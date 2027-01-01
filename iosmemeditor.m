#import <UIKit/UIKit.h>
#import <mach/mach.h>
#import <mach/vm_map.h>
#import <mach-o/dyld.h>
#import <mach-o/nlist.h>
#import <sys/time.h>
#import <time.h>
#import <dlfcn.h>
#import <pthread.h>

#pragma mark - 底層工具與時間倍率核心

static inline BOOL rd32(vm_address_t a, int32_t *v) {
    vm_size_t out = 0; return vm_read_overwrite(mach_task_self(), a, 4, (vm_address_t)v, &out) == KERN_SUCCESS;
}
static inline void wr32(vm_address_t a, int32_t v) {
    vm_write(mach_task_self(), a, (vm_offset_t)&v, 4);
}

static double g_scale = 1.0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int (*orig_gtod)(struct timeval *, void *), (*orig_clk)(clockid_t, struct timespec *);

static double scaleTime(double now, bool *init, double *last, double *virt) {
    pthread_mutex_lock(&g_lock);
    if (!*init) { *last = *virt = now; *init = true; }
    else { double d = now - *last; *last = now; if (d > 0) *virt += d * g_scale; }
    double r = *virt; pthread_mutex_unlock(&g_lock); return r;
}

static int hook_gtod(struct timeval *tv, void *tz) {
    static bool i; static double l, v; int r = orig_gtod(tv, tz);
    if (!r && tv) { double t = scaleTime(tv->tv_sec + tv->tv_usec / 1e6, &i, &l, &v); tv->tv_sec = (time_t)t; tv->tv_usec = (suseconds_t)((t - tv->tv_sec) * 1e6); }
    return r;
}

static int hook_clk(clockid_t id, struct timespec *tp) {
    static bool i; static double l, v; int r = orig_clk(id, tp);
    if (!r && tp && id == CLOCK_MONOTONIC) { double t = scaleTime(tp->tv_sec + tp->tv_nsec / 1e9, &i, &l, &v); tp->tv_sec = (time_t)t; tp->tv_nsec = (long)((t - tp->tv_sec) * 1e9); }
    return r;
}

static void rebind_image(const struct mach_header *hdr, intptr_t slide) {
    const struct mach_header_64 *h = (void *)hdr;
    struct segment_command_64 *le = NULL; struct symtab_command *st = NULL; struct dysymtab_command *dst = NULL;
    uintptr_t cur = (uintptr_t)h + sizeof(*h);
    for (uint32_t i = 0; i < h->ncmds; i++, cur += ((struct load_command *)cur)->cmdsize) {
        struct load_command *c = (void *)cur;
        if (c->cmd == LC_SEGMENT_64 && !strcmp(((struct segment_command_64 *)c)->segname, SEG_LINKEDIT)) le = (void *)c;
        else if (c->cmd == LC_SYMTAB) st = (void *)c;
        else if (c->cmd == LC_DYSYMTAB) dst = (void *)c;
    }
    if (!le || !st || !dst) return;
    uintptr_t base = (uintptr_t)slide + le->vmaddr - le->fileoff;
    struct nlist_64 *syms = (void *)(base + st->symoff);
    char *strs = (void *)(base + st->stroff);
    uint32_t *ind = (void *)(base + dst->indirectsymoff);

    cur = (uintptr_t)h + sizeof(*h);
    for (uint32_t i = 0; i < h->ncmds; i++, cur += ((struct load_command *)cur)->cmdsize) {
        struct segment_command_64 *seg = (void *)cur;
        if (seg->cmd != LC_SEGMENT_64 || (strcmp(seg->segname, SEG_DATA) && strcmp(seg->segname, "__DATA_CONST"))) continue;
        struct section_64 *sects = (void *)(cur + sizeof(*seg));
        for (uint32_t j = 0; j < seg->nsects; j++) {
            uint32_t t = sects[j].flags & SECTION_TYPE;
            if (t != S_LAZY_SYMBOL_POINTERS && t != S_NON_LAZY_SYMBOL_POINTERS) continue;
            uint32_t *idxs = ind + sects[j].reserved1;
            void **ptrs = (void **)((uintptr_t)slide + sects[j].addr);
            for (size_t k = 0; k < sects[j].size / sizeof(void *); k++) {
                uint32_t idx = idxs[k];
                if (idx == INDIRECT_SYMBOL_ABS || idx == INDIRECT_SYMBOL_LOCAL || idx == (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS)) continue;
                char *n = strs + syms[idx].n_un.n_strx;
                void *rep = (*n && !strcmp(n + 1, "gettimeofday")) ? (void *)hook_gtod : (*n && !strcmp(n + 1, "clock_gettime")) ? (void *)hook_clk : NULL;
                if (rep) { vm_protect(mach_task_self(), (vm_address_t)&ptrs[k], sizeof(void *), false, VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY); ptrs[k] = rep; }
            }
        }
    }
}

#pragma mark - 懸浮面板、書籤與凍結核心

@interface RuntimeStateInspector : NSObject <UITableViewDataSource, UITableViewDelegate>
@property (nonatomic, strong) UIButton *toggleBtn;
@property (nonatomic, strong) UILabel *badgeLabel, *speedLabel, *infoLabel;
@property (nonatomic, strong) UIView *panelView, *speedBarView;
@property (nonatomic, strong) UISlider *speedSlider;
@property (nonatomic, strong) UITextField *valueField;
@property (nonatomic, strong) UITableView *tableView;
@property (nonatomic, strong) NSMutableArray<NSNumber *> *results;
@property (nonatomic, strong) NSMutableDictionary<NSNumber *, NSNumber *> *frozenMap;
@property (nonatomic, strong) dispatch_source_t freezeTimer;
@end

@implementation RuntimeStateInspector

+ (instancetype)shared {
    static RuntimeStateInspector *s; static dispatch_once_t t;
    dispatch_once(&t, ^{
        s = [self new]; s.results = [NSMutableArray array]; s.frozenMap = [NSMutableDictionary dictionary];
        s.freezeTimer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0));
        dispatch_source_set_timer(s.freezeTimer, DISPATCH_TIME_NOW, 50 * NSEC_PER_MSEC, 5 * NSEC_PER_MSEC);
        dispatch_source_set_event_handler(s.freezeTimer, ^{
            NSDictionary *snap; @synchronized(s.frozenMap) { if (!s.frozenMap.count) return; snap = [s.frozenMap copy]; }
            [snap enumerateKeysAndObjectsUsingBlock:^(NSNumber *k, NSNumber *v, BOOL *stop) { wr32(k.unsignedLongLongValue, v.intValue); }];
        });
        dispatch_resume(s.freezeTimer);
    });
    return s;
}

- (NSString *)bmKey { return [@"QA_BM_" stringByAppendingString:NSBundle.mainBundle.bundleIdentifier ?: @"App"]; }

- (UIWindow *)activeWin {
    for (UIScene *s in UIApplication.sharedApplication.connectedScenes)
        if (s.activationState == UISceneActivationStateForegroundActive && [s isKindOfClass:UIWindowScene.class])
            for (UIWindow *w in ((UIWindowScene *)s).windows) if (w.isKeyWindow) return w;
    return UIApplication.sharedApplication.windows.firstObject;
}

- (UILabel *)lbl:(NSString *)t f:(CGRect)f c:(UIColor *)c sz:(CGFloat)sz bold:(BOOL)b {
    UILabel *l = [[UILabel alloc] initWithFrame:f]; l.text = t; l.textColor = c;
    l.font = b ? [UIFont boldSystemFontOfSize:sz] : [UIFont systemFontOfSize:sz]; return l;
}

- (UIButton *)btn:(NSString *)t f:(CGRect)f bg:(UIColor *)c act:(SEL)s {
    UIButton *b = [UIButton buttonWithType:UIButtonTypeSystem];
    b.frame = f; b.backgroundColor = c; b.layer.cornerRadius = 8; b.titleLabel.font = [UIFont boldSystemFontOfSize:13];
    [b setTitle:t forState:UIControlStateNormal]; [b setTitleColor:UIColor.whiteColor forState:UIControlStateNormal];
    [b addTarget:self action:s forControlEvents:UIControlEventTouchUpInside]; return b;
}

- (void)showAlert:(NSString *)t msg:(NSString *)m setup:(void(^)(UIAlertController *a))blk {
    UIAlertController *a = [UIAlertController alertControllerWithTitle:t message:m preferredStyle:UIAlertControllerStyleAlert];
    if (blk) blk(a);
    [a addAction:[UIAlertAction actionWithTitle:@"關閉" style:UIAlertActionStyleCancel handler:nil]];
    [self.activeWin.rootViewController presentViewController:a animated:YES completion:nil];
}

- (void)scanRW:(BOOL(^)(vm_address_t base, uint8_t *buf, vm_size_t len))blk done:(void(^)(void))done {
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        mach_port_t task = mach_task_self(); vm_address_t addr = 0; vm_size_t size = 0;
        vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64; mach_port_t obj = MACH_PORT_NULL;
        while (vm_region_64(task, &addr, &size, VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &cnt, &obj) == KERN_SUCCESS) {
            if ((info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE) && size > 0 && size <= 64 * 1024 * 1024) {
                uint8_t *buf = malloc(size);
                if (buf) {
                    vm_size_t out = 0;
                    BOOL stop = (vm_read_overwrite(task, addr, size, (vm_address_t)buf, &out) == KERN_SUCCESS) ? blk(addr, buf, out) : NO;
                    free(buf); if (stop) break;
                }
            }
            addr += size; cnt = VM_REGION_BASIC_INFO_COUNT_64;
        }
        dispatch_async(dispatch_get_main_queue(), done);
    });
}

#pragma mark - 💘 懸浮球與變速滑塊

- (void)attachOverlay {
    UIWindow *win = self.activeWin; if (!win || self.toggleBtn) return;
    self.toggleBtn = [UIButton buttonWithType:UIButtonTypeCustom];
    self.toggleBtn.frame = CGRectMake(20, 120, 54, 54);
    self.toggleBtn.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.85];
    self.toggleBtn.layer.cornerRadius = 27; self.toggleBtn.clipsToBounds = YES; self.toggleBtn.layer.zPosition = 9999;
    self.toggleBtn.layer.borderWidth = 1.5; self.toggleBtn.layer.borderColor = [UIColor colorWithWhite:1 alpha:0.25].CGColor;
    [self.toggleBtn setTitle:@"💘" forState:UIControlStateNormal]; self.toggleBtn.titleLabel.font = [UIFont systemFontOfSize:26];

    self.badgeLabel = [self lbl:@"" f:CGRectMake(5, 36, 44, 16) c:UIColor.systemYellowColor sz:10 bold:YES];
    self.badgeLabel.backgroundColor = [UIColor colorWithWhite:0 alpha:0.8]; self.badgeLabel.textAlignment = NSTextAlignmentCenter;
    self.badgeLabel.layer.cornerRadius = 6; self.badgeLabel.clipsToBounds = YES; self.badgeLabel.hidden = YES;
    [self.toggleBtn addSubview:self.badgeLabel];

    [self.toggleBtn addTarget:self action:@selector(togglePanel) forControlEvents:UIControlEventTouchUpInside];
    [self.toggleBtn addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDrag:)]];
    UILongPressGestureRecognizer *lp = [[UILongPressGestureRecognizer alloc] initWithTarget:self action:@selector(onLongPress:)];
    lp.minimumPressDuration = 0.4; [self.toggleBtn addGestureRecognizer:lp];
    [win addSubview:self.toggleBtn];
}

- (void)onDrag:(UIPanGestureRecognizer *)p {
    CGPoint pt = [p translationInView:self.activeWin];
    self.toggleBtn.center = CGPointMake(self.toggleBtn.center.x + pt.x, self.toggleBtn.center.y + pt.y);
    [p setTranslation:CGPointZero inView:self.activeWin];
}
- (void)onLongPress:(UILongPressGestureRecognizer *)lp { if (lp.state == UIGestureRecognizerStateBegan) [self toggleSpeedBar]; }

- (void)toggleSpeedBar {
    if (self.speedBarView) { [self.speedBarView removeFromSuperview]; self.speedBarView = nil; return; }
    UIWindow *win = self.activeWin; CGFloat w = 260, h = 50, x = self.toggleBtn.frame.origin.x + 60;
    if (x + w > win.bounds.size.width - 15) x = self.toggleBtn.frame.origin.x - w - 8;
    self.speedBarView = [[UIView alloc] initWithFrame:CGRectMake(MAX(15, MIN(x, win.bounds.size.width - w - 15)), MAX(45, MIN(self.toggleBtn.frame.origin.y, win.bounds.size.height - h - 25)), w, h)];
    self.speedBarView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.92]; self.speedBarView.layer.cornerRadius = 25; self.speedBarView.layer.zPosition = 9999;

    self.speedLabel = [self lbl:[NSString stringWithFormat:@"%.1fx", g_scale] f:CGRectMake(12, 10, 44, 30) c:UIColor.systemYellowColor sz:13 bold:YES];
    self.speedLabel.textAlignment = NSTextAlignmentCenter;
    self.speedSlider = [[UISlider alloc] initWithFrame:CGRectMake(58, 10, 125, 30)];
    self.speedSlider.minimumValue = 0; self.speedSlider.maximumValue = 5; self.speedSlider.value = (float)g_scale;
    self.speedSlider.minimumTrackTintColor = UIColor.systemTealColor;
    [self.speedSlider addTarget:self action:@selector(onSlide:) forControlEvents:UIControlEventValueChanged];

    UIButton *cls = [self btn:@"✕" f:CGRectMake(224, 10, 28, 30) bg:UIColor.clearColor act:@selector(toggleSpeedBar)];
    [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal];
    for (UIView *v in @[self.speedLabel, self.speedSlider, [self btn:@"1x" f:CGRectMake(188, 10, 32, 30) bg:[UIColor colorWithWhite:0.28 alpha:1] act:@selector(resetSpeed)], cls]) [self.speedBarView addSubview:v];
    [win addSubview:self.speedBarView];
}

- (void)setScale:(double)s {
    pthread_mutex_lock(&g_lock); g_scale = s; pthread_mutex_unlock(&g_lock);
    self.speedLabel.text = self.badgeLabel.text = [NSString stringWithFormat:@"%.1fx", s];
    self.badgeLabel.hidden = (fabs(s - 1.0) < 0.05);
    self.badgeLabel.textColor = (s == 0.0) ? UIColor.systemRedColor : UIColor.systemYellowColor;
}
- (void)onSlide:(UISlider *)s { [self setScale:round(s.value * 10.0) / 10.0]; }
- (void)resetSpeed { self.speedSlider.value = 1.0; [self setScale:1.0]; }

#pragma mark - 主面板、掃描與凍結

- (void)togglePanel {
    if (self.panelView) { [self.panelView removeFromSuperview]; self.panelView = nil; return; }
    UIWindow *win = self.activeWin; CGFloat w = MIN(win.bounds.size.width - 40, 350), h = 460, w3 = (w - 46) / 3;
    self.panelView = [[UIView alloc] initWithFrame:CGRectMake((win.bounds.size.width - w) / 2, (win.bounds.size.height - h) / 2, w, h)];
    self.panelView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.95]; self.panelView.layer.cornerRadius = 14; self.panelView.layer.zPosition = 9998;

    UIButton *cls = [self btn:@"✕" f:CGRectMake(w - 50, 8, 40, 34) bg:UIColor.clearColor act:@selector(togglePanel)];
    [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal];

    self.valueField = [[UITextField alloc] initWithFrame:CGRectMake(15, 48, w - 30, 36)];
    self.valueField.backgroundColor = [UIColor colorWithWhite:0.22 alpha:1]; self.valueField.textColor = UIColor.whiteColor;
    self.valueField.layer.cornerRadius = 8; self.valueField.placeholder = @"輸入目標測試值 (例如 100)";
    self.valueField.keyboardType = UIKeyboardTypeNumbersAndPunctuation;
    self.valueField.leftView = [[UIView alloc] initWithFrame:CGRectMake(0, 0, 10, 36)]; self.valueField.leftViewMode = UITextFieldViewModeAlways;

    self.infoLabel = [self lbl:[NSString stringWithFormat:@"目前符合：%lu 筆｜凍結中：%lu 筆", (unsigned long)self.results.count, (unsigned long)self.frozenMap.count] f:CGRectMake(15, 174, w - 30, 22) c:UIColor.lightGrayColor sz:12 bold:NO];
    self.tableView = [[UITableView alloc] initWithFrame:CGRectMake(10, 202, w - 20, h - 212) style:UITableViewStylePlain];
    self.tableView.backgroundColor = UIColor.clearColor; self.tableView.dataSource = self; self.tableView.delegate = self;

    for (UIView *v in @[
        [self lbl:@"執行期診斷工具 (Int32)" f:CGRectMake(15, 10, 220, 30) c:UIColor.whiteColor sz:15 bold:YES],
        cls, self.valueField, self.infoLabel, self.tableView,
        [self btn:@"初始掃描" f:CGRectMake(15, 92, w3, 34) bg:UIColor.systemBlueColor act:@selector(runScan)],
        [self btn:@"條件篩選" f:CGRectMake(23 + w3, 92, w3, 34) bg:UIColor.systemGreenColor act:@selector(runFilter)],
        [self btn:@"特徵書籤" f:CGRectMake(31 + w3 * 2, 92, w3, 34) bg:UIColor.systemOrangeColor act:@selector(showBookmarks)],
        [self btn:@"⚡ 全部套用" f:CGRectMake(15, 134, w3, 34) bg:UIColor.systemPurpleColor act:@selector(applyAll)],
        [self btn:@"💾 存書籤" f:CGRectMake(23 + w3, 134, w3, 34) bg:UIColor.systemTealColor act:@selector(saveBookmark)],
        [self btn:@"❄️ 凍結清單" f:CGRectMake(31 + w3 * 2, 134, w3, 34) bg:UIColor.systemIndigoColor act:@selector(showFrozenList)]
    ]) [self.panelView addSubview:v];
    [win addSubview:self.panelView];
}

- (void)runScan {
    [self.valueField resignFirstResponder]; if (!self.valueField.text.length) return;
    int32_t target = (int32_t)self.valueField.text.integerValue; self.infoLabel.text = @"掃描中...";
    NSMutableArray *found = [NSMutableArray array];
    [self scanRW:^BOOL(vm_address_t base, uint8_t *buf, vm_size_t len) {
        for (vm_size_t off = 0; off + 4 <= len; off += 4)
            if (*(int32_t *)(buf + off) == target) { [found addObject:@(base + off)]; if (found.count >= 50000) return YES; }
        return NO;
    } done:^{
        self.results = found; self.infoLabel.text = [NSString stringWithFormat:@"找到 %lu 筆（顯示前 200 筆）", (unsigned long)found.count];
        [self.tableView reloadData];
    }];
}

- (void)runFilter {
    [self.valueField resignFirstResponder]; if (!self.valueField.text.length || !self.results.count) return;
    int32_t target = (int32_t)self.valueField.text.integerValue; NSMutableArray *next = [NSMutableArray array];
    for (NSNumber *n in self.results) { int32_t v = 0; if (rd32(n.unsignedLongLongValue, &v) && v == target) [next addObject:n]; }
    self.results = next; self.infoLabel.text = [NSString stringWithFormat:@"篩選後剩下 %lu 筆", (unsigned long)next.count];
    [self.tableView reloadData];
}

- (void)applyAll {
    if (!self.results.count || self.results.count > 50) { self.infoLabel.text = @"請先篩選到 1~50 筆再操作"; return; }
    [self showAlert:@"同步套用 / 凍結" msg:[NSString stringWithFormat:@"目標為目前這 %lu 個位址", (unsigned long)self.results.count] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入新數值 (例如 99999)"; tf.keyboardType = UIKeyboardTypeNumbersAndPunctuation; }];
        void (^exec)(BOOL) = ^(BOOL f) {
            int32_t val = (int32_t)a.textFields.firstObject.text.integerValue;
            @synchronized(self.frozenMap) { for (NSNumber *n in self.results) { wr32(n.unsignedLongLongValue, val); if (f) self.frozenMap[n] = @(val); } }
            self.infoLabel.text = [NSString stringWithFormat:@"已同步%@ %lu 個位址為 %d %@", f ? @"凍結" : @"更新", (unsigned long)self.results.count, val, f ? @"❄️" : @"✅"];
            [self.tableView reloadData];
        };
        [a addAction:[UIAlertAction actionWithTitle:@"⚡ 瞬間全部寫入" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { exec(NO); }]];
        [a addAction:[UIAlertAction actionWithTitle:@"❄️ 瞬間全部凍結" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { exec(YES); }]];
    }];
}

- (void)showFrozenList {
    NSDictionary *snap; @synchronized(self.frozenMap) { snap = [self.frozenMap copy]; }
    [self showAlert:@"❄️ 凍結清單" msg:snap.count ? @"點擊項目即可單獨解除凍結" : @"目前沒有任何凍結中的位址" setup:^(UIAlertController *a) {
        [snap enumerateKeysAndObjectsUsingBlock:^(NSNumber *k, NSNumber *v, BOOL *stop) {
            [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"0x%llX = %d（點擊解凍）", k.unsignedLongLongValue, v.intValue] style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) {
                @synchronized(self.frozenMap) { [self.frozenMap removeObjectForKey:k]; }
                self.infoLabel.text = [NSString stringWithFormat:@"已解凍 0x%llX 🔓", k.unsignedLongLongValue]; [self.tableView reloadData];
            }]];
        }];
        if (snap.count) [a addAction:[UIAlertAction actionWithTitle:@"🔓 全部解除凍結" style:UIAlertActionStyleDestructive handler:^(UIAlertAction *_) {
            @synchronized(self.frozenMap) { [self.frozenMap removeAllObjects]; }
            self.infoLabel.text = @"已解除所有凍結 🔓"; [self.tableView reloadData];
        }]];
    }];
}

#pragma mark - 獨立群組特徵書籤 (支援指定刪除)

- (void)saveBookmark {
    if (!self.results.count || self.results.count > 10) { self.infoLabel.text = @"請先篩選到 1~10 筆再存書籤！"; return; }
    [self showAlert:@"存成整組特徵書籤" msg:[NSString stringWithFormat:@"將打包目前這 %lu 個位址", (unsigned long)self.results.count] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入書籤名稱 (例如 金幣雙位址)"; }];
        [a addAction:[UIAlertAction actionWithTitle:@"儲存" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) {
            NSString *name = a.textFields.firstObject.text ?: @""; NSMutableArray *pats = [NSMutableArray array];
            int32_t offs[] = {-16, -12, -8, -4, 4, 8, 12, 16};
            for (NSNumber *n in self.results) {
                NSMutableArray *p = [NSMutableArray array];
                for (int i = 0; i < 8 && p.count < 4; i++) { int32_t v = 0; if (rd32(n.unsignedLongLongValue + offs[i], &v) && v) [p addObject:@{@"o": @(offs[i]), @"v": @(v)}]; }
                if (p.count) [pats addObject:p];
            }
            if (!pats.count) { self.infoLabel.text = @"周圍皆為 0，無法建立有效特徵"; return; }
            NSUserDefaults *ud = NSUserDefaults.standardUserDefaults;
            NSMutableArray *list = [[ud arrayForKey:self.bmKey] mutableCopy] ?: [NSMutableArray array];
            [list addObject:@{@"name": name.length ? name : @"未命名群組", @"pats": pats}];
            [ud setObject:list forKey:self.bmKey]; [ud synchronize];
            self.infoLabel.text = [NSString stringWithFormat:@"已儲存「%@」(%lu 位址)", name, (unsigned long)pats.count];
        }]];
    }];
}

- (void)loadBookmark:(NSDictionary *)bm {
    NSArray<NSArray *> *pats = bm[@"pats"]; if (!pats.count) return;
    struct { int pc[10]; int32_t po[10][8], pv[10][8]; } d = {0};
    int gc = (int)MIN(pats.count, 10);
    for (int g = 0; g < gc; g++) {
        d.pc[g] = (int)MIN(pats[g].count, 8);
        for (int i = 0; i < d.pc[g]; i++) {
            d.po[g][i] = [pats[g][i][@"o"] intValue];
            d.pv[g][i] = [pats[g][i][@"v"] intValue];
        }
    }
    self.infoLabel.text = [NSString stringWithFormat:@"正在定位「%@」...", bm[@"name"]];
    NSMutableArray *found = [NSMutableArray array];
    [self scanRW:^BOOL(vm_address_t base, uint8_t *buf, vm_size_t len) {
        if (len <= 36) return NO;
        for (vm_size_t off = 16; off + 20 <= len; off += 4) {
            for (int g = 0; g < gc; g++) {
                BOOL ok = YES;
                for (int i = 0; i < d.pc[g]; i++)
                    if (*(int32_t *)(buf + off + d.po[g][i]) != d.pv[g][i]) { ok = NO; break; }
                if (ok) { [found addObject:@(base + off)]; break; }
            }
            if (found.count >= 50) return YES;
        }
        return NO;
    } done:^{
        self.results = found; self.infoLabel.text = [NSString stringWithFormat:@"定位完成：找到 %lu 個位址", (unsigned long)found.count];
        [self.tableView reloadData]; if (found.count) [self applyAll];
    }];
}

- (void)showBookmarks {
    NSArray *list = [NSUserDefaults.standardUserDefaults arrayForKey:self.bmKey];
    [self showAlert:@"特徵書籤清單" msg:list.count ? @"點擊項目即可自動定位並修改/凍結" : @"目前沒有書籤" setup:^(UIAlertController *a) {
        for (NSDictionary *bm in list)
            [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"%@ (%lu位址)", bm[@"name"], (unsigned long)[bm[@"pats"] count]] style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { [self loadBookmark:bm]; }]];
        if (list.count) [a addAction:[UIAlertAction actionWithTitle:@"🗑️ 刪除指定書籤" style:UIAlertActionStyleDestructive handler:^(UIAlertAction *_) {
            NSMutableArray *mut = [list mutableCopy];
            [self showAlert:@"刪除指定書籤" msg:@"點擊要刪除的項目" setup:^(UIAlertController *d) {
                for (NSUInteger i = 0; i < mut.count; i++) {
                    NSString *name = mut[i][@"name"];
                    [d addAction:[UIAlertAction actionWithTitle:[@"刪除：" stringByAppendingString:name] style:UIAlertActionStyleDestructive handler:^(UIAlertAction *_) {
                        [mut removeObjectAtIndex:i]; [NSUserDefaults.standardUserDefaults setObject:mut forKey:self.bmKey];
                        self.infoLabel.text = [NSString stringWithFormat:@"已刪除「%@」🗑️", name];
                    }]];
                }
            }];
        }]];
    }];
}

#pragma mark - 列表顯示與單筆操作

- (NSInteger)tableView:(UITableView *)tv numberOfRowsInSection:(NSInteger)s { return MIN(self.results.count, 200); }

- (UITableViewCell *)tableView:(UITableView *)tv cellForRowAtIndexPath:(NSIndexPath *)ip {
    UITableViewCell *c = [tv dequeueReusableCellWithIdentifier:@"c"] ?: [[UITableViewCell alloc] initWithStyle:UITableViewCellStyleValue1 reuseIdentifier:@"c"];
    c.backgroundColor = UIColor.clearColor; c.textLabel.textColor = UIColor.whiteColor; c.textLabel.font = [UIFont fontWithName:@"Menlo" size:12];
    NSNumber *n = self.results[ip.row]; BOOL f; @synchronized(self.frozenMap) { f = (self.frozenMap[n] != nil); }
    int32_t v = 0; rd32(n.unsignedLongLongValue, &v);
    c.textLabel.text = [NSString stringWithFormat:@"0x%llX", n.unsignedLongLongValue];
    c.detailTextLabel.text = f ? [NSString stringWithFormat:@"❄️ %d", v] : [NSString stringWithFormat:@"%d", v];
    c.detailTextLabel.textColor = f ? UIColor.systemTealColor : UIColor.systemYellowColor;
    return c;
}

- (void)tableView:(UITableView *)tv didSelectRowAtIndexPath:(NSIndexPath *)ip {
    [tv deselectRowAtIndexPath:ip animated:YES];
    NSNumber *n = self.results[ip.row]; vm_address_t addr = n.unsignedLongLongValue;
    int32_t cur = 0; rd32(addr, &cur); BOOL f; @synchronized(self.frozenMap) { f = (self.frozenMap[n] != nil); }
    [self showAlert:@"單筆更新 / 凍結" msg:[NSString stringWithFormat:@"位址: 0x%llX（目前: %d）", (unsigned long long)addr, cur] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入新數值（留空則沿用現值）"; tf.keyboardType = UIKeyboardTypeNumbersAndPunctuation; }];
        int32_t (^getV)(void) = ^{ NSString *t = a.textFields.firstObject.text; return t.length ? (int32_t)t.integerValue : cur; };
        [a addAction:[UIAlertAction actionWithTitle:@"套用一次" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { wr32(addr, getV()); [self.tableView reloadData]; }]];
        [a addAction:[UIAlertAction actionWithTitle:@"❄️ 凍結數值" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) {
            int32_t v = getV(); wr32(addr, v); @synchronized(self.frozenMap) { self.frozenMap[n] = @(v); }
            self.infoLabel.text = [NSString stringWithFormat:@"已凍結 0x%llX = %d ❄️", (unsigned long long)addr, v]; [self.tableView reloadData];
        }]];
        if (f) [a addAction:[UIAlertAction actionWithTitle:@"🔓 解除凍結" style:UIAlertActionStyleDestructive handler:^(UIAlertAction *_) {
            @synchronized(self.frozenMap) { [self.frozenMap removeObjectForKey:n]; }
            self.infoLabel.text = [NSString stringWithFormat:@"已解凍 0x%llX 🔓", (unsigned long long)addr]; [self.tableView reloadData];
        }]];
    }];
}

@end

__attribute__((constructor))
static void initInspector() {
    orig_gtod = dlsym(RTLD_DEFAULT, "gettimeofday"); orig_clk = dlsym(RTLD_DEFAULT, "clock_gettime");
    if (orig_gtod && orig_clk) _dyld_register_func_for_add_image(rebind_image);
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 3 * NSEC_PER_SEC), dispatch_get_main_queue(), ^{ [RuntimeStateInspector.shared attachOverlay]; });
}
