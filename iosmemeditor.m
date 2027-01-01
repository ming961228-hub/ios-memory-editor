#import <UIKit/UIKit.h>
#import <mach/mach.h>
#import <mach/vm_map.h>
#import <mach-o/dyld.h>
#import <mach-o/nlist.h>
#import <sys/time.h>#import <UIKit/UIKit.h>
#import <mach/mach.h>
#import <mach/vm_map.h>
#import <mach-o/dyld.h>
#import <mach-o/nlist.h>
#import <sys/time.h>
#import <time.h>
#import <dlfcn.h>
#import <pthread.h>
#import <math.h>
#import <stdio.h>
#import <unistd.h>
#import <objc/runtime.h>

#pragma mark - 數值核心與時間倍率 Hook

typedef struct { vm_address_t base; uint32_t cnt; uint64_t foff; uint8_t *mask; } FReg;
typedef struct {
    int bc, bt[16], gc[16], pc[16][10], align[16][10], bestSc[16][10];
    int32_t po[16][10][6], minO[16][10], maxO[16][10];
    uint32_t pv[16][10][6];
    uint64_t v0[16][10];
    uint8_t hasV0[16][10];
    vm_address_t bestAddr[16][10];
} BMScan;

static const size_t FZ_CHUNK = 1024 * 1024;
static NSString *tName(int t) { return t == 1 ? @"Int64" : t == 2 ? @"Float" : t == 3 ? @"Double" : @"Int32"; }
static inline size_t vSize(int t) { return (t == 1 || t == 3) ? 8 : 4; }

static inline BOOL rdRaw(vm_address_t a, int t, uint64_t *out) {
    *out = 0; vm_size_t sz = 0;
    return vm_read_overwrite(mach_task_self(), a, vSize(t), (vm_address_t)out, &sz) == KERN_SUCCESS;
}
static inline BOOL wrRaw(vm_address_t a, int t, uint64_t v) {
    return vm_write(mach_task_self(), a, (vm_offset_t)&v, (mach_msg_type_number_t)vSize(t)) == KERN_SUCCESS;
}
static inline uint64_t parseRaw(NSString *s, int t) {
    const char *cs = s.UTF8String ?: "";
    if (t == 1) return (strchr(cs, 'e') || strchr(cs, 'E')) ? (uint64_t)(int64_t)strtod(cs, NULL) : (uint64_t)strtoll(cs, NULL, 10);
    if (t == 2) { float f = (float)strtod(cs, NULL); uint32_t u = 0; memcpy(&u, &f, 4); return u; }
    if (t == 3) { double d = strtod(cs, NULL); uint64_t u = 0; memcpy(&u, &d, 8); return u; }
    return (uint32_t)(int32_t)((strchr(cs, 'e') || strchr(cs, 'E')) ? (int64_t)strtod(cs, NULL) : strtoll(cs, NULL, 10));
}
static inline double toDbl(uint64_t r, int t) {
    if (t == 1) return (double)(int64_t)r;
    if (t == 2) { float f = 0; uint32_t u = (uint32_t)r; memcpy(&f, &u, 4); return (double)f; }
    if (t == 3) { double d = 0; memcpy(&d, &r, 8); return d; }
    return (double)(int32_t)r;
}
static inline NSString *fmtRaw(uint64_t r, int t) {
    if (t == 1) return [NSString stringWithFormat:@"%lld", (int64_t)r];
    if (t == 2) { float f = 0; uint32_t u = (uint32_t)r; memcpy(&f, &u, 4); return [NSString stringWithFormat:@"%.2f", f]; }
    if (t == 3) { double d = 0; memcpy(&d, &r, 8); return (fabs(d) >= 1e9) ? [NSString stringWithFormat:@"%.3e", d] : [NSString stringWithFormat:@"%.2f", d]; }
    return [NSString stringWithFormat:@"%d", (int32_t)r];
}
typedef struct { int mode; uint64_t tgt; double lo, hi, delta; uint32_t xorTgt; } QSpec;
static QSpec parseQuery(NSString *raw, int t, BOOL isFilter) {
    QSpec q = {0};
    NSString *s = [raw stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet];
    if (!s.length) return q;
    unichar c0 = [s characterAtIndex:0];
    if (c0 == 'x' || c0 == 'X') {
        q.mode = 7; q.xorTgt = (uint32_t)(int32_t)strtoll([s substringFromIndex:1].UTF8String ?: "", NULL, 10); return q;
    }
    NSRange tilde = [s rangeOfString:@"~"];
    if (tilde.location != NSNotFound) {
        q.mode = 5;
        double a = strtod([s substringToIndex:tilde.location].UTF8String ?: "", NULL);
        double b = strtod([s substringFromIndex:tilde.location + 1].UTF8String ?: "", NULL);
        q.lo = MIN(a, b); q.hi = MAX(a, b); return q;
    }
    if (c0 == '+' || (isFilter && c0 == '-')) {
        q.mode = 6; q.delta = strtod(s.UTF8String ?: "", NULL); return q;
    }
    q.mode = 0; q.tgt = parseRaw(s, t); return q;
}
static inline BOOL cmpRaw(uint64_t cur, uint64_t old, uint64_t tgt, int t, int m) {
    if (t == 2) {
        float c, o, g; uint32_t uc = (uint32_t)cur, uo = (uint32_t)old, ug = (uint32_t)tgt;
        memcpy(&c, &uc, 4); memcpy(&o, &uo, 4); memcpy(&g, &ug, 4);
        if (isnan(c) || isinf(c)) return NO;
        return m == 0 ? fabsf(c - g) < 0.01f : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
    }
    if (t == 3) {
        double c, o, g; memcpy(&c, &cur, 8); memcpy(&o, &old, 8); memcpy(&g, &tgt, 8);
        if (isnan(c) || isinf(c)) return NO;
        return m == 0 ? fabs(c - g) < 0.01 : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
    }
    if (t == 1) {
        int64_t c = (int64_t)cur, o = (int64_t)old, g = (int64_t)tgt;
        return m == 0 ? c == g : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
    }
    int32_t c = (int32_t)cur, o = (int32_t)old, g = (int32_t)tgt;
    return m == 0 ? c == g : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
}
static inline BOOL cmpQ(uint64_t cur, uint64_t old, int t, QSpec q) {
    if (q.mode == 5) { double cd = toDbl(cur, t); return !isnan(cd) && !isinf(cd) && cd >= q.lo && cd <= q.hi; }
    if (q.mode == 6) {
        double cd = toDbl(cur, t), od = toDbl(old, t);
        return !isnan(cd) && !isinf(cd) && !isnan(od) && !isinf(od) && fabs((cd - od) - q.delta) < (t >= 2 ? 0.01 : 0.5);
    }
    return cmpRaw(cur, old, q.tgt, t, q.mode);
}

static NSDictionary *findStaticAddr(vm_address_t addr) {
    uint32_t cnt = _dyld_image_count();
    for (uint32_t i = 0; i < cnt; i++) {
        const struct mach_header_64 *h = (const struct mach_header_64 *)_dyld_get_image_header(i);
        if (!h || h->magic != MH_MAGIC_64) continue;
        intptr_t slide = _dyld_get_image_vmaddr_slide(i);
        uintptr_t cur = (uintptr_t)h + sizeof(*h);
        for (uint32_t j = 0; j < h->ncmds; j++, cur += ((struct load_command *)cur)->cmdsize) {
            struct segment_command_64 *seg = (void *)cur;
            if (seg->cmd != LC_SEGMENT_64) continue;
            uintptr_t start = (uintptr_t)seg->vmaddr + (uintptr_t)slide;
            if (addr >= start && addr < start + seg->vmsize) {
                const char *fn = _dyld_get_image_name(i); if (!fn) return nil;
                NSString *img = [NSString stringWithUTF8String:fn].lastPathComponent;
                return @{@"img": img, @"u": @((uint64_t)((int64_t)addr - slide))};
            }
        }
    }
    return nil;
}

static vm_address_t resolveStaticAddr(NSDictionary *st) {
    NSString *img = st[@"img"]; if (!img.length) return 0;
    uint64_t unslid = [st[@"u"] unsignedLongLongValue];
    uint32_t cnt = _dyld_image_count();
    for (uint32_t i = 0; i < cnt; i++) {
        const char *fn = _dyld_get_image_name(i);
        if (fn && [[NSString stringWithUTF8String:fn].lastPathComponent isEqualToString:img])
            return (vm_address_t)((int64_t)unslid + _dyld_get_image_vmaddr_slide(i));
    }
    return 0;
}

static inline BOOL isLikelyPtr64(vm_address_t a) {
    uint64_t u64 = 0;
    if (!rdRaw(a & ~7ULL, 1, &u64)) return NO;
    return ((u64 >> 32) != 0 && (uint32_t)u64 >= 0x10000);
}

static double g_scale = 1.0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int (*orig_gtod)(struct timeval *, void *), (*orig_clk)(clockid_t, struct timespec *);
static uint64_t (*orig_mat)(void), (*orig_mct)(void), (*orig_clkn)(clockid_t);
static double (*orig_camt)(void), (*orig_cfat)(void);

static double scaleTime(double now, bool *init, double *last, double *virt) {
    pthread_mutex_lock(&g_lock);
    if (!*init) { *last = *virt = now; *init = true; }
    else { double d = now - *last; *last = now; if (d > 0) *virt += (d > 1.0 ? d : d * g_scale); }
    double r = *virt; pthread_mutex_unlock(&g_lock); return r;
}
static uint64_t scaleTicks(uint64_t now, uint64_t maxStep, bool *init, uint64_t *last, uint64_t *virt, double *frac) {
    pthread_mutex_lock(&g_lock);
    if (!*init) { *last = *virt = now; *init = true; }
    else if (now > *last) {
        uint64_t d = now - *last; *last = now;
        if (d > maxStep) *virt += d;
        else { *frac += (double)d * g_scale; uint64_t inc = (uint64_t)*frac; *virt += inc; *frac -= (double)inc; }
    }
    uint64_t r = *virt; pthread_mutex_unlock(&g_lock); return r;
}
static inline int clkSlot(clockid_t id) {
    return id == CLOCK_MONOTONIC ? 0 : id == CLOCK_UPTIME_RAW ? 1 : id == CLOCK_MONOTONIC_RAW ? 2 : -1;
}
static int hook_gtod(struct timeval *tv, void *tz) {
    static bool i; static double l, v; int r = orig_gtod(tv, tz);
    if (!r && tv) { double t = scaleTime(tv->tv_sec + tv->tv_usec / 1e6, &i, &l, &v); tv->tv_sec = (time_t)t; tv->tv_usec = (suseconds_t)((t - tv->tv_sec) * 1e6); }
    return r;
}
static int hook_clk(clockid_t id, struct timespec *tp) {
    static bool i[3]; static double l[3], v[3]; int r = orig_clk(id, tp), k = clkSlot(id);
    if (!r && tp && k >= 0) { double t = scaleTime(tp->tv_sec + tp->tv_nsec / 1e9, &i[k], &l[k], &v[k]); tp->tv_sec = (time_t)t; tp->tv_nsec = (long)((t - tp->tv_sec) * 1e9); }
    return r;
}
static uint64_t hook_clkn(clockid_t id) {
    static bool i[3]; static uint64_t l[3], v[3]; static double f[3]; uint64_t now = orig_clkn(id); int k = clkSlot(id);
    return k >= 0 ? scaleTicks(now, 1000000000ULL, &i[k], &l[k], &v[k], &f[k]) : now;
}
static uint64_t hook_mat(void) { static bool i; static uint64_t l, v; static double f; return scaleTicks(orig_mat(), 24000000ULL, &i, &l, &v, &f); }
static uint64_t hook_mct(void) { static bool i; static uint64_t l, v; static double f; return scaleTicks(orig_mct(), 24000000ULL, &i, &l, &v, &f); }
static double hook_camt(void) { static bool i; static double l, v; return scaleTime(orig_camt(), &i, &l, &v); }
static double hook_cfat(void) { static bool i; static double l, v; return scaleTime(orig_cfat(), &i, &l, &v); }

static void rebind_image(const struct mach_header *hdr, intptr_t slide) {
    static const char *selfPath = NULL;
    if (!selfPath) { Dl_info si; if (dladdr((void *)rebind_image, &si)) selfPath = si.dli_fname; }
    Dl_info di;
    if (dladdr(hdr, &di) && di.dli_fname && ((selfPath && !strcmp(di.dli_fname, selfPath)) || !strncmp(di.dli_fname, "/System/", 8) || !strncmp(di.dli_fname, "/usr/lib/", 9))) return;
    const struct mach_header_64 *h = (const struct mach_header_64 *)hdr;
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
        if (seg->cmd != LC_SEGMENT_64 || (strcmp(seg->segname, SEG_DATA) && strcmp(seg->segname, "__DATA_CONST") && strcmp(seg->segname, "__AUTH_CONST"))) continue;
        struct section_64 *sects = (void *)(cur + sizeof(*seg));
        for (uint32_t j = 0; j < seg->nsects; j++) {
            uint32_t t = sects[j].flags & SECTION_TYPE;
            if (t != S_LAZY_SYMBOL_POINTERS && t != S_NON_LAZY_SYMBOL_POINTERS) continue;
            uint32_t *idxs = ind + sects[j].reserved1;
            void **ptrs = (void **)((uintptr_t)slide + sects[j].addr);
            for (size_t k = 0; k < sects[j].size / sizeof(void *); k++) {
                uint32_t idx = idxs[k];
                if (idx == INDIRECT_SYMBOL_ABS || idx == INDIRECT_SYMBOL_LOCAL || idx == (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS)) continue;
                char *n = strs + syms[idx].n_un.n_strx; void *rep = NULL;
                if (*n) {
                    const char *s = n + 1;
                    if (orig_gtod && !strcmp(s, "gettimeofday")) rep = (void *)hook_gtod;
                    else if (orig_clk && !strcmp(s, "clock_gettime")) rep = (void *)hook_clk;
                    else if (orig_clkn && !strcmp(s, "clock_gettime_nsec_np")) rep = (void *)hook_clkn;
                    else if (orig_mat && !strcmp(s, "mach_absolute_time")) rep = (void *)hook_mat;
                    else if (orig_mct && !strcmp(s, "mach_continuous_time")) rep = (void *)hook_mct;
                    else if (orig_camt && !strcmp(s, "CACurrentMediaTime")) rep = (void *)hook_camt;
                    else if (orig_cfat && !strcmp(s, "CFAbsoluteTimeGetCurrent")) rep = (void *)hook_cfat;
                }
                if (rep && vm_protect(mach_task_self(), (vm_address_t)&ptrs[k], sizeof(void *), false, VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY) == KERN_SUCCESS) ptrs[k] = rep;
            }
        }
    }
}

#pragma mark - 主核心介面

@interface OverlayWindow : UIWindow @end
@implementation OverlayWindow
- (UIView *)hitTest:(CGPoint)p withEvent:(UIEvent *)e {
    UIView *v = [super hitTest:p withEvent:e];
    return (v == self || v == self.rootViewController.view) ? nil : v;
}
@end

@interface RuntimeStateInspector : NSObject <UITableViewDataSource, UITableViewDelegate>
@property (nonatomic, strong) OverlayWindow *overlayWin;
@property (nonatomic, strong) UIButton *toggleBtn, *typeBtn, *subActBtn;
@property (nonatomic, strong) UILabel *badgeLabel, *speedLabel, *infoLabel, *subTitle, *subInfo;
@property (nonatomic, strong) UIView *panelView, *speedBarView, *subView;
@property (nonatomic, strong) UISlider *speedSlider;
@property (nonatomic, strong) UITextField *valueField;
@property (nonatomic, strong) UITableView *tableView, *subTV;
@property (nonatomic, strong) NSMutableArray<NSNumber *> *results, *lastVals;
@property (nonatomic, strong) NSMutableDictionary<NSNumber *, NSDictionary *> *frozenMap;
@property (nonatomic, strong) NSArray<NSNumber *> *frozenKeys;
@property (nonatomic, strong) NSMutableDictionary<NSString *, NSArray<NSNumber *> *> *bmAddrs;
@property (nonatomic, strong) dispatch_source_t freezeTimer;
@end

@implementation RuntimeStateInspector {
    FReg *_fregs; int _fregCnt, _valType, _fzType, _subMode, _nearType;
    vm_address_t _nearBase; BOOL _busy, _xorMode;
}

+ (instancetype)shared {
    static RuntimeStateInspector *s; static dispatch_once_t t;
    dispatch_once(&t, ^{
        s = [self new]; s.results = [NSMutableArray array]; s.lastVals = [NSMutableArray array];
        s.frozenMap = [NSMutableDictionary dictionary]; s.frozenKeys = @[]; s.bmAddrs = [NSMutableDictionary dictionary];
        NSMutableDictionary<NSNumber *, NSNumber *> *fails = [NSMutableDictionary dictionary];
        s.freezeTimer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0));
        dispatch_source_set_timer(s.freezeTimer, DISPATCH_TIME_NOW, 50 * NSEC_PER_MSEC, 5 * NSEC_PER_MSEC);
        dispatch_source_set_event_handler(s.freezeTimer, ^{
            static int tick = 0;
            if (++tick >= 10) { tick = 0; dispatch_async(dispatch_get_main_queue(), ^{ if (s.panelView && !s->_busy) [s refreshVisible]; }); }
            NSDictionary *snap; @synchronized(s.frozenMap) { if (!s.frozenMap.count) return; snap = [s.frozenMap copy]; }
            __block NSMutableArray<NSNumber *> *dead = nil;
            [snap enumerateKeysAndObjectsUsingBlock:^(NSNumber *k, NSDictionary *d, BOOL *stop) {
                if (wrRaw(k.unsignedLongLongValue, [d[@"t"] intValue], [d[@"v"] unsignedLongLongValue])) {
                    [fails removeObjectForKey:k];
                } else {
                    int fc = [fails[k] intValue] + 1;
                    if (fc >= 5) { if (!dead) dead = [NSMutableArray array]; [dead addObject:k]; [fails removeObjectForKey:k]; }
                    else fails[k] = @(fc);
                }
            }];
            if (dead.count) {
                @synchronized(s.frozenMap) { [s.frozenMap removeObjectsForKeys:dead]; }
                dispatch_async(dispatch_get_main_queue(), ^{ if (s.panelView) [s reloadUI]; });
            }
        });
        dispatch_resume(s.freezeTimer);
    });
    return s;
}

- (NSString *)bmKey { return [@"QA_BM_" stringByAppendingString:NSBundle.mainBundle.bundleIdentifier ?: @"App"]; }
- (NSArray *)bmList { return [NSUserDefaults.standardUserDefaults arrayForKey:self.bmKey] ?: @[]; }
- (NSString *)fzPath { return [NSTemporaryDirectory() stringByAppendingPathComponent:@"iosmem_fz.bin"]; }
- (BOOL)isFrozen:(NSArray<NSNumber *> *)addrs { @synchronized(self.frozenMap) { for (NSNumber *n in addrs) if (self.frozenMap[n]) return YES; } return NO; }
- (void)hideKB { [self.valueField resignFirstResponder]; }

- (void)clearFuzzy {
    for (int i = 0; i < _fregCnt; i++) free(_fregs[i].mask);
    free(_fregs); _fregs = NULL; _fregCnt = 0; unlink(self.fzPath.UTF8String);
}

- (void)reloadUI {
    @synchronized(self.frozenMap) { self.frozenKeys = [self.frozenMap.allKeys sortedArrayUsingSelector:@selector(compare:)]; }
    [self.tableView reloadData]; [self.subTV reloadData];
}

- (UIWindowScene *)activeScene {
    for (UIScene *s in UIApplication.sharedApplication.connectedScenes)
        if (s.activationState == UISceneActivationStateForegroundActive && [s isKindOfClass:UIWindowScene.class])
            return (UIWindowScene *)s;
    return nil;
}

- (UIView *)hostView { return self.overlayWin.rootViewController.view; }

- (UIViewController *)topVC {
    UIViewController *vc = self.overlayWin.rootViewController;
    while (vc.presentedViewController) vc = vc.presentedViewController;
    return vc;
}

- (UILabel *)lbl:(NSString *)t f:(CGRect)f c:(UIColor *)c sz:(CGFloat)sz b:(BOOL)b {
    UILabel *l = [[UILabel alloc] initWithFrame:f]; l.text = t; l.textColor = c;
    l.font = b ? [UIFont boldSystemFontOfSize:sz] : [UIFont systemFontOfSize:sz]; return l;
}

- (UIButton *)btn:(NSString *)t f:(CGRect)f bg:(UIColor *)c act:(SEL)s {
    UIButton *b = [UIButton buttonWithType:UIButtonTypeSystem];
    b.frame = f; b.backgroundColor = c; b.layer.cornerRadius = 8; b.titleLabel.font = [UIFont boldSystemFontOfSize:12.5];
    [b setTitle:t forState:UIControlStateNormal]; [b setTitleColor:UIColor.whiteColor forState:UIControlStateNormal];
    [b addTarget:self action:s forControlEvents:UIControlEventTouchUpInside]; return b;
}

- (UITableView *)mkTV:(CGRect)f {
    UITableView *t = [[UITableView alloc] initWithFrame:f style:UITableViewStylePlain];
    t.backgroundColor = UIColor.clearColor; t.dataSource = self; t.delegate = self; return t;
}

- (void)showAlert:(NSString *)t msg:(NSString *)m setup:(void(^)(UIAlertController *a))blk {
    UIViewController *vc = self.topVC; if (!vc) return;
    UIAlertController *a = [UIAlertController alertControllerWithTitle:t message:m preferredStyle:UIAlertControllerStyleAlert];
    if (blk) blk(a);
    [a addAction:[UIAlertAction actionWithTitle:@"關閉" style:UIAlertActionStyleCancel handler:nil]];
    [vc presentViewController:a animated:YES completion:nil];
}

- (void)scanRWWithOverlap:(vm_size_t)ovl block:(BOOL(^)(vm_address_t base, uint8_t *buf, vm_size_t len))blk done:(void(^)(void))done {
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        mach_port_t task = mach_task_self(); vm_address_t addr = 0; vm_size_t size = 0;
        vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64; mach_port_t obj = MACH_PORT_NULL;
        uint8_t *buf = malloc(FZ_CHUNK);
        vm_size_t step = (ovl < FZ_CHUNK) ? (FZ_CHUNK - ovl) : FZ_CHUNK;
        while (buf && vm_region_64(task, &addr, &size, VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &cnt, &obj) == KERN_SUCCESS) {
            if ((info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE) && size > 0 && size <= 64 * 1024 * 1024) {
                BOOL stop = NO;
                for (vm_size_t off = 0; off < size; off += step) {
                    vm_size_t ch = MIN(FZ_CHUNK, size - off), out = 0;
                    if (vm_read_overwrite(task, addr + off, ch, (vm_address_t)buf, &out) == KERN_SUCCESS && out > 0) {
                        if (blk(addr + off, buf, out)) { stop = YES; break; }
                    }
                    if (off + ch >= size) break;
                }
                if (stop) break;
            }
            addr += size; cnt = VM_REGION_BASIC_INFO_COUNT_64;
        }
        free(buf);
        dispatch_async(dispatch_get_main_queue(), done);
    });
}

#pragma mark - 懸浮球與變速滑塊

- (void)fadeOverlay {
    if (self.toggleBtn) [UIView animateWithDuration:0.3 animations:^{ self.toggleBtn.alpha = 0.8; }];
}
- (void)bumpOverlayAlpha {
    if (!self.toggleBtn) return;
    self.toggleBtn.alpha = 1.0;
    [NSObject cancelPreviousPerformRequestsWithTarget:self selector:@selector(fadeOverlay) object:nil];
    [self performSelector:@selector(fadeOverlay) withObject:nil afterDelay:3.0];
}
- (void)clampOverlay {
    UIView *hv = self.hostView; if (!hv) return;
    CGSize bs = hv.bounds.size;
    if (self.toggleBtn) {
        CGPoint c = self.toggleBtn.center;
        self.toggleBtn.center = CGPointMake(MAX(30, MIN(c.x, bs.width - 30)), MAX(45, MIN(c.y, bs.height - 30)));
    }
    if (self.panelView) {
        CGPoint c = self.panelView.center; CGFloat hw = self.panelView.bounds.size.width / 2, hh = self.panelView.bounds.size.height / 2;
        self.panelView.center = CGPointMake(MAX(hw, MIN(c.x, bs.width - hw)), MAX(hh, MIN(c.y, bs.height - hh)));
    }
}
- (void)onRotate {
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.25 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{ [self clampOverlay]; });
}

- (void)attachOverlay {
    if (self.toggleBtn) return;
    UIWindowScene *ws = self.activeScene;
    self.overlayWin = ws ? [[OverlayWindow alloc] initWithWindowScene:ws] : [[OverlayWindow alloc] initWithFrame:UIScreen.mainScreen.bounds];
    self.overlayWin.windowLevel = UIWindowLevelStatusBar + 1000;
    self.overlayWin.backgroundColor = UIColor.clearColor;
    UIViewController *rc = [UIViewController new]; rc.view.backgroundColor = UIColor.clearColor;
    self.overlayWin.rootViewController = rc;
    self.overlayWin.hidden = NO;

    self.toggleBtn = [UIButton buttonWithType:UIButtonTypeCustom];
    self.toggleBtn.frame = CGRectMake(20, 120, 54, 54);
    self.toggleBtn.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.85];
    self.toggleBtn.layer.cornerRadius = 27; self.toggleBtn.clipsToBounds = YES; self.toggleBtn.layer.zPosition = 9999;
    self.toggleBtn.layer.borderWidth = 2.0; self.toggleBtn.layer.borderColor = [UIColor colorWithWhite:1 alpha:0.65].CGColor;
    [self.toggleBtn setTitle:@"💘" forState:UIControlStateNormal]; self.toggleBtn.titleLabel.font = [UIFont systemFontOfSize:26];

    self.badgeLabel = [self lbl:@"" f:CGRectMake(5, 36, 44, 16) c:UIColor.systemYellowColor sz:10 b:YES];
    self.badgeLabel.backgroundColor = [UIColor colorWithWhite:0 alpha:0.8]; self.badgeLabel.textAlignment = NSTextAlignmentCenter; self.badgeLabel.adjustsFontSizeToFitWidth = YES;
    self.badgeLabel.layer.cornerRadius = 6; self.badgeLabel.clipsToBounds = YES; self.badgeLabel.hidden = YES;
    [self.toggleBtn addSubview:self.badgeLabel];

    [self.toggleBtn addTarget:self action:@selector(togglePanel) forControlEvents:UIControlEventTouchUpInside];
    [self.toggleBtn addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDragBtn:)]];
    UILongPressGestureRecognizer *lp = [[UILongPressGestureRecognizer alloc] initWithTarget:self action:@selector(onLongPress:)];
    lp.minimumPressDuration = 0.4; [self.toggleBtn addGestureRecognizer:lp];
    [self.hostView addSubview:self.toggleBtn];
    [NSNotificationCenter.defaultCenter addObserver:self selector:@selector(onRotate) name:UIDeviceOrientationDidChangeNotification object:nil];
    [self bumpOverlayAlpha];
}

- (void)dragView:(UIView *)v pan:(UIPanGestureRecognizer *)p {
    CGPoint pt = [p translationInView:self.hostView];
    v.center = CGPointMake(v.center.x + pt.x, v.center.y + pt.y); [p setTranslation:CGPointZero inView:self.hostView];
}
- (void)onDragBtn:(UIPanGestureRecognizer *)p {
    [self bumpOverlayAlpha]; [self dragView:self.toggleBtn pan:p];
    if (p.state == UIGestureRecognizerStateEnded || p.state == UIGestureRecognizerStateCancelled) [self clampOverlay];
}
- (void)onDragPanel:(UIPanGestureRecognizer *)p { [self dragView:self.panelView pan:p]; }
- (void)onLongPress:(UILongPressGestureRecognizer *)lp { if (lp.state == UIGestureRecognizerStateBegan) { [self bumpOverlayAlpha]; [self toggleSpeedBar]; } }

- (void)toggleSpeedBar {
    if (self.speedBarView) { [self.speedBarView removeFromSuperview]; self.speedBarView = nil; return; }
    UIView *hv = self.hostView; CGFloat w = 260, h = 50, x = self.toggleBtn.frame.origin.x + 60;
    if (x + w > hv.bounds.size.width - 15) x = self.toggleBtn.frame.origin.x - w - 8;
    self.speedBarView = [[UIView alloc] initWithFrame:CGRectMake(MAX(15, MIN(x, hv.bounds.size.width - w - 15)), MAX(45, MIN(self.toggleBtn.frame.origin.y, hv.bounds.size.height - h - 25)), w, h)];
    self.speedBarView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.92]; self.speedBarView.layer.cornerRadius = 25; self.speedBarView.layer.zPosition = 9999;

    self.speedLabel = [self lbl:[NSString stringWithFormat:@"%.1fx", g_scale] f:CGRectMake(10, 10, 48, 30) c:UIColor.systemYellowColor sz:13 b:YES];
    self.speedLabel.textAlignment = NSTextAlignmentCenter; self.speedLabel.adjustsFontSizeToFitWidth = YES;
    self.speedSlider = [[UISlider alloc] initWithFrame:CGRectMake(60, 10, 123, 30)];
    self.speedSlider.minimumValue = 0; self.speedSlider.maximumValue = 1;
    self.speedSlider.value = (g_scale <= 5.0) ? (float)(g_scale / 10.0) : (float)(0.5 + MIN(g_scale - 5.0, 15.0) / 30.0);
    self.speedSlider.minimumTrackTintColor = UIColor.systemTealColor;
    [self.speedSlider addTarget:self action:@selector(onSlide:) forControlEvents:UIControlEventValueChanged];

    UIButton *cls = [self btn:@"×" f:CGRectMake(224, 10, 28, 30) bg:UIColor.clearColor act:@selector(toggleSpeedBar)];
    [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal]; cls.titleLabel.font = [UIFont boldSystemFontOfSize:18];
    for (UIView *v in @[self.speedLabel, self.speedSlider, [self btn:@"1x" f:CGRectMake(188, 10, 32, 30) bg:[UIColor colorWithWhite:0.28 alpha:1] act:@selector(resetSpeed)], cls]) [self.speedBarView addSubview:v];
    [hv addSubview:self.speedBarView];
}

- (void)setScale:(double)s {
    pthread_mutex_lock(&g_lock); g_scale = s; pthread_mutex_unlock(&g_lock);
    self.speedLabel.text = self.badgeLabel.text = [NSString stringWithFormat:@"%.1fx", s];
    self.badgeLabel.hidden = (fabs(s - 1.0) < 0.05);
    self.badgeLabel.textColor = (s == 0.0) ? UIColor.systemRedColor : UIColor.systemYellowColor;
}
- (void)onSlide:(UISlider *)s {
    double v = s.value;
    [self setScale:(v <= 0.5) ? round(v * 100.0) / 10.0 : 5.0 + round((v - 0.5) * 60.0) / 2.0];
}
- (void)resetSpeed { self.speedSlider.value = 0.1f; [self setScale:1.0]; }

#pragma mark - 主面板與統一子面板

- (void)togglePanel {
    [self bumpOverlayAlpha];
    if (self.panelView) { [self.panelView removeFromSuperview]; self.panelView = self.subView = nil; self.subTV = nil; _subMode = 0; return; }
    UIView *hv = self.hostView;
    CGFloat w = MIN(hv.bounds.size.width - 24, 350), h = MIN(hv.bounds.size.height - 40, 480);
    CGFloat w3 = (w - 36) / 3, w5 = (w - 40) / 5;
    self.panelView = [[UIView alloc] initWithFrame:CGRectMake((hv.bounds.size.width - w) / 2, (hv.bounds.size.height - h) / 2, w, h)];
    self.panelView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.95]; self.panelView.layer.cornerRadius = 14;
    UITapGestureRecognizer *tap = [[UITapGestureRecognizer alloc] initWithTarget:self action:@selector(hideKB)];
    tap.cancelsTouchesInView = NO; [self.panelView addGestureRecognizer:tap];

    UIView *hdr = [[UIView alloc] initWithFrame:CGRectMake(0, 0, w, 40)];
    [hdr addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDragPanel:)]];
    self.typeBtn = [self btn:tName(_valType) f:CGRectMake(100, 7, 64, 26) bg:[UIColor colorWithWhite:0.26 alpha:1] act:@selector(cycleType)];
    UIButton *cls = [self btn:@"×" f:CGRectMake(w - 42, 4, 34, 32) bg:UIColor.clearColor act:@selector(togglePanel)];
    [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal]; cls.titleLabel.font = [UIFont boldSystemFontOfSize:20];
    for (UIView *v in @[[self lbl:@"診斷工具" f:CGRectMake(14, 6, 82, 28) c:UIColor.whiteColor sz:15 b:YES], self.typeBtn, cls]) [hdr addSubview:v];

    self.valueField = [[UITextField alloc] initWithFrame:CGRectMake(12, 44, w - 24, 34)];
    self.valueField.backgroundColor = [UIColor colorWithWhite:0.22 alpha:1]; self.valueField.textColor = UIColor.whiteColor;
    self.valueField.layer.cornerRadius = 8; self.valueField.placeholder = @"數值 / a~b / +變化 / x加密";
    self.valueField.keyboardType = UIKeyboardTypeNumbersAndPunctuation; self.valueField.returnKeyType = UIReturnKeyDone;
    self.valueField.leftView = [[UIView alloc] initWithFrame:CGRectMake(0, 0, 10, 34)]; self.valueField.leftViewMode = UITextFieldViewModeAlways;
    [self.valueField addTarget:self action:@selector(hideKB) forControlEvents:UIControlEventEditingDidEndOnExit];

    NSString *st = _fregCnt ? [NSString stringWithFormat:@"模糊快照中 | 凍結 %lu 筆", (unsigned long)self.frozenMap.count]
                            : [NSString stringWithFormat:@"符合 %lu 筆 | 凍結 %lu 筆", (unsigned long)self.results.count, (unsigned long)self.frozenMap.count];
    self.infoLabel = [self lbl:st f:CGRectMake(12, 188, w - 24, 18) c:UIColor.lightGrayColor sz:12 b:NO];
    self.tableView = [self mkTV:CGRectMake(8, 210, w - 16, h - 218)];

    for (UIView *v in @[
        hdr, self.valueField, self.infoLabel, self.tableView,
        [self btn:@"初始掃描" f:CGRectMake(12, 84, w3, 30) bg:UIColor.systemBlueColor act:@selector(runScan)],
        [self btn:@"條件篩選" f:CGRectMake(18 + w3, 84, w3, 30) bg:UIColor.systemGreenColor act:@selector(runFilter)],
        [self btn:@"特徵書籤" f:CGRectMake(24 + w3 * 2, 84, w3, 30) bg:UIColor.systemOrangeColor act:@selector(openBookmarks)],
        [self btn:@"全部套用" f:CGRectMake(12, 120, w3, 30) bg:UIColor.systemPurpleColor act:@selector(applyAll)],
        [self btn:@"存書籤" f:CGRectMake(18 + w3, 120, w3, 30) bg:UIColor.systemTealColor act:@selector(saveBookmark)],
        [self btn:@"凍結清單" f:CGRectMake(24 + w3 * 2, 120, w3, 30) bg:UIColor.systemIndigoColor act:@selector(openFrozen)],
        [self btn:@"模糊" f:CGRectMake(12, 156, w5, 28) bg:UIColor.systemPinkColor act:@selector(fuzzyStart)]
    ]) [self.panelView addSubview:v];

    NSArray *ft = @[@"變大", @"變小", @"變動", @"未變"];
    for (int i = 0; i < 4; i++) {
        UIButton *fb = [self btn:ft[i] f:CGRectMake(12 + (i + 1) * (w5 + 4), 156, w5, 28) bg:[UIColor colorWithWhite:0.26 alpha:1] act:@selector(onFuzzyBtn:)];
        fb.tag = i + 1; fb.titleLabel.font = [UIFont boldSystemFontOfSize:12]; [self.panelView addSubview:fb];
    }
    [hv addSubview:self.panelView];
}

- (void)cycleType {
    if (_busy) return;
    _valType = (_valType + 1) % 4; _xorMode = NO; [self clearFuzzy];
    [self.results removeAllObjects]; [self.lastVals removeAllObjects];
    [self.typeBtn setTitle:tName(_valType) forState:UIControlStateNormal];
    self.infoLabel.text = [NSString stringWithFormat:@"已切換為 %@", tName(_valType)];
    [self reloadUI];
}

- (void)openSub:(int)mode title:(NSString *)title act:(NSString *)act info:(NSString *)info {
    if (!self.panelView) return;
    [self hideKB]; _subMode = mode;
    if (!self.subView) {
        CGFloat w = self.panelView.bounds.size.width, h = self.panelView.bounds.size.height;
        self.subView = [[UIView alloc] initWithFrame:self.panelView.bounds];
        self.subView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.98]; self.subView.layer.cornerRadius = 14; self.subView.clipsToBounds = YES;
        UIView *hdr = [[UIView alloc] initWithFrame:CGRectMake(0, 0, w, 40)];
        [hdr addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDragPanel:)]];
        self.subTitle = [self lbl:@"" f:CGRectMake(14, 6, 150, 28) c:UIColor.whiteColor sz:15 b:YES];
        self.subActBtn = [self btn:@"" f:CGRectMake(w - 110, 7, 62, 26) bg:[UIColor colorWithWhite:0.26 alpha:1] act:@selector(onSubAct)];
        UIButton *cls = [self btn:@"×" f:CGRectMake(w - 42, 4, 34, 32) bg:UIColor.clearColor act:@selector(closeSub)];
        [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal]; cls.titleLabel.font = [UIFont boldSystemFontOfSize:20];
        for (UIView *v in @[self.subTitle, self.subActBtn, cls]) [hdr addSubview:v];
        self.subInfo = [self lbl:@"" f:CGRectMake(12, 42, w - 24, 18) c:UIColor.lightGrayColor sz:12 b:NO];
        self.subTV = [self mkTV:CGRectMake(8, 64, w - 16, h - 72)];
        for (UIView *v in @[hdr, self.subInfo, self.subTV]) [self.subView addSubview:v];
        [self.panelView addSubview:self.subView];
    }
    self.subTitle.text = title; [self.subActBtn setTitle:act forState:UIControlStateNormal]; self.subInfo.text = info;
    [self reloadUI];
}

- (void)closeSub { [self.subView removeFromSuperview]; self.subView = nil; self.subTV = nil; _subMode = 0; }
- (void)openBookmarks {
    [self openSub:1 title:@"特徵書籤" act:@"重掃" info:self.bmList.count ? @"點擊修改 / 左滑刪除" : @"尚無書籤"];
    if (self.bmList.count) [self resolveBookmarks:self.bmList force:NO done:^{ [self reloadUI]; }];
}
- (void)openFrozen {
    [self openSub:2 title:@"凍結清單" act:@"全解凍" info:self.frozenMap.count ? @"點擊修改 / 左滑解凍" : @"目前無凍結項目"];
}
- (void)openNearby:(vm_address_t)addr type:(int)t {
    _nearBase = addr; _nearType = t;
    [self openSub:3 title:@"附近記憶體" act:tName(t) info:[NSString stringWithFormat:@"中心 0x%llX (%@)", (unsigned long long)addr, tName(t)]];
}
- (void)onSubAct {
    if (_subMode == 1 && self.bmList.count) [self resolveBookmarks:self.bmList force:YES done:^{ [self reloadUI]; }];
    else if (_subMode == 2) { @synchronized(self.frozenMap) { [self.frozenMap removeAllObjects]; } self.subInfo.text = self.infoLabel.text = @"已解除全部凍結"; [self reloadUI]; }
    else if (_subMode == 3) { _nearType = (_nearType + 1) % 4; [self openNearby:_nearBase type:_nearType]; }
}

#pragma mark - 精確與暫存檔模糊掃描

- (void)runScan {
    [self hideKB]; if (_busy || !self.valueField.text.length) return;
    int t = _valType; QSpec q = parseQuery(self.valueField.text, t, NO);
    if (q.mode == 6) { self.infoLabel.text = @"變化量請先模糊或掃描後再按篩選"; return; }
    _busy = YES; _xorMode = (q.mode == 7); [self clearFuzzy];
    size_t stride = (q.mode == 7) ? 8 : vSize(t);
    self.infoLabel.text = (q.mode == 7) ? @"XOR 加密掃描中..." : @"掃描中...";
    NSMutableArray *found = [NSMutableArray array], *vals = [NSMutableArray array];
    [self scanRWWithOverlap:(stride == 8 ? 4 : 0) block:^BOOL(vm_address_t base, uint8_t *buf, vm_size_t len) {
        if (q.mode == 7) {
            for (vm_size_t off = 0; off + 8 <= len; off += 4) {
                uint32_t k = *(uint32_t *)(buf + off), h = *(uint32_t *)(buf + off + 4);
                if (k && h && (k ^ h) == q.xorTgt) {
                    [found addObject:@(base + off)]; [vals addObject:@((uint64_t)q.xorTgt)];
                    if (found.count >= 500000) return YES;
                }
            }
            return NO;
        }
        for (vm_size_t off = 0; off + stride <= len; off += 4) {
            uint64_t c = 0; memcpy(&c, buf + off, stride);
            if (cmpQ(c, 0, t, q)) { [found addObject:@(base + off)]; [vals addObject:@(c)]; if (found.count >= 500000) return YES; }
        }
        return NO;
    } done:^{
        self.results = found; self.lastVals = vals; self->_busy = NO;
        self.infoLabel.text = [NSString stringWithFormat:@"找到 %lu 筆 (顯示前 200 筆)", (unsigned long)found.count];
        [self reloadUI];
    }];
}

- (void)fuzzyStart {
    [self hideKB]; if (_busy) return;
    _busy = YES; _xorMode = NO; int t = _valType; size_t stride = vSize(t);
    self.infoLabel.text = @"建立模糊快照中...";
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        [self clearFuzzy];
        typedef struct { vm_address_t base; vm_size_t size; } RawReg;
        RawReg *raw = NULL; int rawCnt = 0, rawCap = 0;
        mach_port_t task = mach_task_self(); vm_address_t addr = 0; vm_size_t size = 0;
        vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64; mach_port_t obj = MACH_PORT_NULL;
        while (vm_region_64(task, &addr, &size, VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &cnt, &obj) == KERN_SUCCESS) {
            if ((info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE) && size >= stride && size <= 64 * 1024 * 1024) {
                if (rawCnt == rawCap) { rawCap = rawCap ? rawCap * 2 : 256; RawReg *nr = realloc(raw, rawCap * sizeof(RawReg)); if (!nr) break; raw = nr; }
                raw[rawCnt++] = (RawReg){ addr, size };
            }
            addr += size; cnt = VM_REGION_BASIC_INFO_COUNT_64;
        }
        FILE *fp = fopen(self.fzPath.UTF8String, "wb"); uint8_t *buf = malloc(FZ_CHUNK);
        FReg *fregs = (rawCnt && fp && buf) ? calloc(rawCnt, sizeof(FReg)) : NULL;
        int fcnt = 0; uint64_t totalVals = 0; size_t totalBytes = 0, maxBytes = 256 * 1024 * 1024;
        for (int i = 0; i < rawCnt && fregs && totalBytes < maxBytes; i++) {
            uint64_t foff = (uint64_t)ftello(fp); vm_size_t got = 0;
            for (vm_size_t off = 0; off < raw[i].size && totalBytes + got < maxBytes; off += FZ_CHUNK) {
                vm_size_t ch = MIN(FZ_CHUNK, raw[i].size - off), out = 0;
                if (vm_read_overwrite(task, raw[i].base + off, ch, (vm_address_t)buf, &out) != KERN_SUCCESS || out < stride) break;
                out = (out / stride) * stride;
                if (fwrite(buf, 1, out, fp) != out) break;
                got += out;
            }
            if (got >= stride) {
                uint32_t c = (uint32_t)(got / stride), mlen = (c + 7) >> 3; uint8_t *mask = malloc(mlen);
                if (mask) { memset(mask, 0xFF, mlen); fregs[fcnt++] = (FReg){ raw[i].base, c, foff, mask }; totalBytes += got; totalVals += c; }
            }
        }
        if (fp) fclose(fp); free(buf); free(raw);
        dispatch_async(dispatch_get_main_queue(), ^{
            self->_fregs = fregs; self->_fregCnt = fcnt; self->_fzType = t; self->_busy = NO;
            self.results = [NSMutableArray array]; self.lastVals = [NSMutableArray array];
            self.infoLabel.text = [NSString stringWithFormat:@"快照完成: %llu 萬筆，變動後請篩選", totalVals / 10000];
            [self reloadUI];
        });
    });
}

- (void)filterQuery:(QSpec)q {
    if (_busy) return;
    if (!_fregCnt && !self.results.count) { self.infoLabel.text = @"請先執行模糊或初始掃描"; return; }
    _busy = YES; self.infoLabel.text = @"篩選中...";

    if (_fregCnt > 0) {
        if (q.mode == 7) { _busy = NO; self.infoLabel.text = @"XOR 請用初始掃描"; return; }
        int t = _fzType; size_t stride = vSize(t);
        dispatch_async(dispatch_get_global_queue(0, 0), ^{
            FILE *fp = fopen(self.fzPath.UTF8String, "r+b");
            uint8_t *oldB = malloc(FZ_CHUNK), *curB = malloc(FZ_CHUNK);
            mach_port_t task = mach_task_self(); uint64_t total = 0;
            for (int i = 0; i < self->_fregCnt && fp && oldB && curB; i++) {
                FReg *r = &self->_fregs[i]; if (!r->mask) continue;
                vm_size_t totalB = (vm_size_t)r->cnt * stride; uint32_t kept = 0;
                for (vm_size_t off = 0; off < totalB; off += FZ_CHUNK) {
                    vm_size_t ch = MIN(FZ_CHUNK, totalB - off), out = 0;
                    uint32_t j0 = (uint32_t)(off / stride), cn = (uint32_t)(ch / stride);
                    if (vm_read_overwrite(task, r->base + off, ch, (vm_address_t)curB, &out) != KERN_SUCCESS || out < stride) {
                        for (uint32_t k = 0; k < cn; k++) r->mask[(j0 + k) >> 3] &= ~(1u << ((j0 + k) & 7));
                        continue;
                    }
                    uint32_t vn = (uint32_t)(out / stride), ck = 0;
                    for (uint32_t k = vn; k < cn; k++) r->mask[(j0 + k) >> 3] &= ~(1u << ((j0 + k) & 7));
                    fseeko(fp, (off_t)(r->foff + off), SEEK_SET);
                    if (fread(oldB, 1, (size_t)vn * stride, fp) != (size_t)vn * stride) continue;
                    for (uint32_t k = 0; k < vn; k++) {
                        uint32_t j = j0 + k; if (!(r->mask[j >> 3] & (1u << (j & 7)))) continue;
                        uint64_t o = 0, c = 0; memcpy(&o, oldB + k * stride, stride); memcpy(&c, curB + k * stride, stride);
                        if (cmpQ(c, o, t, q)) { kept++; ck++; } else r->mask[j >> 3] &= ~(1u << (j & 7));
                    }
                    if (ck) { fseeko(fp, (off_t)(r->foff + off), SEEK_SET); fwrite(curB, 1, (size_t)vn * stride, fp); }
                }
                if (!kept) { free(r->mask); r->mask = NULL; } else total += kept;
            }
            if (fp) fclose(fp); free(oldB); free(curB);
            NSMutableArray *found = nil, *vals = nil;
            if (total <= 50000) {
                found = [NSMutableArray arrayWithCapacity:(NSUInteger)total]; vals = [NSMutableArray arrayWithCapacity:(NSUInteger)total];
                for (int i = 0; i < self->_fregCnt; i++) {
                    FReg *r = &self->_fregs[i]; if (!r->mask) continue;
                    for (uint32_t j = 0; j < r->cnt; j++) if (r->mask[j >> 3] & (1u << (j & 7))) {
                        vm_address_t a = r->base + (vm_address_t)j * stride; uint64_t v = 0; rdRaw(a, t, &v);
                        [found addObject:@(a)]; [vals addObject:@(v)];
                    }
                }
                [self clearFuzzy];
            }
            dispatch_async(dispatch_get_main_queue(), ^{
                self->_busy = NO;
                if (found) { self.results = found; self.lastVals = vals; self.infoLabel.text = [NSString stringWithFormat:@"剩餘 %lu 筆", (unsigned long)found.count]; }
                else self.infoLabel.text = [NSString stringWithFormat:@"模糊剩餘 %llu 筆，請繼續篩選", total];
                [self reloadUI];
            });
        });
        return;
    }

    int t = _valType; BOOL xm = _xorMode;
    NSArray<NSNumber *> *curR = [self.results copy], *curV = [self.lastVals copy];
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        NSMutableArray *next = [NSMutableArray array], *nv = [NSMutableArray array];
        for (NSUInteger i = 0; i < curR.count; i++) {
            uint64_t c = 0, o = (i < curV.count) ? curV[i].unsignedLongLongValue : 0;
            if (xm || q.mode == 7) {
                uint64_t pair = 0;
                if (rdRaw(curR[i].unsignedLongLongValue, 1, &pair)) {
                    uint32_t k = (uint32_t)pair, h = (uint32_t)(pair >> 32), dec = k ^ h;
                    BOOL ok = (k && h) && (q.mode == 7 ? (dec == q.xorTgt) : cmpQ((uint64_t)dec, o, 0, q));
                    if (ok) { [next addObject:curR[i]]; [nv addObject:@((uint64_t)dec)]; }
                }
            } else if (rdRaw(curR[i].unsignedLongLongValue, t, &c) && cmpQ(c, o, t, q)) {
                [next addObject:curR[i]]; [nv addObject:@(c)];
            }
        }
        dispatch_async(dispatch_get_main_queue(), ^{
            self.results = next; self.lastVals = nv; self->_busy = NO;
            self.infoLabel.text = [NSString stringWithFormat:@"剩餘 %lu 筆", (unsigned long)next.count]; [self reloadUI];
        });
    });
}

- (void)runFilter { [self hideKB]; if (self.valueField.text.length) [self filterQuery:parseQuery(self.valueField.text, _fregCnt ? _fzType : _valType, YES)]; }
- (void)onFuzzyBtn:(UIButton *)b { [self hideKB]; QSpec q = {0}; q.mode = (int)b.tag; [self filterQuery:q]; }

#pragma mark - 寫入、凍結與書籤

- (void)editAddresses:(NSArray<NSNumber *> *)addrs type:(int)t title:(NSString *)title {
    if (!addrs.count) return;
    BOOL xm = (_xorMode && _subMode == 0);
    uint64_t cur = 0;
    if (xm) { uint64_t pr = 0; if (rdRaw(addrs[0].unsignedLongLongValue, 1, &pr)) cur = (uint32_t)pr ^ (uint32_t)(pr >> 32); }
    else rdRaw(addrs[0].unsignedLongLongValue, t, &cur);
    BOOL fz = [self isFrozen:addrs];
    NSString *tn = xm ? @"XOR" : tName(t);
    [self showAlert:title msg:[NSString stringWithFormat:@"目前: %@ (%@ / %lu 個位址)", fmtRaw(cur, xm ? 0 : t), tn, (unsigned long)addrs.count] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入新數值 (留空沿用現值)"; tf.keyboardType = UIKeyboardTypeNumbersAndPunctuation; }];
        void (^exec)(BOOL) = ^(BOOL f) {
            NSString *txt = a.textFields.firstObject.text; uint64_t v = txt.length ? parseRaw(txt, xm ? 0 : t) : cur;
            @synchronized(self.frozenMap) {
                for (NSNumber *n in addrs) {
                    if (xm) {
                        uint64_t k = 0; rdRaw(n.unsignedLongLongValue, 0, &k);
                        uint64_t enc = (uint32_t)v ^ (uint32_t)k;
                        vm_address_t ta = n.unsignedLongLongValue + 4;
                        wrRaw(ta, 0, enc); if (f) self.frozenMap[@(ta)] = @{@"t": @(0), @"v": @(enc)};
                    } else {
                        wrRaw(n.unsignedLongLongValue, t, v); if (f) self.frozenMap[n] = @{@"t": @(t), @"v": @(v)};
                    }
                }
            }
            self.infoLabel.text = self.subInfo.text = [NSString stringWithFormat:@"已%@ %@ = %@", f ? @"凍結" : @"寫入", title, fmtRaw(v, xm ? 0 : t)]; [self reloadUI];
        };
        [a addAction:[UIAlertAction actionWithTitle:@"寫入" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { exec(NO); }]];
        [a addAction:[UIAlertAction actionWithTitle:@"凍結" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { exec(YES); }]];
        [a addAction:[UIAlertAction actionWithTitle:@"附近記憶體" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { [self openNearby:addrs[0].unsignedLongLongValue type:t]; }]];
        if (self->_subMode != 1 && addrs.count <= 10) [a addAction:[UIAlertAction actionWithTitle:@"存成書籤" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { [self saveBookmarkFor:addrs type:t]; }]];
        if (fz) [a addAction:[UIAlertAction actionWithTitle:@"解除凍結" style:UIAlertActionStyleDestructive handler:^(UIAlertAction *_) {
            @synchronized(self.frozenMap) { [self.frozenMap removeObjectsForKeys:addrs]; }
            self.infoLabel.text = self.subInfo.text = [NSString stringWithFormat:@"已解凍 %@", title]; [self reloadUI];
        }]];
    }];
}

- (void)applyAll {
    if (!self.results.count || self.results.count > 50) { self.infoLabel.text = @"請先篩選到 1~50 筆再操作"; return; }
    [self editAddresses:self.results type:_valType title:@"全部套用"];
}

- (void)saveBookmark {
    if (!self.results.count || self.results.count > 10) { self.infoLabel.text = @"請先篩選到 1~10 筆再存書籤"; return; }
    [self saveBookmarkFor:self.results type:_valType];
}

- (void)saveBookmarkFor:(NSArray<NSNumber *> *)addrs type:(int)t {
    [self showAlert:@"存成書籤" msg:[NSString stringWithFormat:@"打包 %lu 個位址 (%@)", (unsigned long)addrs.count, tName(t)] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入名稱 (例如 寶石、金幣)"; }];
        [a addAction:[UIAlertAction actionWithTitle:@"儲存" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) {
            NSString *raw = a.textFields.firstObject.text, *name = raw.length ? raw : @"未命名";
            NSArray<NSNumber *> *snapAddrs = [addrs copy];
            self.infoLabel.text = self.subInfo.text = @"採樣特徵中...";
            dispatch_async(dispatch_get_global_queue(0, 0), ^{
                NSMutableArray *pats = [NSMutableArray array];
                NSUInteger nCnt = snapAddrs.count;
                uint32_t s1[10][49] = {{0}}, s2[10][49] = {{0}};
                BOOL ok1[10][49] = {{0}}, isSt[10] = {0};
                NSDictionary *stInfo[10] = {nil};
                BOOL needDyn = NO;
                for (NSUInteger i = 0; i < nCnt && i < 10; i++) {
                    vm_address_t addr = snapAddrs[i].unsignedLongLongValue;
                    stInfo[i] = findStaticAddr(addr);
                    if (stInfo[i]) { isSt[i] = YES; continue; }
                    needDyn = YES;
                    for (int k = 0; k < 49; k++) {
                        int32_t off = -96 + k * 4;
                        if (!off || (vSize(t) == 8 && off == 4)) continue;
                        uint64_t r = 0;
                        if (rdRaw(addr + off, 0, &r)) { s1[i][k] = (uint32_t)r; ok1[i][k] = YES; }
                    }
                }
                if (needDyn) {
                    usleep(180000);
                    for (NSUInteger i = 0; i < nCnt && i < 10; i++) {
                        if (isSt[i]) continue;
                        vm_address_t addr = snapAddrs[i].unsignedLongLongValue;
                        for (int k = 0; k < 49; k++) {
                            if (!ok1[i][k]) continue;
                            uint64_t r = 0;
                            if (rdRaw(addr + (-96 + k * 4), 0, &r)) s2[i][k] = (uint32_t)r;
                            else ok1[i][k] = NO;
                        }
                    }
                }
                for (NSUInteger i = 0; i < nCnt && i < 10; i++) {
                    vm_address_t addr = snapAddrs[i].unsignedLongLongValue;
                    if (isSt[i]) { [pats addObject:@{@"st": stInfo[i]}]; continue; }
                    typedef struct { int32_t off; uint32_t val; int pri; } Slot;
                    Slot sl[49]; int sc = 0;
                    for (int k = 0; k < 49; k++) {
                        if (!ok1[i][k] || s1[i][k] != s2[i][k]) continue;
                        uint32_t v = s1[i][k]; int32_t off = -96 + k * 4; int ao = abs(off);
                        if (isLikelyPtr64(addr + off)) continue;
                        int tier = -1;
                        if (v >= 16 && v < 10000000) tier = (ao <= 64) ? 0 : 400;
                        else if (v >= 2 && v < 16 && ao <= 64) tier = 200;
                        else if (ao <= 64) {
                            float fv = 0; memcpy(&fv, &v, 4);
                            if (!isnan(fv) && !isinf(fv) && fabsf(fv) >= 0.01f && fabsf(fv) <= 100000.0f &&
                                fv != 0.5f && fv != 1.0f && fv != -1.0f && fv != 2.0f && fv != 100.0f) tier = 600;
                        }
                        if (tier >= 0) sl[sc++] = (Slot){ off, v, tier + ao };
                    }
                    for (int a0 = 0; a0 < sc; a0++)
                        for (int b0 = a0 + 1; b0 < sc; b0++)
                            if (sl[b0].pri < sl[a0].pri) { Slot tmp = sl[a0]; sl[a0] = sl[b0]; sl[b0] = tmp; }
                    NSMutableArray *p = [NSMutableArray array];
                    for (int k = 0; k < sc && k < 6; k++) [p addObject:@{@"o": @(sl[k].off), @"v": @(sl[k].val)}];
                    uint64_t cv = 0; rdRaw(addr, t, &cv);
                    if (p.count) [pats addObject:@{@"a": @((uint32_t)(addr & 0xFFF)), @"v0": @(cv), @"p": p}];
                }
                dispatch_async(dispatch_get_main_queue(), ^{
                    if (!pats.count) { self.infoLabel.text = self.subInfo.text = @"周圍無穩定特徵，請換場景再存"; return; }
                    NSMutableArray *list = [self.bmList mutableCopy];
                    NSSet *used = [NSSet setWithArray:[list valueForKey:@"name"]];
                    NSString *finalName = name;
                    for (int idx = 2; [used containsObject:finalName]; idx++) finalName = [NSString stringWithFormat:@"%@ %d", name, idx];
                    [list addObject:@{@"name": finalName, @"t": @(t), @"pats": pats}];
                    [NSUserDefaults.standardUserDefaults setObject:list forKey:self.bmKey];
                    self.bmAddrs[finalName] = snapAddrs;
                    self.infoLabel.text = self.subInfo.text = [NSString stringWithFormat:@"已儲存 %@ (%lu 位址)", finalName, (unsigned long)pats.count];
                    [self reloadUI];
                });
            });
        }]];
    }];
}

- (void)resolveBookmarks:(NSArray *)list force:(BOOL)force done:(void(^)(void))done {
    NSMutableArray *todo = [NSMutableArray array];
    for (NSDictionary *bm in list) if (force || !self.bmAddrs[bm[@"name"]].count) [todo addObject:bm];
    if (!todo.count) { if (done) done(); return; }
    BMScan *d = calloc(1, sizeof(BMScan));
    d->bc = (int)MIN(todo.count, 16);
    NSMutableArray<NSMutableArray<NSNumber *> *> *stAddrs = [NSMutableArray array];
    BOOL needScan = NO;
    for (int b = 0; b < d->bc; b++) {
        [stAddrs addObject:[NSMutableArray array]];
        d->bt[b] = [todo[b][@"t"] intValue];
        NSArray *pats = todo[b][@"pats"]; int gIdx = 0;
        for (NSUInteger k = 0; k < pats.count && gIdx < 10; k++) {
            id item = pats[k]; BOOL isDict = [item isKindOfClass:NSDictionary.class];
            if (isDict && item[@"st"]) {
                vm_address_t sa = resolveStaticAddr(item[@"st"]);
                if (sa) [stAddrs[b] addObject:@(sa)];
                continue;
            }
            NSArray *p = isDict ? item[@"p"] : (NSArray *)item;
            if (![p isKindOfClass:NSArray.class] || !p.count) continue;
            d->align[b][gIdx] = (isDict && item[@"a"]) ? [item[@"a"] intValue] : -1;
            if (isDict && item[@"v0"]) { d->hasV0[b][gIdx] = 1; d->v0[b][gIdx] = [item[@"v0"] unsignedLongLongValue]; }
            int pc = (int)MIN(p.count, 6), minO = 0, maxO = 0;
            for (int i = 0; i < pc; i++) {
                int32_t o = [p[i][@"o"] intValue];
                d->po[b][gIdx][i] = o; d->pv[b][gIdx][i] = [p[i][@"v"] unsignedIntValue];
                if (o < minO) minO = o; if (o > maxO) maxO = o;
            }
            d->pc[b][gIdx] = pc; d->minO[b][gIdx] = minO; d->maxO[b][gIdx] = maxO;
            gIdx++; needScan = YES;
        }
        d->gc[b] = gIdx;
    }
    if (!needScan) {
        for (int b = 0; b < d->bc; b++) self.bmAddrs[todo[b][@"name"]] = stAddrs[b];
        free(d); if (done) done(); return;
    }
    self.subInfo.text = @"定位中...";
    [self scanRWWithOverlap:256 block:^BOOL(vm_address_t base, uint8_t *buf, vm_size_t len) {
        for (int b = 0; b < d->bc; b++) {
            int bt = d->bt[b];
            for (int g = 0; g < d->gc[b]; g++) {
                int pc = d->pc[b][g]; if (!pc) continue;
                int32_t minO = d->minO[b][g], maxO = d->maxO[b][g];
                vm_size_t sOff = minO < 0 ? (vm_size_t)(-minO) : 0;
                vm_size_t tail = (vm_size_t)MAX(maxO + 4, (int32_t)vSize(bt));
                if (len <= sOff + tail) continue;
                vm_size_t eOff = len - tail;
                int32_t ao0 = d->po[b][g][0], ao1 = pc >= 2 ? d->po[b][g][1] : ao0;
                uint32_t av0 = d->pv[b][g][0], av1 = pc >= 2 ? d->pv[b][g][1] : av0;
                int need = pc >= 4 ? pc - 1 : pc, al = d->align[b][g];
                BOOL hv0 = d->hasV0[b][g]; double vd = hv0 ? toDbl(d->v0[b][g], bt) : 0;
                size_t vsz = vSize(bt);
                for (vm_size_t off = sOff; off <= eOff; off += 4) {
                    if (*(uint32_t *)(buf + off + ao0) != av0 && (pc < 2 || *(uint32_t *)(buf + off + ao1) != av1)) continue;
                    int hit = 0;
                    for (int i = 0; i < pc; i++) if (*(uint32_t *)(buf + off + d->po[b][g][i]) == d->pv[b][g][i]) hit++;
                    if (hit < need) continue;
                    vm_address_t cand = base + off;
                    int sc = hit * 100 + (hit == pc ? 50 : 0);
                    if (al >= 0) {
                        if (((int)(cand & 0xFFF)) == al) sc += 40;
                        else if (((int)(cand & 0xFF)) == (al & 0xFF)) sc += 25;
                        else if (((int)(cand & 0xF)) == (al & 0xF)) sc += 10;
                    }
                    uint64_t cr = 0; memcpy(&cr, buf + off, vsz); double cd = toDbl(cr, bt);
                    if ((bt == 2 && (isnan(cd) || isinf(cd) || fabs(cd) > 1e12)) ||
                        (bt == 3 && (isnan(cd) || isinf(cd) || fabs(cd) > 1e150))) sc -= 200;
                    else if (hv0) {
                        if (fabs(cd - vd) < 0.01) sc += 30;
                        else if (vd >= 10.0 && cd >= vd * 0.1 && cd <= vd * 10.0) sc += 15;
                        else if (vd >= 100.0 && cd >= 10.0) sc += 5;
                        else if (vd >= 100.0 && fabs(cd) <= 1.0) sc -= 25;
                    }
                    if (sc > d->bestSc[b][g]) { d->bestSc[b][g] = sc; d->bestAddr[b][g] = cand; }
                }
            }
        }
        return NO;
    } done:^{
        for (int b = 0; b < d->bc; b++) {
            NSMutableArray<NSNumber *> *res = stAddrs[b];
            for (int g = 0; g < d->gc[b]; g++) {
                if (d->bestAddr[b][g]) {
                    NSNumber *n = @(d->bestAddr[b][g]);
                    if (![res containsObject:n]) [res addObject:n];
                }
            }
            self.bmAddrs[todo[b][@"name"]] = res;
        }
        free(d);
        if (self->_subMode == 1) self.subInfo.text = @"點擊修改 / 左滑刪除";
        if (done) done();
    }];
}

#pragma mark - 統一列表顯示與即時刷新

- (NSInteger)tableView:(UITableView *)tv numberOfRowsInSection:(NSInteger)s {
    if (tv == self.tableView) return MIN(self.results.count, 200);
    return _subMode == 1 ? self.bmList.count : _subMode == 2 ? self.frozenKeys.count : _subMode == 3 ? (vSize(_nearType) == 8 ? 17 : 33) : 0;
}

- (void)cfgCell:(UITableViewCell *)c tv:(UITableView *)tv row:(NSInteger)row {
    if (row < 0 || row >= [self tableView:tv numberOfRowsInSection:0]) return;
    c.backgroundColor = UIColor.clearColor; c.textLabel.textColor = UIColor.whiteColor;
    NSArray<NSNumber *> *addrs = nil; int t = _valType;
    if (tv == self.tableView) {
        addrs = @[self.results[row]];
        c.textLabel.font = [UIFont fontWithName:@"Menlo" size:12];
        c.textLabel.text = [NSString stringWithFormat:@"0x%llX", addrs[0].unsignedLongLongValue];
    } else if (_subMode == 1) {
        NSDictionary *bm = self.bmList[row]; t = [bm[@"t"] intValue]; addrs = self.bmAddrs[bm[@"name"]];
        c.textLabel.font = [UIFont boldSystemFontOfSize:14]; c.textLabel.text = bm[@"name"];
    } else if (_subMode == 2) {
        NSNumber *k = self.frozenKeys[row]; NSDictionary *d; @synchronized(self.frozenMap) { d = self.frozenMap[k]; }
        t = [d[@"t"] intValue]; addrs = @[k];
        c.textLabel.font = [UIFont fontWithName:@"Menlo" size:12];
        c.textLabel.text = [NSString stringWithFormat:@"0x%llX (%@)", k.unsignedLongLongValue, tName(t)];
    } else if (_subMode == 3) {
        int step = (int)vSize(_nearType), mid = step == 8 ? 8 : 16, off = ((int)row - mid) * step;
        vm_address_t a = (vm_address_t)((int64_t)_nearBase + off); t = _nearType; addrs = @[@(a)];
        c.textLabel.font = [UIFont fontWithName:@"Menlo" size:11.5];
        c.textLabel.textColor = off == 0 ? UIColor.systemTealColor : UIColor.whiteColor;
        c.textLabel.text = [NSString stringWithFormat:@"%+3d  0x%llX", off, (unsigned long long)a];
    }
    if (addrs.count) {
        BOOL xm = (tv == self.tableView && _xorMode);
        uint64_t v = 0; BOOL ok = NO;
        if (xm) { uint64_t pr = 0; ok = rdRaw(addrs[0].unsignedLongLongValue, 1, &pr); v = (uint32_t)pr ^ (uint32_t)(pr >> 32); }
        else ok = rdRaw(addrs[0].unsignedLongLongValue, t, &v);
        BOOL f = [self isFrozen:addrs];
        NSString *vs = fmtRaw(v, xm ? 0 : t);
        c.detailTextLabel.text = !ok ? @"無法讀取" : f ? [@"[凍] " stringByAppendingString:vs] : xm ? [vs stringByAppendingString:@" (XOR)"] : vs;
        c.detailTextLabel.textColor = !ok ? UIColor.lightGrayColor : f ? UIColor.systemTealColor : UIColor.systemYellowColor;
    } else {
        c.detailTextLabel.text = @"未定位"; c.detailTextLabel.textColor = UIColor.lightGrayColor;
    }
}

- (void)refreshVisible {
    for (UITableView *tv in @[self.tableView ?: (id)NSNull.null, self.subTV ?: (id)NSNull.null]) {
        if (![tv isKindOfClass:UITableView.class] || tv.isEditing || tv.isDragging || tv.isDecelerating) continue;
        for (NSIndexPath *ip in tv.indexPathsForVisibleRows) { UITableViewCell *c = [tv cellForRowAtIndexPath:ip]; if (c) [self cfgCell:c tv:tv row:ip.row]; }
    }
}

- (UITableViewCell *)tableView:(UITableView *)tv cellForRowAtIndexPath:(NSIndexPath *)ip {
    UITableViewCell *c = [tv dequeueReusableCellWithIdentifier:@"c"] ?: [[UITableViewCell alloc] initWithStyle:UITableViewCellStyleValue1 reuseIdentifier:@"c"];
    [self cfgCell:c tv:tv row:ip.row]; return c;
}

- (void)tableView:(UITableView *)tv didSelectRowAtIndexPath:(NSIndexPath *)ip {
    [tv deselectRowAtIndexPath:ip animated:YES];
    if (tv == self.tableView) {
        NSNumber *n = self.results[ip.row];
        [self editAddresses:@[n] type:_valType title:[NSString stringWithFormat:@"0x%llX", n.unsignedLongLongValue]];
    } else if (_subMode == 1) {
        NSDictionary *bm = self.bmList[ip.row]; NSArray *addrs = self.bmAddrs[bm[@"name"]];
        if (addrs.count) [self editAddresses:addrs type:[bm[@"t"] intValue] title:bm[@"name"]];
        else [self resolveBookmarks:@[bm] force:YES done:^{ [self reloadUI]; }];
    } else if (_subMode == 2) {
        NSNumber *k = self.frozenKeys[ip.row]; NSDictionary *d; @synchronized(self.frozenMap) { d = self.frozenMap[k]; }
        [self editAddresses:@[k] type:[d[@"t"] intValue] title:[NSString stringWithFormat:@"0x%llX", k.unsignedLongLongValue]];
    } else if (_subMode == 3) {
        int step = (int)vSize(_nearType), mid = step == 8 ? 8 : 16;
        vm_address_t a = (vm_address_t)((int64_t)_nearBase + ((int)ip.row - mid) * step);
        [self editAddresses:@[@(a)] type:_nearType title:[NSString stringWithFormat:@"0x%llX", (unsigned long long)a]];
    }
}

- (BOOL)tableView:(UITableView *)tv canEditRowAtIndexPath:(NSIndexPath *)ip { return tv == self.subTV && (_subMode == 1 || _subMode == 2); }

- (void)tableView:(UITableView *)tv commitEditingStyle:(UITableViewCellEditingStyle)st forRowAtIndexPath:(NSIndexPath *)ip {
    if (tv != self.subTV || st != UITableViewCellEditingStyleDelete) return;
    if (_subMode == 1) {
        NSMutableArray *mut = [self.bmList mutableCopy]; NSString *name = mut[ip.row][@"name"];
        [mut removeObjectAtIndex:ip.row]; [self.bmAddrs removeObjectForKey:name];
        [NSUserDefaults.standardUserDefaults setObject:mut forKey:self.bmKey];
        self.subInfo.text = [NSString stringWithFormat:@"已刪除 %@", name];
    } else if (_subMode == 2) {
        NSNumber *k = self.frozenKeys[ip.row]; @synchronized(self.frozenMap) { [self.frozenMap removeObjectForKey:k]; }
        self.subInfo.text = [NSString stringWithFormat:@"已解凍 0x%llX", k.unsignedLongLongValue];
    }
    [self reloadUI];
}

@end

__attribute__((constructor))
static void initInspector() {
    orig_gtod = dlsym(RTLD_DEFAULT, "gettimeofday"); orig_clk = dlsym(RTLD_DEFAULT, "clock_gettime");
    orig_clkn = dlsym(RTLD_DEFAULT, "clock_gettime_nsec_np"); orig_mat = dlsym(RTLD_DEFAULT, "mach_absolute_time");
    orig_mct = dlsym(RTLD_DEFAULT, "mach_continuous_time"); orig_camt = dlsym(RTLD_DEFAULT, "CACurrentMediaTime");
    orig_cfat = dlsym(RTLD_DEFAULT, "CFAbsoluteTimeGetCurrent");
    typedef double (*TimeIMP)(id, SEL);
    Method upM = class_getInstanceMethod(NSProcessInfo.class, @selector(systemUptime));
    if (upM) {
        TimeIMP oUp = (TimeIMP)method_getImplementation(upM);
        __block bool ui = false; __block double ul = 0, uv = 0;
        method_setImplementation(upM, imp_implementationWithBlock(^double(id _s) { return scaleTime(oUp(_s, @selector(systemUptime)), &ui, &ul, &uv); }));
    }
    Class dlC = NSClassFromString(@"CADisplayLink");
    SEL tsS = NSSelectorFromString(@"timestamp"), ttS = NSSelectorFromString(@"targetTimestamp");
    Method tsM = dlC ? class_getInstanceMethod(dlC, tsS) : NULL, ttM = dlC ? class_getInstanceMethod(dlC, ttS) : NULL;
    if (tsM) {
        TimeIMP oTs = (TimeIMP)method_getImplementation(tsM);
        __block bool di = false; __block double dl = 0, dv = 0;
        method_setImplementation(tsM, imp_implementationWithBlock(^double(id _s) { return scaleTime(oTs(_s, tsS), &di, &dl, &dv); }));
        if (ttM) {
            TimeIMP oTt = (TimeIMP)method_getImplementation(ttM);
            method_setImplementation(ttM, imp_implementationWithBlock(^double(id _s) {
                double t = oTt(_s, ttS); pthread_mutex_lock(&g_lock);
                double r = di ? dv + (t - dl) * g_scale : t; pthread_mutex_unlock(&g_lock); return r;
            }));
        }
    }
    _dyld_register_func_for_add_image(rebind_image);
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 3 * NSEC_PER_SEC), dispatch_get_main_queue(), ^{ [RuntimeStateInspector.shared attachOverlay]; });
}
#import <time.h>
#import <dlfcn.h>
#import <pthread.h>
#import <math.h>
#import <stdio.h>
#import <unistd.h>
#import <objc/runtime.h>

#pragma mark - 數值核心與時間倍率 Hook

typedef struct { vm_address_t base; uint32_t cnt; uint64_t foff; uint8_t *mask; } FReg;
typedef struct {
    int bc, bt[16], gc[16], pc[16][10], align[16][10], bestSc[16][10];
    int32_t po[16][10][6], minO[16][10], maxO[16][10];
    uint32_t pv[16][10][6];
    uint64_t v0[16][10];
    uint8_t hasV0[16][10];
    vm_address_t bestAddr[16][10];
} BMScan;

static const size_t FZ_CHUNK = 1024 * 1024;
static NSString *tName(int t) { return t == 1 ? @"Int64" : t == 2 ? @"Float" : t == 3 ? @"Double" : @"Int32"; }
static inline size_t vSize(int t) { return (t == 1 || t == 3) ? 8 : 4; }

static inline BOOL rdRaw(vm_address_t a, int t, uint64_t *out) {
    *out = 0; vm_size_t sz = 0;
    return vm_read_overwrite(mach_task_self(), a, vSize(t), (vm_address_t)out, &sz) == KERN_SUCCESS;
}
static inline BOOL wrRaw(vm_address_t a, int t, uint64_t v) {
    return vm_write(mach_task_self(), a, (vm_offset_t)&v, (mach_msg_type_number_t)vSize(t)) == KERN_SUCCESS;
}
static inline uint64_t parseRaw(NSString *s, int t) {
    if (t == 1) return (uint64_t)s.longLongValue;
    if (t == 2) { float f = s.floatValue; uint32_t u = 0; memcpy(&u, &f, 4); return u; }
    if (t == 3) { double d = s.doubleValue; uint64_t u = 0; memcpy(&u, &d, 8); return u; }
    return (uint32_t)(int32_t)s.longLongValue;
}
static inline double toDbl(uint64_t r, int t) {
    if (t == 1) return (double)(int64_t)r;
    if (t == 2) { float f = 0; uint32_t u = (uint32_t)r; memcpy(&f, &u, 4); return (double)f; }
    if (t == 3) { double d = 0; memcpy(&d, &r, 8); return d; }
    return (double)(int32_t)r;
}
static inline NSString *fmtRaw(uint64_t r, int t) {
    if (t == 1) return [NSString stringWithFormat:@"%lld", (int64_t)r];
    if (t == 2) { float f = 0; uint32_t u = (uint32_t)r; memcpy(&f, &u, 4); return [NSString stringWithFormat:@"%.2f", f]; }
    if (t == 3) { double d = 0; memcpy(&d, &r, 8); return [NSString stringWithFormat:@"%.2f", d]; }
    return [NSString stringWithFormat:@"%d", (int32_t)r];
}
static inline BOOL cmpRaw(uint64_t cur, uint64_t old, uint64_t tgt, int t, int m) {
    if (t == 2) {
        float c, o, g; uint32_t uc = (uint32_t)cur, uo = (uint32_t)old, ug = (uint32_t)tgt;
        memcpy(&c, &uc, 4); memcpy(&o, &uo, 4); memcpy(&g, &ug, 4);
        if (isnan(c) || isinf(c)) return NO;
        return m == 0 ? fabsf(c - g) < 0.01f : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
    }
    if (t == 3) {
        double c, o, g; memcpy(&c, &cur, 8); memcpy(&o, &old, 8); memcpy(&g, &tgt, 8);
        if (isnan(c) || isinf(c)) return NO;
        return m == 0 ? fabs(c - g) < 0.01 : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
    }
    if (t == 1) {
        int64_t c = (int64_t)cur, o = (int64_t)old, g = (int64_t)tgt;
        return m == 0 ? c == g : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
    }
    int32_t c = (int32_t)cur, o = (int32_t)old, g = (int32_t)tgt;
    return m == 0 ? c == g : m == 1 ? c > o : m == 2 ? c < o : m == 3 ? c != o : c == o;
}

static NSDictionary *findStaticAddr(vm_address_t addr) {
    uint32_t cnt = _dyld_image_count();
    for (uint32_t i = 0; i < cnt; i++) {
        const struct mach_header_64 *h = (const struct mach_header_64 *)_dyld_get_image_header(i);
        if (!h || h->magic != MH_MAGIC_64) continue;
        intptr_t slide = _dyld_get_image_vmaddr_slide(i);
        uintptr_t cur = (uintptr_t)h + sizeof(*h);
        for (uint32_t j = 0; j < h->ncmds; j++, cur += ((struct load_command *)cur)->cmdsize) {
            struct segment_command_64 *seg = (void *)cur;
            if (seg->cmd != LC_SEGMENT_64) continue;
            uintptr_t start = (uintptr_t)seg->vmaddr + (uintptr_t)slide;
            if (addr >= start && addr < start + seg->vmsize) {
                const char *fn = _dyld_get_image_name(i); if (!fn) return nil;
                NSString *img = [NSString stringWithUTF8String:fn].lastPathComponent;
                return @{@"img": img, @"u": @((uint64_t)((int64_t)addr - slide))};
            }
        }
    }
    return nil;
}

static vm_address_t resolveStaticAddr(NSDictionary *st) {
    NSString *img = st[@"img"]; if (!img.length) return 0;
    uint64_t unslid = [st[@"u"] unsignedLongLongValue];
    uint32_t cnt = _dyld_image_count();
    for (uint32_t i = 0; i < cnt; i++) {
        const char *fn = _dyld_get_image_name(i);
        if (fn && [[NSString stringWithUTF8String:fn].lastPathComponent isEqualToString:img])
            return (vm_address_t)((int64_t)unslid + _dyld_get_image_vmaddr_slide(i));
    }
    return 0;
}

static inline BOOL isLikelyPtr64(vm_address_t a) {
    uint64_t u64 = 0;
    if (!rdRaw(a & ~7ULL, 1, &u64)) return NO;
    return ((u64 >> 32) != 0 && (uint32_t)u64 >= 0x10000);
}

static double g_scale = 1.0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int (*orig_gtod)(struct timeval *, void *), (*orig_clk)(clockid_t, struct timespec *);
static uint64_t (*orig_mat)(void), (*orig_mct)(void), (*orig_clkn)(clockid_t);
static double (*orig_camt)(void), (*orig_cfat)(void);

static double scaleTime(double now, bool *init, double *last, double *virt) {
    pthread_mutex_lock(&g_lock);
    if (!*init) { *last = *virt = now; *init = true; }
    else { double d = now - *last; *last = now; if (d > 0) *virt += (d > 1.0 ? d : d * g_scale); }
    double r = *virt; pthread_mutex_unlock(&g_lock); return r;
}
static uint64_t scaleTicks(uint64_t now, uint64_t maxStep, bool *init, uint64_t *last, uint64_t *virt, double *frac) {
    pthread_mutex_lock(&g_lock);
    if (!*init) { *last = *virt = now; *init = true; }
    else if (now > *last) {
        uint64_t d = now - *last; *last = now;
        if (d > maxStep) *virt += d;
        else { *frac += (double)d * g_scale; uint64_t inc = (uint64_t)*frac; *virt += inc; *frac -= (double)inc; }
    }
    uint64_t r = *virt; pthread_mutex_unlock(&g_lock); return r;
}
static inline int clkSlot(clockid_t id) {
    return id == CLOCK_MONOTONIC ? 0 : id == CLOCK_UPTIME_RAW ? 1 : id == CLOCK_MONOTONIC_RAW ? 2 : -1;
}
static int hook_gtod(struct timeval *tv, void *tz) {
    static bool i; static double l, v; int r = orig_gtod(tv, tz);
    if (!r && tv) { double t = scaleTime(tv->tv_sec + tv->tv_usec / 1e6, &i, &l, &v); tv->tv_sec = (time_t)t; tv->tv_usec = (suseconds_t)((t - tv->tv_sec) * 1e6); }
    return r;
}
static int hook_clk(clockid_t id, struct timespec *tp) {
    static bool i[3]; static double l[3], v[3]; int r = orig_clk(id, tp), k = clkSlot(id);
    if (!r && tp && k >= 0) { double t = scaleTime(tp->tv_sec + tp->tv_nsec / 1e9, &i[k], &l[k], &v[k]); tp->tv_sec = (time_t)t; tp->tv_nsec = (long)((t - tp->tv_sec) * 1e9); }
    return r;
}
static uint64_t hook_clkn(clockid_t id) {
    static bool i[3]; static uint64_t l[3], v[3]; static double f[3]; uint64_t now = orig_clkn(id); int k = clkSlot(id);
    return k >= 0 ? scaleTicks(now, 1000000000ULL, &i[k], &l[k], &v[k], &f[k]) : now;
}
static uint64_t hook_mat(void) { static bool i; static uint64_t l, v; static double f; return scaleTicks(orig_mat(), 24000000ULL, &i, &l, &v, &f); }
static uint64_t hook_mct(void) { static bool i; static uint64_t l, v; static double f; return scaleTicks(orig_mct(), 24000000ULL, &i, &l, &v, &f); }
static double hook_camt(void) { static bool i; static double l, v; return scaleTime(orig_camt(), &i, &l, &v); }
static double hook_cfat(void) { static bool i; static double l, v; return scaleTime(orig_cfat(), &i, &l, &v); }

static void rebind_image(const struct mach_header *hdr, intptr_t slide) {
    static const char *selfPath = NULL;
    if (!selfPath) { Dl_info si; if (dladdr((void *)rebind_image, &si)) selfPath = si.dli_fname; }
    Dl_info di;
    if (dladdr(hdr, &di) && di.dli_fname && ((selfPath && !strcmp(di.dli_fname, selfPath)) || !strncmp(di.dli_fname, "/System/", 8) || !strncmp(di.dli_fname, "/usr/lib/", 9))) return;
    const struct mach_header_64 *h = (const struct mach_header_64 *)hdr;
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
        if (seg->cmd != LC_SEGMENT_64 || (strcmp(seg->segname, SEG_DATA) && strcmp(seg->segname, "__DATA_CONST") && strcmp(seg->segname, "__AUTH_CONST"))) continue;
        struct section_64 *sects = (void *)(cur + sizeof(*seg));
        for (uint32_t j = 0; j < seg->nsects; j++) {
            uint32_t t = sects[j].flags & SECTION_TYPE;
            if (t != S_LAZY_SYMBOL_POINTERS && t != S_NON_LAZY_SYMBOL_POINTERS) continue;
            uint32_t *idxs = ind + sects[j].reserved1;
            void **ptrs = (void **)((uintptr_t)slide + sects[j].addr);
            for (size_t k = 0; k < sects[j].size / sizeof(void *); k++) {
                uint32_t idx = idxs[k];
                if (idx == INDIRECT_SYMBOL_ABS || idx == INDIRECT_SYMBOL_LOCAL || idx == (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS)) continue;
                char *n = strs + syms[idx].n_un.n_strx; void *rep = NULL;
                if (*n) {
                    const char *s = n + 1;
                    if (orig_gtod && !strcmp(s, "gettimeofday")) rep = (void *)hook_gtod;
                    else if (orig_clk && !strcmp(s, "clock_gettime")) rep = (void *)hook_clk;
                    else if (orig_clkn && !strcmp(s, "clock_gettime_nsec_np")) rep = (void *)hook_clkn;
                    else if (orig_mat && !strcmp(s, "mach_absolute_time")) rep = (void *)hook_mat;
                    else if (orig_mct && !strcmp(s, "mach_continuous_time")) rep = (void *)hook_mct;
                    else if (orig_camt && !strcmp(s, "CACurrentMediaTime")) rep = (void *)hook_camt;
                    else if (orig_cfat && !strcmp(s, "CFAbsoluteTimeGetCurrent")) rep = (void *)hook_cfat;
                }
                if (rep && vm_protect(mach_task_self(), (vm_address_t)&ptrs[k], sizeof(void *), false, VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY) == KERN_SUCCESS) ptrs[k] = rep;
            }
        }
    }
}

#pragma mark - 主核心介面

@interface OverlayWindow : UIWindow @end
@implementation OverlayWindow
- (UIView *)hitTest:(CGPoint)p withEvent:(UIEvent *)e {
    UIView *v = [super hitTest:p withEvent:e];
    return (v == self || v == self.rootViewController.view) ? nil : v;
}
@end

@interface RuntimeStateInspector : NSObject <UITableViewDataSource, UITableViewDelegate>
@property (nonatomic, strong) OverlayWindow *overlayWin;
@property (nonatomic, strong) UIButton *toggleBtn, *typeBtn, *subActBtn;
@property (nonatomic, strong) UILabel *badgeLabel, *speedLabel, *infoLabel, *subTitle, *subInfo;
@property (nonatomic, strong) UIView *panelView, *speedBarView, *subView;
@property (nonatomic, strong) UISlider *speedSlider;
@property (nonatomic, strong) UITextField *valueField;
@property (nonatomic, strong) UITableView *tableView, *subTV;
@property (nonatomic, strong) NSMutableArray<NSNumber *> *results, *lastVals;
@property (nonatomic, strong) NSMutableDictionary<NSNumber *, NSDictionary *> *frozenMap;
@property (nonatomic, strong) NSArray<NSNumber *> *frozenKeys;
@property (nonatomic, strong) NSMutableDictionary<NSString *, NSArray<NSNumber *> *> *bmAddrs;
@property (nonatomic, strong) dispatch_source_t freezeTimer;
@end

@implementation RuntimeStateInspector {
    FReg *_fregs; int _fregCnt, _valType, _fzType, _subMode, _nearType;
    vm_address_t _nearBase; BOOL _busy;
}

+ (instancetype)shared {
    static RuntimeStateInspector *s; static dispatch_once_t t;
    dispatch_once(&t, ^{
        s = [self new]; s.results = [NSMutableArray array]; s.lastVals = [NSMutableArray array];
        s.frozenMap = [NSMutableDictionary dictionary]; s.frozenKeys = @[]; s.bmAddrs = [NSMutableDictionary dictionary];
        NSMutableDictionary<NSNumber *, NSNumber *> *fails = [NSMutableDictionary dictionary];
        s.freezeTimer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0));
        dispatch_source_set_timer(s.freezeTimer, DISPATCH_TIME_NOW, 50 * NSEC_PER_MSEC, 5 * NSEC_PER_MSEC);
        dispatch_source_set_event_handler(s.freezeTimer, ^{
            static int tick = 0;
            if (++tick >= 10) { tick = 0; dispatch_async(dispatch_get_main_queue(), ^{ if (s.panelView && !s->_busy) [s refreshVisible]; }); }
            NSDictionary *snap; @synchronized(s.frozenMap) { if (!s.frozenMap.count) return; snap = [s.frozenMap copy]; }
            __block NSMutableArray<NSNumber *> *dead = nil;
            [snap enumerateKeysAndObjectsUsingBlock:^(NSNumber *k, NSDictionary *d, BOOL *stop) {
                if (wrRaw(k.unsignedLongLongValue, [d[@"t"] intValue], [d[@"v"] unsignedLongLongValue])) {
                    [fails removeObjectForKey:k];
                } else {
                    int fc = [fails[k] intValue] + 1;
                    if (fc >= 5) { if (!dead) dead = [NSMutableArray array]; [dead addObject:k]; [fails removeObjectForKey:k]; }
                    else fails[k] = @(fc);
                }
            }];
            if (dead.count) {
                @synchronized(s.frozenMap) { [s.frozenMap removeObjectsForKeys:dead]; }
                dispatch_async(dispatch_get_main_queue(), ^{ if (s.panelView) [s reloadUI]; });
            }
        });
        dispatch_resume(s.freezeTimer);
    });
    return s;
}

- (NSString *)bmKey { return [@"QA_BM_" stringByAppendingString:NSBundle.mainBundle.bundleIdentifier ?: @"App"]; }
- (NSArray *)bmList { return [NSUserDefaults.standardUserDefaults arrayForKey:self.bmKey] ?: @[]; }
- (NSString *)fzPath { return [NSTemporaryDirectory() stringByAppendingPathComponent:@"iosmem_fz.bin"]; }
- (BOOL)isFrozen:(NSArray<NSNumber *> *)addrs { @synchronized(self.frozenMap) { for (NSNumber *n in addrs) if (self.frozenMap[n]) return YES; } return NO; }
- (void)hideKB { [self.valueField resignFirstResponder]; }

- (void)clearFuzzy {
    for (int i = 0; i < _fregCnt; i++) free(_fregs[i].mask);
    free(_fregs); _fregs = NULL; _fregCnt = 0; unlink(self.fzPath.UTF8String);
}

- (void)reloadUI {
    @synchronized(self.frozenMap) { self.frozenKeys = [self.frozenMap.allKeys sortedArrayUsingSelector:@selector(compare:)]; }
    [self.tableView reloadData]; [self.subTV reloadData];
}

- (UIWindowScene *)activeScene {
    for (UIScene *s in UIApplication.sharedApplication.connectedScenes)
        if (s.activationState == UISceneActivationStateForegroundActive && [s isKindOfClass:UIWindowScene.class])
            return (UIWindowScene *)s;
    return nil;
}

- (UIView *)hostView { return self.overlayWin.rootViewController.view; }

- (UIViewController *)topVC {
    UIViewController *vc = self.overlayWin.rootViewController;
    while (vc.presentedViewController) vc = vc.presentedViewController;
    return vc;
}

- (UILabel *)lbl:(NSString *)t f:(CGRect)f c:(UIColor *)c sz:(CGFloat)sz b:(BOOL)b {
    UILabel *l = [[UILabel alloc] initWithFrame:f]; l.text = t; l.textColor = c;
    l.font = b ? [UIFont boldSystemFontOfSize:sz] : [UIFont systemFontOfSize:sz]; return l;
}

- (UIButton *)btn:(NSString *)t f:(CGRect)f bg:(UIColor *)c act:(SEL)s {
    UIButton *b = [UIButton buttonWithType:UIButtonTypeSystem];
    b.frame = f; b.backgroundColor = c; b.layer.cornerRadius = 8; b.titleLabel.font = [UIFont boldSystemFontOfSize:12.5];
    [b setTitle:t forState:UIControlStateNormal]; [b setTitleColor:UIColor.whiteColor forState:UIControlStateNormal];
    [b addTarget:self action:s forControlEvents:UIControlEventTouchUpInside]; return b;
}

- (UITableView *)mkTV:(CGRect)f {
    UITableView *t = [[UITableView alloc] initWithFrame:f style:UITableViewStylePlain];
    t.backgroundColor = UIColor.clearColor; t.dataSource = self; t.delegate = self; return t;
}

- (void)showAlert:(NSString *)t msg:(NSString *)m setup:(void(^)(UIAlertController *a))blk {
    UIViewController *vc = self.topVC; if (!vc) return;
    UIAlertController *a = [UIAlertController alertControllerWithTitle:t message:m preferredStyle:UIAlertControllerStyleAlert];
    if (blk) blk(a);
    [a addAction:[UIAlertAction actionWithTitle:@"關閉" style:UIAlertActionStyleCancel handler:nil]];
    [vc presentViewController:a animated:YES completion:nil];
}

- (void)scanRWWithOverlap:(vm_size_t)ovl block:(BOOL(^)(vm_address_t base, uint8_t *buf, vm_size_t len))blk done:(void(^)(void))done {
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        mach_port_t task = mach_task_self(); vm_address_t addr = 0; vm_size_t size = 0;
        vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64; mach_port_t obj = MACH_PORT_NULL;
        uint8_t *buf = malloc(FZ_CHUNK);
        vm_size_t step = (ovl < FZ_CHUNK) ? (FZ_CHUNK - ovl) : FZ_CHUNK;
        while (buf && vm_region_64(task, &addr, &size, VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &cnt, &obj) == KERN_SUCCESS) {
            if ((info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE) && size > 0 && size <= 64 * 1024 * 1024) {
                BOOL stop = NO;
                for (vm_size_t off = 0; off < size; off += step) {
                    vm_size_t ch = MIN(FZ_CHUNK, size - off), out = 0;
                    if (vm_read_overwrite(task, addr + off, ch, (vm_address_t)buf, &out) == KERN_SUCCESS && out > 0) {
                        if (blk(addr + off, buf, out)) { stop = YES; break; }
                    }
                    if (off + ch >= size) break;
                }
                if (stop) break;
            }
            addr += size; cnt = VM_REGION_BASIC_INFO_COUNT_64;
        }
        free(buf);
        dispatch_async(dispatch_get_main_queue(), done);
    });
}

#pragma mark - 懸浮球與變速滑塊

- (void)fadeOverlay {
    if (self.toggleBtn) [UIView animateWithDuration:0.3 animations:^{ self.toggleBtn.alpha = 0.4; }];
}
- (void)bumpOverlayAlpha {
    if (!self.toggleBtn) return;
    self.toggleBtn.alpha = 1.0;
    [NSObject cancelPreviousPerformRequestsWithTarget:self selector:@selector(fadeOverlay) object:nil];
    [self performSelector:@selector(fadeOverlay) withObject:nil afterDelay:3.0];
}
- (void)clampOverlay {
    UIView *hv = self.hostView; if (!hv) return;
    CGSize bs = hv.bounds.size;
    if (self.toggleBtn) {
        CGPoint c = self.toggleBtn.center;
        self.toggleBtn.center = CGPointMake(MAX(30, MIN(c.x, bs.width - 30)), MAX(45, MIN(c.y, bs.height - 30)));
    }
    if (self.panelView) {
        CGPoint c = self.panelView.center; CGFloat hw = self.panelView.bounds.size.width / 2, hh = self.panelView.bounds.size.height / 2;
        self.panelView.center = CGPointMake(MAX(hw, MIN(c.x, bs.width - hw)), MAX(hh, MIN(c.y, bs.height - hh)));
    }
}
- (void)onRotate {
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.25 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{ [self clampOverlay]; });
}

- (void)attachOverlay {
    if (self.toggleBtn) return;
    UIWindowScene *ws = self.activeScene;
    self.overlayWin = ws ? [[OverlayWindow alloc] initWithWindowScene:ws] : [[OverlayWindow alloc] initWithFrame:UIScreen.mainScreen.bounds];
    self.overlayWin.windowLevel = UIWindowLevelStatusBar + 1000;
    self.overlayWin.backgroundColor = UIColor.clearColor;
    UIViewController *rc = [UIViewController new]; rc.view.backgroundColor = UIColor.clearColor;
    self.overlayWin.rootViewController = rc;
    self.overlayWin.hidden = NO;

    self.toggleBtn = [UIButton buttonWithType:UIButtonTypeCustom];
    self.toggleBtn.frame = CGRectMake(20, 120, 54, 54);
    self.toggleBtn.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.85];
    self.toggleBtn.layer.cornerRadius = 27; self.toggleBtn.clipsToBounds = YES; self.toggleBtn.layer.zPosition = 9999;
    self.toggleBtn.layer.borderWidth = 1.5; self.toggleBtn.layer.borderColor = [UIColor colorWithWhite:1 alpha:0.25].CGColor;
    [self.toggleBtn setTitle:@"💘" forState:UIControlStateNormal]; self.toggleBtn.titleLabel.font = [UIFont systemFontOfSize:26];

    self.badgeLabel = [self lbl:@"" f:CGRectMake(5, 36, 44, 16) c:UIColor.systemYellowColor sz:10 b:YES];
    self.badgeLabel.backgroundColor = [UIColor colorWithWhite:0 alpha:0.8]; self.badgeLabel.textAlignment = NSTextAlignmentCenter; self.badgeLabel.adjustsFontSizeToFitWidth = YES;
    self.badgeLabel.layer.cornerRadius = 6; self.badgeLabel.clipsToBounds = YES; self.badgeLabel.hidden = YES;
    [self.toggleBtn addSubview:self.badgeLabel];

    [self.toggleBtn addTarget:self action:@selector(togglePanel) forControlEvents:UIControlEventTouchUpInside];
    [self.toggleBtn addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDragBtn:)]];
    UILongPressGestureRecognizer *lp = [[UILongPressGestureRecognizer alloc] initWithTarget:self action:@selector(onLongPress:)];
    lp.minimumPressDuration = 0.4; [self.toggleBtn addGestureRecognizer:lp];
    [self.hostView addSubview:self.toggleBtn];
    [NSNotificationCenter.defaultCenter addObserver:self selector:@selector(onRotate) name:UIDeviceOrientationDidChangeNotification object:nil];
    [self bumpOverlayAlpha];
}

- (void)dragView:(UIView *)v pan:(UIPanGestureRecognizer *)p {
    CGPoint pt = [p translationInView:self.hostView];
    v.center = CGPointMake(v.center.x + pt.x, v.center.y + pt.y); [p setTranslation:CGPointZero inView:self.hostView];
}
- (void)onDragBtn:(UIPanGestureRecognizer *)p {
    [self bumpOverlayAlpha]; [self dragView:self.toggleBtn pan:p];
    if (p.state == UIGestureRecognizerStateEnded || p.state == UIGestureRecognizerStateCancelled) [self clampOverlay];
}
- (void)onDragPanel:(UIPanGestureRecognizer *)p { [self dragView:self.panelView pan:p]; }
- (void)onLongPress:(UILongPressGestureRecognizer *)lp { if (lp.state == UIGestureRecognizerStateBegan) { [self bumpOverlayAlpha]; [self toggleSpeedBar]; } }

- (void)toggleSpeedBar {
    if (self.speedBarView) { [self.speedBarView removeFromSuperview]; self.speedBarView = nil; return; }
    UIView *hv = self.hostView; CGFloat w = 260, h = 50, x = self.toggleBtn.frame.origin.x + 60;
    if (x + w > hv.bounds.size.width - 15) x = self.toggleBtn.frame.origin.x - w - 8;
    self.speedBarView = [[UIView alloc] initWithFrame:CGRectMake(MAX(15, MIN(x, hv.bounds.size.width - w - 15)), MAX(45, MIN(self.toggleBtn.frame.origin.y, hv.bounds.size.height - h - 25)), w, h)];
    self.speedBarView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.92]; self.speedBarView.layer.cornerRadius = 25; self.speedBarView.layer.zPosition = 9999;

    self.speedLabel = [self lbl:[NSString stringWithFormat:@"%.1fx", g_scale] f:CGRectMake(10, 10, 48, 30) c:UIColor.systemYellowColor sz:13 b:YES];
    self.speedLabel.textAlignment = NSTextAlignmentCenter; self.speedLabel.adjustsFontSizeToFitWidth = YES;
    self.speedSlider = [[UISlider alloc] initWithFrame:CGRectMake(60, 10, 123, 30)];
    self.speedSlider.minimumValue = 0; self.speedSlider.maximumValue = 1;
    self.speedSlider.value = (g_scale <= 5.0) ? (float)(g_scale / 10.0) : (float)(0.5 + MIN(g_scale - 5.0, 15.0) / 30.0);
    self.speedSlider.minimumTrackTintColor = UIColor.systemTealColor;
    [self.speedSlider addTarget:self action:@selector(onSlide:) forControlEvents:UIControlEventValueChanged];

    UIButton *cls = [self btn:@"×" f:CGRectMake(224, 10, 28, 30) bg:UIColor.clearColor act:@selector(toggleSpeedBar)];
    [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal]; cls.titleLabel.font = [UIFont boldSystemFontOfSize:18];
    for (UIView *v in @[self.speedLabel, self.speedSlider, [self btn:@"1x" f:CGRectMake(188, 10, 32, 30) bg:[UIColor colorWithWhite:0.28 alpha:1] act:@selector(resetSpeed)], cls]) [self.speedBarView addSubview:v];
    [hv addSubview:self.speedBarView];
}

- (void)setScale:(double)s {
    pthread_mutex_lock(&g_lock); g_scale = s; pthread_mutex_unlock(&g_lock);
    self.speedLabel.text = self.badgeLabel.text = [NSString stringWithFormat:@"%.1fx", s];
    self.badgeLabel.hidden = (fabs(s - 1.0) < 0.05);
    self.badgeLabel.textColor = (s == 0.0) ? UIColor.systemRedColor : UIColor.systemYellowColor;
}
- (void)onSlide:(UISlider *)s {
    double v = s.value;
    [self setScale:(v <= 0.5) ? round(v * 100.0) / 10.0 : 5.0 + round((v - 0.5) * 60.0) / 2.0];
}
- (void)resetSpeed { self.speedSlider.value = 0.1f; [self setScale:1.0]; }

#pragma mark - 主面板與統一子面板

- (void)togglePanel {
    [self bumpOverlayAlpha];
    if (self.panelView) { [self.panelView removeFromSuperview]; self.panelView = self.subView = nil; self.subTV = nil; _subMode = 0; return; }
    UIView *hv = self.hostView;
    CGFloat w = MIN(hv.bounds.size.width - 24, 350), h = MIN(hv.bounds.size.height - 40, 480);
    CGFloat w3 = (w - 36) / 3, w5 = (w - 40) / 5;
    self.panelView = [[UIView alloc] initWithFrame:CGRectMake((hv.bounds.size.width - w) / 2, (hv.bounds.size.height - h) / 2, w, h)];
    self.panelView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.95]; self.panelView.layer.cornerRadius = 14;
    UITapGestureRecognizer *tap = [[UITapGestureRecognizer alloc] initWithTarget:self action:@selector(hideKB)];
    tap.cancelsTouchesInView = NO; [self.panelView addGestureRecognizer:tap];

    UIView *hdr = [[UIView alloc] initWithFrame:CGRectMake(0, 0, w, 40)];
    [hdr addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDragPanel:)]];
    self.typeBtn = [self btn:tName(_valType) f:CGRectMake(100, 7, 64, 26) bg:[UIColor colorWithWhite:0.26 alpha:1] act:@selector(cycleType)];
    UIButton *cls = [self btn:@"×" f:CGRectMake(w - 42, 4, 34, 32) bg:UIColor.clearColor act:@selector(togglePanel)];
    [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal]; cls.titleLabel.font = [UIFont boldSystemFontOfSize:20];
    for (UIView *v in @[[self lbl:@"診斷工具" f:CGRectMake(14, 6, 82, 28) c:UIColor.whiteColor sz:15 b:YES], self.typeBtn, cls]) [hdr addSubview:v];

    self.valueField = [[UITextField alloc] initWithFrame:CGRectMake(12, 44, w - 24, 34)];
    self.valueField.backgroundColor = [UIColor colorWithWhite:0.22 alpha:1]; self.valueField.textColor = UIColor.whiteColor;
    self.valueField.layer.cornerRadius = 8; self.valueField.placeholder = @"輸入數值 (未知數值請用模糊)";
    self.valueField.keyboardType = UIKeyboardTypeNumbersAndPunctuation; self.valueField.returnKeyType = UIReturnKeyDone;
    self.valueField.leftView = [[UIView alloc] initWithFrame:CGRectMake(0, 0, 10, 34)]; self.valueField.leftViewMode = UITextFieldViewModeAlways;
    [self.valueField addTarget:self action:@selector(hideKB) forControlEvents:UIControlEventEditingDidEndOnExit];

    NSString *st = _fregCnt ? [NSString stringWithFormat:@"模糊快照中 | 凍結 %lu 筆", (unsigned long)self.frozenMap.count]
                            : [NSString stringWithFormat:@"符合 %lu 筆 | 凍結 %lu 筆", (unsigned long)self.results.count, (unsigned long)self.frozenMap.count];
    self.infoLabel = [self lbl:st f:CGRectMake(12, 188, w - 24, 18) c:UIColor.lightGrayColor sz:12 b:NO];
    self.tableView = [self mkTV:CGRectMake(8, 210, w - 16, h - 218)];

    for (UIView *v in @[
        hdr, self.valueField, self.infoLabel, self.tableView,
        [self btn:@"初始掃描" f:CGRectMake(12, 84, w3, 30) bg:UIColor.systemBlueColor act:@selector(runScan)],
        [self btn:@"條件篩選" f:CGRectMake(18 + w3, 84, w3, 30) bg:UIColor.systemGreenColor act:@selector(runFilter)],
        [self btn:@"特徵書籤" f:CGRectMake(24 + w3 * 2, 84, w3, 30) bg:UIColor.systemOrangeColor act:@selector(openBookmarks)],
        [self btn:@"全部套用" f:CGRectMake(12, 120, w3, 30) bg:UIColor.systemPurpleColor act:@selector(applyAll)],
        [self btn:@"存書籤" f:CGRectMake(18 + w3, 120, w3, 30) bg:UIColor.systemTealColor act:@selector(saveBookmark)],
        [self btn:@"凍結清單" f:CGRectMake(24 + w3 * 2, 120, w3, 30) bg:UIColor.systemIndigoColor act:@selector(openFrozen)],
        [self btn:@"模糊" f:CGRectMake(12, 156, w5, 28) bg:UIColor.systemPinkColor act:@selector(fuzzyStart)]
    ]) [self.panelView addSubview:v];

    NSArray *ft = @[@"變大", @"變小", @"變動", @"未變"];
    for (int i = 0; i < 4; i++) {
        UIButton *fb = [self btn:ft[i] f:CGRectMake(12 + (i + 1) * (w5 + 4), 156, w5, 28) bg:[UIColor colorWithWhite:0.26 alpha:1] act:@selector(onFuzzyBtn:)];
        fb.tag = i + 1; fb.titleLabel.font = [UIFont boldSystemFontOfSize:12]; [self.panelView addSubview:fb];
    }
    [hv addSubview:self.panelView];
}

- (void)cycleType {
    if (_busy) return;
    _valType = (_valType + 1) % 4; [self clearFuzzy];
    [self.results removeAllObjects]; [self.lastVals removeAllObjects];
    [self.typeBtn setTitle:tName(_valType) forState:UIControlStateNormal];
    self.infoLabel.text = [NSString stringWithFormat:@"已切換為 %@", tName(_valType)];
    [self reloadUI];
}

- (void)openSub:(int)mode title:(NSString *)title act:(NSString *)act info:(NSString *)info {
    if (!self.panelView) return;
    [self hideKB]; _subMode = mode;
    if (!self.subView) {
        CGFloat w = self.panelView.bounds.size.width, h = self.panelView.bounds.size.height;
        self.subView = [[UIView alloc] initWithFrame:self.panelView.bounds];
        self.subView.backgroundColor = [UIColor colorWithWhite:0.12 alpha:0.98]; self.subView.layer.cornerRadius = 14; self.subView.clipsToBounds = YES;
        UIView *hdr = [[UIView alloc] initWithFrame:CGRectMake(0, 0, w, 40)];
        [hdr addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(onDragPanel:)]];
        self.subTitle = [self lbl:@"" f:CGRectMake(14, 6, 150, 28) c:UIColor.whiteColor sz:15 b:YES];
        self.subActBtn = [self btn:@"" f:CGRectMake(w - 110, 7, 62, 26) bg:[UIColor colorWithWhite:0.26 alpha:1] act:@selector(onSubAct)];
        UIButton *cls = [self btn:@"×" f:CGRectMake(w - 42, 4, 34, 32) bg:UIColor.clearColor act:@selector(closeSub)];
        [cls setTitleColor:UIColor.systemRedColor forState:UIControlStateNormal]; cls.titleLabel.font = [UIFont boldSystemFontOfSize:20];
        for (UIView *v in @[self.subTitle, self.subActBtn, cls]) [hdr addSubview:v];
        self.subInfo = [self lbl:@"" f:CGRectMake(12, 42, w - 24, 18) c:UIColor.lightGrayColor sz:12 b:NO];
        self.subTV = [self mkTV:CGRectMake(8, 64, w - 16, h - 72)];
        for (UIView *v in @[hdr, self.subInfo, self.subTV]) [self.subView addSubview:v];
        [self.panelView addSubview:self.subView];
    }
    self.subTitle.text = title; [self.subActBtn setTitle:act forState:UIControlStateNormal]; self.subInfo.text = info;
    [self reloadUI];
}

- (void)closeSub { [self.subView removeFromSuperview]; self.subView = nil; self.subTV = nil; _subMode = 0; }
- (void)openBookmarks {
    [self openSub:1 title:@"特徵書籤" act:@"重掃" info:self.bmList.count ? @"點擊修改 / 左滑刪除" : @"尚無書籤"];
    if (self.bmList.count) [self resolveBookmarks:self.bmList force:NO done:^{ [self reloadUI]; }];
}
- (void)openFrozen {
    [self openSub:2 title:@"凍結清單" act:@"全解凍" info:self.frozenMap.count ? @"點擊修改 / 左滑解凍" : @"目前無凍結項目"];
}
- (void)openNearby:(vm_address_t)addr type:(int)t {
    _nearBase = addr; _nearType = t;
    [self openSub:3 title:@"附近記憶體" act:tName(t) info:[NSString stringWithFormat:@"中心 0x%llX (%@)", (unsigned long long)addr, tName(t)]];
}
- (void)onSubAct {
    if (_subMode == 1 && self.bmList.count) [self resolveBookmarks:self.bmList force:YES done:^{ [self reloadUI]; }];
    else if (_subMode == 2) { @synchronized(self.frozenMap) { [self.frozenMap removeAllObjects]; } self.subInfo.text = self.infoLabel.text = @"已解除全部凍結"; [self reloadUI]; }
    else if (_subMode == 3) { _nearType = (_nearType + 1) % 4; [self openNearby:_nearBase type:_nearType]; }
}

#pragma mark - 精確與暫存檔模糊掃描

- (void)runScan {
    [self hideKB]; if (_busy || !self.valueField.text.length) return;
    _busy = YES; [self clearFuzzy];
    int t = _valType; size_t stride = vSize(t); uint64_t tgt = parseRaw(self.valueField.text, t);
    self.infoLabel.text = @"掃描中...";
    NSMutableArray *found = [NSMutableArray array], *vals = [NSMutableArray array];
    [self scanRWWithOverlap:(stride == 8 ? 4 : 0) block:^BOOL(vm_address_t base, uint8_t *buf, vm_size_t len) {
        for (vm_size_t off = 0; off + stride <= len; off += 4) {
            uint64_t c = 0; memcpy(&c, buf + off, stride);
            if (cmpRaw(c, 0, tgt, t, 0)) { [found addObject:@(base + off)]; [vals addObject:@(c)]; if (found.count >= 50000) return YES; }
        }
        return NO;
    } done:^{
        self.results = found; self.lastVals = vals; self->_busy = NO;
        self.infoLabel.text = [NSString stringWithFormat:@"找到 %lu 筆 (顯示前 200 筆)", (unsigned long)found.count];
        [self reloadUI];
    }];
}

- (void)fuzzyStart {
    [self hideKB]; if (_busy) return;
    _busy = YES; int t = _valType; size_t stride = vSize(t);
    self.infoLabel.text = @"建立模糊快照中...";
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        [self clearFuzzy];
        typedef struct { vm_address_t base; vm_size_t size; } RawReg;
        RawReg *raw = NULL; int rawCnt = 0, rawCap = 0;
        mach_port_t task = mach_task_self(); vm_address_t addr = 0; vm_size_t size = 0;
        vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64; mach_port_t obj = MACH_PORT_NULL;
        while (vm_region_64(task, &addr, &size, VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &cnt, &obj) == KERN_SUCCESS) {
            if ((info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE) && size >= stride && size <= 64 * 1024 * 1024) {
                if (rawCnt == rawCap) { rawCap = rawCap ? rawCap * 2 : 256; RawReg *nr = realloc(raw, rawCap * sizeof(RawReg)); if (!nr) break; raw = nr; }
                raw[rawCnt++] = (RawReg){ addr, size };
            }
            addr += size; cnt = VM_REGION_BASIC_INFO_COUNT_64;
        }
        FILE *fp = fopen(self.fzPath.UTF8String, "wb"); uint8_t *buf = malloc(FZ_CHUNK);
        FReg *fregs = (rawCnt && fp && buf) ? calloc(rawCnt, sizeof(FReg)) : NULL;
        int fcnt = 0; uint64_t totalVals = 0; size_t totalBytes = 0, maxBytes = 256 * 1024 * 1024;
        for (int i = 0; i < rawCnt && fregs && totalBytes < maxBytes; i++) {
            uint64_t foff = (uint64_t)ftello(fp); vm_size_t got = 0;
            for (vm_size_t off = 0; off < raw[i].size && totalBytes + got < maxBytes; off += FZ_CHUNK) {
                vm_size_t ch = MIN(FZ_CHUNK, raw[i].size - off), out = 0;
                if (vm_read_overwrite(task, raw[i].base + off, ch, (vm_address_t)buf, &out) != KERN_SUCCESS || out < stride) break;
                out = (out / stride) * stride;
                if (fwrite(buf, 1, out, fp) != out) break;
                got += out;
            }
            if (got >= stride) {
                uint32_t c = (uint32_t)(got / stride), mlen = (c + 7) >> 3; uint8_t *mask = malloc(mlen);
                if (mask) { memset(mask, 0xFF, mlen); fregs[fcnt++] = (FReg){ raw[i].base, c, foff, mask }; totalBytes += got; totalVals += c; }
            }
        }
        if (fp) fclose(fp); free(buf); free(raw);
        dispatch_async(dispatch_get_main_queue(), ^{
            self->_fregs = fregs; self->_fregCnt = fcnt; self->_fzType = t; self->_busy = NO;
            self.results = [NSMutableArray array]; self.lastVals = [NSMutableArray array];
            self.infoLabel.text = [NSString stringWithFormat:@"快照完成: %llu 萬筆，變動後請篩選", totalVals / 10000];
            [self reloadUI];
        });
    });
}

- (void)filterMode:(int)mode target:(uint64_t)tgt {
    if (_busy) return;
    if (!_fregCnt && !self.results.count) { self.infoLabel.text = @"請先執行模糊或初始掃描"; return; }
    _busy = YES; self.infoLabel.text = @"篩選中...";

    if (_fregCnt > 0) {
        int t = _fzType; size_t stride = vSize(t);
        dispatch_async(dispatch_get_global_queue(0, 0), ^{
            FILE *fp = fopen(self.fzPath.UTF8String, "r+b");
            uint8_t *oldB = malloc(FZ_CHUNK), *curB = malloc(FZ_CHUNK);
            mach_port_t task = mach_task_self(); uint64_t total = 0;
            for (int i = 0; i < self->_fregCnt && fp && oldB && curB; i++) {
                FReg *r = &self->_fregs[i]; if (!r->mask) continue;
                vm_size_t totalB = (vm_size_t)r->cnt * stride; uint32_t kept = 0;
                for (vm_size_t off = 0; off < totalB; off += FZ_CHUNK) {
                    vm_size_t ch = MIN(FZ_CHUNK, totalB - off), out = 0;
                    uint32_t j0 = (uint32_t)(off / stride), cn = (uint32_t)(ch / stride);
                    if (vm_read_overwrite(task, r->base + off, ch, (vm_address_t)curB, &out) != KERN_SUCCESS || out < stride) {
                        for (uint32_t k = 0; k < cn; k++) r->mask[(j0 + k) >> 3] &= ~(1u << ((j0 + k) & 7));
                        continue;
                    }
                    uint32_t vn = (uint32_t)(out / stride), ck = 0;
                    for (uint32_t k = vn; k < cn; k++) r->mask[(j0 + k) >> 3] &= ~(1u << ((j0 + k) & 7));
                    fseeko(fp, (off_t)(r->foff + off), SEEK_SET);
                    if (fread(oldB, 1, (size_t)vn * stride, fp) != (size_t)vn * stride) continue;
                    for (uint32_t k = 0; k < vn; k++) {
                        uint32_t j = j0 + k; if (!(r->mask[j >> 3] & (1u << (j & 7)))) continue;
                        uint64_t o = 0, c = 0; memcpy(&o, oldB + k * stride, stride); memcpy(&c, curB + k * stride, stride);
                        if (cmpRaw(c, o, tgt, t, mode)) { kept++; ck++; } else r->mask[j >> 3] &= ~(1u << (j & 7));
                    }
                    if (ck) { fseeko(fp, (off_t)(r->foff + off), SEEK_SET); fwrite(curB, 1, (size_t)vn * stride, fp); }
                }
                if (!kept) { free(r->mask); r->mask = NULL; } else total += kept;
            }
            if (fp) fclose(fp); free(oldB); free(curB);
            NSMutableArray *found = nil, *vals = nil;
            if (total <= 50000) {
                found = [NSMutableArray arrayWithCapacity:(NSUInteger)total]; vals = [NSMutableArray arrayWithCapacity:(NSUInteger)total];
                for (int i = 0; i < self->_fregCnt; i++) {
                    FReg *r = &self->_fregs[i]; if (!r->mask) continue;
                    for (uint32_t j = 0; j < r->cnt; j++) if (r->mask[j >> 3] & (1u << (j & 7))) {
                        vm_address_t a = r->base + (vm_address_t)j * stride; uint64_t v = 0; rdRaw(a, t, &v);
                        [found addObject:@(a)]; [vals addObject:@(v)];
                    }
                }
                [self clearFuzzy];
            }
            dispatch_async(dispatch_get_main_queue(), ^{
                self->_busy = NO;
                if (found) { self.results = found; self.lastVals = vals; self.infoLabel.text = [NSString stringWithFormat:@"剩餘 %lu 筆", (unsigned long)found.count]; }
                else self.infoLabel.text = [NSString stringWithFormat:@"模糊剩餘 %llu 筆，請繼續篩選", total];
                [self reloadUI];
            });
        });
        return;
    }

    int t = _valType; NSArray<NSNumber *> *curR = [self.results copy], *curV = [self.lastVals copy];
    dispatch_async(dispatch_get_global_queue(0, 0), ^{
        NSMutableArray *next = [NSMutableArray array], *nv = [NSMutableArray array];
        for (NSUInteger i = 0; i < curR.count; i++) {
            uint64_t c = 0, o = (i < curV.count) ? curV[i].unsignedLongLongValue : 0;
            if (rdRaw(curR[i].unsignedLongLongValue, t, &c) && cmpRaw(c, o, tgt, t, mode)) { [next addObject:curR[i]]; [nv addObject:@(c)]; }
        }
        dispatch_async(dispatch_get_main_queue(), ^{
            self.results = next; self.lastVals = nv; self->_busy = NO;
            self.infoLabel.text = [NSString stringWithFormat:@"剩餘 %lu 筆", (unsigned long)next.count]; [self reloadUI];
        });
    });
}

- (void)runFilter { [self hideKB]; if (self.valueField.text.length) [self filterMode:0 target:parseRaw(self.valueField.text, _fregCnt ? _fzType : _valType)]; }
- (void)onFuzzyBtn:(UIButton *)b { [self hideKB]; [self filterMode:(int)b.tag target:0]; }

#pragma mark - 寫入、凍結與書籤

- (void)editAddresses:(NSArray<NSNumber *> *)addrs type:(int)t title:(NSString *)title {
    if (!addrs.count) return;
    uint64_t cur = 0; rdRaw(addrs[0].unsignedLongLongValue, t, &cur); BOOL fz = [self isFrozen:addrs];
    [self showAlert:title msg:[NSString stringWithFormat:@"目前: %@ (%@ / %lu 個位址)", fmtRaw(cur, t), tName(t), (unsigned long)addrs.count] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入新數值 (留空沿用現值)"; tf.keyboardType = UIKeyboardTypeNumbersAndPunctuation; }];
        void (^exec)(BOOL) = ^(BOOL f) {
            NSString *txt = a.textFields.firstObject.text; uint64_t v = txt.length ? parseRaw(txt, t) : cur;
            @synchronized(self.frozenMap) { for (NSNumber *n in addrs) { wrRaw(n.unsignedLongLongValue, t, v); if (f) self.frozenMap[n] = @{@"t": @(t), @"v": @(v)}; } }
            self.infoLabel.text = self.subInfo.text = [NSString stringWithFormat:@"已%@ %@ = %@", f ? @"凍結" : @"寫入", title, fmtRaw(v, t)]; [self reloadUI];
        };
        [a addAction:[UIAlertAction actionWithTitle:@"寫入" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { exec(NO); }]];
        [a addAction:[UIAlertAction actionWithTitle:@"凍結" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { exec(YES); }]];
        [a addAction:[UIAlertAction actionWithTitle:@"附近記憶體" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { [self openNearby:addrs[0].unsignedLongLongValue type:t]; }]];
        if (self->_subMode != 1 && addrs.count <= 10) [a addAction:[UIAlertAction actionWithTitle:@"存成書籤" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) { [self saveBookmarkFor:addrs type:t]; }]];
        if (fz) [a addAction:[UIAlertAction actionWithTitle:@"解除凍結" style:UIAlertActionStyleDestructive handler:^(UIAlertAction *_) {
            @synchronized(self.frozenMap) { [self.frozenMap removeObjectsForKeys:addrs]; }
            self.infoLabel.text = self.subInfo.text = [NSString stringWithFormat:@"已解凍 %@", title]; [self reloadUI];
        }]];
    }];
}

- (void)applyAll {
    if (!self.results.count || self.results.count > 50) { self.infoLabel.text = @"請先篩選到 1~50 筆再操作"; return; }
    [self editAddresses:self.results type:_valType title:@"全部套用"];
}

- (void)saveBookmark {
    if (!self.results.count || self.results.count > 10) { self.infoLabel.text = @"請先篩選到 1~10 筆再存書籤"; return; }
    [self saveBookmarkFor:self.results type:_valType];
}

- (void)saveBookmarkFor:(NSArray<NSNumber *> *)addrs type:(int)t {
    [self showAlert:@"存成書籤" msg:[NSString stringWithFormat:@"打包 %lu 個位址 (%@)", (unsigned long)addrs.count, tName(t)] setup:^(UIAlertController *a) {
        [a addTextFieldWithConfigurationHandler:^(UITextField *tf) { tf.placeholder = @"輸入名稱 (例如 寶石、金幣)"; }];
        [a addAction:[UIAlertAction actionWithTitle:@"儲存" style:UIAlertActionStyleDefault handler:^(UIAlertAction *_) {
            NSString *raw = a.textFields.firstObject.text, *name = raw.length ? raw : @"未命名";
            NSArray<NSNumber *> *snapAddrs = [addrs copy];
            self.infoLabel.text = self.subInfo.text = @"採樣特徵中...";
            dispatch_async(dispatch_get_global_queue(0, 0), ^{
                NSMutableArray *pats = [NSMutableArray array];
                NSUInteger nCnt = snapAddrs.count;
                uint32_t s1[10][49] = {{0}}, s2[10][49] = {{0}};
                BOOL ok1[10][49] = {{0}}, isSt[10] = {0};
                NSDictionary *stInfo[10] = {nil};
                BOOL needDyn = NO;
                for (NSUInteger i = 0; i < nCnt && i < 10; i++) {
                    vm_address_t addr = snapAddrs[i].unsignedLongLongValue;
                    stInfo[i] = findStaticAddr(addr);
                    if (stInfo[i]) { isSt[i] = YES; continue; }
                    needDyn = YES;
                    for (int k = 0; k < 49; k++) {
                        int32_t off = -96 + k * 4;
                        if (!off || (vSize(t) == 8 && off == 4)) continue;
                        uint64_t r = 0;
                        if (rdRaw(addr + off, 0, &r)) { s1[i][k] = (uint32_t)r; ok1[i][k] = YES; }
                    }
                }
                if (needDyn) {
                    usleep(180000);
                    for (NSUInteger i = 0; i < nCnt && i < 10; i++) {
                        if (isSt[i]) continue;
                        vm_address_t addr = snapAddrs[i].unsignedLongLongValue;
                        for (int k = 0; k < 49; k++) {
                            if (!ok1[i][k]) continue;
                            uint64_t r = 0;
                            if (rdRaw(addr + (-96 + k * 4), 0, &r)) s2[i][k] = (uint32_t)r;
                            else ok1[i][k] = NO;
                        }
                    }
                }
                for (NSUInteger i = 0; i < nCnt && i < 10; i++) {
                    vm_address_t addr = snapAddrs[i].unsignedLongLongValue;
                    if (isSt[i]) { [pats addObject:@{@"st": stInfo[i]}]; continue; }
                    typedef struct { int32_t off; uint32_t val; int pri; } Slot;
                    Slot sl[49]; int sc = 0;
                    for (int k = 0; k < 49; k++) {
                        if (!ok1[i][k] || s1[i][k] != s2[i][k]) continue;
                        uint32_t v = s1[i][k]; int32_t off = -96 + k * 4; int ao = abs(off);
                        if (isLikelyPtr64(addr + off)) continue;
                        int tier = -1;
                        if (v >= 16 && v < 10000000) tier = (ao <= 64) ? 0 : 400;
                        else if (v >= 2 && v < 16 && ao <= 64) tier = 200;
                        else if (ao <= 64) {
                            float fv = 0; memcpy(&fv, &v, 4);
                            if (!isnan(fv) && !isinf(fv) && fabsf(fv) >= 0.01f && fabsf(fv) <= 100000.0f &&
                                fv != 0.5f && fv != 1.0f && fv != -1.0f && fv != 2.0f && fv != 100.0f) tier = 600;
                        }
                        if (tier >= 0) sl[sc++] = (Slot){ off, v, tier + ao };
                    }
                    for (int a0 = 0; a0 < sc; a0++)
                        for (int b0 = a0 + 1; b0 < sc; b0++)
                            if (sl[b0].pri < sl[a0].pri) { Slot tmp = sl[a0]; sl[a0] = sl[b0]; sl[b0] = tmp; }
                    NSMutableArray *p = [NSMutableArray array];
                    for (int k = 0; k < sc && k < 6; k++) [p addObject:@{@"o": @(sl[k].off), @"v": @(sl[k].val)}];
                    uint64_t cv = 0; rdRaw(addr, t, &cv);
                    if (p.count) [pats addObject:@{@"a": @((uint32_t)(addr & 0xFFF)), @"v0": @(cv), @"p": p}];
                }
                dispatch_async(dispatch_get_main_queue(), ^{
                    if (!pats.count) { self.infoLabel.text = self.subInfo.text = @"周圍無穩定特徵，請換場景再存"; return; }
                    NSMutableArray *list = [self.bmList mutableCopy];
                    NSSet *used = [NSSet setWithArray:[list valueForKey:@"name"]];
                    NSString *finalName = name;
                    for (int idx = 2; [used containsObject:finalName]; idx++) finalName = [NSString stringWithFormat:@"%@ %d", name, idx];
                    [list addObject:@{@"name": finalName, @"t": @(t), @"pats": pats}];
                    [NSUserDefaults.standardUserDefaults setObject:list forKey:self.bmKey];
                    self.bmAddrs[finalName] = snapAddrs;
                    self.infoLabel.text = self.subInfo.text = [NSString stringWithFormat:@"已儲存 %@ (%lu 位址)", finalName, (unsigned long)pats.count];
                    [self reloadUI];
                });
            });
        }]];
    }];
}

- (void)resolveBookmarks:(NSArray *)list force:(BOOL)force done:(void(^)(void))done {
    NSMutableArray *todo = [NSMutableArray array];
    for (NSDictionary *bm in list) if (force || !self.bmAddrs[bm[@"name"]].count) [todo addObject:bm];
    if (!todo.count) { if (done) done(); return; }
    BMScan *d = calloc(1, sizeof(BMScan));
    d->bc = (int)MIN(todo.count, 16);
    NSMutableArray<NSMutableArray<NSNumber *> *> *stAddrs = [NSMutableArray array];
    BOOL needScan = NO;
    for (int b = 0; b < d->bc; b++) {
        [stAddrs addObject:[NSMutableArray array]];
        d->bt[b] = [todo[b][@"t"] intValue];
        NSArray *pats = todo[b][@"pats"]; int gIdx = 0;
        for (NSUInteger k = 0; k < pats.count && gIdx < 10; k++) {
            id item = pats[k]; BOOL isDict = [item isKindOfClass:NSDictionary.class];
            if (isDict && item[@"st"]) {
                vm_address_t sa = resolveStaticAddr(item[@"st"]);
                if (sa) [stAddrs[b] addObject:@(sa)];
                continue;
            }
            NSArray *p = isDict ? item[@"p"] : (NSArray *)item;
            if (![p isKindOfClass:NSArray.class] || !p.count) continue;
            d->align[b][gIdx] = (isDict && item[@"a"]) ? [item[@"a"] intValue] : -1;
            if (isDict && item[@"v0"]) { d->hasV0[b][gIdx] = 1; d->v0[b][gIdx] = [item[@"v0"] unsignedLongLongValue]; }
            int pc = (int)MIN(p.count, 6), minO = 0, maxO = 0;
            for (int i = 0; i < pc; i++) {
                int32_t o = [p[i][@"o"] intValue];
                d->po[b][gIdx][i] = o; d->pv[b][gIdx][i] = [p[i][@"v"] unsignedIntValue];
                if (o < minO) minO = o; if (o > maxO) maxO = o;
            }
            d->pc[b][gIdx] = pc; d->minO[b][gIdx] = minO; d->maxO[b][gIdx] = maxO;
            gIdx++; needScan = YES;
        }
        d->gc[b] = gIdx;
    }
    if (!needScan) {
        for (int b = 0; b < d->bc; b++) self.bmAddrs[todo[b][@"name"]] = stAddrs[b];
        free(d); if (done) done(); return;
    }
    self.subInfo.text = @"定位中...";
    [self scanRWWithOverlap:256 block:^BOOL(vm_address_t base, uint8_t *buf, vm_size_t len) {
        for (int b = 0; b < d->bc; b++) {
            int bt = d->bt[b];
            for (int g = 0; g < d->gc[b]; g++) {
                int pc = d->pc[b][g]; if (!pc) continue;
                int32_t minO = d->minO[b][g], maxO = d->maxO[b][g];
                vm_size_t sOff = minO < 0 ? (vm_size_t)(-minO) : 0;
                vm_size_t tail = (vm_size_t)MAX(maxO + 4, (int32_t)vSize(bt));
                if (len <= sOff + tail) continue;
                vm_size_t eOff = len - tail;
                int32_t ao0 = d->po[b][g][0], ao1 = pc >= 2 ? d->po[b][g][1] : ao0;
                uint32_t av0 = d->pv[b][g][0], av1 = pc >= 2 ? d->pv[b][g][1] : av0;
                int need = pc >= 4 ? pc - 1 : pc, al = d->align[b][g];
                BOOL hv0 = d->hasV0[b][g]; double vd = hv0 ? toDbl(d->v0[b][g], bt) : 0;
                size_t vsz = vSize(bt);
                for (vm_size_t off = sOff; off <= eOff; off += 4) {
                    if (*(uint32_t *)(buf + off + ao0) != av0 && (pc < 2 || *(uint32_t *)(buf + off + ao1) != av1)) continue;
                    int hit = 0;
                    for (int i = 0; i < pc; i++) if (*(uint32_t *)(buf + off + d->po[b][g][i]) == d->pv[b][g][i]) hit++;
                    if (hit < need) continue;
                    vm_address_t cand = base + off;
                    int sc = hit * 100 + (hit == pc ? 50 : 0);
                    if (al >= 0) {
                        if (((int)(cand & 0xFFF)) == al) sc += 40;
                        else if (((int)(cand & 0xFF)) == (al & 0xFF)) sc += 25;
                        else if (((int)(cand & 0xF)) == (al & 0xF)) sc += 10;
                    }
                    uint64_t cr = 0; memcpy(&cr, buf + off, vsz); double cd = toDbl(cr, bt);
                    if ((bt == 2 && (isnan(cd) || isinf(cd) || fabs(cd) > 1e12)) ||
                        (bt == 3 && (isnan(cd) || isinf(cd) || fabs(cd) > 1e150))) sc -= 200;
                    else if (hv0) {
                        if (fabs(cd - vd) < 0.01) sc += 30;
                        else if (vd >= 10.0 && cd >= vd * 0.1 && cd <= vd * 10.0) sc += 15;
                        else if (vd >= 100.0 && cd >= 10.0) sc += 5;
                        else if (vd >= 100.0 && fabs(cd) <= 1.0) sc -= 25;
                    }
                    if (sc > d->bestSc[b][g]) { d->bestSc[b][g] = sc; d->bestAddr[b][g] = cand; }
                }
            }
        }
        return NO;
    } done:^{
        for (int b = 0; b < d->bc; b++) {
            NSMutableArray<NSNumber *> *res = stAddrs[b];
            for (int g = 0; g < d->gc[b]; g++) {
                if (d->bestAddr[b][g]) {
                    NSNumber *n = @(d->bestAddr[b][g]);
                    if (![res containsObject:n]) [res addObject:n];
                }
            }
            self.bmAddrs[todo[b][@"name"]] = res;
        }
        free(d);
        if (self->_subMode == 1) self.subInfo.text = @"點擊修改 / 左滑刪除";
        if (done) done();
    }];
}

#pragma mark - 統一列表顯示與即時刷新

- (NSInteger)tableView:(UITableView *)tv numberOfRowsInSection:(NSInteger)s {
    if (tv == self.tableView) return MIN(self.results.count, 200);
    return _subMode == 1 ? self.bmList.count : _subMode == 2 ? self.frozenKeys.count : _subMode == 3 ? (vSize(_nearType) == 8 ? 17 : 33) : 0;
}

- (void)cfgCell:(UITableViewCell *)c tv:(UITableView *)tv row:(NSInteger)row {
    if (row < 0 || row >= [self tableView:tv numberOfRowsInSection:0]) return;
    c.backgroundColor = UIColor.clearColor; c.textLabel.textColor = UIColor.whiteColor;
    NSArray<NSNumber *> *addrs = nil; int t = _valType;
    if (tv == self.tableView) {
        addrs = @[self.results[row]];
        c.textLabel.font = [UIFont fontWithName:@"Menlo" size:12];
        c.textLabel.text = [NSString stringWithFormat:@"0x%llX", addrs[0].unsignedLongLongValue];
    } else if (_subMode == 1) {
        NSDictionary *bm = self.bmList[row]; t = [bm[@"t"] intValue]; addrs = self.bmAddrs[bm[@"name"]];
        c.textLabel.font = [UIFont boldSystemFontOfSize:14]; c.textLabel.text = bm[@"name"];
    } else if (_subMode == 2) {
        NSNumber *k = self.frozenKeys[row]; NSDictionary *d; @synchronized(self.frozenMap) { d = self.frozenMap[k]; }
        t = [d[@"t"] intValue]; addrs = @[k];
        c.textLabel.font = [UIFont fontWithName:@"Menlo" size:12];
        c.textLabel.text = [NSString stringWithFormat:@"0x%llX (%@)", k.unsignedLongLongValue, tName(t)];
    } else if (_subMode == 3) {
        int step = (int)vSize(_nearType), mid = step == 8 ? 8 : 16, off = ((int)row - mid) * step;
        vm_address_t a = (vm_address_t)((int64_t)_nearBase + off); t = _nearType; addrs = @[@(a)];
        c.textLabel.font = [UIFont fontWithName:@"Menlo" size:11.5];
        c.textLabel.textColor = off == 0 ? UIColor.systemTealColor : UIColor.whiteColor;
        c.textLabel.text = [NSString stringWithFormat:@"%+3d  0x%llX", off, (unsigned long long)a];
    }
    if (addrs.count) {
        uint64_t v = 0; BOOL ok = rdRaw(addrs[0].unsignedLongLongValue, t, &v), f = [self isFrozen:addrs];
        c.detailTextLabel.text = !ok ? @"無法讀取" : f ? [@"[凍] " stringByAppendingString:fmtRaw(v, t)] : fmtRaw(v, t);
        c.detailTextLabel.textColor = !ok ? UIColor.lightGrayColor : f ? UIColor.systemTealColor : UIColor.systemYellowColor;
    } else {
        c.detailTextLabel.text = @"未定位"; c.detailTextLabel.textColor = UIColor.lightGrayColor;
    }
}

- (void)refreshVisible {
    for (UITableView *tv in @[self.tableView ?: (id)NSNull.null, self.subTV ?: (id)NSNull.null]) {
        if (![tv isKindOfClass:UITableView.class] || tv.isEditing || tv.isDragging || tv.isDecelerating) continue;
        for (NSIndexPath *ip in tv.indexPathsForVisibleRows) { UITableViewCell *c = [tv cellForRowAtIndexPath:ip]; if (c) [self cfgCell:c tv:tv row:ip.row]; }
    }
}

- (UITableViewCell *)tableView:(UITableView *)tv cellForRowAtIndexPath:(NSIndexPath *)ip {
    UITableViewCell *c = [tv dequeueReusableCellWithIdentifier:@"c"] ?: [[UITableViewCell alloc] initWithStyle:UITableViewCellStyleValue1 reuseIdentifier:@"c"];
    [self cfgCell:c tv:tv row:ip.row]; return c;
}

- (void)tableView:(UITableView *)tv didSelectRowAtIndexPath:(NSIndexPath *)ip {
    [tv deselectRowAtIndexPath:ip animated:YES];
    if (tv == self.tableView) {
        NSNumber *n = self.results[ip.row];
        [self editAddresses:@[n] type:_valType title:[NSString stringWithFormat:@"0x%llX", n.unsignedLongLongValue]];
    } else if (_subMode == 1) {
        NSDictionary *bm = self.bmList[ip.row]; NSArray *addrs = self.bmAddrs[bm[@"name"]];
        if (addrs.count) [self editAddresses:addrs type:[bm[@"t"] intValue] title:bm[@"name"]];
        else [self resolveBookmarks:@[bm] force:YES done:^{ [self reloadUI]; }];
    } else if (_subMode == 2) {
        NSNumber *k = self.frozenKeys[ip.row]; NSDictionary *d; @synchronized(self.frozenMap) { d = self.frozenMap[k]; }
        [self editAddresses:@[k] type:[d[@"t"] intValue] title:[NSString stringWithFormat:@"0x%llX", k.unsignedLongLongValue]];
    } else if (_subMode == 3) {
        int step = (int)vSize(_nearType), mid = step == 8 ? 8 : 16;
        vm_address_t a = (vm_address_t)((int64_t)_nearBase + ((int)ip.row - mid) * step);
        [self editAddresses:@[@(a)] type:_nearType title:[NSString stringWithFormat:@"0x%llX", (unsigned long long)a]];
    }
}

- (BOOL)tableView:(UITableView *)tv canEditRowAtIndexPath:(NSIndexPath *)ip { return tv == self.subTV && (_subMode == 1 || _subMode == 2); }

- (void)tableView:(UITableView *)tv commitEditingStyle:(UITableViewCellEditingStyle)st forRowAtIndexPath:(NSIndexPath *)ip {
    if (tv != self.subTV || st != UITableViewCellEditingStyleDelete) return;
    if (_subMode == 1) {
        NSMutableArray *mut = [self.bmList mutableCopy]; NSString *name = mut[ip.row][@"name"];
        [mut removeObjectAtIndex:ip.row]; [self.bmAddrs removeObjectForKey:name];
        [NSUserDefaults.standardUserDefaults setObject:mut forKey:self.bmKey];
        self.subInfo.text = [NSString stringWithFormat:@"已刪除 %@", name];
    } else if (_subMode == 2) {
        NSNumber *k = self.frozenKeys[ip.row]; @synchronized(self.frozenMap) { [self.frozenMap removeObjectForKey:k]; }
        self.subInfo.text = [NSString stringWithFormat:@"已解凍 0x%llX", k.unsignedLongLongValue];
    }
    [self reloadUI];
}

@end

__attribute__((constructor))
static void initInspector() {
    orig_gtod = dlsym(RTLD_DEFAULT, "gettimeofday"); orig_clk = dlsym(RTLD_DEFAULT, "clock_gettime");
    orig_clkn = dlsym(RTLD_DEFAULT, "clock_gettime_nsec_np"); orig_mat = dlsym(RTLD_DEFAULT, "mach_absolute_time");
    orig_mct = dlsym(RTLD_DEFAULT, "mach_continuous_time"); orig_camt = dlsym(RTLD_DEFAULT, "CACurrentMediaTime");
    orig_cfat = dlsym(RTLD_DEFAULT, "CFAbsoluteTimeGetCurrent");
    typedef double (*TimeIMP)(id, SEL);
    Method upM = class_getInstanceMethod(NSProcessInfo.class, @selector(systemUptime));
    if (upM) {
        TimeIMP oUp = (TimeIMP)method_getImplementation(upM);
        __block bool ui = false; __block double ul = 0, uv = 0;
        method_setImplementation(upM, imp_implementationWithBlock(^double(id _s) { return scaleTime(oUp(_s, @selector(systemUptime)), &ui, &ul, &uv); }));
    }
    Class dlC = NSClassFromString(@"CADisplayLink");
    SEL tsS = NSSelectorFromString(@"timestamp"), ttS = NSSelectorFromString(@"targetTimestamp");
    Method tsM = dlC ? class_getInstanceMethod(dlC, tsS) : NULL, ttM = dlC ? class_getInstanceMethod(dlC, ttS) : NULL;
    if (tsM) {
        TimeIMP oTs = (TimeIMP)method_getImplementation(tsM);
        __block bool di = false; __block double dl = 0, dv = 0;
        method_setImplementation(tsM, imp_implementationWithBlock(^double(id _s) { return scaleTime(oTs(_s, tsS), &di, &dl, &dv); }));
        if (ttM) {
            TimeIMP oTt = (TimeIMP)method_getImplementation(ttM);
            method_setImplementation(ttM, imp_implementationWithBlock(^double(id _s) {
                double t = oTt(_s, ttS); pthread_mutex_lock(&g_lock);
                double r = di ? dv + (t - dl) * g_scale : t; pthread_mutex_unlock(&g_lock); return r;
            }));
        }
    }
    _dyld_register_func_for_add_image(rebind_image);
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 3 * NSEC_PER_SEC), dispatch_get_main_queue(), ^{ [RuntimeStateInspector.shared attachOverlay]; });
}
