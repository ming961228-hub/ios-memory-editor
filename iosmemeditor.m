6s
Run xcrun --sdk iphoneos clang -arch arm64 -dynamiclib -fobjc-arc \
iosmemeditor.m:6:21: warning: extra tokens at end of #import directive [-Wextra-tokens]
    6 | #import <sys/time.h>#import <UIKit/UIKit.h>
      |                     ^
      |                     //
iosmemeditor.m:1115:83: error: typedef redefinition with different types ('struct FReg' vs 'struct FReg')
 1115 | typedef struct { vm_address_t base; uint32_t cnt; uint64_t foff; uint8_t *mask; } FReg;
      |                                                                                   ^
iosmemeditor.m:22:83: note: previous definition is here
   22 | typedef struct { vm_address_t base; uint32_t cnt; uint64_t foff; uint8_t *mask; } FReg;
      |                                                                                   ^
iosmemeditor.m:1123:3: error: typedef redefinition with different types ('struct BMScan' vs 'struct BMScan')
 1123 | } BMScan;
      |   ^
iosmemeditor.m:30:3: note: previous definition is here
   30 | } BMScan;
      |   ^
iosmemeditor.m:1125:21: error: redefinition of 'FZ_CHUNK'
 1125 | static const size_t FZ_CHUNK = 1024 * 1024;
      |                     ^
iosmemeditor.m:32:21: note: previous definition is here
   32 | static const size_t FZ_CHUNK = 1024 * 1024;
      |                     ^
iosmemeditor.m:1126:18: error: redefinition of 'tName'
 1126 | static NSString *tName(int t) { return t == 1 ? @"Int64" : t == 2 ? @"Float" : t == 3 ? @"Double" : @"Int32"; }
      |                  ^
iosmemeditor.m:33:18: note: previous definition is here
   33 | static NSString *tName(int t) { return t == 1 ? @"Int64" : t == 2 ? @"Float" : t == 3 ? @"Double" : @"Int32"; }
      |                  ^
iosmemeditor.m:1127:22: error: redefinition of 'vSize'
 1127 | static inline size_t vSize(int t) { return (t == 1 || t == 3) ? 8 : 4; }
      |                      ^
iosmemeditor.m:34:22: note: previous definition is here
   34 | static inline size_t vSize(int t) { return (t == 1 || t == 3) ? 8 : 4; }
      |                      ^
iosmemeditor.m:1129:20: error: redefinition of 'rdRaw'
 1129 | static inline BOOL rdRaw(vm_address_t a, int t, uint64_t *out) {
      |                    ^
iosmemeditor.m:36:20: note: previous definition is here
   36 | static inline BOOL rdRaw(vm_address_t a, int t, uint64_t *out) {
      |                    ^
iosmemeditor.m:1133:20: error: redefinition of 'wrRaw'
 1133 | static inline BOOL wrRaw(vm_address_t a, int t, uint64_t v) {
      |                    ^
iosmemeditor.m:40:20: note: previous definition is here
   40 | static inline BOOL wrRaw(vm_address_t a, int t, uint64_t v) {
      |                    ^
iosmemeditor.m:1136:24: error: redefinition of 'parseRaw'
 1136 | static inline uint64_t parseRaw(NSString *s, int t) {
      |                        ^
iosmemeditor.m:43:24: note: previous definition is here
   43 | static inline uint64_t parseRaw(NSString *s, int t) {
      |                        ^
iosmemeditor.m:1142:22: error: redefinition of 'toDbl'
 1142 | static inline double toDbl(uint64_t r, int t) {
      |                      ^
iosmemeditor.m:50:22: note: previous definition is here
   50 | static inline double toDbl(uint64_t r, int t) {
      |                      ^
iosmemeditor.m:1148:25: error: redefinition of 'fmtRaw'
 1148 | static inline NSString *fmtRaw(uint64_t r, int t) {
      |                         ^
iosmemeditor.m:56:25: note: previous definition is here
   56 | static inline NSString *fmtRaw(uint64_t r, int t) {
      |                         ^
iosmemeditor.m:1154:20: error: redefinition of 'cmpRaw'
 1154 | static inline BOOL cmpRaw(uint64_t cur, uint64_t old, uint64_t tgt, int t, int m) {
      |                    ^
iosmemeditor.m:83:20: note: previous definition is here
   83 | static inline BOOL cmpRaw(uint64_t cur, uint64_t old, uint64_t tgt, int t, int m) {
      |                    ^
iosmemeditor.m:1174:22: error: redefinition of 'findStaticAddr'
 1174 | static NSDictionary *findStaticAddr(vm_address_t addr) {
      |                      ^
iosmemeditor.m:111:22: note: previous definition is here
  111 | static NSDictionary *findStaticAddr(vm_address_t addr) {
      |                      ^
iosmemeditor.m:1195:21: error: redefinition of 'resolveStaticAddr'
 1195 | static vm_address_t resolveStaticAddr(NSDictionary *st) {
      |                     ^
iosmemeditor.m:132:21: note: previous definition is here
  132 | static vm_address_t resolveStaticAddr(NSDictionary *st) {
      |                     ^
iosmemeditor.m:1207:20: error: redefinition of 'isLikelyPtr64'
 1207 | static inline BOOL isLikelyPtr64(vm_address_t a) {
      |                    ^
iosmemeditor.m:144:20: note: previous definition is here
  144 | static inline BOOL isLikelyPtr64(vm_address_t a) {
      |                    ^
iosmemeditor.m:1213:15: error: redefinition of 'g_scale'
 1213 | static double g_scale = 1.0;
      |               ^
iosmemeditor.m:150:15: note: previous definition is here
  150 | static double g_scale = 1.0;
      |               ^
iosmemeditor.m:1214:24: error: redefinition of 'g_lock'
 1214 | static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
      |                        ^
iosmemeditor.m:151:24: note: previous definition is here
  151 | static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
      |                        ^
iosmemeditor.m:1219:15: error: redefinition of 'scaleTime'
 1219 | static double scaleTime(double now, bool *init, double *last, double *virt) {
      |               ^
iosmemeditor.m:156:15: note: previous definition is here
  156 | static double scaleTime(double now, bool *init, double *last, double *virt) {
      |               ^
iosmemeditor.m:1225:17: error: redefinition of 'scaleTicks'
 1225 | static uint64_t scaleTicks(uint64_t now, uint64_t maxStep, bool *init, uint64_t *last, uint64_t *virt, double *frac) {
      |                 ^
iosmemeditor.m:162:17: note: previous definition is here
  162 | static uint64_t scaleTicks(uint64_t now, uint64_t maxStep, bool *init, uint64_t *last, uint64_t *virt, double *frac) {
      |                 ^
iosmemeditor.m:1235:19: error: redefinition of 'clkSlot'
 1235 | static inline int clkSlot(clockid_t id) {
      |                   ^
iosmemeditor.m:172:19: note: previous definition is here
  172 | static inline int clkSlot(clockid_t id) {
      |                   ^
fatal error: too many errors emitted, stopping now [-ferror-limit=]
1 warning and 20 errors generated.
Error: Process completed with exit code 1.
