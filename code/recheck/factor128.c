/* factor128: factor integers < 2^126 read one per line from stdin.
   Output: "N p1 p2 ..." (prime factors with multiplicity, ascending).
   Trial division to 2^16, then deterministic Miller-Rabin (13 prime bases,
   valid below 3.317e24; larger inputs print "N ?LARGE") and Pollard-Brent rho
   in 128-bit Montgomery arithmetic. Results are re-verified in Python. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u128 parse(const char *s) { u128 r = 0; while (*s >= '0' && *s <= '9') r = r * 10 + (u128)(*s++ - '0'); return r; }
static void put(u128 x) { char t[48]; int i = 0; if (!x) t[i++] = '0'; while (x) { t[i++] = '0' + (int)(x % 10); x /= 10; } while (i) putchar(t[--i]); }

static inline void mul256(u128 a, u128 b, u128 *hi, u128 *lo) {
    u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
    *lo = (mid << 64) | (u64)p00;
    *hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

typedef struct { u128 m, mi, one, r2; } Mont;   /* mi = -m^-1 mod 2^128, one = 2^128 mod m */

static inline u128 redc(const Mont *M, u128 hi, u128 lo) {
    u128 u = lo * M->mi, uh, ul;
    mul256(u, M->m, &uh, &ul);
    u128 s = lo + ul, c = (s < lo);
    u128 r = hi + uh + c;
    return r >= M->m ? r - M->m : r;
}
static inline u128 mmul(const Mont *M, u128 a, u128 b) { u128 h, l; mul256(a, b, &h, &l); return redc(M, h, l); }
static inline u128 addm(const Mont *M, u128 a, u128 b) { u128 s = a + b; return s >= M->m ? s - M->m : s; }

static void setup(Mont *M, u128 m) {
    M->m = m;
    u128 x = m;                                   /* Newton: inverse mod 2^128 */
    for (int i = 0; i < 7; i++) x *= 2 - m * x;
    M->mi = (u128)0 - x;
    M->one = ((u128)0 - m) % m;
    u128 r = M->one;
    for (int i = 0; i < 128; i++) { r <<= 1; if (r >= m) r -= m; }
    M->r2 = r;
}
static inline u128 tom(const Mont *M, u128 x) { return mmul(M, x % M->m, M->r2); }

static int is_prime(u128 n) {
    static const u64 B[13] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
    if (n < 2) return 0;
    for (int i = 0; i < 13; i++) { if (n == B[i]) return 1; if (n % B[i] == 0) return 0; }
    Mont M; setup(&M, n);
    u128 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    u128 mone = n - M.one;
    for (int i = 0; i < 13; i++) {
        u128 x = M.one, b = tom(&M, B[i]), e = d;
        while (e) { if (e & 1) x = mmul(&M, x, b); b = mmul(&M, b, b); e >>= 1; }
        if (x == M.one || x == mone) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) { x = mmul(&M, x, x); if (x == mone) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}

static u128 gcd(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }

static u128 rho(u128 n) {                         /* n odd composite, no factor < 2^16 */
    Mont M; setup(&M, n);
    for (u64 c0 = 1; c0 < 1000; c0++) {
        u128 c = tom(&M, c0), y = tom(&M, 2), x = y, ys = y, q = M.one, g = 1;
        u64 r = 1, m = 256;
        while (g == 1) {
            x = y;
            for (u64 i = 0; i < r; i++) y = addm(&M, mmul(&M, y, y), c);
            for (u64 k = 0; k < r && g == 1; k += m) {
                ys = y;
                u64 lim = (m < r - k) ? m : r - k;
                for (u64 i = 0; i < lim; i++) {
                    y = addm(&M, mmul(&M, y, y), c);
                    q = mmul(&M, q, x > y ? x - y : y - x);
                }
                g = gcd(q, n);
            }
            r <<= 1;
            if (r > ((u64)1 << 34)) break;
        }
        if (g == n) {
            do { ys = addm(&M, mmul(&M, ys, ys), c); g = gcd(x > ys ? x - ys : ys - x, n); } while (g == 1);
        }
        if (g != 1 && g != n) return g;
    }
    return 0;
}

static u128 fac[256]; static int nf;
static int small[6600], ns;

static int rec(u128 n) {
    if (n == 1) return 1;
    if (is_prime(n)) { fac[nf++] = n; return 1; }
    u128 d = rho(n);
    if (!d) return 0;
    return rec(d) && rec(n / d);
}

static int cmp(const void *a, const void *b) { u128 x = *(const u128 *)a, y = *(const u128 *)b; return x < y ? -1 : x > y; }

int main(void) {
    static char sieve[65536];
    for (int i = 2; i < 65536; i++) if (!sieve[i]) { small[ns++] = i; for (int j = 2 * i; j < 65536; j += i) sieve[j] = 1; }
    char line[128];
    while (fgets(line, sizeof line, stdin)) {
        u128 n = parse(line), N = n;
        if (!n) continue;
        put(N);
        if (n >= parse("3317044064679887385961981")) { printf(" ?LARGE\n"); continue; }   /* outside MR guarantee */
        nf = 0;
        for (int i = 0; i < ns && (u128)small[i] * small[i] <= n; i++)
            while (n % small[i] == 0) { fac[nf++] = small[i]; n /= small[i]; }
        int ok = 1;
        if (n > 1) {
            if (n < (u128)65536 * 65536) fac[nf++] = n;   /* no factor < 2^16 and < 2^32: prime */
            else ok = rec(n);
        }
        if (!ok) { printf(" ?FAIL\n"); continue; }
        qsort(fac, nf, sizeof(u128), cmp);
        for (int i = 0; i < nf; i++) { putchar(' '); put(fac[i]); }
        putchar('\n');
    }
    return 0;
}
