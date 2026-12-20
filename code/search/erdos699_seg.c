/* Erdős problem #699: segmented, range-parallel version of erdos699.c (identical logic).
 * Owner/Author: Arshad Shaik.
 * Checks every n in [A, B]. Distinct prime factors of each integer in a window
 * [S - W, S + L) come from a segmented sieve with primes <= sqrt(B), plus at most one
 * large leftover prime. W = 4096 exceeds every prime gap below 10^13, so the window
 * always contains the previous prime of every n in [S, S + L).
 * Usage: erdos699_seg A B strict(0|1) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;

#define W 4096ULL
#define L (1ULL << 20)
#define MAXF 15
static u64 B_; static int strict;
static uint32_t *sp; static int nsp;              /* small primes <= sqrt(B) */
static uint8_t *smallprime;                         /* primality of 0..65535 for the p = i test */
static uint32_t fac[(L + W)][MAXF]; static uint8_t nf[L + W]; static u64 big[L + W];
static u64 found = 0, checked_pairs_i = 0;

static int coprime_binom(u64 n, u64 j, u64 p) { while (j) { if (j % p > n % p) return 0; j /= p; n /= p; } return 1; }
static u64 cand[64]; static int nc; static u64 n_, i_;
static void test_j(u64 j) {
    if (j <= i_ || j > n_ / 2) return;
    for (int k = 0; k < nc; k++) if (!coprime_binom(n_, j, cand[k])) return;
    found++;
    if (found <= 200) { printf("COUNTEREXAMPLE n=%llu i=%llu j=%llu (no prime %s %llu divides gcd)\n", n_, i_, j, strict ? ">" : ">=", i_); fflush(stdout); }
}
static u64 dig[64], pw[64]; static int nd;
static void enum_lucas(int pos, u64 acc) {
    if (acc > n_ / 2) return;
    if (pos < 0) { test_j(acc); return; }
    for (u64 e = 0; e <= dig[pos]; e++) { u64 v = acc + e * pw[pos]; if (v > n_ / 2) break; enum_lucas(pos - 1, v); }
}

int main(int argc, char **argv) {
    u64 A = strtoull(argv[1], 0, 10); B_ = strtoull(argv[2], 0, 10); strict = atoi(argv[3]);
    if (A < 3) A = 3;
    u64 r = (u64)sqrtl((long double)B_) + 2;
    uint8_t *c = calloc(r + 1, 1); sp = malloc(sizeof(uint32_t) * (r + 1)); nsp = 0;
    for (u64 x = 2; x <= r; x++) if (!c[x]) { sp[nsp++] = (uint32_t)x; for (u64 y = x * x; y <= r; y += x) c[y] = 1; }
    smallprime = calloc(65536, 1);
    { uint8_t *cc = calloc(65536, 1); for (u64 x = 2; x < 65536; x++) if (!cc[x]) { smallprime[x] = 1; for (u64 y = x * x; y < 65536; y += x) cc[y] = 1; } free(cc); }
    for (u64 S = A; S <= B_; S += L) {
        u64 lo = (S > W + 2) ? S - W : 2, hi = S + L; if (hi > B_ + 1) hi = B_ + 1;
        u64 len = hi - lo;
        for (u64 t = 0; t < len; t++) { nf[t] = 0; big[t] = lo + t; }
        for (int q = 0; q < nsp; q++) {
            u64 p = sp[q]; if (p * p > hi) break;
            u64 st = ((lo + p - 1) / p) * p;
            for (u64 x = st; x < hi; x += p) {
                u64 t = x - lo;
                if (nf[t] < MAXF) fac[t][nf[t]++] = (uint32_t)p;
                while (big[t] % p == 0) big[t] /= p;
            }
        }
        /* previous prime before S */
        u64 lastprime = 0;
        for (u64 x = S - 1; x >= lo && x >= 2; x--) { u64 t = x - lo; if (big[t] == x || (nf[t] == 1 && fac[t][0] == x)) { lastprime = x; break; } }
        if (!lastprime && S > 3) { fprintf(stderr, "window too small at S=%llu\n", S); return 1; }
        for (u64 n = S; n < hi; n++) {
            u64 tn = n - lo;
            if (big[tn] == n || (nf[tn] == 1 && fac[tn][0] == n)) { lastprime = n; continue; }   /* n prime */
            u64 g = n - lastprime;
            static u64 acc[256]; int na = 0;
            for (u64 i = 1; i <= g && i <= n / 2 - 1; i++) {
                checked_pairs_i++;
                u64 t = tn - (i - 1);                            /* m = n - i + 1 */
                for (int f = 0; f <= nf[t]; f++) {
                    u64 p = (f < nf[t]) ? fac[t][f] : big[t];
                    if (p <= 1) continue;
                    int dup = 0; for (int k = 0; k < na; k++) if (acc[k] == p) { dup = 1; break; }
                    if (!dup && na < 256) acc[na++] = p;
                }
                nc = 0;
                for (int k = 0; k < na; k++) if (acc[k] > i && nc < 64) cand[nc++] = acc[k];
                if (!strict && i >= 2 && i < 65536 && smallprime[i] && !coprime_binom(n, i, i)) {
                    int dup = 0; for (int k = 0; k < nc; k++) if (cand[k] == i) dup = 1;
                    if (!dup && nc < 64) cand[nc++] = i;
                }
                if (nc == 0) { printf("NO_CANDIDATE n=%llu i=%llu\n", n, i); continue; }
                int best = 0; double bsz = 1e300;
                for (int k = 0; k < nc; k++) { double sz = 1; u64 x = n; while (x) { sz *= (double)(x % cand[k] + 1); x /= cand[k]; } if (sz < bsz) { bsz = sz; best = k; } }
                u64 P = cand[best]; nd = 0; { u64 x = n, pp = 1; while (x) { dig[nd] = x % P; pw[nd] = pp; nd++; x /= P; pp *= P; } }
                n_ = n; i_ = i;
                enum_lucas(nd - 1, 0);
            }
        }
        printf("progress n=%llu counterexamples=%llu cases=%llu\n", hi - 1, found, checked_pairs_i); fflush(stdout);
    }
    printf("DONE A=%llu B=%llu strict=%d counterexamples=%llu (n,i) cases examined=%llu\n", A, B_, strict, found, checked_pairs_i);
    return 0;
}
