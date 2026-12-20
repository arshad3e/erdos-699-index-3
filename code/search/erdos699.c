/* Erdős problem #699 (Erdős–Szekeres): for every 1 <= i < j <= n/2, is
 * there a prime p >= i dividing gcd(C(n,i), C(n,j))?  (strict mode: p > i)
 * Owner/Author: Arshad Shaik.
 *
 * Reduction: a prime p in (n-i, n] satisfies p > n-i >= n/2 >= j > i, so p
 * divides C(n,j) for every j >= i and the pair is fine. A counterexample
 * therefore needs (n-i, n] to be prime-free, i.e. i <= n - prevprime(n).
 * For such i, the primes p > i dividing C(n,i) are exactly the primes > i
 * dividing one of n-i+1..n. When i is prime and mode >= is used, p = i is
 * checked with Lucas's theorem.
 * By Lucas, p does not divide C(n,j) iff every base-p digit of j is <= that
 * of n. For each (n, i) we enumerate the Lucas set of the candidate prime
 * with the fewest such j and test the j in (i, n/2] against every other
 * candidate prime.
 * Usage: erdos699 NMAX strict(0|1) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long long u64;
static uint32_t *spf;
static u64 NMAX;
static int strict;
static u64 found = 0, checked_pairs_i = 0;

static int coprime_binom(u64 n, u64 j, u64 p) {   /* 1 iff p does not divide C(n,j) */
    while (j) { if (j % p > n % p) return 0; j /= p; n /= p; }
    return 1;
}

static u64 cand[64]; static int nc;
static u64 n_, i_;

static void test_j(u64 j) {
    if (j <= i_ || j > n_ / 2) return;
    for (int k = 0; k < nc; k++) if (!coprime_binom(n_, j, cand[k])) return;
    found++;
    if (found <= 200) {
        printf("COUNTEREXAMPLE n=%llu i=%llu j=%llu (no prime %s %llu divides gcd)\n",
               n_, i_, j, strict ? ">" : ">=", i_);
        fflush(stdout);
    }
}

/* enumerate j with base-p digits <= digits of n (Lucas set), recursively */
static u64 dig[64], pw[64]; static int nd; static u64 P;
static void enum_lucas(int pos, u64 acc) {
    if (acc > n_ / 2) return;
    if (pos < 0) { test_j(acc); return; }
    for (u64 e = 0; e <= dig[pos]; e++) {
        u64 v = acc + e * pw[pos];
        if (v > n_ / 2) break;
        enum_lucas(pos - 1, v);
    }
}

int main(int argc, char **argv) {
    NMAX = strtoull(argv[1], 0, 10); strict = atoi(argv[2]);
    spf = calloc(NMAX + 1, sizeof(uint32_t));
    for (u64 x = 2; x <= NMAX; x++) if (!spf[x]) for (u64 y = x; y <= NMAX; y += x) if (!spf[y]) spf[y] = (uint32_t)x;
    u64 lastprime = 2;
    for (u64 n = 3; n <= NMAX; n++) {
        if (spf[n] == n) { lastprime = n; continue; }
        u64 g = n - lastprime;                 /* (n-i, n] prime-free iff i <= g */
        static u64 acc[256]; int na = 0;              /* primes dividing n, n-1, ..., n-i+1 */
        for (u64 i = 1; i <= g && i <= n / 2 - 1; i++) {
            checked_pairs_i++;
            {   u64 x = n - i + 1;                        /* add the new number m = n-i+1 */
                while (x > 1) {
                    u64 p = spf[x]; while (x % p == 0) x /= p;
                    int dup = 0; for (int k = 0; k < na; k++) if (acc[k] == p) { dup = 1; break; }
                    if (!dup && na < 256) acc[na++] = p;
                }
            }
            nc = 0;
            for (int k = 0; k < na; k++) if (acc[k] > i && nc < 64) cand[nc++] = acc[k];
            if (!strict && i >= 2 && spf[i] == i && !coprime_binom(n, i, i)) {
                int dup = 0; for (int k = 0; k < nc; k++) if (cand[k] == i) dup = 1;
                if (!dup && nc < 64) cand[nc++] = i;
            }
            if (nc == 0) { printf("NO_CANDIDATE n=%llu i=%llu (Sylvester-Schur violated?!)\n", n, i); continue; }
            /* pick the candidate prime whose Lucas set is smallest */
            int best = 0; double bsz = 1e300;
            for (int k = 0; k < nc; k++) {
                double sz = 1; u64 t = n;
                while (t) { sz *= (double)(t % cand[k] + 1); t /= cand[k]; }
                if (sz < bsz) { bsz = sz; best = k; }
            }
            P = cand[best]; nd = 0; { u64 t = n, pp = 1; while (t) { dig[nd] = t % P; pw[nd] = pp; nd++; t /= P; pp *= P; } }
            n_ = n; i_ = i;
            enum_lucas(nd - 1, 0);
        }
        if (n % 10000000 == 0) { printf("progress n=%llu counterexamples=%llu\n", n, found); fflush(stdout); }
    }
    printf("DONE NMAX=%llu strict=%d counterexamples=%llu (n,i) cases examined=%llu\n", NMAX, strict, found, checked_pairs_i);
    return 0;
}
