/* Erdős #699, case i = 3: O(R)-per-R exhaustive search over the 6-smooth part R of n.
 * Owner/Author: Arshad Shaik.
 * NOTEBOOK.md (Theorem A, Lemma 5, Lemma 5', the v2(n) = 1 lemma) reduces every i = 3
 * counterexample (n, 3, j) to: n = R*w, R = 2^a 3^b with a >= 2, gcd(w, 6) = 1, j = k*w,
 * 1 <= k < R/2, 3^b | k when b >= 2, sixfree(n-2) | 2k(R-2k)(R-k), and
 *   (F1) (Rw - 1) | k(R-k)      [cases B, C2, and C1 with 9 | n-1], or
 *   (F3) (Rw - 1) | 3k(R-k)     [case C1 with 3 || n-1].
 * For X in {1, 3} and k < R/2 the cofactor e = X k(R-k)/(Rw-1) lies in [1, R) (R >= 8), so
 * e = X k^2 mod R, and with X k^2 = m R + e we get w = (X k - m)/e. Hence each (R, k, X) gives
 * at most one n, and every n is covered for each R (no upper limit on n or w).
 * k^2 mod R and floor(k^2/R) are maintained incrementally. Survivors are printed for a full
 * check by i3_verify.py.  Usage: i3_fast RMIN RMAX [NPRINTMAX] */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;

static u128 sixfree128(u128 x) { while (!(x & 1)) x >>= 1; while (x % 3 == 0) x /= 3; return x; }
static void pr128(u128 x) { char b[48]; int i = 47; b[i] = 0; do { b[--i] = '0' + (int)(x % 10); x /= 10; } while (x); fputs(b + i, stdout); }

int main(int argc, char **argv) {
    u64 RMIN = strtoull(argv[1], 0, 10), RMAX = strtoull(argv[2], 0, 10);
    long long Rcount = 0, cand = 0, wint = 0; u64 ksteps = 0;
    for (u64 p3 = 1; p3 <= RMAX / 4; p3 *= 3) for (u64 R = 4 * p3; R <= RMAX; R *= 2) {
        if (R < RMIN || R < 8) continue;
        Rcount++;
        int b = 0; for (u64 t = p3; t > 1; t /= 3) b++;
        u64 step = (b >= 2 && !getenv("NOSTEP")) ? p3 : 1;   /* Lemma 5': 3^b | k when 9 | n */
        for (int X = 1; X <= 3; X += 2) {
            if (X == 3 && b > 0) continue;          /* F3 only arises in case C1, where 3 does not divide n */
            /* q = (X k^2) mod R and mq = floor(X k^2 / R), updated incrementally:
             * X (k+step)^2 = X k^2 + X step (2k + step); the increment is < 3 * step * R, so a short loop suffices. */
            u64 q = 0, mq = 0, k0 = step;
            { u128 K2 = (u128)X * k0 * k0; q = (u64)(K2 % R); mq = (u64)(K2 / R); }
            for (u64 k = k0; 2 * k < R; k += step) {
                ksteps++;
                u64 e = q, m = mq;
                { u128 inc = (u128)X * step * (2 * k + step);   /* advance to k + step */
                  u64 incq = (u64)(inc / R), incr = (u64)(inc % R);
                  if (step == 1) { incq = 0; incr = (u64)X * (2 * k + 1); while (incr >= R) { incr -= R; incq++; } }
                  q += incr; mq += incq; if (q >= R) { q -= R; mq++; } }
                if (e == 0) continue;
                u64 num = X * k - m;                  /* > 0 since m < X k^2 / R < X k */
                if (num % e) continue;
                u64 w = num / e;
                wint++;
                if (w % 2 == 0 || w % 3 == 0) continue;
                u128 n = (u128)R * w;
                u128 j = (u128)k * w;
                if (j < 5 || 2 * j >= n) continue;
                u128 T = (u128)2 * k * (R - 2 * k) * (R - k);
                if (!getenv("NON2") && T % sixfree128(n - 2)) continue;
                cand++;
                fputs("CAND n=", stdout); pr128(n); fputs(" j=", stdout); pr128(j);
                printf(" R=%llu k=%llu w=%llu X=%d\n", R, k, w, X);
            }
        }
    }
    printf("DONE RMIN=%llu RMAX=%llu R-values=%lld k-steps=%llu integral-w=%lld candidates=%lld\n",
           RMIN, RMAX, Rcount, ksteps, wint, cand);
    return 0;
}
