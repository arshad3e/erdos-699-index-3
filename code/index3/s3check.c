/* Statement S3 (Erdős #699, case i = 3): find all (n, j) with 5 <= j <= n/2
 * and oddpart(n(n-1)(n-2)) | oddpart(j(j-1)(j-2)).  Owner/Author: Arshad Shaik.
 * Candidates: q = largest prime power coprime to 6 dividing n(n-1)(n-2); since the
 * odd parts of three consecutive integers are pairwise coprime, q must divide one of
 * j, j-1, j-2. Every candidate is checked exactly with 128-bit arithmetic.
 * Usage: s3check NMAX */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static uint32_t *spf;
static u64 oddp(u64 x) { while (!(x & 1)) x >>= 1; return x; }
int main(int argc, char **argv) {
    u64 N = strtoull(argv[1], 0, 10);
    spf = calloc(N + 1, sizeof(uint32_t));
    for (u64 x = 2; x <= N; x++) if (!spf[x]) for (u64 y = x; y <= N; y += x) if (!spf[y]) spf[y] = (uint32_t)x;
    long sols = 0;
    for (u64 n = 10; n <= N; n++) {
        u128 A = (u128)oddp(n) * oddp(n - 1) * oddp(n - 2);
        u64 best = 1;
        for (int s = 0; s < 3; s++) {
            u64 x = n - s;
            while (x > 1) { u64 p = spf[x], pe = 1; while (x % p == 0) { x /= p; pe *= p; } if (p > 3 && pe > best) best = pe; }
        }
        for (u64 s = 0; s < 3; s++) {
            u64 j = s; while (j < 5) j += best;
            for (; j <= n / 2; j += best) {
                u128 B = (u128)oddp(j) * oddp(j - 1) * oddp(j - 2);
                if (B % A == 0) { sols++; printf("SOLUTION n=%llu j=%llu\n", n, j); }
            }
        }
    }
    printf("DONE N=%llu solutions=%ld\n", N, sols);
    return 0;
}
