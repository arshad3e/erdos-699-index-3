# Audit for case (B) of i = 3 (n even, 3 | n, n-1 coprime to 6).  Owner/Author: Arshad Shaik.
# Claim 1: v2(n) = 1 is impossible for any i = 3 counterexample candidate (so 4 | n).
# Claim 2: with R = 6-smooth part of n, w = n/R, k = j/w, s = R - 2k, the two necessary
#   conditions  (n-1) | k(R-k)  and  sixfree(n-2) | 2k(R-2k)(R-k)  imply
#   s(R^2 - s^2) = mu (Rw-1)(Rw-2) for a positive integer mu, and D := s - mu w^2 != 0,
#   where R^2 D = s^3 - 3 mu w R + 2 mu.
# Brute force over all n <= NMAX with 3 | n, all k < R/2.
import sys
def sixfree(x):
    while x % 2 == 0: x //= 2
    while x % 3 == 0: x //= 3
    return x
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
tested = sat = bad = v2one = 0
for n in range(6, NMAX + 1, 6):
    w = sixfree(n); R = n // w
    for k in range(1, (R + 1) // 2):
        if 2 * k >= R: break
        tested += 1
        if (k * (R - k)) % (n - 1): continue
        if (2 * k * (R - 2 * k) * (R - k)) % sixfree(n - 2): continue
        sat += 1
        if n % 4 != 0: v2one += 1
        s = R - 2 * k
        num = s * (R * R - s * s); den = (R * w - 1) * (R * w - 2)
        if n % 4 == 0:
            if num % den: bad += 1; print("cubic fails", n, k); continue
            mu = num // den; D = s - mu * w * w
            if mu <= 0 or D == 0 or R * R * D != s**3 - 3 * mu * w * R + 2 * mu:
                bad += 1; print("BAD", n, k, mu, D)
print(f"NMAX={NMAX} (n,k) tested={tested} satisfying both conditions={sat} with v2(n)=1: {v2one} violations={bad}")
