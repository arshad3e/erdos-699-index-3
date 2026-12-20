# Erdős #699, case i = 3: count (n, j) with 5 <= j <= n/2 and oddpart(C(n,3)) | C(j,3).
# (A necessary condition for a counterexample, derived from the identity.)
# Candidates are generated from the largest prime power q (coprime to 6) dividing n*(n-1)*(n-2):
# q must divide one of j, j-1, j-2. Every candidate is then checked exactly with big integers.
import sys
from math import comb
N = int(sys.argv[1])
spf = list(range(N + 1))
for p in range(2, int(N ** 0.5) + 1):
    if spf[p] == p:
        for m in range(p * p, N + 1, p):
            if spf[m] == m: spf[m] = p
def fac(x):
    f = {}
    while x > 1:
        p = spf[x]; f[p] = f.get(p, 0) + 1; x //= p
    return f
sols = []
for n in range(10, N + 1):
    c = comb(n, 3); V = c >> ((c & -c).bit_length() - 1)
    best = 1
    for m in (n, n - 1, n - 2):
        for p, e in fac(m).items():
            if p > 3: best = max(best, p ** e)
    for s in (0, 1, 2):
        j = s if s >= 5 else s + ((5 - s + best - 1) // best) * best
        while j <= n // 2:
            if j >= 5 and comb(j, 3) % V == 0: sols.append((n, j))
            j += best
print("N =", N, "solutions of oddpart(C(n,3)) | C(j,3) with 5 <= j <= n/2:", len(set(sols)))
print(sorted(set(sols))[:30])
