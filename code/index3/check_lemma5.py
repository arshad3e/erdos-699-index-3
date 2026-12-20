# Brute-force audit of Lemma 5 and Cor 5a/5b (Erdős #699, i = 3) for n <= NMAX.
# Hypotheses (weaker than a counterexample):
#   (H1) no prime p >= 5 dividing C(n,3) divides C(n,j)
#   (H2) oddpart(n(n-1)(n-2)) | oddpart(j(j-1)(j-2))
#   with 5 <= j < n/2.
# Conclusions: (L5) every p^e || n-s (p >= 5) divides j - t for some t <= s;
#   (5a) sixfree(n) | j;  (5b) sixfree(n-1) | k(R-k), sixfree(n-2) | 2k(R-2k)(R-k).
import sys
from math import comb
NMAX = int(sys.argv[1])
def fac(x):
    f = {}; d = 2
    while d * d <= x:
        while x % d == 0: f[d] = f.get(d, 0) + 1; x //= d
        d += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f
def oddpart(x):
    while x % 2 == 0: x //= 2
    return x
def sixfree(x):
    while x % 2 == 0: x //= 2
    while x % 3 == 0: x //= 3
    return x
hyp = viol = 0
for n in range(10, NMAX + 1):
    Fn = [fac(n - s) for s in range(3)]
    big = {p for F in Fn for p in F if p >= 5}
    A = oddpart(n * (n - 1) * (n - 2))
    for j in range(5, (n + 1) // 2):
        if 2 * j >= n: break
        cnj = comb(n, j)
        if any(cnj % p == 0 for p in big): continue          # H1 fails
        if oddpart(j * (j - 1) * (j - 2)) % A: continue       # H2 fails
        hyp += 1
        ok = True
        for s, F in enumerate(Fn):
            for p, e in F.items():
                if p >= 5 and not any((j - t) % (p ** e) == 0 for t in range(s + 1)): ok = False
        w = sixfree(n); R = n // w
        if j % w: ok = False
        else:
            k = j // w
            if (k * (R - k)) % sixfree(n - 1): ok = False
            if (2 * k * (R - 2 * k) * (R - k)) % sixfree(n - 2): ok = False
        if not ok:
            viol += 1; print("VIOLATION", n, j)
print("NMAX", NMAX, "pairs satisfying hypotheses:", hyp, "violations:", viol)
