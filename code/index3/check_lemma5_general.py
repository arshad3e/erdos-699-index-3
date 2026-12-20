# General Lemma 5, core step, tested for i in {4,5,6}.
# Let p > i be prime with p^e || n - s, 0 <= s < i, and 2i <= ... j <= n/2, j > i.
# If p does not divide C(n,j) and p^e | j - t with 0 <= t < i, then t <= s.
import sys
from math import comb
N = int(sys.argv[1])
def fac(x):
    f = {}; d = 2
    while d * d <= x:
        while x % d == 0: f[d] = f.get(d, 0) + 1; x //= d
        d += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f
for i in (4, 5, 6):
    cases = viol = 0
    for n in range(2 * i + 2, N + 1):
        F = [fac(n - s) for s in range(i)]
        for j in range(i + 1, n // 2 + 1):
            c = None
            for s in range(i):
                for p, e in F[s].items():
                    if p <= i: continue
                    q = p ** e
                    for t in range(i):
                        if (j - t) % q == 0:
                            if c is None: c = comb(n, j)
                            if c % p:
                                cases += 1
                                if t > s:
                                    viol += 1
                                    if viol < 4: print("VIOLATION i=%d n=%d j=%d p=%d s=%d t=%d" % (i, n, j, p, s, t))
    print("i=%d N=%d applicable cases %d violations %d" % (i, N, cases, viol))
