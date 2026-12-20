# Core step of Lemma 5, tested directly. Let p >= 5 be prime with p^e || n - s, s in {0,1,2}.
# If p does not divide C(n,j) and p^e | j - t with t in {0,1,2}, then t <= s.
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
cases = viol = 0
for n in range(10, N + 1):
    F = [fac(n - s) for s in range(3)]
    for j in range(5, n // 2 + 1):
        c = None
        for s in range(3):
            for p, e in F[s].items():
                if p < 5: continue
                q = p ** e
                for t in range(3):
                    if (j - t) % q == 0:
                        if c is None: c = comb(n, j)
                        if c % p != 0:
                            cases += 1
                            if t > s:
                                viol += 1
                                if viol < 5: print("VIOLATION n=%d j=%d p=%d e=%d s=%d t=%d" % (n, j, p, e, s, t))
print("N", N, "applicable cases", cases, "violations", viol)
