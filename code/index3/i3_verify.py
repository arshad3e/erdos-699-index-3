# Full check of i3_fast.c survivors.  Owner/Author: Arshad Shaik.
# For each "CAND n=.. j=.." line, decide exactly whether some prime p >= 3 divides both
# C(n,3) and C(n,j) (then it is NOT a counterexample).  Prime factors of n(n-1)(n-2) are
# found by trial division of n, n-1, n-2 after removing the factors of k, R-k, R-2k, w
# (all <= R), which contain every prime of those numbers up to the 6-smooth parts.
import re, sys
from math import isqrt

def lucas_divides(n, j, p):
    # True iff p | C(n, j)  (some base-p digit of j exceeds that of n)
    while j:
        if j % p > n % p: return True
        j //= p; n //= p
    return False

def factor(x, hints):
    ps = set()
    for h in hints:
        h = int(h); d = 2
        while d * d <= h:
            while h % d == 0: ps.add(d); h //= d
            d += 1 if d == 2 else 2
        if h > 1: ps.add(h)
    out = set()
    for p in sorted(ps):
        if x % p == 0:
            out.add(p)
            while x % p == 0: x //= p
    if x > 1:
        # remaining cofactor: factor fully by trial division (must be small in practice)
        d = 2
        while d * d <= x:
            while x % d == 0: out.add(d); x //= d
            d += 1 if d == 2 else 2
        if x > 1: out.add(x)
    return out

def is_counterexample(n, j, R, k, w):
    hints = [k, R - k, R - 2 * k, w, 6]
    primes = set()
    for s in range(3):
        primes |= factor(n - s, hints)
    for p in sorted(primes):
        if p < 3: continue
        if lucas_divides(n, 3, p) and lucas_divides(n, j, p):
            return False, p
    return True, None

bad = 0; tot = 0
for line in sys.stdin:
    m = re.match(r'CAND n=(\d+) j=(\d+) R=(\d+) k=(\d+) w=(\d+)', line)
    if not m:
        if line.startswith('DONE'): print(line.strip())
        continue
    n, j, R, k, w = map(int, m.groups()); tot += 1
    ce, p = is_counterexample(n, j, R, k, w)
    if ce: bad += 1; print("COUNTEREXAMPLE", n, j)
    else: print(f"candidate n={n} j={j} R={R} killed by p={p}")
print(f"checked {tot} candidates, counterexamples {bad}")
