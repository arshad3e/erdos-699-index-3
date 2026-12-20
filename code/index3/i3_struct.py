# Erdős #699, case i = 3, for all n <= NMAX via the 2-part bound.  Owner/Author: Arshad Shaik.
# Proven (NOTEBOOK: Lemma 8 and the 4-fold Bergman/Dixon combination): every counterexample (n, 3, j)
# has n = 2^a * u with u odd, a >= 2 and 2^a >= 0.877 (n-1)^(3/4). We use the safer constant 0.87.
# For each such n we factor n-1 and n-2. By Lucas, for each prime power p^e || n - s with p >= 5
# (or p = 3 when 3 | C(n,3), i.e. n mod 9 in {0,1,2}), j mod p^e must lie in {0..s}.
# CRT enumerates every j in [5, n/2) meeting all of these; each survivor gets the full Lucas test.
# Usage: python i3_struct.py NMIN NMAX WORKER NWORKERS [--all-n] [--no-n2]
#   --all-n : test every n in [NMIN, NMAX] (validation mode, small ranges)
#   --no-n2 : drop the n-2 conditions (relaxed, for non-vacuous validation)
import sys
from math import isqrt
from sympy import factorint

def lucas_divides(n, j, p):
    while j:
        if j % p > n % p: return True
        j //= p; n //= p
    return False

def conditions(n, use_n2=True):
    conds = []                       # (modulus, allowed residues)
    three_divides_C = (n % 9) in (0, 1, 2)
    for s in range(3):
        if s == 2 and not use_n2: continue
        m = n - s
        f = factorint(m)
        for p, e in f.items():
            if p >= 5 or (p == 3 and three_divides_C):
                conds.append((p ** e, s))
    return conds

def crt_candidates(n, conds, cap=2_000_000):
    lim = (n + 1) // 2                # j < n/2  <=>  2j < n
    res = [(0, 1)]                    # list of (r, M)
    for (q, s) in sorted(conds, key=lambda c: -c[0]):
        new = []
        for (r, M) in res:
            inv = pow(M, -1, q)
            for t in range(s + 1):
                k = ((t - r) * inv) % q
                r2 = r + M * k
                if 2 * r2 < n:            # later steps only add nonnegative multiples of the modulus
                    new.append((r2, M * q))
        res = new
        if len(res) > cap: return None
    out = []
    for (r, M) in res:
        j = r
        while 2 * j < n:
            if j >= 5: out.append(j)
            j += M
    return out

def full_test(n, j):
    # True if (n, 3, j) is a counterexample: no prime p >= 3 divides both C(n,3) and C(n,j)
    ps = set()
    for s in range(3): ps |= set(factorint(n - s))
    for p in ps:
        if p < 3: continue
        if lucas_divides(n, 3, p) and lucas_divides(n, j, p): return False
    return True

def candidates_n(NMIN, NMAX):
    a = 2
    while (1 << a) <= NMAX:
        T = 1 << a
        u = 1
        while T * u <= NMAX:
            n = T * u
            if T < 0.87 * (n - 1) ** 0.75: break
            if n >= NMIN: yield n
            u += 2
        a += 1

def main():
    NMIN, NMAX, W, NW = int(float(sys.argv[1])), int(float(sys.argv[2])), int(sys.argv[3]), int(sys.argv[4])
    all_n = '--all-n' in sys.argv; use_n2 = '--no-n2' not in sys.argv
    it = range(max(NMIN, 10), NMAX + 1) if all_n else candidates_n(max(NMIN, 10), NMAX)
    tested = surv = ce = overflow = 0
    for idx, n in enumerate(it):
        if idx % NW != W: continue
        tested += 1
        conds = conditions(n, use_n2)
        js = crt_candidates(n, conds)
        if js is None:
            overflow += 1; print("OVERFLOW n=%d" % n, flush=True); continue
        for j in js:
            surv += 1
            print("SURV n=%d j=%d" % (n, j), flush=True)
            if use_n2 and full_test(n, j):
                ce += 1; print("COUNTEREXAMPLE n=%d j=%d" % (n, j), flush=True)
    print("DONE NMIN=%d NMAX=%d worker=%d/%d n-tested=%d low-digit-survivors=%d overflow=%d counterexamples=%d"
          % (NMIN, NMAX, W, NW, tested, surv, overflow, ce), flush=True)

if __name__ == "__main__":
    main()
