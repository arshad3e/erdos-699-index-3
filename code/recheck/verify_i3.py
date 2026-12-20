"""Independent re-check of Erdos #699, case i = 3 (non-strict: a common prime p >= 3).

A counterexample is (n, j) with 4 <= j <= n/2 such that no prime p >= 3 divides both C(n,3) and C(n,j).
By Lucas, p does not divide C(n,j) iff every base-p digit of j is <= the matching digit of n.

Rows: every n = A*2^t (A odd, t >= 2) with 2^t >= (4/5)(n-1)^(3/4). This is a superset of our
reduction (constant 0.877) and of Plasma AI / zpx320's (3A^3 < 2^t).
Per row: factor n-1, n-2 (factor128, re-verified here: product and deterministic Miller-Rabin).
Every prime p >= 5 dividing n-1, or p = 3 when 9 | n-1, divides C(n,3), so it forces j mod p^e in {0,1}.
CRT gives all such j <= n/2, and each one gets the FULL Lucas test against every prime p >= 3 dividing C(n,3).

Usage: python3 -I verify_i3.py rows LO HI SHARD NSHARDS  -> writes rows_*.txt (n per line)
       python3 -I verify_i3.py check ROWFILE FACTORFILE   -> stats + any counterexample
       python3 -I verify_i3.py selftest NMAX               -> brute force vs generator, n <= NMAX
"""
import sys, math
from functools import reduce

MR_LIMIT = 3317044064679887385961981
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def is_prime(n):
    if n < 2:
        return False
    for b in BASES:
        if n % b == 0:
            return n == b
    if n >= MR_LIMIT:
        raise ValueError("outside deterministic MR range")
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for b in BASES:
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def trial_factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def dominated(j, n, p):
    while j:
        if j % p > n % p:
            return False
        j //= p; n //= p
    return True


def candidates(n, F1, F2, FA, min_p=3):
    """All j in [4, n/2] passing every C(n,3)-prime constraint (full Lucas). min_p=5 gives the strict variant."""
    v = {}
    for F in (F1, F2, FA):
        for p, e in F.items():
            v[p] = v.get(p, 0) + e
    S = sorted(p for p, e in v.items() if p >= min_p and e > (1 if p == 3 else 0))
    Sset = set(S)
    # Low-digit constraints from Lucas: p^e || n - s  forces  j mod p^e in {0..s}.
    cons = []
    for F, s in ((FA, 0), (F1, 1), (F2, 2)):
        for p in F:
            if p in Sset:
                cons.append((p ** F[p], s))
    cons.sort(key=lambda c: (c[1] + 1) / c[0])     # most restrictive first
    half = n // 2
    # CRT over a prefix of constraints until the modulus exceeds n/2 (then j is the residue itself)
    res, M, used = [0], 1, 0
    while used < len(cons) and M <= half:
        q, s = cons[used]
        inv = pow(M, -1, q)
        new = []
        for r in res:
            for a in range(s + 1):
                x = r + M * ((a - r) * inv % q)    # x = r mod M, x = a mod q, 0 <= x < M*q
                if M * q > half and x > half:
                    continue
                new.append(x)
        res, M, used = new, M * q, used + 1
    rest = cons[used:]
    out, tested = [], 0
    for r in res:
        for j in range(r, half + 1, M):
            if j < 4:
                continue
            if any(j % q > s for q, s in rest):
                continue
            tested += 1
            if all(dominated(j, n, p) for p in S):
                out.append(j)
    return out, tested


def gen_rows(lo, hi, shard, nshards):
    rows = []
    for t in range(2, 200):
        p2 = 1 << t
        if p2 > hi:
            break
        A = 1
        while True:
            n = A * p2
            if n > hi or 625 * p2 ** 4 < 256 * (n - 1) ** 3:
                break
            if n >= max(lo, 11):
                rows.append(n)
            A += 2
    return sorted(rows)[shard::nshards]


def gen_rows_lean(lo, hi, off, shard, nshards):
    """Rows n = A*2^t + off (A odd, off in {0,1,2}) with 16(n-1)^3 <= 27*2^(4t): exactly the rows
    allowed by the Lean theorem Erdos699.shape (any 2^e dividing n-off with e <= t is weaker)."""
    rows = []
    for t in range(0, 200):
        p2 = 1 << t
        if p2 + off > hi:
            break
        A = 1
        while True:
            n = A * p2 + off
            if n > hi or 16 * (n - 1) ** 3 > 27 * p2 ** 4:
                break
            if n >= max(lo, 8):
                rows.append(n)
            A += 2
    return sorted(set(rows))[shard::nshards]


def parse_factors(path):
    F = {}
    for line in open(path):
        parts = line.split()
        if len(parts) < 2 or parts[1].startswith("?"):
            raise ValueError("factor failure: " + line.strip())
        N = int(parts[0]); ps = [int(x) for x in parts[1:]]
        if math.prod(ps) != N:
            raise ValueError("product mismatch " + str(N))
        d = {}
        for p in ps:
            if p not in d and not is_prime(p):
                raise ValueError("not prime %d in %d" % (p, N))
            d[p] = d.get(p, 0) + 1
        F[N] = d
    return F


def main():
    mode = sys.argv[1]
    if mode == "rows":
        lo, hi, sh, ns = int(float(sys.argv[2])), int(float(sys.argv[3])), int(sys.argv[4]), int(sys.argv[5])
        rows = gen_rows(lo, hi, sh, ns)
        sys.stdout.write("".join("%d\n%d\n" % (n - 1, n - 2) for n in rows))
        sys.stderr.write("rows %d\n" % len(rows))
    elif mode == "rows3":
        lo, hi, off, sh, ns = int(float(sys.argv[2])), int(float(sys.argv[3])), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
        rows = gen_rows_lean(lo, hi, off, sh, ns)
        sys.stdout.write("".join("%d\n%d\n%d\n" % (n, n - 1, n - 2) for n in rows))
        sys.stderr.write("rows %d\n" % len(rows))
    elif mode == "check3":
        rows = [int(x) for x in open(sys.argv[2])]
        F = parse_factors(sys.argv[3])
        tested = found = nrows = 0
        for k in range(0, len(rows), 3):
            n = rows[k]
            js, te = candidates(n, F[n - 1], F[n - 2], F[n])
            tested += te; nrows += 1
            for j in js:
                found += 1
                print("COUNTEREXAMPLE n=%d j=%d" % (n, j), flush=True)
        print("CHECKED3 rows=%d lucas_tested=%d counterexamples=%d min=%s max=%s"
              % (nrows, tested, found, rows[0] if rows else '-', rows[-3] if rows else '-'))
    elif mode == "check":
        rows = [int(x) for x in open(sys.argv[2])]
        F = parse_factors(sys.argv[3])
        tested = found = 0
        nrows = 0
        for k in range(0, len(rows), 2):
            n = rows[k] + 1
            A, t = n, 0
            while A % 2 == 0:
                A //= 2; t += 1
            FA = trial_factor(A); FA[2] = t
            js, te = candidates(n, F[n - 1], F[n - 2], FA)
            tested += te; nrows += 1
            for j in js:
                found += 1
                print("COUNTEREXAMPLE n=%d j=%d" % (n, j), flush=True)
        print("CHECKED rows=%d lucas_tested=%d counterexamples=%d min=%s max=%s"
              % (nrows, tested, found, rows[0] + 1 if rows else '-', rows[-2] + 1 if rows else '-'))
    elif mode == "allrows":                      # no reduction at all: every n in [8, NMAX]
        NMAX = int(float(sys.argv[2])); found = 0
        for n in range(8, NMAX + 1):
            js, _ = candidates(n, trial_factor(n - 1), trial_factor(n - 2), trial_factor(n))
            for j in js:
                found += 1; print("COUNTEREXAMPLE n=%d j=%d" % (n, j), flush=True)
        print("ALLROWS n<=%d counterexamples=%d" % (NMAX, found))
    elif mode == "selftest":
        NMAX = int(sys.argv[2])
        bad = 0; strict_hits = []
        for n in range(8, NMAX + 1):
            c3 = math.comb(n, 3)
            brute = {3: [], 5: []}
            for j in range(4, n // 2 + 1):
                g = math.gcd(c3, math.comb(n, j))
                while g % 2 == 0:
                    g //= 2
                if g == 1:
                    brute[3].append(j)
                while g % 3 == 0:
                    g //= 3
                if g == 1:
                    brute[5].append(j)
            FA = trial_factor(n)
            for mp in (3, 5):
                got, _ = candidates(n, trial_factor(n - 1), trial_factor(n - 2), FA, min_p=mp)
                if sorted(got) != brute[mp]:
                    bad += 1; print("MISMATCH", n, mp, got, brute[mp])
            strict_hits += [(n, j) for j in brute[5]]
        print("SELFTEST n<=%d mismatches=%d strict(p>=5) exceptions found=%d first=%s"
              % (NMAX, bad, len(strict_hits), strict_hits[:8]))


if __name__ == "__main__":
    main()
