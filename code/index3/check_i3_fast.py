# Validate i3_fast.c: brute-force the set NC of (n, j), 10 <= n <= N0, 5 <= j < n/2, satisfying the
# raw Lemma 5 / Lemma 5' conditions, and check NC is contained in i3_fast's output.  Owner/Author: Arshad Shaik.
import sys, subprocess, re
N0 = int(sys.argv[1])
spf = list(range(N0 + 1))
for p in range(2, int(N0 ** 0.5) + 1):
    if spf[p] == p:
        for q in range(p * p, N0 + 1, p):
            if spf[q] == q: spf[q] = p
def fac(x):
    out = {}
    while x > 1:
        p = spf[x]; e = 0
        while x % p == 0: x //= p; e += 1
        out[p] = e
    return out
NC = set(); odd_or_2mod4 = 0
for n in range(10, N0 + 1):
    conds = []   # (modulus, s)
    for s in range(3):
        for p, e in fac(n - s).items():
            if p >= 5 or (p == 3 and e >= 2): conds.append((p ** e, s))
    for j in range(5, (n + 1) // 2):
        if 2 * j >= n: break
        if all(j % M <= s for M, s in conds):
            NC.add((n, j))
            if n % 4: odd_or_2mod4 += 1
out = subprocess.run(["./i3_fast", "8", str(N0)], capture_output=True, text=True).stdout
FAST = {(int(a), int(b)) for a, b in re.findall(r"CAND n=(\d+) j=(\d+)", out)}
FASTsmall = {x for x in FAST if x[0] <= N0}
missing = NC - FAST
print(f"N0={N0} |NC|={len(NC)} NC with n odd or n=2 mod 4: {odd_or_2mod4}  |FAST(n<=N0)|={len(FASTsmall)}  NC not found by fast: {len(missing)} {sorted(missing)[:10]}")
print("NC:", sorted(NC)[:20])
