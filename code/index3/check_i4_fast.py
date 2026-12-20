# Validate i4_fast.c.  Owner/Author: Arshad Shaik.
# (1) NC4 = {(n,j): n<=N0, n ≡ 0,2 mod 6, 7<=j<n/2, j mod p^e <= s for all p>=5, p^e||n-s, s<=3} must be ⊆ FAST.
# (2) Enumeration: with NON23=1, FAST must equal {(n,kw): (n-1) | k(R-k), gcd(w,6)=1, k<R/2, kw>=7}.
import sys, subprocess, re, os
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
def sixfree(x):
    while x % 2 == 0: x //= 2
    while x % 3 == 0: x //= 3
    return x
NC = set(); BF = set()
for n in range(15, N0 + 1):
    if n % 6 not in (0, 2): continue
    conds = [(p ** e, s) for s in range(4) for p, e in fac(n - s).items() if p >= 5]
    for j in range(7, (n + 1) // 2):
        if 2 * j >= n: break
        if all(j % M <= s for M, s in conds): NC.add((n, j))
    w = sixfree(n); R = n // w
    for k in range(1, (R + 1) // 2):
        if 2 * k >= R: break
        if k * w >= 7 and (k * (R - k)) % (n - 1) == 0: BF.add((n, k * w))
def run(env):
    out = subprocess.run(["./i4_fast", "8", str(N0)], capture_output=True, text=True, env=dict(os.environ, **env)).stdout
    return {(int(a), int(b)) for a, b in re.findall(r"CAND n=(\d+) j=(\d+)", out) if int(a) <= N0}
FAST = run({}); FASTR = run({"NON23": "1"})
print(f"N0={N0} |NC4|={len(NC)} NC4-FAST={sorted(NC-FAST)[:8]} |FAST|={len(FAST)} | enum: |BF|={len(BF)} |FASTR|={len(FASTR)} diff={sorted(BF ^ FASTR)[:8]}")
print("NC4 sample:", sorted(NC)[:10]); print("FAST sample:", sorted(FAST)[:10])
