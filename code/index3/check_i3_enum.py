# Validate the enumeration logic of i3_fast.c (run with NOSTEP=1): for every n <= N0 with
# 4 | n, R = 6-smooth part, w = n/R coprime to 6, k < R/2, j = kw >= 5, X in {1,3} (X=3 only if 3 does not divide n),
# brute-force test (Rw-1) | X k(R-k) and sixfree(n-2) | 2k(R-2k)(R-k); compare with i3_fast.  Owner/Author: Arshad Shaik.
import sys, subprocess, re, os
N0 = int(sys.argv[1])
def sixfree(x):
    while x % 2 == 0: x //= 2
    while x % 3 == 0: x //= 3
    return x
BF = set()
for n in range(4, N0 + 1, 4):
    w = sixfree(n); R = n // w
    if R < 8: continue
    for X in (1, 3):
        if X == 3 and n % 3 == 0: continue
        for k in range(1, R):
            if 2 * k >= R: break
            if k * w < 5: continue
            if (X * k * (R - k)) % (n - 1): continue
            if (2 * k * (R - 2 * k) * (R - k)) % sixfree(n - 2): continue
            BF.add((n, k * w, X))
env = dict(os.environ, NOSTEP="1")
out = subprocess.run(["./i3_fast", "8", str(N0)], capture_output=True, text=True, env=env).stdout
FAST = {(int(a), int(b), int(x)) for a, b, x in re.findall(r"CAND n=(\d+) j=(\d+) R=\d+ k=\d+ w=\d+ X=(\d)", out)}
FASTs = {t for t in FAST if t[0] <= N0}
print(f"N0={N0} |BF|={len(BF)} |FAST(n<=N0)|={len(FASTs)} BF-FAST={sorted(BF-FASTs)[:8]} FAST-BF={sorted(FASTs-BF)[:8]}")
print("sample:", sorted(BF)[:12])
