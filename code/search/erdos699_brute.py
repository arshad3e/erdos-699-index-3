#!/usr/bin/env python3
"""Brute-force reference for Erdős #699 on small n: computes every gcd
exactly with big integers, sharing no code or logic with erdos699.c.
Owner/Author: Arshad Shaik. Usage: erdos699_brute.py NMAX strict(0|1)"""
import sys
from math import comb, gcd


def prime_factors(x):
    f, d = set(), 2
    while d * d <= x:
        while x % d == 0:
            f.add(d)
            x //= d
        d += 1
    if x > 1:
        f.add(x)
    return f


nmax, strict = int(sys.argv[1]), int(sys.argv[2])
hits = []
for n in range(2, nmax + 1):
    for i in range(1, n // 2 + 1):
        for j in range(i + 1, n // 2 + 1):
            g = gcd(comb(n, i), comb(n, j))
            ok = any((p > i if strict else p >= i) for p in prime_factors(g)) if g > 1 else False
            if not ok:
                hits.append((n, i, j))
print("BRUTE NMAX=%d strict=%d counterexamples=%d" % (nmax, strict, len(hits)))
for h in hits:
    print("COUNTEREXAMPLE n=%d i=%d j=%d" % h)
