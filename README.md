# Erdős Problem #699, index 3: no counterexample up to 10^24

**Result.** For i = 3 the Erdős–Szekeres conjecture (Erdős Problem [#699](https://www.erdosproblems.com/699)) holds for every n ≤ 10^24. In the same note we also prove:

- the full conjecture (all i) for n ≤ 10^9;
- the complete list of exceptions to the strict variant for n ≤ 10^8;
- a lower bound gcd(C(n,i), C(n,j)) ≫_i n^{i/4}.

Paper: [`paper/erdos699.pdf`](paper/erdos699.pdf) (Arshad Shaik, December 2026).

This is a **partial result**. Problem #699 remains open.

## The problem in plain words

Take a row n of Pascal's triangle and two positions i < j in its left half (j ≤ n/2). Erdős and Szekeres (1978) conjectured that the two entries C(n,i) and C(n,j) always share a prime factor that is at least i.

Example: n = 28, i = 5, j = 14. Then gcd(C(28,5), C(28,14)) = 2³·3³·5, and the shared prime 5 is ≥ 5. For i = 3, the conjecture says C(n,3) and C(n,j) always share an odd prime.

## Where the problem stands (December 2026)

| Who | What | Date |
|---|---|---|
| Liam Price with GPT-5.6 | Proof when j ≤ 3i/2 or n = 2j (accepted by erdosproblems.com) | Jul 2026 |
| van Doorn and Rocca, using ChatGPT 5.6 (claim, pending review) | Every counterexample has i = 3, or lies in a finite, unspecified set with 4 ≤ i ≤ 1475 | Jul 2026 |
| Plasma AI | i = 3 checked for all n ≤ 10^19 | Oct 2026 |
| Erdős 699 research project (zpx320) | i = 3 checked for all n ≤ 2^64 ≈ 1.8·10^19, plus an astronomically large but explicit bound from OpenAI's effective abc theorem | 13 Dec 2026 |
| **This repository** | **i = 3 checked for all n ≤ 10^24**, about 54,000 times further | Dec 2026 |

If the van Doorn–Rocca reduction is correct, i = 3 is the case that matters most. That is the case this work pushes forward.

## How it works

1. **Shape of a counterexample.** If (n, 3, j) were a counterexample, n would have to be a large power of two times a tiny odd number: n = 2^a·u with 2^a ≥ 0.877·(n−1)^{3/4} (Proposition 18 in the paper). Plasma AI found an independent reduction of the same shape, 3u³ < 2^a.
2. **Few candidates.** Only about 3.6 million values of n ≤ 10^24 have that shape.
3. **Exact test for each candidate.** Lucas's theorem: a prime p fails to divide C(n,j) exactly when every base-p digit of j is ≤ the matching digit of n. Each prime factor of n−1 and n−2 therefore pins j to a few residues. The Chinese remainder theorem lists every j that could still work, and each one gets the full test.
4. **Result.** No j survives for any of the candidates.

## Two independent computations

| Program | Method | Rows | Counterexamples | Log |
|---|---|---|---|---|
| `code/index3/i3_struct.py` (original, Nov 2026) | sympy factoring, CRT on low digits | 3.3 M (for 10^9 < n ≤ 10^24) | 0 | `results/i3_struct_*.txt` |
| `code/recheck/` (re-check, Dec 2026) | Own 128-bit Montgomery factoring. Each factorisation is re-verified by multiplying back and by deterministic 13-base Miller–Rabin (Sorenson–Webster, valid below 3.3·10^24). It uses a looser constant 4/5, so it checks more rows. | 3,583,430 | 0 | `results/i3_recheck_1e24_SUMMARY.txt` |

Validation of the re-check:
- It agrees exactly with direct computation of gcd(C(n,3), C(n,j)) for every n ≤ 4000. This holds both for primes p ≥ 3 and for the strict variant p ≥ 5, where it finds the known exceptions (10,5), (28,14), (244,122) and (2188,1094) (`results/selftest.log`).
- With no reduction at all, it finds nothing for any n ≤ 10^6 (`results/allrows.log`).

## Reproduce

```sh
cd code/recheck
cc -O2 -o factor128 factor128.c
python3 verify_i3.py selftest 4000       # brute force vs the method
./run.sh 11 1e24 4                       # about 20 min on 4 cores; writes out/SUMMARY.txt
```

## Caveats

- The 10^24 computation relies on the shape lemma (Proposition 18). Its proof is short and also appears in the paper. A Lean formalization is in progress.
- This is a finite verification. It does not prove the i = 3 case.

## AI disclosure

The search programs, the first drafts of the lemmas and the write-up were produced with Claude (Anthropic) working as an agent. The author reviewed the work and takes responsibility for it.

## License

Code: MIT. Paper: CC BY 4.0.
