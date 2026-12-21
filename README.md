# Erdős Problem #699, index 3: no counterexample up to 10^24

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25439464.svg)](https://doi.org/10.5281/zenodo.25439464)

Cite as: Arshad Shaik, *Erdős Problem #699, index 3: no counterexample up to 10^24 (with a Lean 4 proof of the reduction)*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25439464

**Result.** For i = 3 the Erdős–Szekeres conjecture (Erdős Problem [#699](https://www.erdosproblems.com/699)) holds for every n ≤ 10^24. In the same note we also prove:

- the full conjecture (all i) for n ≤ 10^9;
- the complete list of exceptions to the strict variant for n ≤ 10^8;
- a lower bound gcd(C(n,i), C(n,j)) ≫_i n^{i/4}.

Paper: [`paper/erdos699.pdf`](paper/erdos699.pdf) (Arshad Shaik, December 2026).

**The key reduction is machine-checked in Lean 4** (see [Lean verification](#lean-verification)).

**Update (20 Dec 2026): extended to n ≤ 3.3·10^24.** All 13,370,396 rows allowed by the Lean theorem up to 3.3·10^24 were checked, and none is a counterexample ([`results/i3_lean_rows_3p3e24_SUMMARY.txt`](results/i3_lean_rows_3p3e24_SUMMARY.txt)). This is the limit of the deterministic Miller–Rabin guarantee we use.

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
| Paul J. Lee (Lean, [Zenodo 10.5281/zenodo.25396614](https://doi.org/10.5281/zenodo.25396614)) | Lean proof that every counterexample has n ≤ j²; for i = 3, (n−2)(n−1)² < 18 j²(j−1)², a bound in terms of j that complements the 2-adic shape below | 18 Dec 2026 |
| Zining Li ([Zenodo 10.5281/zenodo.25365175](https://doi.org/10.5281/zenodo.25365175)) | All i checked for n ≤ 2·10^10 | 18 Dec 2026 |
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
| `code/recheck/run3.sh` (Lean families, Dec 2026) | Same verified factoring. The rows are exactly those allowed by the Lean theorem `Erdos699.shape` (2^e divides n, n−1 or n−2). | 9,806,468 | 0 | `results/i3_lean_rows_1e24_SUMMARY.txt` |
| `code/recheck/` (re-check, Dec 2026) | Own 128-bit Montgomery factoring. Each factorisation is re-verified by multiplying back and by deterministic 13-base Miller–Rabin (Sorenson–Webster, valid below 3.3·10^24). It uses a looser constant 4/5, so it checks more rows. | 3,583,430 | 0 | `results/i3_recheck_1e24_SUMMARY.txt` |

Validation of the re-check:
- It agrees exactly with direct computation of gcd(C(n,3), C(n,j)) for every n ≤ 4000. This holds both for primes p ≥ 3 and for the strict variant p ≥ 5, where it finds the known exceptions (10,5), (28,14), (244,122) and (2188,1094) (`results/selftest.log`).
- With no reduction at all, it finds nothing for any n ≤ 10^6 (`results/allrows.log`).

## Lean verification

[`lean/Erdos699/Shape.lean`](lean/Erdos699/Shape.lean) proves two theorems in Lean 4 with Mathlib v4.37.1. There is no `sorry`, no `native_decide`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Erdos699.gcd_bound`: for 4 ≤ j ≤ N/2, `16·(N−1)^3 ≤ 27·gcd(C(N,3), C(N,j))^4`. It is proved from Bergman's products and an explicit fourfold combination.
- `Erdos699.shape`: if no prime p ≥ 3 divides both C(N,3) and C(N,j), then some 2^e with `16·(N−1)^3 ≤ 27·2^(4e)` divides N, N−1 or N−2.

So any index-3 counterexample lies in one of three explicit families of rows. `code/recheck/run3.sh` checks every row of all three families up to 10^24: 9,806,468 rows, no counterexample ([`results/i3_lean_rows_1e24_SUMMARY.txt`](results/i3_lean_rows_1e24_SUMMARY.txt)). The reduction is therefore machine-checked. The finite row check is done by the program above, whose every factorisation is re-verified. Certifying the row check in Lean is the next step.

```sh
cd lean && lake exe cache get && lake build      # checks Shape.lean
```

## Reproduce

```sh
cd code/recheck
cc -O2 -o factor128 factor128.c
python3 verify_i3.py selftest 4000       # brute force vs the method
./run.sh 11 1e24 4                       # about 20 min on 4 cores; writes out/SUMMARY.txt
```

## Caveats

- The shape lemma is proved in Lean (`Erdos699.shape`). The finite check of the 9.8 M rows is by computer, with every factorisation independently re-verified, and is not yet a Lean certificate.
- This is a finite verification. It does not prove the i = 3 case.

## AI disclosure

The search programs, the first drafts of the lemmas and the write-up were produced with Claude (Anthropic) working as an agent. The author reviewed the work and takes responsibility for it.

## License

Code: MIT. Paper: CC BY 4.0.
