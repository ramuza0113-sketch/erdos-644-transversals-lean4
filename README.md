# Erdős Problem 644: Local-to-Global 2-Transversals in Uniform Hypergraphs (Lean 4 Formalization)

[![Zenodo Preprint](https://img.shields.io/badge/Zenodo%20Preprint-10.5281%2Fzenodo.25223344-blue)](https://doi.org/10.5281/zenodo.25223344)
[![Zenodo Software](https://img.shields.io/badge/Zenodo%20Software-10.5281%2Fzenodo.25223442-blue)](https://doi.org/10.5281/zenodo.25223442)

Pure-kernel **Lean 4 (`v4.36.0` + Mathlib `v4.36.0`)** formalization and accompanying LaTeX manuscript (*"Bounds and exact values for 2-transversals in uniform hypergraphs with property (7,2)"*) for **Erdős Problem 644** ([erdosproblems.com/644](https://www.erdosproblems.com/644)), originally posed by Erdős, Fon-Der-Flaass, Kostochka, and Tuza (`[EFKT92]`, *Siberian Advances in Mathematics* 2 (1992), 82–88) and investigated by Fon-Der-Flaass, Kostochka, and Woodall (`[FKW99]`, *Discrete Mathematics* 207 (1999), 277–284).

## Main Formalized Results (`0 sorry`, `0 native_decide`, `0 custom axioms`)

Let $f(k, r) = f(k, r, 2)$ denote the minimum $t$ such that every $k$-uniform hypergraph in which every at most $r$ edges admit a $2$-element transversal has a global transversal of size at most $t$.

1. **Complete $(7, 2)$-Hypergraph Classification & Infinite $(4m+1)$-Uniform Family (`Erdos644/RefuteCert.lean`, `Erdos644/CompleteFamily.lean`)**:
   - `complete_has_prop_seven_two_of_four_mul_lt` & `ceil_three_quarters_le_f`: Whenever $k \le n$ and $4n < 7k$, $\binom{[n]}{k}$ satisfies property $(7, 2)$, giving $\lceil 3k/4 \rceil \le f(k, 7)$ for all $k \ge 1$.
   - `complete_four_m_add_one_has_prop_seven_two` & `three_m_add_two_le_f_four_m_add_one`: Beyond the $4n < 7k$ double-counting threshold, for every $m \ge 1$, the complete $(4m + 1)$-uniform hypergraph $\binom{[7m+2]}{4m+1}$ ($4n = 7k + 1$) satisfies the $(7, 2)$ property and has transversal number $3m + 2$, establishing $f(4m + 1, 7) \ge 3m + 2 = \lfloor \frac{3}{4}(4m + 1) \rfloor + 2$.
2. **Explicit Four-Candidate Global Transversal Theorem (`Erdos644/FourCover.lean`)**:
   - `four_candidate_global_transversal` & `complementary_pair_four_cover_bound`: Any $(7, 2)$-hypergraph containing three edges $A_1, A_2, A_3$ with $A_1 \cap A_2 \cap A_3 = \emptyset$ admits a global transversal among four explicit complementary-pair sets of size at most $\lfloor (3k - |A_1 \cap A_2| - |A_1 \cap A_3| - |A_2 \cap A_3| + 2) / 2 \rfloor$.
   - `f_le_self_of_seven_le`: $f(k, r) \le k$ for all $k \ge 2$ and $r \ge 7$.
3. **Kernel-Verified Repair of the $\lceil 7k/8 \rceil$ Theorem & Exact Values $f(5, 7) = 5$, $f(9, 7) = 8$ (`Erdos644/SevenEighths.lean`)**:
   - `isValidBound_ceil_seven_eighth` & `f_le_ceil_seven_eighth`: Repairs three boundary omissions in Theorem 2 of `[FKW99]` (Case 2 odd-$s$ threshold, Case 4 small-intersection branch, and Case 4 saturating budget at $k = 14$) to establish $f(k, r) \le \lceil 7k/8 \rceil$ for all $k \ge 8, r \ge 7$ over arbitrary vertex types.
   - `f_five_seven_eq_five : f 5 7 = 5`, `f_nine_seven_eq_eight : f 9 7 = 8`, and boundary value `f_two_five_eq_three : f 2 5 = 3`.
4. **Monotonicity in Uniformity & Super-Multiplicativity Counterexamples (`Erdos644/Monotonicity.lean`, `Erdos644/SevenEighths.lean`)**:
   - `isValidBound_of_succ`, `subfamilyTransversalBound_mono_k`, `f_mono`: $f(k, r) \le f(k + 1, r)$ for all $k \ge 0, r \ge 3$ (and general `subfamilyTransversalBound k q a` monotonicity for all $q, a$), forcing residue-class limit equality $\limsup_{m \to \infty} f(dm + j, r)/(dm + j) = \limsup_{k \to \infty} f(k, r)/k$.
   - `super_mult_counterexample_five` ($f(40, 7) \le 35 < 8 f(5, 7) = 40$) and `super_mult_counterexample_nine` ($f(72, 7) \le 63 < 8 f(9, 7) = 64$), together with `affine_parity_hypergraph_transversal_le`.

## Verification Commands

```bash
lake build
lake env lean scripts/verify_axioms.lean
python scripts/verify_tables.py
```

Every audited declaration depends exclusively on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` occurrences of `sorryAx` or `Lean.ofReduceBool` (`native_decide`).
