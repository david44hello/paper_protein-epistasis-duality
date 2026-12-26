<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six main theorems of the paper (Theorems 1, 1B, 2, 3, 4, and 5, spanning 12 declarations) are proved in Lean (`EpistasisDuality`) using only Lean's three standard axioms, with no external results assumed—excluding only the runtime bounds and explicit FIFO procedure in Theorem 1B, random independent cycle choice in Theorem 4(1), and randomized tests and a standalone `Δ^*` symbol in Theorem 4(2). All 12 declarations are compared verbatim in `RegistryChallenge.lean` and `comparator.json`.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof in `EpistasisDuality` (all 12 declarations) | passed |
| nanoda | an independent proof checker, run on all 12 declarations both standalone and alongside Comparator | passed |
| Comparator | all 12 declarations (Theorems 1, 1B, 2, 3, 4, and 5) are proved exactly as stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_protein-epistasis-duality/
<!-- LIVE-LINKS-END -->

# Real Proteins Defy Every Single-Score Curve, and Foundation Models Flatten Three-Way Interactions — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_protein-epistasis-duality).

## What is proved

All six mathematical theorems of Section 2 (Theorems 1, 1B, 2, 3, 4, and 5, spanning 12 declarations in `EpistasisDuality/Paper/Statements.lean`) are proved in Lean 4 (`v4.35.0`) directly from Mathlib4 using only Lean's three standard axioms—excluding only the runtime bounds and explicit FIFO procedure of Theorem 1B, random independent cycle choice in Theorem 4(1), and randomized tests/standalone `Δ^*` symbol in Theorem 4(2) (detailed below)—with zero external theorem hypotheses, zero custom axioms, zero `sorry` in the solution library (`RegistryChallenge.lean` contains intentional `sorry` challenge stubs for Comparator), and zero `native_decide`. All 12 declarations are compared verbatim in `RegistryChallenge.lean` and `comparator.json` (exported via `RegistrySolution`):

1. **Theorem 1(1) (`EpistasisDuality.theorem_1_1_minimax_duality`):** For any finite nonempty `Ω`, linear subspace `V ⊆ ℝ^Ω` containing `1`, `y : Ω → ℝ`, and `σ : Ω → ℝ` with `∀ x, 0 < σ x`: attainment of the minimum `λ_V^*(y, σ)` over `(φ ∈ V, g ∈ G_nd)`, equality with the infimum over strictly increasing links `g ∈ G_si`, exact minimax duality `λ_V^*(y, σ) = max {0, sup_{C V-balanced} cycleMargin y σ C}`, and unconditional attainment `cycleMargin y σ C = dualCycleSup V y σ` (positive-margin when `λ_V^*(y, σ) > 0`; a trivial self-loop zero-margin cycle when `λ_V^*(y, σ) = 0`).
2. **Theorem 1(2) (`EpistasisDuality.theorem_1_2_integer_d_sparsity`):** Every order-`≤ k` subspace `H_{≤ k}(Ω)` admits a rational basis; for any finite nonempty `Ω`, subspace `V ⊆ ℝ^Ω` containing `1` with a rational basis, `∀ x, 0 < σ x`, and `λ_V^*(y, σ) > 0`, the dual maximum is attained by a `V`-balanced cycle with distinct edges, strictly positive integer weights `n_r ∈ ℕ_{>0}`, and support size `m ≤ dim V`.
3. **Theorem 1B(1) (`EpistasisDuality.theorem_1B_1_primal_collapse`):** For finite nonempty `Ω` embedded in `∏ i : Fin L, A i`, `k : ℕ`, `∀ x, 0 < σ x`, and `λ ≥ 0`, existence of sorted distinct upper endpoints `B_0 < ... < B_{m-1}` (`0 < m ≤ |Ω|`), equivalence of strict ordering on `E_λ` with the collapsed primal LP (2.2), and the upper bound `≤ 3|Ω| - 1` on the number of inequalities in (2.2).
4. **Theorem 1B(2) (`EpistasisDuality.theorem_1B_2_dual_fifo_extraction`):** For `∀ x, 0 < σ x`, `λ ≥ 0`, and sorted distinct upper endpoints `B` with `B (jIdx u) = y u + λ σ u`: Farkas equivalence between infeasibility of (2.2) and feasibility of the dual flow-balance system (2.3), and from every feasible `(α, β, f)` of (2.3) the existence of an order-`k` balanced cycle supported inside `E_λ` with at most `|supp(α)| + |supp(β)| - 1 ≤ 2|Ω| - 1` edges, exact marginals `β` and `α`, and strictly positive rational weights whenever `(α, β)` is rational (constructed via greedy FIFO matching in the proof; the statement proves existence of the cycle rather than specifying the algorithm).
5. **Theorem 2(1) (`EpistasisDuality.theorem_2_1_parity_bottleneck`):** On `{0, 1}^{k+1}` (`k ≥ 1`) with arbitrary `∀ x, 0 < σ x`, exact parity bottleneck matching duality over all bijections `π : E ≃ O` in both orientations, with both forward and backward outer maxima attained.
6. **Theorem 2(2) (`EpistasisDuality.theorem_2_2_unweighted_tie_iff`):** On `{0, 1}^{k+1}` (`k ≥ 1`) with `σ ≡ 1`, given sorted even and odd order statistics `uSort, vSort`, exact distortion formula `δ_k^*(y) = (1/2) max {0, min_r (v_(r) - u_(r)), min_r (u_(r) - v_(r))}` and the necessary-and-sufficient tie law for both `G_nd` exact realizability and `inf_{g ∈ G_si} = 0`.
7. **Theorem 3(1) (`EpistasisDuality.theorem_3_1_binary_L3`):** Concrete binary `L = 3` witness `witnessThm3_1` increasing by `≥ 1` along all 12 single-site edges with exact `δ_1^*(y) = 1`, certified by the explicit order-1 balanced cycle `{(100→001), (011→110)}` with margin `1`; converse that background 2-site rank concordance on `{0, 1}^3` implies `λ_1^*(y, σ) = 0` for every function `σ` with `∀ x, 0 < σ x`.
8. **Theorem 3(2) (`EpistasisDuality.theorem_3_2_separation`):** Concrete `3 × 3` DMS matrix `witnessDMS3x3 C` (`C > 0`, strictly row- and column-monotone, `BackgroundConcordant 1`, exact `δ_1^*(Y) = 0.25 C`, certified by the explicit 3-edge double-cancellation cycle `{(1,0)→(0,1), (2,1)→(1,2), (0,2)→(2,0)}`); `{0, 1}^4` witness `witnessHypercube4` preserving all 1-site flips by `≥ 0.30` and all 2-site swaps by `≥ 0.50` with exact `δ_1^* = 0.05`, certified by the explicit cycle `{(0110→1000), (1001→0111)}`; existence of a `{0, 1}^5` function satisfying full subset-rank concordance (`BackgroundConcordant 5`) with `δ_1^* > 0` (an explicit 32-value integer witness is constructed in `Theorem3.lean`); and `{0, 1}^3` order-attribution separation (`BackgroundConcordant 1 → δ_2^* = 0`, plus pairwise witnesses with and without sign epistasis and an irreducible order-2 witness).
9. **Theorem 3(3) (`EpistasisDuality.theorem_3_3_B2_basis`):** On the complete double-mutant ball `B_2(x_0)` (`L ≥ 2`, `|A_i| ≥ 2`), the family `{χ_{ij;ab} : i < j, a ≠ x_0(i), b ≠ x_0(j)}` is linearly independent and spans `H_{≤ 1}(B_2)^⊥`, giving `dim H_{≤ 1}(B_2)^⊥ = ∑_{i < j} (q_i - 1)(q_j - 1)`; for distinct sites `i, j, k` and mutant alleles `a ≠ x_0(i), b ≠ x_0(j), c ≠ x_0(k)`, the four-cycle identity `χ_{ij;ab} - χ_{jk;bc} = (e_{(i:a,j:b)} + e_{(k:c)}) - (e_{(j:b,k:c)} + e_{(i:a)}) ∈ H_{≤ 1}(B_2)^⊥`; and every `c ∈ H_{≤ 1}(B_2)^⊥` vanishing outside a subset `Ω ⊆ B_2(x_0)` restricts to an element of `H_{≤ 1}(Ω)^⊥`.
10. **Theorem 4(1) (`EpistasisDuality.theorem_4_1_gaussian_validity`):** Under independent Gaussian noise `Y(x) ~ N(g(φ(x)), σ_x^2)` (`∀ x, 0 < σ x`, `φ ∈ H_{≤ k}(Ω)`, `Monotone g`), exact finite-sample intersection-union validity `P(Z_Scott(C; Y) ≥ z) ≤ 1 - Φ(z)` for any fixed order-`k` balanced cycle `C` (`∀ r, C.u r ≠ C.v r`) and simultaneous Bonferroni bound `M (1 - Φ(z))` for `M` fixed cycles (`∀ j r, (C_j).u r ≠ (C_j).v r`).
11. **Theorem 4(2) (`EpistasisDuality.theorem_4_2_minimax_rate`):** For `k ≥ 1` and `α, β ∈ (0, 1/2)` with `α + β < 1`, existence of constants `0 < c_lo ≤ C_hi` (depending only on `k, α, β`) such that for every `M ≥ 1` and scalar `σ > 0` on `Fin M × BinaryCube k` under homoscedastic `N(μ, σ^2 I)` noise: (a) whenever `Δ ≥ C_hi σ √(log(M + 1))`, a measurable rejection region `R` has Type-I error `≤ α` over the cube-by-cube null `DisjointCubesNull M k` (it contains the global `H_{0,k}` null by a short restriction argument on paper, not a separate Lean statement) and Type-II error `≤ β` whenever `∃ j, Δ ≤ δ_k^*(μ_j)`; (b) whenever `0 ≤ Δ ≤ c_lo σ √(log(M + 1))`, no measurable rejection region `R` with Type-I error `≤ α` at `μ = 0` (hence in particular on any composite null containing `0`) achieves Type-II error `≤ β` over all such alternatives. The symbol `Δ^*` itself is not defined separately in Lean.
12. **Theorem 5 (`EpistasisDuality.theorem_5_monotone_calibration`):** For any fixed predictor `s_FM` and `∀ x, 0 < σ x`: (a) for any order-`k` balanced cycle `C` with `0 < cycleMargin y σ C` and `min_r (s_FM(C.v r) - s_FM(C.u r)) ≤ 0`, every non-decreasing `h` obeys `cycleMargin y σ C ≤ maxNormErr y σ (h ∘ s_FM)`; (b) whenever `δ_k^*(s_FM) = 0`, every monotone (non-decreasing or non-increasing) `h` obeys `λ_k^*(y, σ) ≤ maxNormErr y σ (h ∘ s_FM)`.

## What is assumed and what is not in Lean

- **Assumed results:** None. Zero external theorem hypotheses and zero custom axioms are used. Finite-cone closedness, conical Carathéodory reduction, Farkas's lemma, and Gordan's alternative are proved in `EpistasisDuality/Proofs/Farkas.lean` (adapting the Apache-2.0 finite-cone proof of Philip Hierhager's `OptimizationDynamics`).
- **Not formalized:** The empirical analyses of the four protein mutational atlases (Sections 3–4), the foundation-model empirical audits (Section 5), Remarks 2.1–2.3 (tie illustration and Catalan probability, multi-trait folding-times-binding example, sequencing-count discussion), the concrete numerical protein certificates in Appendix A, asymptotic `O(|Ω| log |Ω|)` / `O(|Ω|)` runtime complexity bounds and an explicit FIFO algorithm specification in Theorem 1B (Lean proves the upper bound `≤ 3|Ω| - 1` on the number of LP constraints and existence of a cycle with at most `|supp(α)| + |supp(β)| - 1 ≤ 2|Ω| - 1` edges, constructed by greedy FIFO in the proof), cycles chosen randomly independently of `Y` in Theorem 4(1) (Lean states fixed cycles), randomized tests and a standalone `Δ^*` symbol in Theorem 4(2) (Lean proves upper and lower rate bounds matching up to `(k, α, β)`-dependent constants over measurable rejection regions), and the open questions and conjecture in Section 7.2.

See `WHAT_TO_READ.md` for the proof architecture and `CLAIM_MAP.tsv` for the claim-by-claim map.

## How to verify

Install Lean 4 (`v4.35.0` via `elan`), then from `lean/` run:

```sh
./scripts/check.sh
```

To also run the statement comparator (requires a Lean toolchain providing `lake comparator` and `nanoda`), run from `lean/`:

```sh
lake comparator --config comparator.json
```

Expected output: `./scripts/check.sh` verifies `FROZEN_STATEMENTS_SHA256SUMS`, builds `EpistasisDuality` and `RegistrySolution` with zero errors and zero `sorry` warnings, and confirms that `PrintAxioms.lean` reports only `[propext, Classical.choice, Quot.sound]` for all 12 theorem declarations; `lake comparator --config comparator.json` checks all 12 declarations and ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see `LICENSE`.
