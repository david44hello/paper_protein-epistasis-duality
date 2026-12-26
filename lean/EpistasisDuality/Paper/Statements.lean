-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EpistasisDuality.Defs.Core
public import EpistasisDuality.Proofs.Theorem1
public import EpistasisDuality.Proofs.Theorem1B
public import EpistasisDuality.Proofs.Theorem2
public import EpistasisDuality.Proofs.Theorem3
public import EpistasisDuality.Proofs.Theorem4

/-! # Formal Statements of Theorems 1, 1B, 2, 3, 4, and 5

Every theorem statement below formalizes Section 2 of *Real Proteins Defy Every Single-Score Curve,
and Foundation Models Flatten Three-Way Interactions*. All twelve declarations appear verbatim in
`RegistryChallenge.lean`.
-/

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators

/-! ## Theorem 1: Exact Weighted-Minimax Duality and Integer-Weighted d-Sparsity -/

/-- **Theorem 1(1) (Exact Minimax Duality and Strict-Monotonicity Infimum).**
For any finite nonempty set `Ω`, linear subspace `V ⊆ ℝ^Ω` containing the constant vector `1`,
observed phenotypes `y : Ω → ℝ`, and strictly positive uncertainties `σ : Ω → ℝ` (`∀ x, 0 < σ x`):
1. The minimum `λ_V^*(y, σ)` over `(φ ∈ V, g ∈ G_nd)` is attained.
2. `λ_V^*(y, σ)` equals the infimum over strictly increasing links `g ∈ G_si`.
3. `λ_V^*(y, σ)` equals `max {0, sup_{C V-balanced} cycleMargin y σ C}`, and the right-hand
   supremum over `V`-balanced cycles is unconditionally attained (`cycleMargin y σ C = dualCycleSup V y σ`,
   by a positive-margin cycle when `λ_V^*(y, σ) > 0` and a zero-margin cycle when `λ_V^*(y, σ) = 0`). -/
theorem theorem_1_1_minimax_duality
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (h1 : (fun _ : Ω => (1 : ℝ)) ∈ V)
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) :
    (∃ (φ : Ω → ℝ) (g : ℝ → ℝ),
        φ ∈ V ∧ Monotone g ∧ maxNormErr y σ (g ∘ φ) = lambdaStar V y σ) ∧
    (lambdaStar V y σ = lambdaStarStrict V y σ) ∧
    (lambdaStar V y σ = dualCycleSup V y σ) ∧
    (∃ C : BalancedCycle V, cycleMargin y σ C = dualCycleSup V y σ) ∧
    (0 < lambdaStar V y σ → ∃ C : BalancedCycle V, cycleMargin y σ C = lambdaStar V y σ) :=
  theorem_1_1_minimax_duality_proof V h1 y σ hσ

/-- **Theorem 1(2) (Exact Integer-Weighted `d`-Sparsity and Rational Basis of `H_{≤ k}(Ω)`).**
Part (a): Every order-`≤ k` subspace `H_{≤ k}(Ω)` on a finite subset `Ω` of a finite product
sequence space admits a rational basis.
Part (b): Whenever `V ⊆ ℝ^Ω` contains `1`, admits a rational basis, `∀ x, 0 < σ x`, and
`λ_V^*(y, σ) > 0`, the right-hand maximum in Theorem 1(1) is attained by a `V`-balanced cycle
`C` with distinct edges, strictly positive integer weights `n_r ∈ ℕ_{>0}`, and support size
`m ≤ dim V`. -/
theorem theorem_1_2_integer_d_sparsity :
    (∀ {L : ℕ} {A : Fin L → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
        {Ω : Type} [Fintype Ω] (embed : Ω → (i : Fin L) → A i) (k : ℕ),
        HasRationalBasis (orderLeSubspace embed k)) ∧
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
        (V : Submodule ℝ (Ω → ℝ)) (_h1 : (fun _ : Ω => (1 : ℝ)) ∈ V)
        (_hrat : HasRationalBasis V)
        (y σ : Ω → ℝ) (_hσ : ∀ x : Ω, 0 < σ x)
        (_hpos : 0 < lambdaStar V y σ),
        ∃ C : BalancedCycle V,
          cycleMargin y σ C = lambdaStar V y σ ∧
          C.m ≤ Module.finrank ℝ V ∧
          Function.Injective (fun r : Fin C.m => (C.u r, C.v r)) ∧
          ∀ r : Fin C.m, ∃ n : ℕ, 0 < n ∧ C.w r = (n : ℝ)) :=
  ⟨fun embed k => orderLeSubspace_hasRationalBasis embed k,
   fun V h1 hrat y σ hσ hpos => theorem_1_2_integer_d_sparsity_part2 V h1 hrat y σ hσ hpos⟩

/-! ## Theorem 1B: Compact Interval-Order LP Collapse and Rational Cycle Extraction -/

/-- **Theorem 1B(1) (Primal Collapse to `≤ 3|Ω| - 1` Constraints).**
Given a finite nonempty subset `Ω` embedded in `∏ i : Fin L, A i`, `k : ℕ`, `y, σ : Ω → ℝ`
with `∀ x, 0 < σ x`, and `lam ≥ 0`: there exist sorted distinct upper endpoints `B_0 < ... < B_{m-1}`
(`0 < m ≤ |Ω|`) and index map `jIdx : Ω → Fin m` with `B (jIdx u) = y u + lam * σ u` such that:
1. Some `φ ∈ H_{≤ k}(Ω)` satisfies `φ u < φ v` on every `(u, v) ∈ E_λ` iff the collapsed LP
   system (2.2) is feasible.
2. The total number of linear inequalities in (2.2) is at most `3 * |Ω| - 1`. -/
theorem theorem_1B_1_primal_collapse
    {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (embed : Ω → (i : Fin L) → A i) (k : ℕ)
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) (lam : ℝ) (hlam : 0 ≤ lam)
    [DecidableRel (fun a b : ℝ => a < b)] :
    ∃ (m : ℕ) (_hm : 0 < m) (B : Fin m → ℝ) (jIdx : Ω → Fin m),
      m ≤ Fintype.card Ω ∧
      StrictMono B ∧
      (∀ u : Ω, B (jIdx u) = y u + lam * σ u) ∧
      (∀ idx : Fin m, ∃ u : Ω, jIdx u = idx) ∧
      ((∃ φ : Ω → ℝ, φ ∈ orderLeSubspace embed k ∧
          ∀ u v : Ω, edgeSet y σ lam u v → φ u < φ v) ↔
        PrimalCollapseFeasible (orderLeSubspace embed k) jIdx (predIdx B y σ lam)) ∧
      ((m - 1) + Fintype.card Ω +
        (Finset.univ.filter (fun v : Ω => 0 < predIdx B y σ lam v)).card ≤
          3 * Fintype.card Ω - 1) :=
  theorem_1B_1_primal_collapse_proof embed k y σ hσ lam hlam

/-- **Theorem 1B(2) (Dual Flow Balance and Rational Cycle Extraction).**
For any finite nonempty subset `Ω` embedded in `∏ i : Fin L, A i`, `k : ℕ`, `y, σ : Ω → ℝ`
with `∀ x, 0 < σ x`, `0 ≤ lam`, and sorted distinct upper endpoints `B : Fin m → ℝ` (`0 < m`,
`StrictMono B`, `B (jIdx u) = y u + lam * σ u`), with `pIdx := predIdx B y σ lam`:
1. The collapsed primal system (2.2) is infeasible iff the dual flow-balance system (2.3) has
   a feasible solution `(α, β, f)`.
2. From any feasible `(α, β, f)` of (2.3), there exists an order-`k` balanced cycle `C` supported
   inside `E_λ` with support size `C.m ≤ |supp(α)| + |supp(β)| - 1 ≤ 2|Ω| - 1`, exact marginals
   `β` and `α`, and strictly positive rational weights whenever `(α, β)` is rational (constructed
   by greedy FIFO matching in the proof). -/
theorem theorem_1B_2_dual_fifo_extraction
    {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (embed : Ω → (i : Fin L) → A i) (k : ℕ)
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) (lam : ℝ) (hlam : 0 ≤ lam)
    [DecidableRel (fun a b : ℝ => a < b)]
    {m : ℕ} (hm : 0 < m) (B : Fin m → ℝ) (hB : StrictMono B)
    (jIdx : Ω → Fin m) (hjIdx : ∀ u : Ω, B (jIdx u) = y u + lam * σ u) :
    (¬ PrimalCollapseFeasible (orderLeSubspace embed k) jIdx (predIdx B y σ lam) ↔
      ∃ (α β : Ω → ℝ) (f : Fin (m + 1) → ℝ),
        DualFlowFeasible (orderLeSubspace embed k) jIdx (predIdx B y σ lam) α β f) ∧
    (∀ (α β : Ω → ℝ) (f : Fin (m + 1) → ℝ),
      DualFlowFeasible (orderLeSubspace embed k) jIdx (predIdx B y σ lam) α β f →
      ∃ C : BalancedCycle (orderLeSubspace embed k),
        (∀ r : Fin C.m, edgeSet y σ lam (C.u r) (C.v r)) ∧
        C.m ≤ (Finset.univ.filter (fun u : Ω => α u ≠ 0)).card +
              (Finset.univ.filter (fun v : Ω => β v ≠ 0)).card - 1 ∧
        C.m ≤ 2 * Fintype.card Ω - 1 ∧
        (∀ v : Ω, ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.v r = v), C.w r = β v) ∧
        (∀ u : Ω, ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.u r = u), C.w r = α u) ∧
        ((∃ (αq βq : Ω → ℚ), (∀ u : Ω, α u = (αq u : ℝ)) ∧ (∀ v : Ω, β v = (βq v : ℝ))) →
          ∀ r : Fin C.m, ∃ q : ℚ, 0 < q ∧ C.w r = (q : ℝ))) :=
  theorem_1B_2_dual_fifo_extraction_proof embed k y σ hσ lam hlam hm B hB jIdx hjIdx

/-! ## Theorem 2: Parity Bottleneck Matching and Strict Rankwise Quantile Dominance -/

/-- **Theorem 2(1) (Parity Bottleneck Matching for Arbitrary Heterogeneous `σ_x > 0`).**
On the `(k + 1)`-site binary cube `{0, 1}^{k+1}` (`k ≥ 1`), `λ_k^*(y, σ)` equals the parity
bottleneck matching value (2.4) over all bijections `π : E ≃ O`, with both forward and backward
outer maxima attained. -/
theorem theorem_2_1_parity_bottleneck
    (k : ℕ) (hk : 1 ≤ k) (y σ : BinaryCube k → ℝ) (hσ : ∀ x : BinaryCube k, 0 < σ x) :
    lambdaStar (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) y σ =
      parityBottleneckRHS k y σ ∧
    (∃ π : EvenCube k ≃ OddCube k,
      matchingForwardMargin k y σ π = sSup (Set.range (matchingForwardMargin k y σ))) ∧
    (∃ π : EvenCube k ≃ OddCube k,
      matchingBackwardMargin k y σ π = sSup (Set.range (matchingBackwardMargin k y σ))) :=
  theorem_2_1_parity_bottleneck_proof k hk y σ hσ

/-- **Theorem 2(2) (Unweighted Distortion and Exact Tie IFF Law, `σ ≡ 1`).**
On `{0, 1}^{k+1}` (`k ≥ 1`), for sorted even scores `uSort` and sorted odd scores `vSort`
(`Fin (2^k) → ℝ`):
1. `δ_k^*(y) = (1/2) max {0, min_r (v_(r) - u_(r)), min_r (u_(r) - v_(r))}`.
2. `y = g ∘ φ` is realizable with `φ ∈ H_{≤ k}` and `g ∈ G_nd` iff neither parity class strictly
   dominates the other at every paired order statistic.
3. `inf_{g ∈ G_si, φ ∈ H_{≤ k}} ‖y - g ∘ φ‖_∞ = 0` iff neither parity class strictly dominates
   the other at every paired order statistic. -/
theorem theorem_2_2_unweighted_tie_iff
    (k : ℕ) (hk : 1 ≤ k) (y : BinaryCube k → ℝ)
    (uSort vSort : Fin (2 ^ k) → ℝ)
    (hu : IsEvenOrderStats k y uSort) (hv : IsOddOrderStats k y vSort) :
    deltaStar k y =
      (1 / 2 : ℝ) * max 0 (max
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.two_pow_pos k)))
          (fun r : Fin (2 ^ k) => vSort r - uSort r))
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.two_pow_pos k)))
          (fun r : Fin (2 ^ k) => uSort r - vSort r))) ∧
    ((∃ (φ : BinaryCube k → ℝ) (g : ℝ → ℝ),
        φ ∈ orderLeSubspace (id : BinaryCube k → BinaryCube k) k ∧
        Monotone g ∧ ∀ x : BinaryCube k, y x = g (φ x)) ↔
      (¬ (∀ r : Fin (2 ^ k), uSort r < vSort r) ∧ ¬ (∀ r : Fin (2 ^ k), vSort r < uSort r))) ∧
    ((lambdaStarStrict (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) y (fun _ => 1) = 0) ↔
      (¬ (∀ r : Fin (2 ^ k), uSort r < vSort r) ∧ ¬ (∀ r : Fin (2 ^ k), vSort r < uSort r))) :=
  theorem_2_2_unweighted_tie_iff_proof k hk y uSort vSort hu hv

/-! ## Theorem 3: Strict Obstruction Hierarchy and `B_2` Cycle Basis -/

/-- **Theorem 3(1) (Binary `L = 3` Tightness vs. Edge Monotonicity).**
1. The concrete function `witnessThm3_1` on `{0, 1}^3` increases by at least `1` along all 12
   single-site edges (`x i = false → true`), yet satisfies exact distortion `δ_1^*(y) = 1`,
   certified by the order-1 balanced cycle `{(100→001), (011→110)}` with margin `1`.
2. Conversely, for any `y : {0, 1}^3 → ℝ` and `σ : {0, 1}^3 → ℝ` with `∀ x, 0 < σ x`,
   background 2-site rank concordance implies `λ_1^*(y, σ) = 0`. -/
theorem theorem_3_1_binary_L3 :
    (∀ (x : Fin 3 → Bool) (i : Fin 3), x i = false →
      1 ≤ witnessThm3_1 (Function.update x i true) - witnessThm3_1 x) ∧
    (lambdaStar (orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1)
      witnessThm3_1 (fun _ => 1) = 1) ∧
    (∃ C : BalancedCycle (orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1),
      C.m = 2 ∧
      (∀ r : Fin C.m, (C.u r, C.v r) =
        if r.val = 0 then (![true, false, false], ![false, false, true])
        else (![false, true, true], ![true, true, false])) ∧
      cycleMargin witnessThm3_1 (fun _ => 1) C = 1) ∧
    (∀ (y σ : (Fin 3 → Bool) → ℝ), (∀ x, 0 < σ x) → BackgroundConcordant 2 y →
      lambdaStar (orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1) y σ = 0) :=
  theorem_3_1_binary_L3_proof

/-- **Theorem 3(2) (Strict Separation Beyond Single-Site Rank Concordance).**
1. (`3 × 3` DMS Matrix): For any `C > 0`, `witnessDMS3x3 C` is strictly row- and column-monotone,
   satisfies `BackgroundConcordant 1`, and has exact distortion `δ_1^*(Y) = 0.25 * C`, certified
   by the balanced double-cancellation cycle `{(1,0)→(0,1), (2,1)→(1,2), (0,2)→(2,0)}`.
2. (`{0, 1}^4` Witness and `{0, 1}^5` Non-Additivity): `witnessHypercube4` preserves all single-site
   flips by `≥ 0.30` and all two-site swaps by `≥ 0.50`, yet has exact distortion `δ_1^* = 0.05`,
   certified by the balanced cycle `{(0110→1000), (1001→0111)}`. At `L = 5`, there exists
   `y : {0, 1}^5 → ℝ` satisfying full subset-rank concordance (`BackgroundConcordant 5 y`) with
   `δ_1^*(y) > 0`.
3. (Order Attribution on `{0, 1}^3`): Every `m = 1` concordant function on `{0, 1}^3` has
   `δ_2^*(y) = 0` (so `δ_2^*(y) > 0` forces a single-site reversal). Conversely, there exist
   purely pairwise functions (`δ_1^* > 0, δ_2^* = 0`) both with and without single-site reversals,
   as well as irreducible order-2 functions (`δ_2^* > 0`). -/
theorem theorem_3_2_separation :
    (∀ (C : ℝ), 0 < C →
      (∀ (i j₁ j₂ : Fin 3), j₁ < j₂ →
        witnessDMS3x3 C ![i, j₁] < witnessDMS3x3 C ![i, j₂]) ∧
      (∀ (i₁ i₂ j : Fin 3), i₁ < i₂ →
        witnessDMS3x3 C ![i₁, j] < witnessDMS3x3 C ![i₂, j]) ∧
      BackgroundConcordant 1 (witnessDMS3x3 C) ∧
      lambdaStar (orderLeSubspace (id : (Fin 2 → Fin 3) → (Fin 2 → Fin 3)) 1)
        (witnessDMS3x3 C) (fun _ => 1) = (1 / 4 : ℝ) * C ∧
      (∃ Cyc : BalancedCycle (orderLeSubspace (id : (Fin 2 → Fin 3) → (Fin 2 → Fin 3)) 1),
        Cyc.m = 3 ∧
        (∀ r : Fin Cyc.m, (Cyc.u r, Cyc.v r) =
          if r.val = 0 then (![1, 0], ![0, 1])
          else if r.val = 1 then (![2, 1], ![1, 2])
          else (![0, 2], ![2, 0])) ∧
        cycleMargin (witnessDMS3x3 C) (fun _ => 1) Cyc = (1 / 4 : ℝ) * C)) ∧
    ((∀ (x : Fin 4 → Bool) (i : Fin 4), x i = false →
        (3 / 10 : ℝ) ≤ witnessHypercube4 (Function.update x i true) - witnessHypercube4 x) ∧
      (∀ (x : Fin 4 → Bool) (i j : Fin 4), i < j → x i = false → x j = true →
        (1 / 2 : ℝ) ≤ witnessHypercube4 (Function.update (Function.update x i true) j false) -
          witnessHypercube4 x) ∧
      lambdaStar (orderLeSubspace (id : (Fin 4 → Bool) → (Fin 4 → Bool)) 1)
        witnessHypercube4 (fun _ => 1) = (1 / 20 : ℝ) ∧
      (∃ Cyc : BalancedCycle (orderLeSubspace (id : (Fin 4 → Bool) → (Fin 4 → Bool)) 1),
        Cyc.m = 2 ∧
        (∀ r : Fin Cyc.m, (Cyc.u r, Cyc.v r) =
          if r.val = 0 then (![false, true, true, false], ![true, false, false, false])
          else (![true, false, false, true], ![false, true, true, true])) ∧
        cycleMargin witnessHypercube4 (fun _ => 1) Cyc = (1 / 20 : ℝ))) ∧
    (∃ y : (Fin 5 → Bool) → ℝ,
      BackgroundConcordant 5 y ∧
      0 < lambdaStar (orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1) y (fun _ => 1)) ∧
    ((∀ y : BinaryCube 2 → ℝ, BackgroundConcordant 1 y → deltaStar 2 y = 0) ∧
      (∃ y : BinaryCube 2 → ℝ,
        ¬ BackgroundConcordant 1 y ∧
        0 < lambdaStar (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1) y (fun _ => 1) ∧
        deltaStar 2 y = 0) ∧
      (∃ y : BinaryCube 2 → ℝ,
        BackgroundConcordant 1 y ∧
        0 < lambdaStar (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1) y (fun _ => 1) ∧
        deltaStar 2 y = 0) ∧
      (∃ y : BinaryCube 2 → ℝ, 0 < deltaStar 2 y)) :=
  theorem_3_2_separation_proof

/-- **Theorem 3(3) (Complete Double-Mutant Ball `B_2` Cycle Basis and Cross-Pair Four-Cycles).**
On the complete Hamming ball `B_2(x_0)` for `L ≥ 2` with finite alphabets `A i` (`|A i| ≥ 2`):
1. The family `{χ_{ij;ab} : i < j, a ≠ x_0 i, b ≠ x_0 j}` is linearly independent and spans
   `H_{≤ 1}(B_2)^⊥`, giving `dim H_{≤ 1}(B_2)^⊥ = ∑_{i < j} (q_i - 1)(q_j - 1)`.
2. For distinct sites `i, j, k` and mutant alleles `a ≠ x_0 i, b ≠ x_0 j, c ≠ x_0 k`,
   `χ_{ij;ab} - χ_{jk;bc} = (e_{(i:a,j:b)} + e_{(k:c)}) - (e_{(j:b,k:c)} + e_{(i:a)}) ∈ H_{≤ 1}(B_2)^⊥`.
3. Any observed subset `Ω ⊆ B_2(x_0)` inherits every `c ∈ H_{≤ 1}(B_2)^⊥` supported inside `Ω`. -/
theorem theorem_3_3_B2_basis
    {L : ℕ} (hL : 2 ≤ L) {A : Fin L → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (hA : ∀ i : Fin L, 2 ≤ Fintype.card (A i))
    (x0 : (i : Fin L) → A i) :
    let B2 := doubleMutantBall x0
    let Idx := Σ (p : { p : Fin L × Fin L // p.1 < p.2 }),
      { a : A p.1.1 // a ≠ x0 p.1.1 } × { b : A p.1.2 // b ≠ x0 p.1.2 }
    let fam : Idx → ↥B2 → ℝ := fun idx =>
      b2CycleBasisVec x0 idx.1.1.1 idx.1.1.2 idx.2.1.1 idx.2.2.1
    LinearIndependent ℝ fam ∧
    Submodule.span ℝ (Set.range fam) =
      orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) ∧
    Module.finrank ℝ
      (orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1)) =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j),
        (Fintype.card (A i) - 1) * (Fintype.card (A j) - 1) ∧
    (∀ (i j k : Fin L), i ≠ j → j ≠ k → i ≠ k →
      ∀ (a : A i) (b : A j) (c : A k), a ≠ x0 i → b ≠ x0 j → c ≠ x0 k →
        (fun x : ↥B2 => b2CycleBasisVec x0 i j a b x - b2CycleBasisVec x0 j k b c x) =
          (fun x : ↥B2 =>
            ((if x.1 = doubleMut x0 i j a b then (1 : ℝ) else 0) +
             (if x.1 = singleMut x0 k c then 1 else 0)) -
            ((if x.1 = doubleMut x0 j k b c then 1 else 0) +
             (if x.1 = singleMut x0 i a then 1 else 0))) ∧
        (fun x : ↥B2 => b2CycleBasisVec x0 i j a b x - b2CycleBasisVec x0 j k b c x) ∈
          orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1)) ∧
    (∀ (Ω : Finset ((i : Fin L) → A i)) (hΩ : Ω ⊆ B2)
        (c : ↥B2 → ℝ),
        c ∈ orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) →
        (∀ x : ↥B2, x.1 ∉ Ω → c x = 0) →
        (fun x : ↥Ω => c ⟨x.1, hΩ x.2⟩) ∈
          orthogonalComplement (orderLeSubspace (Subtype.val : ↥Ω → (i : Fin L) → A i) 1)) :=
  theorem_3_3_B2_basis_proof hL hA x0

/-! ## Theorem 4: Composite-Null Gaussian Validity and Sharp Minimax Detection Rate -/

/-- **Theorem 4(1) (Exact Finite-Sample Intersection-Union Validity and Bonferroni Bound).**
Under `Y(x) = μ(x) + ε_x` with independent `ε_x ~ N(0, σ_x^2)` (`σ_x > 0`), for any fixed
order-`k` balanced cycle `C` with `C.u r ≠ C.v r`, any `φ ∈ H_{≤ k}(Ω)`, any `g ∈ G_nd`, and
any `z ∈ ℝ`:
1. `P_{g ∘ φ}(Z_Scott(C; Y) ≥ z) ≤ 1 - Φ(z)`.
2. For `M` fixed order-`k` balanced cycles `C_1, ..., C_M` (`(C_j).u r ≠ (C_j).v r`),
   `P_{g ∘ φ}(∃ j, Z_Scott(C_j; Y) ≥ z) ≤ M * (1 - Φ(z))`. -/
theorem theorem_4_1_gaussian_validity
    {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (embed : Ω → (i : Fin L) → A i) (k : ℕ)
    (σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x)
    (φ : Ω → ℝ) (hφ : φ ∈ orderLeSubspace embed k)
    (g : ℝ → ℝ) (hg : Monotone g) (z : ℝ) :
    (∀ (C : BalancedCycle (orderLeSubspace embed k)), (∀ r : Fin C.m, C.u r ≠ C.v r) →
      (gaussianProductMeasure (g ∘ φ) σ).real { Y : Ω → ℝ | z ≤ zScott C σ Y } ≤
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici z)) ∧
    (∀ (M : ℕ) (Cs : Fin M → BalancedCycle (orderLeSubspace embed k)),
      (∀ (j : Fin M) (r : Fin (Cs j).m), (Cs j).u r ≠ (Cs j).v r) →
      (gaussianProductMeasure (g ∘ φ) σ).real
          { Y : Ω → ℝ | ∃ j : Fin M, z ≤ zScott (Cs j) σ Y } ≤
        (M : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici z)) :=
  theorem_4_1_gaussian_validity_proof embed k σ hσ φ hφ g hg z

/-- **Theorem 4(2) (Sharp Minimax Testing Separation Rate `Δ^* ≍_{k,α,β} σ √(log(M + 1))`).**
Given `k ≥ 1` and error levels `α, β ∈ (0, 1/2)` with `α + β < 1`, there exist positive constants
`0 < c_lo ≤ C_hi` (depending only on `k, α, β`) such that for every `M ≥ 1` and every `σ > 0`:
1. (Upper bound): For all `Δ ≥ C_hi * σ * √(log(M + 1))`, there exists a measurable rejection
   region `R` with Type-I error `≤ α` over the composite null `DisjointCubesNull M k` and Type-II
   error `≤ β` over all `μ` with `∃ j, Δ ≤ δ_k^*(μ_j)`.
2. (Lower bound): For all `0 ≤ Δ ≤ c_lo * σ * √(log(M + 1))`, no measurable rejection region `R`
   with Type-I error `≤ α` at `μ = 0` (hence in particular on any composite null containing `0`,
   such as the global null `H_{0,k}` or `DisjointCubesNull M k`) achieves Type-II error `≤ β` over
   all `μ` with `∃ j, Δ ≤ δ_k^*(μ_j)`. -/
theorem theorem_4_2_minimax_rate
    (k : ℕ) (hk : 1 ≤ k) (α β : ℝ)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ0 : 0 < β) (hβ : β < 1 / 2) (hαβ : α + β < 1) :
    ∃ (c_lo C_hi : ℝ), 0 < c_lo ∧ c_lo ≤ C_hi ∧
      (∀ (M : ℕ), 1 ≤ M → ∀ (σ Δ : ℝ), 0 < σ →
        C_hi * σ * Real.sqrt (Real.log ((M : ℝ) + 1)) ≤ Δ →
        ∃ (R : Set ((Fin M × BinaryCube k) → ℝ)), MeasurableSet R ∧
          (∀ μ : (Fin M × BinaryCube k) → ℝ, DisjointCubesNull M k μ →
            (gaussianProductMeasure μ (fun _ => σ)).real R ≤ α) ∧
          (∀ μ : (Fin M × BinaryCube k) → ℝ,
            (∃ j : Fin M, Δ ≤ deltaStar k (fun x => μ (j, x))) →
            (gaussianProductMeasure μ (fun _ => σ)).real Rᶜ ≤ β)) ∧
      (∀ (M : ℕ), 1 ≤ M → ∀ (σ Δ : ℝ), 0 < σ → 0 ≤ Δ →
        Δ ≤ c_lo * σ * Real.sqrt (Real.log ((M : ℝ) + 1)) →
        ∀ (R : Set ((Fin M × BinaryCube k) → ℝ)), MeasurableSet R →
          (gaussianProductMeasure (0 : (Fin M × BinaryCube k) → ℝ) (fun _ => σ)).real R ≤ α →
          ∃ μ : (Fin M × BinaryCube k) → ℝ,
            (∃ j : Fin M, Δ ≤ deltaStar k (fun x => μ (j, x))) ∧
            β < (gaussianProductMeasure μ (fun _ => σ)).real Rᶜ) :=
  theorem_4_2_minimax_rate_proof k hk α β hα0 hα hβ0 hβ hαβ

/-! ## Theorem 5: Fixed-Score Monotone-Calibration Lower Bound -/

/-- **Theorem 5 (Monotone-Calibration Lower Bound).**
Let `sFM : Ω → ℝ` be any fixed sequence-to-score predictor, `y, σ : Ω → ℝ` with `∀ x, 0 < σ x`:
1. For any order-`k` balanced cycle `C` with `cycleMargin y σ C > 0`, if
   `min_r (sFM (C.v r) - sFM (C.u r)) ≤ 0`, then every non-decreasing calibration head `h ∈ G_nd`
   obeys `max_x |y(x) - h(sFM(x))| / σ_x ≥ cycleMargin y σ C`.
2. Whenever `δ_k^*(sFM) = 0` on `Ω`, every monotone (non-decreasing or non-increasing)
   calibration head `h` obeys `max_x |y(x) - h(sFM(x))| / σ_x ≥ λ_k^*(y, σ)`. -/
theorem theorem_5_monotone_calibration
    {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (embed : Ω → (i : Fin L) → A i) (k : ℕ)
    (y σ sFM : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) :
    (∀ (C : BalancedCycle (orderLeSubspace embed k)),
      0 < cycleMargin y σ C →
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm))
        (fun r : Fin C.m => sFM (C.v r) - sFM (C.u r)) ≤ 0) →
      ∀ (h : ℝ → ℝ), Monotone h →
        cycleMargin y σ C ≤ maxNormErr y σ (h ∘ sFM)) ∧
    (lambdaStar (orderLeSubspace embed k) sFM (fun _ => 1) = 0 →
      ∀ (h : ℝ → ℝ), (Monotone h ∨ Antitone h) →
        lambdaStar (orderLeSubspace embed k) y σ ≤ maxNormErr y σ (h ∘ sFM)) :=
  theorem_5_monotone_calibration_proof embed k y σ sFM hσ

end EpistasisDuality
