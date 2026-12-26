-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Core Definitions for Weighted-Minimax Epistasis Duality

All 39 definitions referenced by the 12 formal theorem statements live in this single file and
appear verbatim in `RegistryChallenge.lean`.
-/

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators

/-! ## 1. Sequence Spaces, Order-≤ k Subspaces, and Orthogonality -/

/-- Functions on `Ω` (embedded into the finite product sequence space `∏ i : Fin L, A i`)
that depend only on coordinates in `S : Finset (Fin L)`. -/
def coordSubspace {L : ℕ} {A : Fin L → Type*} {Ω : Type*}
    (embed : Ω → (i : Fin L) → A i) (S : Finset (Fin L)) : Submodule ℝ (Ω → ℝ) where
  carrier := { φ : Ω → ℝ | ∀ x y : Ω, (∀ i ∈ S, embed x i = embed y i) → φ x = φ y }
  add_mem' := fun {_φ₁ _φ₂} h₁ h₂ x y hxy =>
    congrArg₂ (· + ·) (h₁ x y hxy) (h₂ x y hxy)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c {_φ} hφ x y hxy =>
    congrArg (c * ·) (hφ x y hxy)

/-- The order-`≤ k` scalar latent subspace `H_{≤ k}(Ω)` of sums of functions depending on at most
`k` sequence sites. -/
def orderLeSubspace {L : ℕ} {A : Fin L → Type*} {Ω : Type*}
    (embed : Ω → (i : Fin L) → A i) (k : ℕ) : Submodule ℝ (Ω → ℝ) :=
  ⨆ (S : Finset (Fin L)) (_ : S.card ≤ k), coordSubspace embed S

/-- The Euclidean orthogonal complement `V^⊥` inside `Ω → ℝ`. -/
def orthogonalComplement {Ω : Type*} [Fintype Ω] (V : Submodule ℝ (Ω → ℝ)) :
    Submodule ℝ (Ω → ℝ) where
  carrier := { c : Ω → ℝ | ∀ φ : Ω → ℝ, φ ∈ V → ∑ x : Ω, c x * φ x = 0 }
  add_mem' := fun {c₁ c₂} h₁ h₂ φ hφ =>
    Eq.trans
      (Finset.sum_congr rfl fun x _ => add_mul (c₁ x) (c₂ x) (φ x))
      (Eq.trans (Finset.sum_add_distrib)
        (Eq.trans (congrArg₂ (· + ·) (h₁ φ hφ) (h₂ φ hφ)) (add_zero 0)))
  zero_mem' := fun φ _ =>
    Eq.trans (Finset.sum_congr rfl fun x _ => zero_mul (φ x)) Finset.sum_const_zero
  smul_mem' := fun a {c} hc φ hφ =>
    Eq.trans
      (Finset.sum_congr rfl fun x _ => mul_assoc a (c x) (φ x))
      (Eq.trans (Finset.mul_sum Finset.univ (fun x => c x * φ x) a).symm
        (Eq.trans (congrArg (a * ·) (hc φ hφ)) (mul_zero a)))

/-- A subspace `V ⊆ ℝ^Ω` admits a rational basis if it is spanned by a linearly independent
finite family of rational-valued vectors. -/
def HasRationalBasis {Ω : Type*} [Fintype Ω] (V : Submodule ℝ (Ω → ℝ)) : Prop :=
  ∃ (m : ℕ) (b : Fin m → Ω → ℚ),
    LinearIndependent ℝ (fun (i : Fin m) (x : Ω) => (b i x : ℝ)) ∧
    V = Submodule.span ℝ (Set.range (fun (i : Fin m) (x : Ω) => (b i x : ℝ)))

/-! ## 2. Normalized Worst-Case Residuals and V-Balanced Cycles -/

/-- Normalized worst-case residual `max_{x ∈ Ω} |y(x) - f(x)| / σ_x`. -/
def maxNormErr {Ω : Type*} [Fintype Ω] [Nonempty Ω] (y σ f : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Ω => |y x - f x| / σ x)

/-- Set of normalized residuals achievable by `g ∘ φ` with `φ ∈ V` and `g` non-decreasing. -/
def achievableResiduals {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (y σ : Ω → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (φ : Ω → ℝ) (g : ℝ → ℝ), φ ∈ V ∧ Monotone g ∧ r = maxNormErr y σ (g ∘ φ) }

/-- Set of normalized residuals achievable by `g ∘ φ` with `φ ∈ V` and `g` strictly increasing. -/
def achievableStrictResiduals {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (y σ : Ω → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (φ : Ω → ℝ) (g : ℝ → ℝ), φ ∈ V ∧ StrictMono g ∧ r = maxNormErr y σ (g ∘ φ) }

/-- Exact weighted minimax distortion `λ_V^*(y, σ)` over non-decreasing links `g ∈ G_nd`. -/
def lambdaStar {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (y σ : Ω → ℝ) : ℝ :=
  sInf (achievableResiduals V y σ)

/-- Infimum normalized distortion over strictly increasing links `g ∈ G_si`. -/
def lambdaStarStrict {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (y σ : Ω → ℝ) : ℝ :=
  sInf (achievableStrictResiduals V y σ)

/-- A `V`-balanced cycle `C = {(u_r, v_r, w_r)}_{r=1}^m` (Definition 2.1): `m ≥ 1`, `w_r > 0`,
and `∑_r w_r (e_{v_r} - e_{u_r}) ∈ V^⊥`. -/
structure BalancedCycle {Ω : Type*} [Fintype Ω] (V : Submodule ℝ (Ω → ℝ)) where
  m : ℕ
  hm : 0 < m
  u : Fin m → Ω
  v : Fin m → Ω
  w : Fin m → ℝ
  hw : ∀ r : Fin m, 0 < w r
  hbal : ∀ φ : Ω → ℝ, φ ∈ V → ∑ r : Fin m, w r * (φ (v r) - φ (u r)) = 0

/-- Bottleneck separation `min_{1 ≤ r ≤ m} (y(v_r) - y(u_r)) / (σ_{v_r} + σ_{u_r})` of a cycle. -/
def cycleMargin {Ω : Type*} [Fintype Ω] {V : Submodule ℝ (Ω → ℝ)}
    (y σ : Ω → ℝ) (C : BalancedCycle V) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm))
    (fun r : Fin C.m => (y (C.v r) - y (C.u r)) / (σ (C.v r) + σ (C.u r)))

/-- Dual supremum `max {0, sup_{C V-balanced} cycleMargin y σ C}`. -/
def dualCycleSup {Ω : Type*} [Fintype Ω]
    (V : Submodule ℝ (Ω → ℝ)) (y σ : Ω → ℝ) : ℝ :=
  max 0 (sSup { b : ℝ | ∃ C : BalancedCycle V, b = cycleMargin y σ C })

/-! ## 3. Interval-Order LP Collapse (Theorem 1B) -/

/-- Directed edge set `E_λ = {(u, v) : y(u) + λ σ_u < y(v) - λ σ_v}`. -/
def edgeSet {Ω : Type*} (y σ : Ω → ℝ) (lam : ℝ) (u v : Ω) : Prop :=
  y u + lam * σ u < y v - lam * σ v

/-- Predecessor index `p(v) = |{ j : B_j < y(v) - λ σ_v }| ∈ {0, ..., m}` for sorted distinct
upper endpoints `B : Fin m → ℝ`. `p(v) = 0` iff `y(v) - λ σ_v ≤ B_0`. -/
def predIdx {Ω : Type*} {m : ℕ} [DecidableRel (fun a b : ℝ => a < b)]
    (B : Fin m → ℝ) (y σ : Ω → ℝ) (lam : ℝ) (v : Ω) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => B j < y v - lam * σ v)).card

/-- Collapsed primal LP system (2.2) of Theorem 1B(1). -/
def PrimalCollapseFeasible {Ω : Type*} [Fintype Ω]
    (V : Submodule ℝ (Ω → ℝ)) {m : ℕ}
    (jIdx : Ω → Fin m) (pIdx : Ω → ℕ) : Prop :=
  ∃ (φ : Ω → ℝ) (M : Fin m → ℝ),
    φ ∈ V ∧
    (∀ (j : Fin m) (hj : j.val + 1 < m), M j ≤ M ⟨j.val + 1, hj⟩) ∧
    (∀ u : Ω, φ u ≤ M (jIdx u)) ∧
    (∀ (v : Ω) (j : Fin m), pIdx v = j.val + 1 → M j + 1 ≤ φ v)

/-- Dual flow balance system (2.3) of Theorem 1B(2). -/
def DualFlowFeasible {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : Submodule ℝ (Ω → ℝ)) {m : ℕ}
    (jIdx : Ω → Fin m) (pIdx : Ω → ℕ)
    (α β : Ω → ℝ) (f : Fin (m + 1) → ℝ) : Prop :=
  (∀ u : Ω, 0 ≤ α u) ∧
  (∀ v : Ω, 0 ≤ β v) ∧
  (∀ j : Fin (m + 1), 0 ≤ f j) ∧
  f 0 = 0 ∧
  f ⟨m, Nat.lt_succ_self m⟩ = 0 ∧
  (∀ v : Ω, pIdx v = 0 → β v = 0) ∧
  (∑ v : Ω, β v = 1) ∧
  (∀ φ : Ω → ℝ, φ ∈ V → ∑ x : Ω, (β x - α x) * φ x = 0) ∧
  (∀ j : Fin m,
    (∑ u ∈ Finset.univ.filter (fun u : Ω => jIdx u = j), α u) + f j.castSucc =
    (∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v = j.val + 1), β v) + f j.succ)

/-! ## 4. Binary Cubes and Parity Bottleneck Matching (Theorem 2) -/

/-- The `(k + 1)`-site binary hypercube `{0, 1}^{k+1}`. -/
abbrev BinaryCube (k : ℕ) : Type := Fin (k + 1) → Bool

/-- Hamming weight of a binary sequence. -/
def hammingWeight {L : ℕ} (x : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => x i = true)).card

/-- Even-parity vertices `E ⊆ {0, 1}^{k+1}`. -/
abbrev EvenCube (k : ℕ) : Type := { x : BinaryCube k // Even (hammingWeight x) }

/-- Odd-parity vertices `O ⊆ {0, 1}^{k+1}`. -/
abbrev OddCube (k : ℕ) : Type := { x : BinaryCube k // Odd (hammingWeight x) }

/-- Unweighted order-`≤ k` distortion `δ_k^*(y) := λ_k^*(y, 1)` on `{0, 1}^{k+1}`. -/
def deltaStar (k : ℕ) (y : BinaryCube k → ℝ) : ℝ :=
  lambdaStar (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) y (fun _ => 1)

/-- Bottleneck margin of a parity bijection `π : E ≃ O` in the forward (`E → O`) direction. -/
def matchingForwardMargin (k : ℕ) (y σ : BinaryCube k → ℝ) (π : EvenCube k ≃ OddCube k) : ℝ :=
  sInf (Set.range (fun u : EvenCube k => (y (π u).1 - y u.1) / (σ (π u).1 + σ u.1)))

/-- Bottleneck margin of a parity bijection `π : E ≃ O` in the backward (`O → E`) direction. -/
def matchingBackwardMargin (k : ℕ) (y σ : BinaryCube k → ℝ) (π : EvenCube k ≃ OddCube k) : ℝ :=
  sInf (Set.range (fun u : EvenCube k => (y u.1 - y (π u).1) / (σ (π u).1 + σ u.1)))

/-- Right-hand side of the parity bottleneck matching formula (2.4) in Theorem 2(1). -/
def parityBottleneckRHS (k : ℕ) (y σ : BinaryCube k → ℝ) : ℝ :=
  max 0 (max
    (sSup (Set.range (matchingForwardMargin k y σ)))
    (sSup (Set.range (matchingBackwardMargin k y σ))))

/-- `uSort : Fin (2^k) → ℝ` is the non-decreasing order-statistic vector of `y` on `EvenCube k`. -/
def IsEvenOrderStats (k : ℕ) (y : BinaryCube k → ℝ) (uSort : Fin (2 ^ k) → ℝ) : Prop :=
  Monotone uSort ∧ ∃ e : Fin (2 ^ k) ≃ EvenCube k, ∀ r : Fin (2 ^ k), uSort r = y (e r).1

/-- `vSort : Fin (2^k) → ℝ` is the non-decreasing order-statistic vector of `y` on `OddCube k`. -/
def IsOddOrderStats (k : ℕ) (y : BinaryCube k → ℝ) (vSort : Fin (2 ^ k) → ℝ) : Prop :=
  Monotone vSort ∧ ∃ e : Fin (2 ^ k) ≃ OddCube k, ∀ r : Fin (2 ^ k), vSort r = y (e r).1

/-! ## 5. Background Concordance and Double-Mutant Ball `B_2` (Theorem 3) -/

/-- Substitute alleles `a` on site subset `S` into background `z`. -/
def patchAt {L : ℕ} {A : Fin L → Type*} (S : Finset (Fin L))
    (a z : (i : Fin L) → A i) : (i : Fin L) → A i :=
  fun i => if i ∈ S then a i else z i

/-- Background `m`-site rank concordance: no subset `S` of size `≤ m` and allele pair `a, b`
reverses strict rank order across two backgrounds `z, z'`. -/
def BackgroundConcordant {L : ℕ} {A : Fin L → Type*} (m : ℕ)
    (y : ((i : Fin L) → A i) → ℝ) : Prop :=
  ∀ (S : Finset (Fin L)), S.card ≤ m →
  ∀ (a b z z' : (i : Fin L) → A i),
    ¬ (y (patchAt S a z) < y (patchAt S b z) ∧ y (patchAt S b z') < y (patchAt S a z'))

/-- Concrete binary `L = 3` witness from Theorem 3(1). -/
def witnessThm3_1 (x : Fin 3 → Bool) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => 0
  | true,  false, false => 1
  | false, true,  false => 2
  | false, false, true  => 3
  | false, true,  true  => 4
  | true,  false, true  => 5
  | true,  true,  false => 6
  | true,  true,  true  => 7

/-- Concrete `3 × 3` DMS matrix `Y(C)` from Theorem 3(2). -/
def witnessDMS3x3 (C : ℝ) (x : Fin 2 → Fin 3) : ℝ :=
  C * match x 0, x 1 with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 2
      | ⟨0, _⟩, ⟨2, _⟩ => 4
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 4.2
      | ⟨1, _⟩, ⟨2, _⟩ => 7
      | ⟨2, _⟩, ⟨0, _⟩ => 4.5
      | ⟨2, _⟩, ⟨1, _⟩ => 6
      | ⟨2, _⟩, ⟨2, _⟩ => 8

/-- Concrete `{0, 1}^4` witness from Theorem 3(2). -/
def witnessHypercube4 (x : Fin 4 → Bool) : ℝ :=
  let base : ℝ :=
    (if x 0 then 3 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 1 else 0) + (if x 3 then 0.4 else 0)
  match x 0, x 1, x 2, x 3 with
  | true,  false, false, false => 3.05
  | false, true,  true,  false => 2.95
  | false, true,  true,  true  => 3.45
  | true,  false, false, true  => 3.35
  | _,     _,     _,     _     => base

/-- Hamming distance between two sequences of length `L`. -/
def hammingDist {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    (x y : (i : Fin L) → A i) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => x i ≠ y i)).card

/-- Complete double-mutant Hamming ball `B_2(x_0) = {x : d_H(x, x_0) ≤ 2}`. -/
def doubleMutantBall {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (x0 : (i : Fin L) → A i) : Finset ((i : Fin L) → A i) :=
  Finset.univ.filter (fun x => hammingDist x x0 ≤ 2)

/-- Single mutant `(i : a)` relative to reference `x_0`. -/
def singleMut {L : ℕ} {A : Fin L → Type*} (x0 : (i : Fin L) → A i)
    (i : Fin L) (a : A i) : (j : Fin L) → A j :=
  Function.update x0 i a

/-- Double mutant `(i : a, j : b)` relative to reference `x_0`. -/
def doubleMut {L : ℕ} {A : Fin L → Type*} (x0 : (i : Fin L) → A i)
    (i j : Fin L) (a : A i) (b : A j) : (k : Fin L) → A k :=
  Function.update (Function.update x0 i a) j b

/-- Double-mutant basis vector `χ_{ij;ab} = e_{(i:a,j:b)} - e_{(i:a)} - e_{(j:b)} + e_{x_0}`
on `B_2(x_0)`. -/
def b2CycleBasisVec {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (x0 : (i : Fin L) → A i) (i j : Fin L) (a : A i) (b : A j)
    (x : ↥(doubleMutantBall x0)) : ℝ :=
  (if x.1 = doubleMut x0 i j a b then 1 else 0) -
  (if x.1 = singleMut x0 i a then 1 else 0) -
  (if x.1 = singleMut x0 j b then 1 else 0) +
  (if x.1 = x0 then 1 else 0)

/-! ## 6. Gaussian Model, Scott Z-Statistic, and Composite Null (Theorem 4) -/

/-- Product Gaussian measure `∏_{x ∈ Ω} N(μ(x), σ_x^2)` on `Ω → ℝ`. -/
def gaussianProductMeasure {Ω : Type*} [Fintype Ω] (μ σ : Ω → ℝ) :
    MeasureTheory.Measure (Ω → ℝ) :=
  MeasureTheory.Measure.pi (fun x : Ω =>
    ProbabilityTheory.gaussianReal (μ x) ⟨(σ x) ^ 2, sq_nonneg (σ x)⟩)

/-- Scott bottleneck Z-statistic `Z_Scott(C; Y) = min_r (Y(v_r) - Y(u_r)) / √(σ_{v_r}^2 + σ_{u_r}^2)`. -/
def zScott {Ω : Type*} [Fintype Ω] {V : Submodule ℝ (Ω → ℝ)}
    (C : BalancedCycle V) (σ Y : Ω → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm))
    (fun r : Fin C.m =>
      (Y (C.v r) - Y (C.u r)) / Real.sqrt ((σ (C.v r)) ^ 2 + (σ (C.u r)) ^ 2))

/-- Composite null `H_{0,k}` on `M` disjoint binary `(k + 1)`-cubes: on every cube `j`,
`μ(j, ·) = g_j ∘ φ_j` for some `φ_j ∈ H_{≤ k}` and non-decreasing `g_j`. -/
def DisjointCubesNull (M k : ℕ) (μ : (Fin M × BinaryCube k) → ℝ) : Prop :=
  ∀ j : Fin M, ∃ (φ : BinaryCube k → ℝ) (g : ℝ → ℝ),
    φ ∈ orderLeSubspace (id : BinaryCube k → BinaryCube k) k ∧
    Monotone g ∧
    ∀ x : BinaryCube k, μ (j, x) = g (φ x)

end EpistasisDuality
