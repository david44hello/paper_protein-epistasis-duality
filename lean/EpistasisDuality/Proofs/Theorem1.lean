-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EpistasisDuality.Defs.Core
public import EpistasisDuality.Proofs.Farkas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators Matrix

/-! ## Helper Lemmas for Theorem 1 and Theorem 5 -/

lemma maxNormErr_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (y σ f : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) :
    0 ≤ maxNormErr y σ f := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hle : |y x₀ - f x₀| / σ x₀ ≤ maxNormErr y σ f :=
    Finset.le_sup' (f := fun x : Ω => |y x - f x| / σ x) (Finset.mem_univ x₀)
  exact le_trans (div_nonneg (abs_nonneg _) (hσ x₀).le) hle

lemma maxNormErr_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (y σ f : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) (lam : ℝ) :
    maxNormErr y σ f ≤ lam ↔ ∀ x : Ω, |y x - f x| ≤ lam * σ x := by
  unfold maxNormErr
  rw [Finset.sup'_le_iff]
  constructor
  · intro h x
    exact (div_le_iff₀ (hσ x)).mp (h x (Finset.mem_univ x))
  · intro h x _
    exact (div_le_iff₀ (hσ x)).mpr (h x)

lemma le_maxNormErr_of_le_at {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (y σ f : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) {u v : Ω} (hf : f v ≤ f u) :
    (y v - y u) / (σ v + σ u) ≤ maxNormErr y σ f := by
  set M := maxNormErr y σ f
  have hM : ∀ x : Ω, |y x - f x| ≤ M * σ x := (maxNormErr_le_iff y σ f hσ M).mp le_rfl
  have hu := (abs_le.mp (hM u)).1
  have hv := (abs_le.mp (hM v)).2
  have hden : 0 < σ v + σ u := add_pos (hσ v) (hσ u)
  rw [div_le_iff₀ hden]
  linarith

/-- Weak duality: every `V`-balanced cycle lower-bounds `maxNormErr y σ (g ∘ φ)`. -/
theorem cycleMargin_le_maxNormErr {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {V : Submodule ℝ (Ω → ℝ)} (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x)
    {φ : Ω → ℝ} (hφ : φ ∈ V) {g : ℝ → ℝ} (hg : Monotone g) (C : BalancedCycle V) :
    cycleMargin y σ C ≤ maxNormErr y σ (g ∘ φ) := by
  have hne : (Finset.univ : Finset (Fin C.m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
  have hex : ∃ r : Fin C.m, φ (C.v r) ≤ φ (C.u r) := by
    by_contra hall
    push Not at hall
    have hpos : 0 < ∑ r : Fin C.m, C.w r * (φ (C.v r) - φ (C.u r)) :=
      Finset.sum_pos (fun r _ => mul_pos (C.hw r) (sub_pos.mpr (hall r))) hne
    linarith [C.hbal φ hφ]
  obtain ⟨r₀, hr₀⟩ := hex
  have hinf : cycleMargin y σ C ≤ (y (C.v r₀) - y (C.u r₀)) / (σ (C.v r₀) + σ (C.u r₀)) :=
    Finset.inf'_le (f := fun r : Fin C.m => (y (C.v r) - y (C.u r)) / (σ (C.v r) + σ (C.u r)))
      (Finset.mem_univ r₀)
  exact le_trans hinf (le_maxNormErr_of_le_at y σ (g ∘ φ) hσ (hg hr₀))

/-- Envelope construction: if `φ` strictly orders every edge in `E_λ` (`λ ≥ 0`), then there exists
a non-decreasing link `g` with `maxNormErr y σ (g ∘ φ) ≤ λ`. -/
theorem exists_monotone_of_edge_order {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) (lam : ℝ) (φ : Ω → ℝ)
    (hord : ∀ u v : Ω, edgeSet y σ lam u v → φ u < φ v) :
    ∃ g : ℝ → ℝ, Monotone g ∧ maxNormErr y σ (g ∘ φ) ≤ lam := by
  classical
  let tMin : ℝ := Finset.univ.inf' Finset.univ_nonempty φ
  let tMax : ℝ := Finset.univ.sup' Finset.univ_nonempty φ
  let clamp : ℝ → ℝ := fun t => max tMin (min tMax t)
  have hclamp_mono : Monotone clamp := fun a b hab =>
    max_le_max_left tMin (min_le_min_left tMax hab)
  have hmin_le : ∀ x : Ω, tMin ≤ φ x := fun x => Finset.inf'_le φ (Finset.mem_univ x)
  have hle_max : ∀ x : Ω, φ x ≤ tMax := fun x => Finset.le_sup' φ (Finset.mem_univ x)
  have hclamp_eq : ∀ x : Ω, clamp (φ x) = φ x := fun x => by
    dsimp [clamp]
    rw [min_eq_right (hle_max x), max_eq_right (hmin_le x)]
  have hL_ne : ∀ t : ℝ, (Finset.univ.filter (fun x : Ω => φ x ≤ clamp t)).Nonempty := by
    intro t
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
    refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, ?_⟩⟩
    change φ x₀ ≤ max tMin (min tMax t)
    rw [← hx₀]
    exact le_max_left _ _
  have hU_ne : ∀ t : ℝ, (Finset.univ.filter (fun x : Ω => clamp t ≤ φ x)).Nonempty := by
    intro t
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
    refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, ?_⟩⟩
    change max tMin (min tMax t) ≤ φ x₀
    rw [← hx₀]
    refine max_le ?_ (min_le_left _ _)
    obtain ⟨x₁⟩ := ‹Nonempty Ω›
    exact le_trans (hmin_le x₁) (hle_max x₁)
  let L : ℝ → ℝ := fun t =>
    (Finset.univ.filter (fun x : Ω => φ x ≤ clamp t)).sup' (hL_ne t) (fun x => y x - lam * σ x)
  let U : ℝ → ℝ := fun t =>
    (Finset.univ.filter (fun x : Ω => clamp t ≤ φ x)).inf' (hU_ne t) (fun x => y x + lam * σ x)
  have hL_mono : Monotone L := by
    intro a b hab
    refine Finset.sup'_le (hL_ne a) _ fun x hx => ?_
    have hx' : x ∈ Finset.univ.filter (fun x : Ω => φ x ≤ clamp b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans (Finset.mem_filter.mp hx).2 (hclamp_mono hab)⟩
    exact Finset.le_sup' (fun x => y x - lam * σ x) hx'
  have hU_mono : Monotone U := by
    intro a b hab
    refine Finset.le_inf' (hU_ne b) _ fun x hx => ?_
    have hx' : x ∈ Finset.univ.filter (fun x : Ω => clamp a ≤ φ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans (hclamp_mono hab) (Finset.mem_filter.mp hx).2⟩
    exact Finset.inf'_le (fun x => y x + lam * σ x) hx'
  have hLU : ∀ t : ℝ, L t ≤ U t := by
    intro t
    refine Finset.sup'_le (hL_ne t) _ fun x hx => Finset.le_inf' (hU_ne t) _ fun x' hx' => ?_
    have hφle : φ x ≤ φ x' := le_trans (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
    by_contra hlt
    push Not at hlt
    have hedge : edgeSet y σ lam x' x := hlt
    linarith [hord x' x hedge]
  let g : ℝ → ℝ := fun t => (L t + U t) / 2
  refine ⟨g, fun a b hab => by dsimp [g]; linarith [hL_mono hab, hU_mono hab], ?_⟩
  rw [maxNormErr_le_iff y σ (g ∘ φ) hσ lam]
  intro x
  have hxL : x ∈ Finset.univ.filter (fun z : Ω => φ z ≤ clamp (φ x)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hclamp_eq x]⟩
  have hxU : x ∈ Finset.univ.filter (fun z : Ω => clamp (φ x) ≤ φ z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hclamp_eq x]⟩
  have h1 : y x - lam * σ x ≤ L (φ x) := Finset.le_sup' (fun z => y z - lam * σ z) hxL
  have h2 : U (φ x) ≤ y x + lam * σ x := Finset.inf'_le (fun z => y z + lam * σ z) hxU
  have h3 : L (φ x) ≤ U (φ x) := hLU (φ x)
  rw [abs_le]
  change -(lam * σ x) ≤ y x - (L (φ x) + U (φ x)) / 2 ∧
    y x - (L (φ x) + U (φ x)) / 2 ≤ lam * σ x
  constructor <;> linarith

/-- Gordan alternative for `E_λ`: there is no `φ ∈ V` strictly increasing on `E_λ` iff
there is a `V`-balanced cycle supported inside `E_λ`. -/
theorem no_edge_order_iff_exists_cycle_in_edgeSet
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : Submodule ℝ (Ω → ℝ)) (y σ : Ω → ℝ) (lam : ℝ) :
    (¬ ∃ φ : Ω → ℝ, φ ∈ V ∧ ∀ u v : Ω, edgeSet y σ lam u v → φ u < φ v) ↔
      ∃ C : BalancedCycle V, ∀ r : Fin C.m, edgeSet y σ lam (C.u r) (C.v r) := by
  classical
  let E := { e : Ω × Ω // edgeSet y σ lam e.1 e.2 }
  let b := Module.finBasis ℝ V
  let d := Module.finrank ℝ V
  let A : Matrix E (Fin d) ℝ := Matrix.of fun e j => (b j : Ω → ℝ) e.1.2 - (b j : Ω → ℝ) e.1.1
  have hprimal : (∃ φ : Ω → ℝ, φ ∈ V ∧ ∀ u v : Ω, edgeSet y σ lam u v → φ u < φ v) ↔
      (∃ θ : Fin d → ℝ, ∀ e : E, 0 < (A *ᵥ θ) e) := by
    constructor
    · rintro ⟨φ, hφ, hord⟩
      let θ : Fin d → ℝ := b.repr ⟨φ, hφ⟩
      refine ⟨θ, fun e => ?_⟩
      have hφ_eq : φ = ∑ j : Fin d, θ j • (b j : Ω → ℝ) := by
        conv_lhs => rw [show φ = (⟨φ, hφ⟩ : V).1 from rfl, ← b.sum_repr ⟨φ, hφ⟩]
        rw [AddSubmonoidClass.coe_finsetSum]; rfl
      have hmul : (A *ᵥ θ) e = φ e.1.2 - φ e.1.1 := by
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
        rw [hφ_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      exact sub_pos.mpr (hord e.1.1 e.1.2 e.2)
    · rintro ⟨θ, hθ⟩
      let φ : Ω → ℝ := ∑ j : Fin d, θ j • (b j : Ω → ℝ)
      refine ⟨φ, Submodule.sum_mem V (fun j _ => V.smul_mem (θ j) (b j).2), fun u v huv => ?_⟩
      have hpos := hθ ⟨(u, v), huv⟩
      have hmul : (A *ᵥ θ) ⟨(u, v), huv⟩ = φ v - φ u := by
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, φ, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
  rw [hprimal, Farkas.gordan_alternative A]
  constructor
  · rintro ⟨w, hw0, hwsum, hATw⟩
    let S : Finset E := Finset.univ.filter (fun e : E => 0 < w e)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ e : E, w e = 0 := fun e => by
        have hnot : ¬ (0 < w e) := fun hpos => by
          have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩
          rw [hempty] at this
          exact Finset.notMem_empty e this
        linarith [hw0 e]
      have : ∑ e : E, w e = 0 := Finset.sum_eq_zero (fun e _ => hzero e)
      linarith
    let eqv : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨{
      m := S.card
      hm := Finset.card_pos.mpr hSne
      u := fun r => (eqv r).1.1.1
      v := fun r => (eqv r).1.1.2
      w := fun r => w (eqv r).1
      hw := fun r => (Finset.mem_filter.mp (eqv r).2).2
      hbal := fun φ hφ => ?_
    }, fun r => (eqv r).1.2⟩
    have hsum_eq : ∑ r : Fin S.card, w (eqv r).1 * (φ (eqv r).1.1.2 - φ (eqv r).1.1.1) =
        ∑ e : E, w e * (φ e.1.2 - φ e.1.1) := by
      rw [Equiv.sum_comp eqv (fun s : S => w s.1 * (φ s.1.1.2 - φ s.1.1.1))]
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun e : E => w e * (φ e.1.2 - φ e.1.1))]
      refine Finset.sum_subset (Finset.subset_univ S) fun e _ he => ?_
      have hnot : ¬ (0 < w e) := fun hpos => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩)
      have hwe : w e = 0 := le_antisymm (le_of_not_gt hnot) (hw0 e)
      simp [hwe]
    rw [hsum_eq]
    have hφ_eq : φ = ∑ j : Fin d, (b.repr ⟨φ, hφ⟩ j) • (b j : Ω → ℝ) := by
      conv_lhs => rw [show φ = (⟨φ, hφ⟩ : V).1 from rfl, ← b.sum_repr ⟨φ, hφ⟩]
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hφ_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hATw j
    have hterm : ∑ e : E, w e * (b.repr ⟨φ, hφ⟩ j * (b j : Ω → ℝ) e.1.2 -
        b.repr ⟨φ, hφ⟩ j * (b j : Ω → ℝ) e.1.1) =
        b.repr ⟨φ, hφ⟩ j * ((Aᵀ *ᵥ w) j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hterm]
    simp [hj]
  · rintro ⟨C, hC⟩
    let Wtot : ℝ := ∑ r : Fin C.m, C.w r
    have hWpos : 0 < Wtot :=
      Finset.sum_pos (fun r _ => C.hw r)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm))
    let w : E → ℝ := fun e =>
      (∑ r ∈ Finset.univ.filter (fun r : Fin C.m => (C.u r, C.v r) = e.1), C.w r) / Wtot
    refine ⟨w, fun e => div_nonneg (Finset.sum_nonneg fun r _ => (C.hw r).le) hWpos.le, ?_, ?_⟩
    · simp only [w, ← Finset.sum_div]
      have hpart : ∑ e : E, ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => (C.u r, C.v r) = e.1), C.w r = Wtot := by
        dsimp [Wtot]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin C.m => (⟨(C.u r, C.v r), hC r⟩ : E))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp [Subtype.ext_iff]
      rw [hpart, div_self hWpos.ne']
    · ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply, Pi.zero_apply]
      have hsum : ∑ e : E, ((b j : Ω → ℝ) e.1.2 - (b j : Ω → ℝ) e.1.1) * w e =
          (∑ r : Fin C.m, C.w r * ((b j : Ω → ℝ) (C.v r) - (b j : Ω → ℝ) (C.u r))) / Wtot := by
        dsimp [w]
        rw [Finset.sum_div]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin C.m => (⟨(C.u r, C.v r), hC r⟩ : E))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr ?_ fun r hr => ?_
        · ext r; simp [Subtype.ext_iff]
        · have heq : (C.u r, C.v r) = e.1 := congrArg Subtype.val (Finset.mem_filter.mp hr).2
          have hu : C.u r = e.1.1 := congrArg Prod.fst heq
          have hv : C.v r = e.1.2 := congrArg Prod.snd heq
          rw [← hu, ← hv]; ring
      rw [hsum, C.hbal (b j : Ω → ℝ) (b j).2, zero_div]

/-- Trivial self-loop `V`-balanced cycle at any `x₀ ∈ Ω`, with margin `0`. -/
def trivialBalancedCycle {Ω : Type*} [Fintype Ω] (V : Submodule ℝ (Ω → ℝ)) (x₀ : Ω) :
    BalancedCycle V where
  m := 1
  hm := Nat.one_pos
  u := fun _ => x₀
  v := fun _ => x₀
  w := fun _ => 1
  hw := fun _ => zero_lt_one
  hbal := fun φ _ => by simp

lemma cycleMargin_trivial {Ω : Type*} [Fintype Ω] (V : Submodule ℝ (Ω → ℝ))
    (y σ : Ω → ℝ) (x₀ : Ω) :
    cycleMargin y σ (trivialBalancedCycle V x₀) = 0 := by
  unfold cycleMargin trivialBalancedCycle
  simp

/-- **Theorem 1(1)** proof. -/
theorem theorem_1_1_minimax_duality_proof
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (_h1 : (fun _ : Ω => (1 : ℝ)) ∈ V)
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) :
    (∃ (φ : Ω → ℝ) (g : ℝ → ℝ),
        φ ∈ V ∧ Monotone g ∧ maxNormErr y σ (g ∘ φ) = lambdaStar V y σ) ∧
    (lambdaStar V y σ = lambdaStarStrict V y σ) ∧
    (lambdaStar V y σ = dualCycleSup V y σ) ∧
    (∃ C : BalancedCycle V, cycleMargin y σ C = dualCycleSup V y σ) ∧
    (0 < lambdaStar V y σ → ∃ C : BalancedCycle V, cycleMargin y σ C = lambdaStar V y σ) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let S_cyc : Set ℝ := { b : ℝ | ∃ C : BalancedCycle V, b = cycleMargin y σ C }
  let Λ : Finset ℝ := Finset.univ.image (fun e : Ω × Ω => (y e.2 - y e.1) / (σ e.2 + σ e.1))
  have hS_sub : S_cyc ⊆ (Λ : Set ℝ) := by
    rintro b ⟨C, rfl⟩
    have hne : (Finset.univ : Finset (Fin C.m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne
      (fun r : Fin C.m => (y (C.v r) - y (C.u r)) / (σ (C.v r) + σ (C.u r)))
    change cycleMargin y σ C ∈ (Λ : Set ℝ)
    unfold cycleMargin
    rw [hr₀]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(C.u r₀, C.v r₀), Finset.mem_univ _, rfl⟩)
  have hS_fin : S_cyc.Finite := Λ.finite_toSet.subset hS_sub
  have h0_mem : (0 : ℝ) ∈ S_cyc := ⟨trivialBalancedCycle V x₀, (cycleMargin_trivial V y σ x₀).symm⟩
  have hS_ne : S_cyc.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S_cyc := hS_fin.bddAbove
  have hsSup_mem : sSup S_cyc ∈ S_cyc := Set.Nonempty.csSup_mem hS_ne hS_fin
  have hsSup_nonneg : 0 ≤ sSup S_cyc := le_csSup hS_bdd h0_mem
  let M : ℝ := dualCycleSup V y σ
  have hM_eq : M = sSup S_cyc := max_eq_right hsSup_nonneg
  obtain ⟨C_opt, hC_opt⟩ := hsSup_mem
  have hC_opt_eq : cycleMargin y σ C_opt = M := by rw [hM_eq, hC_opt]
  -- At lam = M, no V-balanced cycle lies inside E_M
  have hno_cyc : ¬ ∃ C : BalancedCycle V, ∀ r : Fin C.m, edgeSet y σ M (C.u r) (C.v r) := by
    rintro ⟨C, hC⟩
    have hne : (Finset.univ : Finset (Fin C.m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
    have hlt : M < cycleMargin y σ C := by
      unfold cycleMargin
      rw [Finset.lt_inf'_iff hne]
      intro r _
      have hden : 0 < σ (C.v r) + σ (C.u r) := add_pos (hσ (C.v r)) (hσ (C.u r))
      rw [lt_div_iff₀ hden]
      have hedge : y (C.u r) + M * σ (C.u r) < y (C.v r) - M * σ (C.v r) := hC r
      linarith
    have hle : cycleMargin y σ C ≤ M := by
      rw [hM_eq]
      exact le_csSup hS_bdd ⟨C, rfl⟩
    linarith
  have hord_ex : ∃ φ : Ω → ℝ, φ ∈ V ∧ ∀ u v : Ω, edgeSet y σ M u v → φ u < φ v := by
    by_contra hnot
    exact hno_cyc ((no_edge_order_iff_exists_cycle_in_edgeSet V y σ M).mp hnot)
  obtain ⟨φ_opt, hφ_opt, hord_opt⟩ := hord_ex
  obtain ⟨g_opt, hg_opt, herr_le⟩ := exists_monotone_of_edge_order y σ hσ M φ_opt hord_opt
  -- Weak duality: every achievable residual is ≥ M
  have hlb : ∀ r ∈ achievableResiduals V y σ, M ≤ r := by
    rintro r ⟨φ, g, hφ, hg, rfl⟩
    rw [← hC_opt_eq]
    exact cycleMargin_le_maxNormErr y σ hσ hφ hg C_opt
  have herr_eq : maxNormErr y σ (g_opt ∘ φ_opt) = M :=
    le_antisymm herr_le (hlb _ ⟨φ_opt, g_opt, hφ_opt, hg_opt, rfl⟩)
  have hach_ne : (achievableResiduals V y σ).Nonempty :=
    ⟨M, φ_opt, g_opt, hφ_opt, hg_opt, herr_eq.symm⟩
  have hlam_eq : lambdaStar V y σ = M := by
    unfold lambdaStar
    exact le_antisymm (csInf_le ⟨M, hlb⟩ ⟨φ_opt, g_opt, hφ_opt, hg_opt, herr_eq.symm⟩)
      (le_csInf hach_ne hlb)
  -- Strict-monotonicity infimum via arctan smoothing
  have hstrict_lb : ∀ r ∈ achievableStrictResiduals V y σ, M ≤ r := by
    rintro r ⟨φ, g, hφ, hg, rfl⟩
    exact hlb _ ⟨φ, g, hφ, hg.monotone, rfl⟩
  let σmin : ℝ := Finset.univ.inf' Finset.univ_nonempty σ
  have hσmin_pos : 0 < σmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ => hσ x
  have hstrict_approx : ∀ ε : ℝ, 0 < ε →
      ∃ r ∈ achievableStrictResiduals V y σ, r ≤ M + ε := by
    intro ε hε
    let g_ε : ℝ → ℝ := fun t => g_opt t + ε * σmin * (2 / Real.pi) * Real.arctan t
    have hg_ε_strict : StrictMono g_ε := by
      intro a b hab
      have hc : 0 < ε * σmin * (2 / Real.pi) :=
        mul_pos (mul_pos hε hσmin_pos) (div_pos two_pos Real.pi_pos)
      have hat : Real.arctan a < Real.arctan b := Real.arctan_strictMono hab
      have h1 : g_opt a ≤ g_opt b := hg_opt hab.le
      have h2 : ε * σmin * (2 / Real.pi) * Real.arctan a <
          ε * σmin * (2 / Real.pi) * Real.arctan b := mul_lt_mul_of_pos_left hat hc
      dsimp [g_ε]
      linarith
    have herr_ε : maxNormErr y σ (g_ε ∘ φ_opt) ≤ M + ε := by
      rw [maxNormErr_le_iff y σ (g_ε ∘ φ_opt) hσ (M + ε)]
      intro x
      have hbase : |y x - g_opt (φ_opt x)| ≤ M * σ x :=
        (maxNormErr_le_iff y σ (g_opt ∘ φ_opt) hσ M).mp herr_le x
      have hat_bound : |Real.arctan (φ_opt x)| ≤ Real.pi / 2 := by
        rw [abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hshift : |ε * σmin * (2 / Real.pi) * Real.arctan (φ_opt x)| ≤ ε * σ x := by
        have hc : 0 ≤ ε * σmin * (2 / Real.pi) :=
          (mul_pos (mul_pos hε hσmin_pos) (div_pos two_pos Real.pi_pos)).le
        rw [abs_mul, abs_of_nonneg hc]
        have h1 : ε * σmin * (2 / Real.pi) * |Real.arctan (φ_opt x)| ≤
            ε * σmin * (2 / Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hat_bound hc
        have h2 : ε * σmin * (2 / Real.pi) * (Real.pi / 2) = ε * σmin := by
          field_simp [Real.pi_pos.ne']
        have h3 : ε * σmin ≤ ε * σ x :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le σ (Finset.mem_univ x)) hε.le
        linarith
      have htri : |y x - g_ε (φ_opt x)| ≤
          |y x - g_opt (φ_opt x)| + |ε * σmin * (2 / Real.pi) * Real.arctan (φ_opt x)| := by
        have heq : y x - g_ε (φ_opt x) =
            (y x - g_opt (φ_opt x)) - (ε * σmin * (2 / Real.pi) * Real.arctan (φ_opt x)) := by
          dsimp [g_ε]; ring
        rw [heq]
        exact abs_sub _ _
      dsimp only [Function.comp_apply]
      linarith
    exact ⟨maxNormErr y σ (g_ε ∘ φ_opt), ⟨φ_opt, g_ε, hφ_opt, hg_ε_strict, rfl⟩, herr_ε⟩
  have hstrict_ne : (achievableStrictResiduals V y σ).Nonempty := by
    obtain ⟨r, hr, _⟩ := hstrict_approx 1 one_pos
    exact ⟨r, hr⟩
  have hstrict_eq : lambdaStarStrict V y σ = M := by
    unfold lambdaStarStrict
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨r, hr, hrle⟩ := hstrict_approx ε hε
      exact le_trans (csInf_le ⟨M, hstrict_lb⟩ hr) hrle
    · exact le_csInf hstrict_ne hstrict_lb
  refine ⟨⟨φ_opt, g_opt, hφ_opt, hg_opt, by rw [herr_eq, hlam_eq]⟩,
    by rw [hlam_eq, hstrict_eq], hlam_eq,
    ⟨C_opt, hC_opt_eq⟩,
    fun _ => ⟨C_opt, by rw [hC_opt_eq, hlam_eq]⟩⟩

/-! ## Theorem 1(2): Rational Basis of `H_{≤ k}(Ω)` and Integer `d`-Sparsity -/

/-- Every `orderLeSubspace embed k` is spanned by its `{0, 1}`-valued equivalence-class indicator
vectors and hence admits a rational basis. -/
lemma orderLeSubspace_hasRationalBasis
    {L : ℕ} {A : Fin L → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type} [Fintype Ω] (embed : Ω → (i : Fin L) → A i) (k : ℕ) :
    HasRationalBasis (orderLeSubspace embed k) := by
  classical
  let GenIdx := { S : Finset (Fin L) // S.card ≤ k } × Ω
  let genQ : GenIdx → Ω → ℚ := fun ⟨S, x₀⟩ x =>
    if ∀ i ∈ S.1, embed x i = embed x₀ i then 1 else 0
  let genR : GenIdx → Ω → ℝ := fun g x => (genQ g x : ℝ)
  have hspan : orderLeSubspace embed k = Submodule.span ℝ (Set.range genR) := by
    apply le_antisymm
    · refine iSup₂_le fun S hS => ?_
      intro φ hφ
      let cls : Ω → Finset Ω := fun x₀ =>
        Finset.univ.filter (fun y : Ω => ∀ i ∈ S, embed y i = embed x₀ i)
      have hdecomp : φ = ∑ x₀ : Ω, (φ x₀ / (cls x₀).card) • genR ⟨⟨S, hS⟩, x₀⟩ := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, genR, genQ]
        have hfilt : ∑ x₀ : Ω, (φ x₀ / (cls x₀).card) *
            ((if ∀ i ∈ S, embed x i = embed x₀ i then (1 : ℚ) else 0 : ℚ) : ℝ) =
            ∑ x₀ ∈ cls x, (φ x / (cls x).card) := by
          have hite : ∀ x₀ : Ω, (φ x₀ / (cls x₀).card) *
              ((if ∀ i ∈ S, embed x i = embed x₀ i then (1 : ℚ) else 0 : ℚ) : ℝ) =
              if ∀ i ∈ S, embed x i = embed x₀ i then φ x₀ / (cls x₀).card else 0 := fun x₀ => by
            split_ifs <;> simp
          simp_rw [hite]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun x₀ hx₀ => ?_
          · ext x₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
            constructor <;> intro h i hi <;> exact (h i hi).symm
          · have hsame : ∀ i ∈ S, embed x₀ i = embed x i := (Finset.mem_filter.mp hx₀).2
            have hsym : ∀ i ∈ S, embed x i = embed x₀ i := fun i hi => (hsame i hi).symm
            have hcls : cls x₀ = cls x := by
              ext y
              simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor <;> intro hy i hi
              · exact (hy i hi).trans (hsame i hi)
              · exact (hy i hi).trans (hsym i hi)
            have hφeq : φ x₀ = φ x := hφ x₀ x hsame
            rw [hcls, hφeq]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        have hpos : 0 < (cls x).card := Finset.card_pos.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ _ => rfl⟩⟩
        have hne : ((cls x).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp [hne]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun x₀ _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨S, hS⟩, x₀⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨S, hS⟩, x₀⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS ?_)
      intro x y hxy
      change (genQ ⟨⟨S, hS⟩, x₀⟩ x : ℝ) = (genQ ⟨⟨S, hS⟩, x₀⟩ y : ℝ)
      congr 1
      dsimp [genQ]
      have hiff : (∀ i ∈ S, embed x i = embed x₀ i) ↔ (∀ i ∈ S, embed y i = embed x₀ i) := by
        constructor <;> intro h i hi
        · rw [← hxy i hi]; exact h i hi
        · rw [hxy i hi]; exact h i hi
      simp [hiff]
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℝ (Set.range genR)
  have hs_fin : s.Finite := (Set.finite_range genR).subset hs_sub
  let sFin : Finset (Ω → ℝ) := hs_fin.toFinset
  let eqv : Fin sFin.card ≃ sFin := sFin.equivFin.symm
  have hmem : ∀ i : Fin sFin.card, ∃ g : GenIdx, genR g = (eqv i).1 := fun i =>
    hs_sub (hs_fin.mem_toFinset.mp (eqv i).2)
  choose gIdx hgIdx using hmem
  refine ⟨sFin.card, fun i => genQ (gIdx i), ?_, ?_⟩
  · have hfun : (fun (i : Fin sFin.card) (x : Ω) => (genQ (gIdx i) x : ℝ)) =
        fun i => ((⟨(eqv i).1, hs_fin.mem_toFinset.mp (eqv i).2⟩ : s) : Ω → ℝ) := by
      ext i x
      exact congrFun (hgIdx i) x
    rw [hfun]
    let e' : Fin sFin.card ≃ s :=
      eqv.trans ⟨fun x => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩,
        fun x => ⟨x.1, hs_fin.mem_toFinset.mpr x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact hs_li.comp e' e'.injective
  · rw [hspan, ← hs_sp]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · intro hv
      let i := eqv.symm ⟨v, hs_fin.mem_toFinset.mpr hv⟩
      refine ⟨i, ?_⟩
      have h := hgIdx i
      simpa [i, genR] using h
    · rintro ⟨i, rfl⟩
      have h := hgIdx i
      change genR (gIdx i) ∈ s
      rw [h]
      exact hs_fin.mem_toFinset.mp (eqv i).2

/-- Rationality of unique coordinates for a `ℚ`-linearly-independent family of rational vectors. -/
lemma rational_coords_of_linearIndependent
    {I S : Type*} [Fintype I] [Fintype S]
    (vQ : S → I → ℚ) (bQ : I → ℚ) (w : S → ℝ)
    (hli : LinearIndependent ℝ (fun (s : S) (i : I) => (vQ s i : ℝ)))
    (hsum : ∀ i : I, ∑ s : S, w s * (vQ s i : ℝ) = (bQ i : ℝ)) :
    ∃ q : S → ℚ, ∀ s : S, w s = (q s : ℝ) := by
  classical
  let Lq : (S → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun c i => ∑ s : S, c s * vQ s i
      map_add' := fun a b => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hLq_inj : Function.Injective Lq := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hR : ∑ s : S, (c s : ℝ) • (fun i : I => (vQ s i : ℝ)) = 0 := by
      ext i
      have hi : (Lq c i : ℝ) = 0 := by
        have := congrFun hc i
        simp [this]
      simpa [Lq, Finset.sum_apply] using hi
    ext s
    have hs := Fintype.linearIndependent_iff.mp hli (fun s => (c s : ℝ)) hR s
    exact Rat.cast_eq_zero.mp hs
  obtain ⟨Rq, hRq⟩ := LinearMap.exists_leftInverse_of_injective Lq (LinearMap.ker_eq_bot.mpr hLq_inj)
  -- Express Rq as a rational matrix `M : S → I → ℚ`
  let M : S → I → ℚ := fun s i => Rq (Pi.single i 1) s
  have hRq_apply : ∀ (z : I → ℚ) (s : S), Rq z s = ∑ i : I, M s i * z i := by
    intro z s
    have hz : z = ∑ i : I, z i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, M, mul_comm]
  have hML : ∀ (s s' : S), ∑ i : I, M s i * vQ s' i = if s = s' then 1 else 0 := by
    intro s s'
    have h1 := congrFun (congrFun (congrArg DFunLike.coe hRq) (Pi.single s' (1 : ℚ))) s
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply] at h1
    rw [hRq_apply] at h1
    have hLq_s : Lq (Pi.single s' 1) = vQ s' := by
      ext i; simp [Lq, Pi.single_apply]
    rw [hLq_s] at h1
    exact h1
  refine ⟨fun s => ∑ i : I, M s i * bQ i, fun s => ?_⟩
  have hcalc : ∑ i : I, (M s i : ℝ) * (bQ i : ℝ) = w s := by
    calc ∑ i : I, (M s i : ℝ) * (bQ i : ℝ)
        = ∑ i : I, (M s i : ℝ) * (∑ s' : S, w s' * (vQ s' i : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hsum i]
      _ = ∑ s' : S, w s' * (∑ i : I, (M s i : ℝ) * (vQ s' i : ℝ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ s' : S, w s' * (if s = s' then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            have hcast : ∑ i : I, (M s i : ℝ) * (vQ s' i : ℝ) =
                ((∑ i : I, M s i * vQ s' i : ℚ) : ℝ) := by push_cast; rfl
            rw [hcast, hML s s']
            split_ifs <;> simp
      _ = w s := by simp
  rw [← hcalc]
  push_cast
  rfl

/-- **Theorem 1(2)** proof (part b: integer-weighted `d`-sparse attaining cycle). -/
theorem theorem_1_2_integer_d_sparsity_part2
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (V : Submodule ℝ (Ω → ℝ)) (h1 : (fun _ : Ω => (1 : ℝ)) ∈ V)
    (hrat : HasRationalBasis V)
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x)
    (hpos : 0 < lambdaStar V y σ) :
    ∃ C : BalancedCycle V,
      cycleMargin y σ C = lambdaStar V y σ ∧
      C.m ≤ Module.finrank ℝ V ∧
      Function.Injective (fun r : Fin C.m => (C.u r, C.v r)) ∧
      ∀ r : Fin C.m, ∃ n : ℕ, 0 < n ∧ C.w r = (n : ℝ) := by
  classical
  obtain ⟨d, bQ, hli_b, hspan_b⟩ := hrat
  let bR : Fin d → Ω → ℝ := fun i x => (bQ i x : ℝ)
  have hd_eq : d = Module.finrank ℝ V := by
    have hbV : ∀ i : Fin d, bR i ∈ V := fun i => by
      rw [hspan_b]; exact Submodule.subset_span ⟨i, rfl⟩
    let bV : Fin d → V := fun i => ⟨bR i, hbV i⟩
    have hliV : LinearIndependent ℝ bV :=
      LinearIndependent.of_comp V.subtype hli_b
    have hspV : ⊤ ≤ Submodule.span ℝ (Set.range bV) := by
      rintro ⟨φ, hφ⟩ _
      rw [hspan_b] at hφ
      rw [Submodule.mem_span_range_iff_exists_fun] at hφ ⊢
      obtain ⟨c, hc⟩ := hφ
      refine ⟨c, Subtype.ext ?_⟩
      simpa [bV, bR, AddSubmonoidClass.coe_finsetSum] using hc
    have hbasis : Module.Basis (Fin d) ℝ V := Module.Basis.mk hliV hspV
    simpa [Fintype.card_fin] using (Module.finrank_eq_card_basis hbasis).symm
  -- Get an attaining cycle from Theorem 1(1)
  set M := lambdaStar V y σ with hM_def
  obtain ⟨_, _, _, _, hC_att⟩ := theorem_1_1_minimax_duality_proof V h1 y σ hσ
  obtain ⟨C₀, hC₀_margin⟩ := hC_att hpos
  let E_minus := { e : Ω × Ω // M ≤ (y e.2 - y e.1) / (σ e.2 + σ e.1) }
  let vecQ : E_minus → (Fin d ⊕ Unit) → ℚ := fun e idx =>
    match idx with
    | Sum.inl i => bQ i e.1.2 - bQ i e.1.1
    | Sum.inr () => 1
  let vecR : E_minus → (Fin d ⊕ Unit) → ℝ := fun e idx => (vecQ e idx : ℝ)
  let targetQ : (Fin d ⊕ Unit) → ℚ := fun idx =>
    match idx with
    | Sum.inl _ => 0
    | Sum.inr () => 1
  let targetR : (Fin d ⊕ Unit) → ℝ := fun idx => (targetQ idx : ℝ)
  -- Rescale C₀ to show targetR ∈ conicSpan vecR
  have htarget_mem : targetR ∈ Farkas.conicSpan vecR := by
    let Wtot : ℝ := ∑ r : Fin C₀.m, C₀.w r
    have hWpos : 0 < Wtot :=
      Finset.sum_pos (fun r _ => C₀.hw r)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C₀.hm))
    have hC₀_in : ∀ r : Fin C₀.m, M ≤ (y (C₀.v r) - y (C₀.u r)) / (σ (C₀.v r) + σ (C₀.u r)) := by
      intro r
      rw [hM_def, ← hC₀_margin]
      exact Finset.inf'_le _ (Finset.mem_univ r)
    let w : E_minus → ℝ := fun e =>
      (∑ r ∈ Finset.univ.filter (fun r : Fin C₀.m => (C₀.u r, C₀.v r) = e.1), C₀.w r) / Wtot
    refine ⟨w, fun e => div_nonneg (Finset.sum_nonneg fun r _ => (C₀.hw r).le) hWpos.le, ?_⟩
    ext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases idx with i | ⟨⟩
    · have hbi : bR i ∈ V := by rw [hspan_b]; exact Submodule.subset_span ⟨i, rfl⟩
      have hbal := C₀.hbal (bR i) hbi
      have hcalc : ∑ e : E_minus, w e * vecR e (Sum.inl i) =
          (∑ r : Fin C₀.m, C₀.w r * (bR i (C₀.v r) - bR i (C₀.u r))) / Wtot := by
        dsimp [w, vecR, vecQ, bR]
        rw [Finset.sum_div]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun r : Fin C₀.m => (⟨(C₀.u r, C₀.v r), hC₀_in r⟩ : E_minus))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr ?_ fun r hr => ?_
        · ext r; simp [Subtype.ext_iff]
        · have heq : (C₀.u r, C₀.v r) = e.1 := congrArg Subtype.val (Finset.mem_filter.mp hr).2
          have hu : C₀.u r = e.1.1 := congrArg Prod.fst heq
          have hv : C₀.v r = e.1.2 := congrArg Prod.snd heq
          rw [← hu, ← hv]; push_cast; ring
      rw [hcalc, hbal, zero_div]
      simp [targetR, targetQ]
    · have hpart : ∑ e : E_minus, w e * vecR e (Sum.inr ()) = 1 := by
        simp only [vecR, vecQ, Rat.cast_one, mul_one, w, ← Finset.sum_div]
        have htot : ∑ e : E_minus,
            ∑ r ∈ Finset.univ.filter (fun r : Fin C₀.m => (C₀.u r, C₀.v r) = e.1), C₀.w r = Wtot := by
          dsimp [Wtot]
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun r : Fin C₀.m => (⟨(C₀.u r, C₀.v r), hC₀_in r⟩ : E_minus))
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ (fun _ _ => rfl)
          ext r; simp [Subtype.ext_iff]
        rw [htot, div_self hWpos.ne']
      simpa [targetR, targetQ] using hpart
  -- Apply conical Carathéodory
  obtain ⟨S, hS_li, wS, hwS_nonneg, hwS_sum⟩ :=
    Farkas.exists_linearIndependent_sub_conicSpan vecR htarget_mem
  -- Bound S.card ≤ d using 1 ∈ V giving a nonzero linear functional vanishing on all vecR e
  have hS_card_le : S.card ≤ d := by
    rw [hspan_b] at h1
    rw [Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨x₀⟩ := ‹Nonempty Ω›
      have hx := congrFun hc x₀
      simp [hc0] at hx
    let φ_lin : ((Fin d ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ i : Fin d, c i * z (Sum.inl i)
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [mul_left_comm, Finset.mul_sum] }
    have hφ_ne : φ_lin ≠ 0 := by
      intro h0
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, c i₀ ≠ 0 := Function.ne_iff.mp hc_ne
      have := congrArg (fun f : ((Fin d ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ => f (Pi.single (Sum.inl i₀) 1)) h0
      simp [φ_lin, Pi.single_apply] at this
      exact hi₀ this
    have hvec_ker : ∀ e : S, vecR e.1 ∈ LinearMap.ker φ_lin := by
      intro e
      rw [LinearMap.mem_ker]
      have h1v := congrFun hc e.1.1.2
      have h1u := congrFun hc e.1.1.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1v h1u
      dsimp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk, vecR, vecQ]
      push_cast
      calc ∑ i : Fin d, c i * ((bQ i e.1.1.2 : ℝ) - (bQ i e.1.1.1 : ℝ))
          = (∑ i : Fin d, c i * bR i e.1.1.2) - (∑ i : Fin d, c i * bR i e.1.1.1) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by dsimp [bR]; ring
        _ = 1 - 1 := by rw [h1v, h1u]
        _ = 0 := sub_self 1
    let vK : S → LinearMap.ker φ_lin := fun e => ⟨vecR e.1, hvec_ker e⟩
    have hliK : LinearIndependent ℝ vK :=
      LinearIndependent.of_comp (LinearMap.ker φ_lin).subtype hS_li
    have hcard_le_ker : S.card ≤ Module.finrank ℝ (LinearMap.ker φ_lin) := by
      simpa using hliK.fintype_card_le_finrank
    have hrank_eq : Module.finrank ℝ (LinearMap.ker φ_lin) +
        Module.finrank ℝ (LinearMap.range φ_lin) = d + 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker φ_lin
      have hdom : Module.finrank ℝ ((Fin d ⊕ Unit) → ℝ) = d + 1 := by
        simp [Fintype.card_sum]
      linarith
    have hrange_pos : 1 ≤ Module.finrank ℝ (LinearMap.range φ_lin) := by
      have hrange_ne : LinearMap.range φ_lin ≠ ⊥ := by
        intro hbot
        apply hφ_ne
        apply LinearMap.ext
        intro z
        have : φ_lin z ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self φ_lin z
        simpa using this
      exact Nat.pos_of_ne_zero (fun h0 => hrange_ne (Submodule.finrank_eq_zero.mp h0))
    omega
  -- Rationality of wS
  have hwS_sum_coord : ∀ idx : Fin d ⊕ Unit, ∑ s : S, wS s * (vecQ s.1 idx : ℝ) = (targetQ idx : ℝ) := by
    intro idx
    have h := congrFun hwS_sum idx
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR, targetR] using h
  obtain ⟨qS, hqS⟩ := rational_coords_of_linearIndependent (fun s : S => vecQ s.1) targetQ wS hS_li hwS_sum_coord
  -- Filter to positive weights S' ⊆ S
  let S' : Finset S := Finset.univ.filter (fun s : S => 0 < qS s)
  have hS'_ne : S'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hq0 : ∀ s : S, wS s = 0 := fun s => by
      have hnot : ¬ (0 < qS s) := fun hgt => by
        have : s ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hgt⟩
        rw [hempty] at this
        exact Finset.notMem_empty s this
      have hle : (qS s : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnot
      linarith [hwS_nonneg s, hqS s]
    have h1 := hwS_sum_coord (Sum.inr ())
    simp [hq0, targetQ] at h1
  -- Clear denominators
  let D : ℕ := ∏ s ∈ S', (qS s).den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ => (qS s).pos
  let eqv : Fin S'.card ≃ S' := S'.equivFin.symm
  have hqD_int : ∀ s : S', ∃ n : ℕ, 0 < n ∧ (n : ℝ) = (D : ℝ) * wS s.1 := by
    intro s
    have hqs_pos : 0 < qS s.1 := (Finset.mem_filter.mp s.2).2
    have hdiv : (qS s.1).den ∣ D := Finset.dvd_prod_of_mem (fun t : S => (qS t).den) s.2
    obtain ⟨k, hk⟩ := hdiv
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by rw [hk0, mul_zero] at hk; omega
    have hnum_pos : 0 < (qS s.1).num := Rat.num_pos.mpr hqs_pos
    let n : ℕ := (qS s.1).num.toNat * k
    have hn_pos : 0 < n := Nat.mul_pos (Int.lt_toNat.mpr hnum_pos) hk_pos
    refine ⟨n, hn_pos, ?_⟩
    rw [hqS s.1]
    have hq_eq : (qS s.1 : ℝ) = ((qS s.1).num : ℝ) / ((qS s.1).den : ℝ) := Rat.cast_def (qS s.1)
    rw [hq_eq]
    have hD_cast : (D : ℝ) = ((qS s.1).den : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hnum_cast : (((qS s.1).num.toNat : ℕ) : ℝ) = ((qS s.1).num : ℝ) := by
      have : ((qS s.1).num.toNat : ℤ) = (qS s.1).num := Int.toNat_of_nonneg hnum_pos.le
      exact_mod_cast this
    have hden_ne : ((qS s.1).den : ℝ) ≠ 0 := by exact_mod_cast (qS s.1).pos.ne'
    dsimp [n]
    push_cast
    rw [hnum_cast, hD_cast]
    field_simp [hden_ne]
  let C : BalancedCycle V :=
    { m := S'.card
      hm := Finset.card_pos.mpr hS'_ne
      u := fun r => (eqv r).1.1.1.1
      v := fun r => (eqv r).1.1.1.2
      w := fun r => (D : ℝ) * wS (eqv r).1
      hw := fun r => by
        obtain ⟨n, hn, hne⟩ := hqD_int (eqv r)
        rw [← hne]
        exact_mod_cast hn
      hbal := fun φ hφ => by
        rw [hspan_b] at hφ
        rw [Submodule.mem_span_range_iff_exists_fun] at hφ
        obtain ⟨c, rfl⟩ := hφ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hstep : ∑ r : Fin S'.card,
            (D : ℝ) * wS (eqv r).1 * (c i * bR i (eqv r).1.1.1.2 - c i * bR i (eqv r).1.1.1.1) =
            (D : ℝ) * c i * (∑ s : S, wS s * (vecQ s.1 (Sum.inl i) : ℝ)) := by
          rw [Equiv.sum_comp eqv (fun s : S' =>
            (D : ℝ) * wS s.1 * (c i * bR i s.1.1.1.2 - c i * bR i s.1.1.1.1))]
          rw [Finset.univ_eq_attach, Finset.sum_attach S' (fun s : S =>
            (D : ℝ) * wS s * (c i * bR i s.1.1.2 - c i * bR i s.1.1.1))]
          rw [Finset.sum_subset (Finset.subset_univ S') (fun s _ hs => by
            have hnot : ¬ (0 < qS s) := fun hgt => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hgt⟩)
            have hle : (qS s : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnot
            have hw0 : wS s = 0 := by linarith [hwS_nonneg s, hqS s]
            simp [hw0])]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp [vecQ, bR]; push_cast; ring
        rw [hstep, hwS_sum_coord (Sum.inl i)]
        simp [targetQ] }
  refine ⟨C, ?_, ?_, ?_, fun r => by
      obtain ⟨n, hn, hne⟩ := hqD_int (eqv r)
      exact ⟨n, hn, hne.symm⟩⟩
  · -- cycleMargin y σ C = M
    apply le_antisymm
    · obtain ⟨φ_opt, g_opt, hφ_opt, hg_opt, herr⟩ := (theorem_1_1_minimax_duality_proof V h1 y σ hσ).1
      rw [hM_def, ← herr]
      exact cycleMargin_le_maxNormErr y σ hσ hφ_opt hg_opt C
    · unfold cycleMargin
      refine Finset.le_inf' _ _ fun r _ => (eqv r).1.1.2
  · -- C.m ≤ finrank ℝ V
    have h1 : S'.card ≤ S.card := by
      calc S'.card ≤ (Finset.univ : Finset S).card := Finset.card_le_univ S'
        _ = S.card := by simp
    change S'.card ≤ Module.finrank ℝ V
    omega
  · -- Injective edges
    intro r₁ r₂ heq
    apply eqv.injective
    apply Subtype.ext
    apply Subtype.ext
    exact Subtype.ext heq

/-! ## Theorem 5: Fixed-Score Monotone-Calibration Lower Bound -/

theorem theorem_5_monotone_calibration_proof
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
        lambdaStar (orderLeSubspace embed k) y σ ≤ maxNormErr y σ (h ∘ sFM)) := by
  have h1_mem : (fun _ : Ω => (1 : ℝ)) ∈ orderLeSubspace embed k := by
    refine Submodule.mem_iSup_of_mem ∅ ?_
    refine Submodule.mem_iSup_of_mem (Nat.zero_le k) ?_
    intro _ _ _; rfl
  constructor
  · intro C _ hmin h hh
    have hne : (Finset.univ : Finset (Fin C.m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne (fun r : Fin C.m => sFM (C.v r) - sFM (C.u r))
    have hle_s : sFM (C.v r₀) ≤ sFM (C.u r₀) := by linarith
    have hinf : cycleMargin y σ C ≤ (y (C.v r₀) - y (C.u r₀)) / (σ (C.v r₀) + σ (C.u r₀)) :=
      Finset.inf'_le _ (Finset.mem_univ r₀)
    exact le_trans hinf (le_maxNormErr_of_le_at y σ (h ∘ sFM) hσ (hh hle_s))
  · intro hdelta h hh
    obtain ⟨φ, g, hφ, hg, herr⟩ :=
      (theorem_1_1_minimax_duality_proof (orderLeSubspace embed k) h1_mem sFM (fun _ => 1)
        (fun _ => zero_lt_one)).1
    rw [hdelta] at herr
    have hsFM_eq : ∀ x : Ω, sFM x = g (φ x) := by
      intro x
      have hx := (maxNormErr_le_iff sFM (fun _ => 1) (g ∘ φ) (fun _ => zero_lt_one) 0).mp herr.le x
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at hx
      exact hx
    have hach_bdd : BddBelow (achievableResiduals (orderLeSubspace embed k) y σ) :=
      ⟨0, by rintro r ⟨φ', g', _, _, rfl⟩; exact maxNormErr_nonneg y σ (g' ∘ φ') hσ⟩
    rcases hh with hmono | hanti
    · have hcomp : h ∘ sFM = (h ∘ g) ∘ φ := funext fun x => congrArg h (hsFM_eq x)
      rw [hcomp]
      exact csInf_le hach_bdd ⟨φ, h ∘ g, hφ, hmono.comp hg, rfl⟩
    · let g' : ℝ → ℝ := fun t => h (g (-t))
      have hg'_mono : Monotone g' := fun a b hab => hanti (hg (neg_le_neg hab))
      have hcomp : h ∘ sFM = g' ∘ (-φ) := funext fun x => by
        dsimp [g']; rw [neg_neg, hsFM_eq x]
      rw [hcomp]
      exact csInf_le hach_bdd ⟨-φ, g', (orderLeSubspace embed k).neg_mem hφ, hg'_mono, rfl⟩

end EpistasisDuality
