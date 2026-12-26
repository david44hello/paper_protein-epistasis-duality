-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EpistasisDuality.Defs.Core
public import EpistasisDuality.Proofs.Theorem1
public import EpistasisDuality.Proofs.Theorem2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

/-! ## Gaussian Product Measure Helpers -/

lemma gaussianReal_sigmaFinite (m : ℝ) (v : ℝ≥0) : SigmaFinite (gaussianReal m v) := by
  have : IsProbabilityMeasure (gaussianReal m v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal m v
  infer_instance

local instance instSigmaFiniteGaussianReal (m : ℝ) (v : ℝ≥0) : SigmaFinite (gaussianReal m v) :=
  gaussianReal_sigmaFinite m v

private lemma integrable_prod_gaussianZero {Ω : Type*} [Fintype Ω] {σ : ℝ}
    (f : Ω → ℝ → ℝ)
    (hf : ∀ x, Integrable (f x) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)) :
    Integrable (fun Y : Ω → ℝ => ∏ x, f x (Y x))
      (Measure.pi fun _ : Ω => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
  @Integrable.fintype_prod ℝ Ω _ _ ℝ f _ (fun _ => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
    (fun _ => gaussianReal_sigmaFinite _ _) hf

private lemma integral_prod_gaussianZero {Ω : Type*} [Fintype Ω] {σ : ℝ}
    (f : Ω → ℝ → ℝ) :
    ∫ Y : Ω → ℝ, ∏ x, f x (Y x) ∂(Measure.pi fun _ : Ω => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      ∏ x, ∫ t, f x t ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
  @integral_fintype_prod_eq_prod ℝ Ω _ _ (fun _ => ℝ) f _
    (fun _ => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
    (fun _ => gaussianReal_sigmaFinite _ _)

lemma gaussianProductMeasure_isProbability {Ω : Type*} [Fintype Ω] (μ σ : Ω → ℝ) :
    IsProbabilityMeasure (gaussianProductMeasure μ σ) := by
  unfold gaussianProductMeasure
  haveI : ∀ x : Ω, IsProbabilityMeasure (gaussianReal (μ x) ⟨(σ x) ^ 2, sq_nonneg (σ x)⟩) :=
    fun x => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  infer_instance

lemma coord_hasLaw {Ω : Type*} [Fintype Ω] (μ σ : Ω → ℝ) (x : Ω) :
    HasLaw (fun Y : Ω → ℝ => Y x) (gaussianReal (μ x) ⟨(σ x) ^ 2, sq_nonneg (σ x)⟩)
      (gaussianProductMeasure μ σ) where
  aemeasurable := (measurable_pi_apply x).aemeasurable
  map_eq := by
    haveI : ∀ z : Ω, IsProbabilityMeasure (gaussianReal (μ z) ⟨(σ z) ^ 2, sq_nonneg (σ z)⟩) :=
      fun z => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
    exact (measurePreserving_eval (fun z : Ω => gaussianReal (μ z) ⟨(σ z) ^ 2, sq_nonneg (σ z)⟩) x).map_eq

lemma coords_iIndepFun {Ω : Type*} [Fintype Ω] (μ σ : Ω → ℝ) :
    iIndepFun (fun (x : Ω) (Y : Ω → ℝ) => Y x) (gaussianProductMeasure μ σ) := by
  unfold gaussianProductMeasure
  haveI : ∀ z : Ω, IsProbabilityMeasure (gaussianReal (μ z) ⟨(σ z) ^ 2, sq_nonneg (σ z)⟩) :=
    fun z => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  exact iIndepFun_pi (X := fun (_ : Ω) (t : ℝ) => t) (fun _ => measurable_id.aemeasurable)

/-- Under `gaussianProductMeasure μ σ` (`σ > 0`), for `u ≠ v`, the standardized difference
`(Y v - Y u) / √(σ_v^2 + σ_u^2)` has law `N((μ v - μ u) / √(σ_v^2 + σ_u^2), 1)`. -/
lemma edge_std_hasLaw {Ω : Type*} [Fintype Ω] (μ σ : Ω → ℝ) (hσ : ∀ x, 0 < σ x)
    {u v : Ω} (huv : u ≠ v) :
    let s : ℝ := Real.sqrt ((σ v) ^ 2 + (σ u) ^ 2)
    HasLaw (fun Y : Ω → ℝ => (Y v - Y u) / s)
      (gaussianReal ((μ v - μ u) / s) 1) (gaussianProductMeasure μ σ) := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos (hσ v)) (sq_pos_of_pos (hσ u)))
  have hlaw_v := coord_hasLaw μ σ v
  have hlaw_u := coord_hasLaw μ σ u
  have hlaw_neg_u : HasLaw (fun Y : Ω → ℝ => -Y u)
      (gaussianReal (-μ u) ⟨(σ u) ^ 2, sq_nonneg (σ u)⟩) (gaussianProductMeasure μ σ) :=
    gaussianReal_neg hlaw_u
  have hindep_vu : IndepFun (fun Y : Ω → ℝ => Y v) (fun Y : Ω → ℝ => Y u) (gaussianProductMeasure μ σ) :=
    (coords_iIndepFun μ σ).indepFun huv.symm
  have hindep_v_negu : IndepFun (fun Y : Ω → ℝ => Y v) (fun Y : Ω → ℝ => -Y u)
      (gaussianProductMeasure μ σ) :=
    hindep_vu.comp measurable_id measurable_neg
  have hsum_map : (gaussianProductMeasure μ σ).map (fun Y : Ω → ℝ => Y v - Y u) =
      gaussianReal (μ v - μ u) ⟨(σ v) ^ 2 + (σ u) ^ 2, add_nonneg (sq_nonneg _) (sq_nonneg _)⟩ := by
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep_v_negu hlaw_v hlaw_neg_u
    have hfun : ((fun Y : Ω → ℝ => Y v) + (fun Y : Ω → ℝ => -Y u)) = (fun Y : Ω → ℝ => Y v - Y u) := by
      ext Y; simp [sub_eq_add_neg]
    rw [hfun, ← sub_eq_add_neg] at hadd
    exact hadd
  have hlaw_diff : HasLaw (fun Y : Ω → ℝ => Y v - Y u)
      (gaussianReal (μ v - μ u) ⟨(σ v) ^ 2 + (σ u) ^ 2, add_nonneg (sq_nonneg _) (sq_nonneg _)⟩)
      (gaussianProductMeasure μ σ) :=
    ⟨((measurable_pi_apply v).sub (measurable_pi_apply u)).aemeasurable, hsum_map⟩
  have hdiv := gaussianReal_div_const hlaw_diff s
  have hvar : NNReal.mk ((σ v) ^ 2 + (σ u) ^ 2) (add_nonneg (sq_nonneg _) (sq_nonneg _)) /
      NNReal.mk (s ^ 2) (sq_nonneg s) = (1 : ℝ≥0) := by
    apply Subtype.ext
    change ((σ v) ^ 2 + (σ u) ^ 2) / s ^ 2 = 1
    have hsq : s ^ 2 = (σ v) ^ 2 + (σ u) ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq, div_self (add_pos (sq_pos_of_pos (hσ v)) (sq_pos_of_pos (hσ u))).ne']
  convert hdiv using 2
  exact hvar.symm

/-- Monotonicity of Gaussian upper tail in the mean: `m₁ ≤ m₂ → P_{N(m₁,1)}(Z ≥ z) ≤ P_{N(m₂,1)}(Z ≥ z)`. -/
lemma gaussianReal_Ici_mono_mean {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (z : ℝ) :
    (gaussianReal m₁ 1).real (Set.Ici z) ≤ (gaussianReal m₂ 1).real (Set.Ici z) := by
  have hmap : ∀ m : ℝ, (gaussianReal m 1).real (Set.Ici z) =
      (gaussianReal 0 1).real (Set.Ici (z - m)) := by
    intro m
    have h1 : gaussianReal m 1 = (gaussianReal 0 1).map (fun x => x + m) := by
      rw [gaussianReal_map_add_const m, zero_add]
    rw [h1, measureReal_def, Measure.map_apply (measurable_add_const m) measurableSet_Ici,
      ← measureReal_def]
    congr 1
    ext x; simp [sub_le_iff_le_add]
  rw [hmap m₁, hmap m₂]
  exact measureReal_mono (Set.Ici_subset_Ici.mpr (by linarith))

/-- Standard Gaussian Chernoff upper tail bound: for `z ≥ 0`, `P_{N(0,1)}(Z ≥ z) ≤ exp (-z^2 / 2)`. -/
lemma gaussianReal_tail_le_exp {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 1).real (Set.Ici z) ≤ Real.exp (-z ^ 2 / 2) := by
  have hint : Integrable (fun x : ℝ => Real.exp (z * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal z
  have hmarkov : Real.exp (z * z) * (gaussianReal 0 1).real { x : ℝ | Real.exp (z * z) ≤ Real.exp (z * x) } ≤
      ∫ x : ℝ, Real.exp (z * x) ∂(gaussianReal 0 1) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp (z * z))
  have hsub : Set.Ici z ⊆ { x : ℝ | Real.exp (z * z) ≤ Real.exp (z * x) } := fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hz)
  have hmono : (gaussianReal 0 1).real (Set.Ici z) ≤
      (gaussianReal 0 1).real { x : ℝ | Real.exp (z * z) ≤ Real.exp (z * x) } :=
    measureReal_mono hsub
  have hmgf : ∫ x : ℝ, Real.exp (z * x) ∂(gaussianReal 0 1) = Real.exp (z ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) z
    simpa [mgf] using h
  have hle : Real.exp (z * z) * (gaussianReal 0 1).real (Set.Ici z) ≤ Real.exp (z ^ 2 / 2) :=
    le_trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le) (hmgf ▸ hmarkov)
  have hdiv : (gaussianReal 0 1).real (Set.Ici z) ≤ Real.exp (z ^ 2 / 2) / Real.exp (z * z) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hle
  calc (gaussianReal 0 1).real (Set.Ici z)
      ≤ Real.exp (z ^ 2 / 2) / Real.exp (z * z) := hdiv
    _ = Real.exp (z ^ 2 / 2 - z * z) := (Real.exp_sub _ _).symm
    _ = Real.exp (-z ^ 2 / 2) := by ring_nf

/-- Standard Gaussian lower tail bound: for `z ≤ m`, `P_{N(m,1)}(Z < z) ≤ exp (-(m - z)^2 / 2)`. -/
lemma gaussianReal_Iio_le_exp {m z : ℝ} (hzm : z ≤ m) :
    (gaussianReal m 1).real (Set.Iio z) ≤ Real.exp (-(m - z) ^ 2 / 2) := by
  have hmap : (gaussianReal m 1).real (Set.Iio z) = (gaussianReal 0 1).real (Set.Ioi (m - z)) := by
    have h1 : gaussianReal m 1 = (gaussianReal 0 1).map (fun x => -x + m) := by
      have hneg : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      have hadd : (gaussianReal 0 1).map (fun x => x + m) = gaussianReal m 1 := by
        rw [gaussianReal_map_add_const m, zero_add]
      calc gaussianReal m 1
          = (gaussianReal 0 1).map (fun x => x + m) := hadd.symm
        _ = ((gaussianReal 0 1).map (fun x => -x)).map (fun x => x + m) := by rw [hneg]
        _ = (gaussianReal 0 1).map (fun x => -x + m) := Measure.map_map (measurable_add_const m) measurable_neg
    rw [h1, measureReal_def, Measure.map_apply (measurable_neg.add_const m) measurableSet_Iio,
      ← measureReal_def]
    congr 1; ext x; simp; constructor <;> intro h <;> linarith
  rw [hmap]
  exact le_trans (measureReal_mono Set.Ioi_subset_Ici_self) (gaussianReal_tail_le_exp (sub_nonneg.mpr hzm))

/-! ## Theorem 4(1): Exact Finite-Sample Intersection-Union Validity and Bonferroni Bound -/

/-- Single-cycle intersection-union Gaussian validity for any subspace `V`. -/
lemma single_cycle_gaussian_validity
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {V : Submodule ℝ (Ω → ℝ)} (σ : Ω → ℝ) (hσ : ∀ x, 0 < σ x)
    (φ : Ω → ℝ) (hφ : φ ∈ V) (g : ℝ → ℝ) (hg : Monotone g) (z : ℝ)
    (C : BalancedCycle V) (hne_edge : ∀ r : Fin C.m, C.u r ≠ C.v r) :
    (gaussianProductMeasure (g ∘ φ) σ).real { Y : Ω → ℝ | z ≤ zScott C σ Y } ≤
      (gaussianReal 0 1).real (Set.Ici z) := by
  haveI : IsProbabilityMeasure (gaussianProductMeasure (g ∘ φ) σ) :=
    gaussianProductMeasure_isProbability (g ∘ φ) σ
  have hne : (Finset.univ : Finset (Fin C.m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
  have hex : ∃ r : Fin C.m, φ (C.v r) ≤ φ (C.u r) := by
    by_contra hall
    push Not at hall
    have hpos : 0 < ∑ r : Fin C.m, C.w r * (φ (C.v r) - φ (C.u r)) :=
      Finset.sum_pos (fun r _ => mul_pos (C.hw r) (sub_pos.mpr (hall r))) hne
    linarith [C.hbal φ hφ]
  obtain ⟨r₀, hr₀⟩ := hex
  set s := Real.sqrt ((σ (C.v r₀)) ^ 2 + (σ (C.u r₀)) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos (hσ _)) (sq_pos_of_pos (hσ _)))
  have hsub : { Y : Ω → ℝ | z ≤ zScott C σ Y } ⊆
      { Y : Ω → ℝ | z ≤ (Y (C.v r₀) - Y (C.u r₀)) / s } := by
    intro Y hY
    have hle : zScott C σ Y ≤ (Y (C.v r₀) - Y (C.u r₀)) / s :=
      Finset.inf'_le _ (Finset.mem_univ r₀)
    exact le_trans hY hle
  have hlaw := edge_std_hasLaw (g ∘ φ) σ hσ (hne_edge r₀)
  dsimp only [Function.comp_apply] at hlaw
  have hmeas_eq : (gaussianProductMeasure (g ∘ φ) σ).real
      { Y : Ω → ℝ | z ≤ (Y (C.v r₀) - Y (C.u r₀)) / s } =
      (gaussianReal ((g (φ (C.v r₀)) - g (φ (C.u r₀))) / s) 1).real (Set.Ici z) := by
    rw [← hlaw.map_eq]
    simp only [measureReal_def]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    rfl
  have hmean_le : (g (φ (C.v r₀)) - g (φ (C.u r₀))) / s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg hr₀)) hs_pos.le
  calc (gaussianProductMeasure (g ∘ φ) σ).real { Y : Ω → ℝ | z ≤ zScott C σ Y }
      ≤ (gaussianProductMeasure (g ∘ φ) σ).real
          { Y : Ω → ℝ | z ≤ (Y (C.v r₀) - Y (C.u r₀)) / s } := measureReal_mono hsub
    _ = (gaussianReal ((g (φ (C.v r₀)) - g (φ (C.u r₀))) / s) 1).real (Set.Ici z) := hmeas_eq
    _ ≤ (gaussianReal 0 1).real (Set.Ici z) := gaussianReal_Ici_mono_mean hmean_le z

/-- **Theorem 4(1)** proof. -/
theorem theorem_4_1_gaussian_validity_proof
    {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (embed : Ω → (i : Fin L) → A i) (k : ℕ)
    (σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x)
    (φ : Ω → ℝ) (hφ : φ ∈ orderLeSubspace embed k)
    (g : ℝ → ℝ) (hg : Monotone g) (z : ℝ) :
    (∀ (C : BalancedCycle (orderLeSubspace embed k)), (∀ r : Fin C.m, C.u r ≠ C.v r) →
      (gaussianProductMeasure (g ∘ φ) σ).real { Y : Ω → ℝ | z ≤ zScott C σ Y } ≤
        (gaussianReal 0 1).real (Set.Ici z)) ∧
    (∀ (M : ℕ) (Cs : Fin M → BalancedCycle (orderLeSubspace embed k)),
      (∀ (j : Fin M) (r : Fin (Cs j).m), (Cs j).u r ≠ (Cs j).v r) →
      (gaussianProductMeasure (g ∘ φ) σ).real
          { Y : Ω → ℝ | ∃ j : Fin M, z ≤ zScott (Cs j) σ Y } ≤
        (M : ℝ) * (gaussianReal 0 1).real (Set.Ici z)) := by
  haveI : IsProbabilityMeasure (gaussianProductMeasure (g ∘ φ) σ) :=
    gaussianProductMeasure_isProbability (g ∘ φ) σ
  refine ⟨fun C hne => single_cycle_gaussian_validity σ hσ φ hφ g hg z C hne, ?_⟩
  intro M Cs hne
  have hunion : { Y : Ω → ℝ | ∃ j : Fin M, z ≤ zScott (Cs j) σ Y } =
      ⋃ j : Fin M, { Y : Ω → ℝ | z ≤ zScott (Cs j) σ Y } := by
    ext Y; simp
  rw [hunion]
  calc (gaussianProductMeasure (g ∘ φ) σ).real (⋃ j : Fin M, { Y : Ω → ℝ | z ≤ zScott (Cs j) σ Y })
      ≤ ∑ j : Fin M, (gaussianProductMeasure (g ∘ φ) σ).real { Y : Ω → ℝ | z ≤ zScott (Cs j) σ Y } :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin M, (gaussianReal 0 1).real (Set.Ici z) :=
        Finset.sum_le_sum fun j _ => single_cycle_gaussian_validity σ hσ φ hφ g hg z (Cs j) (hne j)
    _ = (M : ℝ) * (gaussianReal 0 1).real (Set.Ici z) := by simp

/-! ## Theorem 4(2): Sharp Minimax Detection Rate Across `M` Disjoint Binary `(k + 1)`-Cubes -/

/-- Uniform MVT inequality: for every `x ≥ 1` and `δ ∈ (0, 1)`, `((x + 1)^δ - 1) / x ≤ δ`. -/
lemma rpow_sub_one_div_le {x δ : ℝ} (hx : 1 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((x + 1) ^ δ - 1) / x ≤ δ := by
  have hle : (x + 1) ^ δ - 1 ≤ δ * x := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ δ) (Set.Icc 1 (x + 1)) :=
      fun t ht => (Real.continuousAt_rpow_const t δ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo 1 (x + 1), HasDerivAt (fun t : ℝ => t ^ δ) (δ * t ^ (δ - 1)) t :=
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ δ)
      (fun t => δ * t ^ (δ - 1)) (by linarith : (1 : ℝ) < x + 1) hcont hderiv
    have hc1 : 1 ≤ c := hc.1.le
    have hpow_le : c ^ (δ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
    have hslope_le : δ * c ^ (δ - 1) ≤ δ := by
      have := mul_le_mul_of_nonneg_left hpow_le hδ0.le
      linarith
    have h1 : (1 : ℝ) ^ δ = 1 := Real.one_rpow δ
    have hden : (x + 1) - 1 = x := by ring
    rw [h1, hden] at hmv
    have hxpos : 0 < x := by linarith
    have heq : (x + 1) ^ δ - 1 = (δ * c ^ (δ - 1)) * x := by
      rw [hmv, div_mul_cancel₀ _ hxpos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hslope_le hxpos.le
  exact (div_le_iff₀ (by linarith : 0 < x)).mpr hle

/-- Elementary Cauchy-Schwarz on a probability space: `(∫_A f)^2 ≤ ∫ f^2` for integrable `f` with `f^2` integrable. -/
lemma sq_setIntegral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Integrable f P) (hf2 : Integrable (fun ω => (f ω) ^ 2) P) :
    (∫ ω in A, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let c : ℝ := ∫ ω in A, f ω ∂P
  let g : Ω → ℝ := A.indicator f
  have hg_int : Integrable g P := hf.indicator hA
  have hg_eq : ∫ ω, g ω ∂P = c := integral_indicator hA
  have hg2_int : Integrable (fun ω => (g ω) ^ 2) P := by
    have : (fun ω => (g ω) ^ 2) = A.indicator (fun ω => (f ω) ^ 2) := by
      ext ω; by_cases h : ω ∈ A <;> simp [g, h]
    rw [this]; exact hf2.indicator hA
  have hnonneg : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hexpand : ∫ ω, (g ω - c) ^ 2 ∂P = (∫ ω, (g ω) ^ 2 ∂P) - 2 * c * (∫ ω, g ω ∂P) + c ^ 2 := by
    have h1 : (fun ω => (g ω - c) ^ 2) = fun ω => ((g ω) ^ 2 - 2 * c * g ω) + c ^ 2 := by
      ext ω; ring
    have h2 : Integrable (fun ω => (g ω) ^ 2 - 2 * c * g ω) P :=
      hg2_int.sub (hg_int.const_mul (2 * c))
    rw [h1, integral_add h2 (integrable_const (c ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * c)), integral_const_mul, integral_const]
    simp [measureReal_def]
  have hg2_le : ∫ ω, (g ω) ^ 2 ∂P ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    refine integral_mono hg2_int hf2 fun ω => ?_
    by_cases h : ω ∈ A
    · simp [g, h]
    · simp [g, h, sq_nonneg]
  rw [hexpand, hg_eq] at hnonneg
  linarith

/-- Single-coordinate Gaussian likelihood ratio identity:
`gaussianReal m v = (gaussianReal 0 v).withDensity (fun t => ofReal (exp (m * t / v - m^2 / (2 * v))))`. -/
lemma gaussianReal_eq_withDensity_zero {m σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    gaussianReal m v =
      (gaussianReal 0 v).withDensity (fun t : ℝ =>
        ENNReal.ofReal (Real.exp (m * t / σ ^ 2 - m ^ 2 / (2 * σ ^ 2)))) := by
  intro v
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv_ne : v ≠ 0 := by
    intro h; have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv_coe] at this; linarith [sq_pos_of_pos hσ]
  rw [gaussianReal_of_var_ne_zero m hv_ne, gaussianReal_of_var_ne_zero 0 hv_ne,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v)
      (Measurable.ennreal_ofReal (by fun_prop))]
  congr 1
  ext t
  simp only [gaussianPDF_def, gaussianPDFReal_def, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [hv_coe]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [← Real.exp_add]
  congr 1
  field_simp [hσ2]
  ring

/-- Product Gaussian likelihood ratio identity on finite product space `Ω → ℝ`:
`gaussianProductMeasure μ (fun _ => σ) = (gaussianProductMeasure 0 (fun _ => σ)).withDensity L`. -/
lemma gaussianProductMeasure_eq_withDensity {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianProductMeasure μ (fun _ => σ) =
      (gaussianProductMeasure 0 (fun _ => σ)).withDensity (fun Y : Ω → ℝ =>
        ENNReal.ofReal (∏ x : Ω, Real.exp (μ x * Y x / σ ^ 2 - (μ x) ^ 2 / (2 * σ ^ 2)))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : Ω → ℝ → ℝ := fun x t => Real.exp (μ x * t / σ ^ 2 - (μ x) ^ 2 / (2 * σ ^ 2))
  have hf_pos : ∀ x t, 0 < f x t := fun x t => Real.exp_pos _
  have hf_meas : ∀ x, Measurable (f x) := fun x => by dsimp [f]; fun_prop
  have hf_int : ∀ x, Integrable (f x) (gaussianReal 0 v) := fun x => by
    have heq : f x = fun t => Real.exp (-(μ x) ^ 2 / (2 * σ ^ 2)) * Real.exp ((μ x / σ ^ 2) * t) := by
      ext t; dsimp [f]; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  -- Verify equality by Measure.pi_eq on measurable rectangles
  unfold gaussianProductMeasure
  dsimp only
  simp only [Pi.zero_apply]
  haveI : ∀ x : Ω, SigmaFinite (gaussianReal (μ x) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun x => gaussianReal_sigmaFinite _ _
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  -- Express lintegral over Set.univ.pi s as ENNReal.ofReal of Bochner integral of product of indicators
  have hind_prod : ∀ Y : Ω → ℝ,
      (Set.univ.pi s).indicator (fun Y => ENNReal.ofReal (∏ x : Ω, f x (Y x))) Y =
      ENNReal.ofReal (∏ x : Ω, (s x).indicator (f x) (Y x)) := by
    intro Y
    by_cases hY : Y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hY]
      congr 1; refine Finset.prod_congr rfl fun x _ => (Set.indicator_of_mem (hY x (Set.mem_univ x)) _).symm
    · rw [Set.indicator_of_notMem hY]
      have hex : ∃ x : Ω, Y x ∉ s x := by
        by_contra hall; push Not at hall
        exact hY fun x _ => hall x
      obtain ⟨x₀, hx₀⟩ := hex
      have hprod0 : ∏ x : Ω, (s x).indicator (f x) (Y x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x₀) (Set.indicator_of_notMem hx₀ _)
      rw [hprod0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind_eq : (Set.univ.pi s).indicator
      (fun Y : Ω → ℝ => ENNReal.ofReal (∏ x : Ω, Real.exp (μ x * Y x / σ ^ 2 - (μ x) ^ 2 / (2 * σ ^ 2)))) =
      fun Y => ENNReal.ofReal (∏ x : Ω, (s x).indicator (f x) (Y x)) :=
    funext hind_prod
  rw [hind_eq]
  have hprod_int : Integrable (fun Y : Ω → ℝ => ∏ x : Ω, (s x).indicator (f x) (Y x))
      (Measure.pi fun _ : Ω => gaussianReal (0 : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    integrable_prod_gaussianZero (fun x t => (s x).indicator (f x) t)
      (fun x => (hf_int x).indicator (hs x))
  have hprod_nonneg : 0 ≤ᵐ[Measure.pi fun _ : Ω => gaussianReal (0 : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩]
      fun Y : Ω → ℝ => ∏ x : Ω, (s x).indicator (f x) (Y x) :=
    ae_of_all _ fun Y => Finset.prod_nonneg fun x _ =>
      Set.indicator_nonneg (fun t _ => (hf_pos x t).le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg]
  rw [integral_prod_gaussianZero (fun x t => (s x).indicator (f x) t)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun x _ => integral_nonneg fun t =>
    Set.indicator_nonneg (fun u _ => (hf_pos x u).le) _)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((hf_int x).indicator (hs x))
    (ae_of_all _ fun t => Set.indicator_nonneg (fun u _ => (hf_pos x u).le) _)]
  have hind_x : ∀ t : ℝ, ENNReal.ofReal ((s x).indicator (f x) t) =
      (s x).indicator (fun t => ENNReal.ofReal (f x t)) t := fun t => by
    by_cases ht : t ∈ s x <;> simp [ht]
  simp_rw [hind_x]
  rw [lintegral_indicator (hs x), ← withDensity_apply _ (hs x)]
  exact (congrArg (fun ν : Measure ℝ => ν (s x)) (gaussianReal_eq_withDensity_zero hσ)).symm

/-- Integral of `exp (a * t - b)` against `N(0, σ^2)` is `exp (σ^2 * a^2 / 2 - b)`. -/
lemma integral_exp_linear_gaussianZero {σ a b : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, Real.exp (a * t - b) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      Real.exp (σ ^ 2 * a ^ 2 / 2 - b) := by
  have heq : (fun t : ℝ => Real.exp (a * t - b)) = fun t => Real.exp (-b) * Real.exp (a * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul]
  have hmgf : ∫ t : ℝ, Real.exp (a * t) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      Real.exp (σ ^ 2 * a ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)) a
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_mk] at h
    exact h
  rw [hmgf, ← Real.exp_add]
  congr 1; ring

/-- Lower bound part of Theorem 4(2) via Le Cam / χ² mixture over `M` disjoint parity cubes. -/
private lemma minimax_lower_bound
    (k : ℕ) (hk : 1 ≤ k) (α β δ_gap : ℝ)
    (hαβ : α + β < 1) (hδ_pos : 0 < δ_gap) (hδ_le1 : δ_gap ≤ 1)
    (hδ_lt : δ_gap < (1 - α - β) ^ 2) :
    let c_lo : ℝ := Real.sqrt (δ_gap / (2 : ℝ) ^ (k + 1))
    ∀ (M : ℕ), 1 ≤ M → ∀ (σ Δ : ℝ), 0 < σ → 0 ≤ Δ →
      Δ ≤ c_lo * σ * Real.sqrt (Real.log ((M : ℝ) + 1)) →
      ∀ (R : Set ((Fin M × BinaryCube k) → ℝ)), MeasurableSet R →
        (gaussianProductMeasure (0 : (Fin M × BinaryCube k) → ℝ) (fun _ => σ)).real R ≤ α →
        ∃ μ : (Fin M × BinaryCube k) → ℝ,
          (∃ j : Fin M, Δ ≤ deltaStar k (fun x => μ (j, x))) ∧
          β < (gaussianProductMeasure μ (fun _ => σ)).real Rᶜ := by
  classical
  intro c_lo M hM σ Δ hσ hΔ0 hΔ R hR_meas hP0_R
  have hc_pos : 0 < c_lo := Real.sqrt_pos.mpr (div_pos hδ_pos (by positivity))
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let μ_alt : Fin M → (Fin M × BinaryCube k) → ℝ := fun j p =>
    if p.1 = j then Δ * parityChar k p.2 else 0
  have hμ_sep : ∀ j : Fin M, Δ ≤ deltaStar k (fun x => μ_alt j (j, x)) := by
    intro j
    have hth21 := (theorem_2_1_parity_bottleneck_proof k hk (fun x => μ_alt j (j, x))
      (fun _ => 1) (fun _ => zero_lt_one)).1
    unfold deltaStar
    rw [hth21]
    unfold parityBottleneckRHS
    have hfwd : matchingForwardMargin k (fun x => μ_alt j (j, x)) (fun _ => 1) (evenOddFlipEquiv k) = Δ := by
      rw [matchingForwardMargin_eq_inf']
      apply le_antisymm
      · have h := Finset.inf'_le (f := fun u : EvenCube k =>
          (μ_alt j (j, (evenOddFlipEquiv k u).1) - μ_alt j (j, u.1)) / (1 + 1))
          (Finset.mem_univ (Classical.choice (evenCube_nonempty k)))
        have hO : parityChar k (evenOddFlipEquiv k (Classical.choice (evenCube_nonempty k))).1 = 1 := by
          simp [parityChar, (evenOddFlipEquiv k (Classical.choice (evenCube_nonempty k))).2]
        have hE : parityChar k (Classical.choice (evenCube_nonempty k)).1 = -1 := by
          simp [parityChar, Nat.not_odd_iff_even.mpr (Classical.choice (evenCube_nonempty k)).2]
        dsimp [μ_alt] at h ⊢; simp only [↓reduceIte] at h ⊢; rw [hO, hE] at h; linarith
      · refine Finset.le_inf' _ _ fun u _ => ?_
        have hO : parityChar k (evenOddFlipEquiv k u).1 = 1 := by
          simp [parityChar, (evenOddFlipEquiv k u).2]
        have hE : parityChar k u.1 = -1 := by
          simp [parityChar, Nat.not_odd_iff_even.mpr u.2]
        dsimp [μ_alt]; simp only [↓reduceIte]; rw [hO, hE]; ring_nf; exact le_rfl
    have hFin : (Set.range (matchingForwardMargin k (fun x => μ_alt j (j, x)) (fun _ => 1))).Finite :=
      Set.finite_range _
    have hle : Δ ≤ sSup (Set.range (matchingForwardMargin k (fun x => μ_alt j (j, x)) (fun _ => 1))) := by
      rw [← hfwd]; exact le_csSup hFin.bddAbove ⟨evenOddFlipEquiv k, rfl⟩
    exact le_trans hle (le_trans (le_max_left _ _) (le_max_right 0 _))
  set P0 := gaussianProductMeasure (0 : (Fin M × BinaryCube k) → ℝ) (fun _ => σ)
  have : IsProbabilityMeasure P0 := gaussianProductMeasure_isProbability _ _
  let L_j : Fin M → ((Fin M × BinaryCube k) → ℝ) → ℝ := fun j Y =>
    ∏ p : Fin M × BinaryCube k,
      Real.exp (μ_alt j p * Y p / σ ^ 2 - (μ_alt j p) ^ 2 / (2 * σ ^ 2))
  have hL_nonneg : ∀ j Y, 0 ≤ L_j j Y := fun j Y =>
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hL_int : ∀ j, Integrable (L_j j) P0 := fun j => by
    dsimp [L_j, P0, gaussianProductMeasure]
    refine integrable_prod_gaussianZero (fun p t => Real.exp (μ_alt j p * t / σ ^ 2 - (μ_alt j p) ^ 2 / (2 * σ ^ 2))) fun p => ?_
    have heq : (fun t : ℝ => Real.exp (μ_alt j p * t / σ ^ 2 - (μ_alt j p) ^ 2 / (2 * σ ^ 2))) =
        fun t => Real.exp (-(μ_alt j p) ^ 2 / (2 * σ ^ 2)) * Real.exp ((μ_alt j p / σ ^ 2) * t) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact (integrable_exp_mul_gaussianReal _).const_mul _
  have hL_mul_int : ∀ j₁ j₂, Integrable (fun Y => L_j j₁ Y * L_j j₂ Y) P0 := fun j₁ j₂ => by
    have hprod : (fun Y => L_j j₁ Y * L_j j₂ Y) = fun Y =>
        ∏ p : Fin M × BinaryCube k,
          Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * Y p -
            ((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2)) := by
      ext Y; dsimp [L_j]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod]
    dsimp [P0, gaussianProductMeasure]
    refine integrable_prod_gaussianZero (fun p t =>
        Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * t -
          ((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2))) fun p => ?_
    have heq : (fun t : ℝ => Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * t -
          ((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2))) =
        fun t => Real.exp (-(((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2))) *
          Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * t) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact (integrable_exp_mul_gaussianReal _).const_mul _
  have hL_mean : ∀ j, ∫ Y, L_j j Y ∂P0 = 1 := fun j => by
    dsimp [L_j, P0, gaussianProductMeasure]
    rw [integral_prod_gaussianZero (fun p t => Real.exp (μ_alt j p * t / σ ^ 2 - (μ_alt j p) ^ 2 / (2 * σ ^ 2)))]
    refine Finset.prod_eq_one fun p _ => ?_
    have heq : (fun t : ℝ => Real.exp (μ_alt j p * t / σ ^ 2 - (μ_alt j p) ^ 2 / (2 * σ ^ 2))) =
        fun t => Real.exp ((μ_alt j p / σ ^ 2) * t - (μ_alt j p) ^ 2 / (2 * σ ^ 2)) := by
      ext t; congr 1; ring
    rw [heq, integral_exp_linear_gaussianZero hσ]
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have h0 : σ ^ 2 * (μ_alt j p / σ ^ 2) ^ 2 / 2 - (μ_alt j p) ^ 2 / (2 * σ ^ 2) = 0 := by
      field_simp [hσ2]; ring
    rw [h0, Real.exp_zero]
  have hL_prod_int : ∀ j₁ j₂, ∫ Y, L_j j₁ Y * L_j j₂ Y ∂P0 =
      if j₁ = j₂ then Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) else 1 := by
    intro j₁ j₂
    have hprod : (fun Y => L_j j₁ Y * L_j j₂ Y) = fun Y =>
        ∏ p : Fin M × BinaryCube k,
          Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * Y p -
            ((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2)) := by
      ext Y; dsimp [L_j]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod]
    dsimp [P0, gaussianProductMeasure]
    rw [integral_prod_gaussianZero (fun p t =>
        Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * t -
          ((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2)))]
    have hfactor : ∀ p : Fin M × BinaryCube k,
        ∫ t : ℝ, Real.exp (((μ_alt j₁ p + μ_alt j₂ p) / σ ^ 2) * t -
          ((μ_alt j₁ p) ^ 2 + (μ_alt j₂ p) ^ 2) / (2 * σ ^ 2)) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
        Real.exp (μ_alt j₁ p * μ_alt j₂ p / σ ^ 2) := by
      intro p
      rw [integral_exp_linear_gaussianZero hσ]
      congr 1
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      field_simp [hσ2]; ring
    simp_rw [hfactor]
    rw [← Real.exp_sum]
    by_cases hjj : j₁ = j₂
    · subst hjj
      simp only [↓reduceIte]
      congr 1
      have hsum : ∑ p : Fin M × BinaryCube k, μ_alt j₁ p * μ_alt j₁ p / σ ^ 2 =
          ∑ x : BinaryCube k, Δ ^ 2 / σ ^ 2 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j₁]
        · refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [μ_alt]; simp only [↓reduceIte]
          have hp2 : (parityChar k x) ^ 2 = 1 := by
            unfold parityChar; split_ifs <;> norm_num
          have : Δ * parityChar k x * (Δ * parityChar k x) = Δ ^ 2 * (parityChar k x) ^ 2 := by ring
          rw [this, hp2, mul_one]
        · intro j _ hne
          refine Finset.sum_eq_zero fun x _ => by simp [μ_alt, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : Fintype.card (BinaryCube k) = 2 ^ (k + 1) := by simp [BinaryCube]
      rw [hcard]; push_cast; ring
    · simp only [hjj, ↓reduceIte]
      have hsum0 : ∑ p : Fin M × BinaryCube k, μ_alt j₁ p * μ_alt j₂ p / σ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        dsimp [μ_alt]
        by_cases h1 : p.1 = j₁
        · simp [h1, hjj]
        · simp [h1]
      rw [hsum0, Real.exp_zero]
  let Lbar : ((Fin M × BinaryCube k) → ℝ) → ℝ := fun Y => (1 / (M : ℝ)) * ∑ j : Fin M, L_j j Y
  have hLbar_int : Integrable Lbar P0 := (integrable_finsetSum _ fun j _ => hL_int j).const_mul _
  have hLbar_sq_expand : (fun Y => (Lbar Y - 1) ^ 2) = fun Y =>
      ((1 / (M : ℝ) ^ 2) * (∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) - 2 * Lbar Y) + 1 := by
    ext Y; dsimp [Lbar]
    have hsq : (∑ j : Fin M, L_j j Y) ^ 2 = ∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y := by
      rw [sq, Finset.sum_mul_sum]
    calc ((1 / (M : ℝ)) * ∑ j : Fin M, L_j j Y - 1) ^ 2
        = (1 / (M : ℝ) ^ 2) * (∑ j : Fin M, L_j j Y) ^ 2 - 2 * ((1 / (M : ℝ)) * ∑ j : Fin M, L_j j Y) + 1 := by ring
      _ = ((1 / (M : ℝ) ^ 2) * (∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) -
            2 * ((1 / (M : ℝ)) * ∑ j : Fin M, L_j j Y)) + 1 := by rw [hsq]
  have hLbar_sq_int : Integrable (fun Y => (Lbar Y - 1) ^ 2) P0 := by
    rw [hLbar_sq_expand]
    have h1 : Integrable (fun Y => ∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) P0 :=
      integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => hL_mul_int j₁ j₂
    exact ((h1.const_mul _).sub (hLbar_int.const_mul 2)).add (integrable_const 1)
  have hchi2 : ∫ Y, (Lbar Y - 1) ^ 2 ∂P0 =
      (Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) - 1) / (M : ℝ) := by
    have h1 : Integrable (fun Y => ∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) P0 :=
      integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => hL_mul_int j₁ j₂
    have h12 : Integrable (fun Y => (1 / (M : ℝ) ^ 2) *
        (∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) - 2 * Lbar Y) P0 :=
      (h1.const_mul _).sub (hLbar_int.const_mul 2)
    rw [hLbar_sq_expand, integral_add h12 (integrable_const 1),
      integral_sub (h1.const_mul _) (hLbar_int.const_mul 2), integral_const_mul, integral_const_mul,
      integral_const]
    have hLbar_mean : ∫ Y, Lbar Y ∂P0 = 1 := by
      dsimp [Lbar]
      rw [integral_const_mul, integral_finsetSum _ fun j _ => hL_int j]
      simp_rw [hL_mean]
      simp [hM_pos.ne']
    have hdouble : ∫ Y, (∑ j₁ : Fin M, ∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) ∂P0 =
        (M : ℝ) * Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) + ((M : ℝ) ^ 2 - (M : ℝ)) := by
      rw [integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => hL_mul_int j₁ j₂]
      have hinner : ∀ j₁ : Fin M,
          ∫ Y, (∑ j₂ : Fin M, L_j j₁ Y * L_j j₂ Y) ∂P0 =
          Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) + ((M : ℝ) - 1) := by
        intro j₁
        rw [integral_finsetSum _ fun j₂ _ => hL_mul_int j₁ j₂]
        simp_rw [hL_prod_int]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        simp only [↓reduceIte]
        have hoff : ∑ j₂ ∈ Finset.univ.erase j₁,
            (if j₁ = j₂ then Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) else 1) = (M : ℝ) - 1 := by
          have h1 : ∑ j₂ ∈ Finset.univ.erase j₁,
              (if j₁ = j₂ then Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) else 1) =
              ∑ _j₂ ∈ Finset.univ.erase j₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun j₂ hj₂ => by simp [(Finset.ne_of_mem_erase hj₂).symm]
          rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hM, Nat.cast_one]
        rw [hoff]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hLbar_mean, hdouble]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    field_simp [hM_pos.ne']
    ring
  have hPj_R : ∀ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R =
      ∫ Y in R, L_j j Y ∂P0 := by
    intro j
    rw [gaussianProductMeasure_eq_withDensity (μ_alt j) hσ, measureReal_def,
      withDensity_apply _ hR_meas]
    have hne : ∫⁻ Y in R, ENNReal.ofReal (L_j j Y) ∂P0 = ENNReal.ofReal (∫ Y in R, L_j j Y ∂P0) :=
      (ofReal_integral_eq_lintegral_ofReal (hL_int j).integrableOn
        (ae_of_all _ fun Y => hL_nonneg j Y)).symm
    rw [hne, ENNReal.toReal_ofReal (integral_nonneg fun Y => hL_nonneg j Y)]
  have havg_diff : (1 / (M : ℝ)) * (∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R) -
      P0.real R = ∫ Y in R, (Lbar Y - 1) ∂P0 := by
    simp_rw [hPj_R]
    rw [integral_sub hLbar_int.integrableOn (integrable_const 1).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    dsimp [Lbar]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hL_int j).integrableOn]
  have hchi2_lt : ∫ Y, (Lbar Y - 1) ^ 2 ∂P0 < (1 - α - β) ^ 2 := by
    rw [hchi2]
    have hlogM_nn : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hΔ2 : Δ ^ 2 ≤ c_lo ^ 2 * σ ^ 2 * Real.log ((M : ℝ) + 1) := by
      have h1 : Δ ^ 2 ≤ (c_lo * σ * Real.sqrt (Real.log ((M : ℝ) + 1))) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (mul_nonneg hc_pos.le hσ.le) (Real.sqrt_nonneg (Real.log ((M : ℝ) + 1)))]) hΔ
      calc Δ ^ 2 ≤ (c_lo * σ * Real.sqrt (Real.log ((M : ℝ) + 1))) ^ 2 := h1
        _ = c_lo ^ 2 * σ ^ 2 * (Real.sqrt (Real.log ((M : ℝ) + 1))) ^ 2 := by ring
        _ = c_lo ^ 2 * σ ^ 2 * Real.log ((M : ℝ) + 1) := by rw [Real.sq_sqrt hlogM_nn]
    have hexp_arg : (2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2 ≤ δ_gap * Real.log ((M : ℝ) + 1) := by
      have hc2 : c_lo ^ 2 = δ_gap / (2 : ℝ) ^ (k + 1) := Real.sq_sqrt (div_nonneg hδ_pos.le (by positivity))
      have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
      rw [div_le_iff₀ hσ2_pos]
      have h1 : (2 : ℝ) ^ (k + 1) * Δ ^ 2 ≤ (2 : ℝ) ^ (k + 1) * (c_lo ^ 2 * σ ^ 2 * Real.log ((M : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hΔ2 (by positivity)
      have h2 : (2 : ℝ) ^ (k + 1) * (c_lo ^ 2 * σ ^ 2 * Real.log ((M : ℝ) + 1)) =
          δ_gap * Real.log ((M : ℝ) + 1) * σ ^ 2 := by
        rw [hc2]; have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        field_simp [h2k]
      linarith
    have hexp_le : Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) ≤ ((M : ℝ) + 1) ^ δ_gap := by
      calc Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2)
          ≤ Real.exp (δ_gap * Real.log ((M : ℝ) + 1)) := Real.exp_le_exp.mpr hexp_arg
        _ = ((M : ℝ) + 1) ^ δ_gap := by
            rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (M : ℝ) + 1), mul_comm]
    calc (Real.exp ((2 : ℝ) ^ (k + 1) * Δ ^ 2 / σ ^ 2) - 1) / (M : ℝ)
        ≤ (((M : ℝ) + 1) ^ δ_gap - 1) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hM_pos.le
      _ ≤ δ_gap := rpow_sub_one_div_le hM_ge1 hδ_pos hδ_le1
      _ < (1 - α - β) ^ 2 := hδ_lt
  have hcs := sq_setIntegral_le_integral_sq hR_meas (hLbar_int.sub (integrable_const 1)) hLbar_sq_int
  have hsq_lt : ((1 / (M : ℝ)) * (∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R) -
      P0.real R) ^ 2 < (1 - α - β) ^ 2 := by
    rw [havg_diff]; exact lt_of_le_of_lt hcs hchi2_lt
  have hdiff_lt : (1 / (M : ℝ)) * (∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R) -
      P0.real R < 1 - α - β := by
    by_contra hge
    push Not at hge
    have hpos : 0 ≤ 1 - α - β := by linarith
    have : (1 - α - β) ^ 2 ≤ ((1 / (M : ℝ)) *
        (∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R) - P0.real R) ^ 2 :=
      sq_le_sq' (by linarith) hge
    linarith
  have havg_lt : (1 / (M : ℝ)) * (∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R) < 1 - β := by
    linarith
  have hex_j : ∃ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R < 1 - β := by
    by_contra hall
    push Not at hall
    have hge : (M : ℝ) * (1 - β) ≤ ∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R := by
      calc (M : ℝ) * (1 - β) = ∑ _j : Fin M, (1 - β) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R :=
            Finset.sum_le_sum fun j _ => hall j
    have hge2 : 1 - β ≤ (1 / (M : ℝ)) * ∑ j : Fin M, (gaussianProductMeasure (μ_alt j) (fun _ => σ)).real R := by
      rw [one_div_mul_eq_div, le_div_iff₀ hM_pos]; linarith
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j
  refine ⟨μ_alt j₀, ⟨j₀, hμ_sep j₀⟩, ?_⟩
  have : IsProbabilityMeasure (gaussianProductMeasure (μ_alt j₀) (fun _ => σ)) :=
    gaussianProductMeasure_isProbability _ _
  rw [probReal_compl_eq_one_sub hR_meas]
  linarith

/-- **Theorem 4(2)** proof: sharp minimax detection rate `Δ^* ≍_{k,α,β} σ √(log(M + 1))`. -/
theorem theorem_4_2_minimax_rate_proof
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
            β < (gaussianProductMeasure μ (fun _ => σ)).real Rᶜ) := by
  classical
  -- Constants
  let N_perm : ℕ := Fintype.card (EvenCube k ≃ OddCube k)
  have hN_perm_pos : 1 ≤ N_perm := Fintype.card_pos_iff.mpr ⟨evenOddFlipEquiv k⟩
  let N_cyc : ℝ := 2 * (N_perm : ℝ)
  have hN_cyc_ge2 : 2 ≤ N_cyc := by
    have : (1 : ℝ) ≤ (N_perm : ℝ) := by exact_mod_cast hN_perm_pos
    dsimp [N_cyc]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Lower bound constant c_lo
  let δ_gap : ℝ := min (1 / 2) ((1 - α - β) ^ 2 / 2)
  have hδ_pos : 0 < δ_gap := lt_min (by norm_num) (div_pos (sq_pos_of_pos (by linarith)) zero_lt_two)
  have hδ_le1 : δ_gap ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδ_lt : δ_gap < (1 - α - β) ^ 2 := by
    have hpos : 0 < (1 - α - β) ^ 2 := sq_pos_of_pos (by linarith)
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let c_lo : ℝ := Real.sqrt (δ_gap / ((2 : ℝ) ^ (k + 1)))
  have hc_pos : 0 < c_lo := Real.sqrt_pos.mpr (div_pos hδ_pos (by positivity))
  -- Upper bound constant C_hi
  let K_α : ℝ := Real.log (N_cyc / α) / Real.log 2 + 1
  have hK_α_pos : 0 < K_α := by
    have hgt1 : 1 < N_cyc / α := (one_lt_div hα0).mpr (by linarith)
    have hlog_pos : 0 < Real.log (N_cyc / α) := Real.log_pos hgt1
    dsimp [K_α]; positivity
  let K_β : ℝ := Real.log ((2 : ℝ) ^ k / β) / Real.log 2
  have hK_β_pos : 0 < K_β := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hgt1 : 1 < (2 : ℝ) ^ k / β := (one_lt_div hβ0).mpr (by linarith)
    exact div_pos (Real.log_pos hgt1) hlog2_pos
  let C_hi : ℝ := max c_lo ((Real.sqrt (2 * K_α) + Real.sqrt (2 * K_β)) / Real.sqrt 2)
  refine ⟨c_lo, C_hi, hc_pos, le_max_left _ _, ?_, ?_⟩
  · -- PART 1: UPPER BOUND TEST
    intro M hM σ Δ hσ hΔ
    haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
    have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM_ge : Real.log 2 ≤ Real.log ((M : ℝ) + 1) :=
      Real.log_le_log zero_lt_two (by linarith)
    have hlogM_pos : 0 < Real.log ((M : ℝ) + 1) := lt_of_lt_of_le hlog2_pos hlogM_ge
    let z : ℝ := Real.sqrt (2 * Real.log (N_cyc * (M : ℝ) / α))
    have harg_ge1 : 1 < N_cyc * (M : ℝ) / α := (one_lt_div hα0).mpr (by nlinarith)
    have hlog_pos : 0 < Real.log (N_cyc * (M : ℝ) / α) := Real.log_pos harg_ge1
    have hz_nonneg : 0 ≤ z := Real.sqrt_nonneg _
    -- Lift forward/backward matching cycles on cube j to Fin M × BinaryCube k
    let restrictJ (j : Fin M) : ((Fin M × BinaryCube k) → ℝ) →ₗ[ℝ] (BinaryCube k → ℝ) :=
      { toFun := fun φ x => φ (j, x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let cubeSubspace (j : Fin M) : Submodule ℝ ((Fin M × BinaryCube k) → ℝ) :=
      Submodule.comap (restrictJ j) (orderLeSubspace (id : BinaryCube k → BinaryCube k) k)
    let liftCyc (j : Fin M) (C : BalancedCycle (orderLeSubspace (id : BinaryCube k → BinaryCube k) k)) :
        BalancedCycle (cubeSubspace j) :=
      { m := C.m, hm := C.hm, u := fun r => (j, C.u r), v := fun r => (j, C.v r),
        w := C.w, hw := C.hw, hbal := fun φ hφ => C.hbal (fun x => φ (j, x)) hφ }
    let R : Set ((Fin M × BinaryCube k) → ℝ) :=
      ⋃ (j : Fin M) (π : EvenCube k ≃ OddCube k),
        ({ Y | z ≤ zScott (liftCyc j (forwardMatchingCycle k π)) (fun _ => σ) Y } ∪
         { Y | z ≤ zScott (liftCyc j (backwardMatchingCycle k π)) (fun _ => σ) Y })
    have hmeas_zScott : ∀ (j : Fin M) (C : BalancedCycle (orderLeSubspace (id : BinaryCube k → BinaryCube k) k)),
        Measurable (fun Y : (Fin M × BinaryCube k) → ℝ => zScott (liftCyc j C) (fun _ => σ) Y) := by
      intro j C
      unfold zScott
      have hne : (Finset.univ : Finset (Fin C.m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
      -- Infimum over a nonempty Finset of measurable functions is measurable
      have hm_edge : ∀ r : Fin C.m,
          Measurable (fun Y : (Fin M × BinaryCube k) → ℝ =>
            (Y (j, C.v r) - Y (j, C.u r)) / Real.sqrt (σ ^ 2 + σ ^ 2)) :=
        fun r => ((measurable_pi_apply (j, C.v r)).sub (measurable_pi_apply (j, C.u r))).div_const _
      have hfin : ∀ (S : Finset (Fin C.m)) (hS : S.Nonempty),
          Measurable (fun Y : (Fin M × BinaryCube k) → ℝ =>
            S.inf' hS (fun r => (Y (j, C.v r) - Y (j, C.u r)) / Real.sqrt (σ ^ 2 + σ ^ 2))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro h; exact (Finset.not_nonempty_empty h).elim
        | insert a s ha ih =>
          intro hS
          by_cases hs : s.Nonempty
          · have heq : (fun Y : (Fin M × BinaryCube k) → ℝ =>
                (insert a s).inf' hS (fun r => (Y (j, C.v r) - Y (j, C.u r)) / Real.sqrt (σ ^ 2 + σ ^ 2))) =
                fun Y => min ((Y (j, C.v a) - Y (j, C.u a)) / Real.sqrt (σ ^ 2 + σ ^ 2))
                  (s.inf' hs (fun r => (Y (j, C.v r) - Y (j, C.u r)) / Real.sqrt (σ ^ 2 + σ ^ 2))) := by
              ext Y; exact Finset.inf'_insert hs _
            rw [heq]
            exact (hm_edge a).min (ih hs)
          · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
            have heq : (fun Y : (Fin M × BinaryCube k) → ℝ =>
                (insert a ∅ : Finset (Fin C.m)).inf' hS (fun r => (Y (j, C.v r) - Y (j, C.u r)) / Real.sqrt (σ ^ 2 + σ ^ 2))) =
                fun Y => (Y (j, C.v a) - Y (j, C.u a)) / Real.sqrt (σ ^ 2 + σ ^ 2) := by
              ext Y; simp [Finset.inf'_singleton]
            rw [heq]
            exact hm_edge a
      exact hfin Finset.univ hne
    have hR_meas : MeasurableSet R :=
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun π =>
        (hmeas_zScott j (forwardMatchingCycle k π) measurableSet_Ici).union
        (hmeas_zScott j (backwardMatchingCycle k π) measurableSet_Ici)
    refine ⟨R, hR_meas, ?_, ?_⟩
    · -- Type-I error ≤ α under DisjointCubesNull M k μ
      intro μ hμ
      haveI : IsProbabilityMeasure (gaussianProductMeasure μ (fun _ => σ)) :=
        gaussianProductMeasure_isProbability μ (fun _ => σ)
      have hcycle_ne_fwd : ∀ (j : Fin M) (π : EvenCube k ≃ OddCube k) (r : Fin (2 ^ k)),
          (liftCyc j (forwardMatchingCycle k π)).u r ≠ (liftCyc j (forwardMatchingCycle k π)).v r := by
        intro j π r heq
        have hval := congrArg Prod.snd heq
        dsimp [liftCyc, forwardMatchingCycle] at hval
        let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
        have hE : Even (hammingWeight (eqv r).1) := (eqv r).2
        have hO : Odd (hammingWeight (π (eqv r)).1) := (π (eqv r)).2
        rw [hval] at hE
        exact (Nat.not_even_iff_odd.mpr hO) hE
      have hcycle_ne_bwd : ∀ (j : Fin M) (π : EvenCube k ≃ OddCube k) (r : Fin (2 ^ k)),
          (liftCyc j (backwardMatchingCycle k π)).u r ≠ (liftCyc j (backwardMatchingCycle k π)).v r :=
        fun j π r h => hcycle_ne_fwd j π r h.symm
      have hsingle_bound : ∀ (j : Fin M) (C : BalancedCycle (orderLeSubspace (id : BinaryCube k → BinaryCube k) k)),
          (∀ r : Fin C.m, (liftCyc j C).u r ≠ (liftCyc j C).v r) →
          (gaussianProductMeasure μ (fun _ => σ)).real { Y | z ≤ zScott (liftCyc j C) (fun _ => σ) Y } ≤
            α / (N_cyc * (M : ℝ)) := by
        intro j C hne
        obtain ⟨φ_j, g_j, hφ_j, hg_j, hμ_j⟩ := hμ j
        -- Extend φ_j to Fin M × BinaryCube k (value on other cubes does not affect liftCyc j C)
        let φ_ext : (Fin M × BinaryCube k) → ℝ := fun p => φ_j p.2
        have hφ_ext : φ_ext ∈ cubeSubspace j := hφ_j
        have hne_fin : (Finset.univ : Finset (Fin C.m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
        have hex : ∃ r : Fin C.m, φ_j (C.v r) ≤ φ_j (C.u r) := by
          by_contra hall; push Not at hall
          have hpos : 0 < ∑ r : Fin C.m, C.w r * (φ_j (C.v r) - φ_j (C.u r)) :=
            Finset.sum_pos (fun r _ => mul_pos (C.hw r) (sub_pos.mpr (hall r))) hne_fin
          linarith [C.hbal φ_j hφ_j]
        obtain ⟨r₀, hr₀⟩ := hex
        set s := Real.sqrt (σ ^ 2 + σ ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        have hsub : { Y : (Fin M × BinaryCube k) → ℝ | z ≤ zScott (liftCyc j C) (fun _ => σ) Y } ⊆
            { Y : (Fin M × BinaryCube k) → ℝ | z ≤ (Y (j, C.v r₀) - Y (j, C.u r₀)) / s } :=
          fun Y hY => le_trans hY (Finset.inf'_le
            (f := fun r : Fin C.m => (Y (j, C.v r) - Y (j, C.u r)) / s) (Finset.mem_univ r₀))
        have hlaw := edge_std_hasLaw μ (fun _ => σ) (fun _ => hσ) (hne r₀)
        have hmeas_eq : (gaussianProductMeasure μ (fun _ => σ)).real
            { Y | z ≤ (Y (j, C.v r₀) - Y (j, C.u r₀)) / s } =
            (gaussianReal ((μ (j, C.v r₀) - μ (j, C.u r₀)) / s) 1).real (Set.Ici z) := by
          dsimp only [liftCyc] at hlaw
          rw [← hlaw.map_eq]
          simp only [measureReal_def]
          rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
          rfl
        have hmean_le : (μ (j, C.v r₀) - μ (j, C.u r₀)) / s ≤ 0 := by
          rw [hμ_j (C.v r₀), hμ_j (C.u r₀)]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg_j hr₀)) hs_pos.le
        have htail : (gaussianReal 0 1).real (Set.Ici z) ≤ α / (N_cyc * (M : ℝ)) := by
          calc (gaussianReal 0 1).real (Set.Ici z)
              ≤ Real.exp (-z ^ 2 / 2) := gaussianReal_tail_le_exp hz_nonneg
            _ = Real.exp (-Real.log (N_cyc * (M : ℝ) / α)) := by
                congr 1; dsimp [z]; rw [Real.sq_sqrt (by linarith)]; ring
            _ = (N_cyc * (M : ℝ) / α)⁻¹ := by
                rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = α / (N_cyc * (M : ℝ)) := by field_simp
        exact le_trans (measureReal_mono hsub) (hmeas_eq ▸ le_trans (gaussianReal_Ici_mono_mean hmean_le z) htail)
      calc (gaussianProductMeasure μ (fun _ => σ)).real R
          ≤ ∑ j : Fin M, (gaussianProductMeasure μ (fun _ => σ)).real
              (⋃ π : EvenCube k ≃ OddCube k,
                ({ Y | z ≤ zScott (liftCyc j (forwardMatchingCycle k π)) (fun _ => σ) Y } ∪
                 { Y | z ≤ zScott (liftCyc j (backwardMatchingCycle k π)) (fun _ => σ) Y })) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ j : Fin M, ∑ π : EvenCube k ≃ OddCube k,
              (gaussianProductMeasure μ (fun _ => σ)).real
                ({ Y | z ≤ zScott (liftCyc j (forwardMatchingCycle k π)) (fun _ => σ) Y } ∪
                 { Y | z ≤ zScott (liftCyc j (backwardMatchingCycle k π)) (fun _ => σ) Y }) :=
            Finset.sum_le_sum fun j _ => measureReal_iUnion_fintype_le _
        _ ≤ ∑ j : Fin M, ∑ π : EvenCube k ≃ OddCube k,
              (α / (N_cyc * (M : ℝ)) + α / (N_cyc * (M : ℝ))) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun π _ =>
              le_trans (measureReal_union_le _ _)
                (add_le_add (hsingle_bound j _ (hcycle_ne_fwd j π)) (hsingle_bound j _ (hcycle_ne_bwd j π)))
        _ = α := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            change (M : ℝ) * ((N_perm : ℝ) * (α / (2 * (N_perm : ℝ) * (M : ℝ)) + α / (2 * (N_perm : ℝ) * (M : ℝ)))) = α
            have hMne : (M : ℝ) ≠ 0 := by linarith
            have hNne : (N_perm : ℝ) ≠ 0 := by
              have hN1 : (1 : ℝ) ≤ (N_perm : ℝ) := by exact_mod_cast hN_perm_pos
              linarith
            field_simp [hMne, hNne]
            ring
    · -- Type-II error ≤ β under alternative ∃ j, Δ ≤ deltaStar k (μ_j)
      rintro μ ⟨j₀, hΔ_j₀⟩
      haveI : IsProbabilityMeasure (gaussianProductMeasure μ (fun _ => σ)) :=
        gaussianProductMeasure_isProbability μ (fun _ => σ)
      have hΔ_pos : 0 < Δ := by
        have hC_pos : 0 < C_hi := lt_of_lt_of_le hc_pos (le_max_left _ _)
        exact lt_of_lt_of_le (by positivity) hΔ
      -- Extract an attaining forward or backward parity bijection on cube j₀ from Theorem 2(1)
      have hth21 := theorem_2_1_parity_bottleneck_proof k hk (fun x => μ (j₀, x)) (fun _ => 1) (fun _ => zero_lt_one)
      obtain ⟨π_f, hπ_f⟩ := hth21.2.1
      obtain ⟨π_b, hπ_b⟩ := hth21.2.2
      have hdelta_eq : deltaStar k (fun x => μ (j₀, x)) =
          max 0 (max (matchingForwardMargin k (fun x => μ (j₀, x)) (fun _ => 1) π_f)
                     (matchingBackwardMargin k (fun x => μ (j₀, x)) (fun _ => 1) π_b)) := by
        unfold deltaStar; rw [hth21.1]; unfold parityBottleneckRHS; rw [← hπ_f, ← hπ_b]
      rw [hdelta_eq] at hΔ_j₀
      -- Therefore either forward matching π_f or backward matching π_b achieves ≥ Δ on every edge!
      have hex_cyc : ∃ C : BalancedCycle (orderLeSubspace (id : BinaryCube k → BinaryCube k) k),
          C.m = 2 ^ k ∧
          (∀ r : Fin C.m, (j₀, C.u r) ≠ (j₀, C.v r)) ∧
          (∀ r : Fin C.m, 2 * Δ ≤ μ (j₀, C.v r) - μ (j₀, C.u r)) ∧
          { Y : (Fin M × BinaryCube k) → ℝ | z ≤ zScott (liftCyc j₀ C) (fun _ => σ) Y } ⊆ R := by
        have hmax_ge : Δ ≤ max (matchingForwardMargin k (fun x => μ (j₀, x)) (fun _ => 1) π_f)
            (matchingBackwardMargin k (fun x => μ (j₀, x)) (fun _ => 1) π_b) := by
          rcases max_choice 0 (max (matchingForwardMargin k (fun x => μ (j₀, x)) (fun _ => 1) π_f)
              (matchingBackwardMargin k (fun x => μ (j₀, x)) (fun _ => 1) π_b)) with h0 | h1
          · linarith
          · linarith
        rcases le_max_iff.mp hmax_ge with hf | hb
        · refine ⟨forwardMatchingCycle k π_f, rfl, fun r heq => ?_, fun r => ?_, ?_⟩
          · have hval := congrArg Prod.snd heq
            dsimp [forwardMatchingCycle] at hval
            let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
            have hE := (eqv r).2; have hO := (π_f (eqv r)).2
            rw [hval] at hE; exact (Nat.not_even_iff_odd.mpr hO) hE
          · rw [matchingForwardMargin_eq_inf'] at hf
            let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
            have hinf := Finset.inf'_le (f := fun u : EvenCube k => (μ (j₀, (π_f u).1) - μ (j₀, u.1)) / (1 + 1))
              (Finset.mem_univ (eqv r))
            dsimp [forwardMatchingCycle]; linarith
          · intro Y hY
            exact Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨π_f, Or.inl hY⟩⟩
        · refine ⟨backwardMatchingCycle k π_b, rfl, fun r heq => ?_, fun r => ?_, ?_⟩
          · have hval := congrArg Prod.snd heq
            dsimp [backwardMatchingCycle, forwardMatchingCycle] at hval
            let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
            have hE := (eqv r).2; have hO := (π_b (eqv r)).2
            rw [← hval] at hE; exact (Nat.not_even_iff_odd.mpr hO) hE
          · rw [matchingBackwardMargin_eq_inf'] at hb
            let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
            have hinf := Finset.inf'_le (f := fun u : EvenCube k => (μ (j₀, u.1) - μ (j₀, (π_b u).1)) / (1 + 1))
              (Finset.mem_univ (eqv r))
            dsimp [backwardMatchingCycle, forwardMatchingCycle]; linarith
          · intro Y hY
            exact Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨π_b, Or.inr hY⟩⟩
      obtain ⟨C, hCm, hCne, hCgap, hCsub⟩ := hex_cyc
      -- Bound the margin √2 Δ / σ - z ≥ √(2 log (2^k / β))
      have hz_bound : z ≤ Real.sqrt (2 * K_α) * Real.sqrt (Real.log ((M : ℝ) + 1)) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hlog_split : Real.log (N_cyc * (M : ℝ) / α) ≤ K_α * Real.log ((M : ℝ) + 1) := by
          have h1 : Real.log (N_cyc * (M : ℝ) / α) = Real.log (N_cyc / α) + Real.log (M : ℝ) := by
            rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity)]
          have h2 : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 1) :=
            Real.log_le_log (by linarith) (by linarith)
          have h3 : Real.log (N_cyc / α) ≤ (Real.log (N_cyc / α) / Real.log 2) * Real.log ((M : ℝ) + 1) := by
            have hgt1 : 1 < N_cyc / α := (one_lt_div hα0).mpr (by linarith)
            have hpos : 0 ≤ Real.log (N_cyc / α) := (Real.log_pos hgt1).le
            calc Real.log (N_cyc / α) = (Real.log (N_cyc / α) / Real.log 2) * Real.log 2 := by
                  field_simp [hlog2_pos.ne']
              _ ≤ (Real.log (N_cyc / α) / Real.log 2) * Real.log ((M : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hlogM_ge (div_nonneg hpos hlog2_pos.le)
          dsimp [K_α]; linarith
        linarith
      have hβ_bound : Real.sqrt (2 * Real.log ((2 : ℝ) ^ k / β)) ≤
          Real.sqrt (2 * K_β) * Real.sqrt (Real.log ((M : ℝ) + 1)) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : Real.log ((2 : ℝ) ^ k / β) = K_β * Real.log 2 := by
          dsimp [K_β]; field_simp [hlog2_pos.ne']
        have h2 : K_β * Real.log 2 ≤ K_β * Real.log ((M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlogM_ge hK_β_pos.le
        linarith
      have hgap_std : z + Real.sqrt (2 * Real.log ((2 : ℝ) ^ k / β)) ≤ Real.sqrt 2 * Δ / σ := by
        have hC_ge : (Real.sqrt (2 * K_α) + Real.sqrt (2 * K_β)) / Real.sqrt 2 ≤ C_hi := le_max_right _ _
        have h1 : (Real.sqrt (2 * K_α) + Real.sqrt (2 * K_β)) * Real.sqrt (Real.log ((M : ℝ) + 1)) ≤
            Real.sqrt 2 * (C_hi * Real.sqrt (Real.log ((M : ℝ) + 1))) := by
          have h2 : Real.sqrt (2 * K_α) + Real.sqrt (2 * K_β) ≤ Real.sqrt 2 * C_hi :=
            (div_le_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp hC_ge
          calc (Real.sqrt (2 * K_α) + Real.sqrt (2 * K_β)) * Real.sqrt (Real.log ((M : ℝ) + 1))
              ≤ (Real.sqrt 2 * C_hi) * Real.sqrt (Real.log ((M : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
            _ = Real.sqrt 2 * (C_hi * Real.sqrt (Real.log ((M : ℝ) + 1))) := by ring
        have h2 : C_hi * Real.sqrt (Real.log ((M : ℝ) + 1)) ≤ Δ / σ := by
          rw [le_div_iff₀ hσ]; linarith
        have h3 : Real.sqrt 2 * (C_hi * Real.sqrt (Real.log ((M : ℝ) + 1))) ≤ Real.sqrt 2 * Δ / σ := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
        linarith
      -- Union bound over the 2^k edges of C
      set s := Real.sqrt (σ ^ 2 + σ ^ 2)
      have hs_eq : s = Real.sqrt 2 * σ := by
        dsimp [s]
        have : σ ^ 2 + σ ^ 2 = 2 * σ ^ 2 := by ring
        rw [this, Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
      have hRc_sub : Rᶜ ⊆ ⋃ r : Fin C.m, { Y : (Fin M × BinaryCube k) → ℝ |
          (Y (j₀, C.v r) - Y (j₀, C.u r)) / s < z } := by
        intro Y hY
        have hnot : ¬ (z ≤ zScott (liftCyc j₀ C) (fun _ => σ) Y) := fun h => hY (hCsub h)
        push Not at hnot
        have hne_fin : (Finset.univ : Finset (Fin C.m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm)
        obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' hne_fin
          (fun r : Fin C.m => (Y (j₀, C.v r) - Y (j₀, C.u r)) / s)
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        change (Y (j₀, C.v r) - Y (j₀, C.u r)) / s < z
        rw [← hr]; exact hnot
      calc (gaussianProductMeasure μ (fun _ => σ)).real Rᶜ
          ≤ (gaussianProductMeasure μ (fun _ => σ)).real
              (⋃ r : Fin C.m, { Y | (Y (j₀, C.v r) - Y (j₀, C.u r)) / s < z }) :=
            measureReal_mono hRc_sub
        _ ≤ ∑ r : Fin C.m, (gaussianProductMeasure μ (fun _ => σ)).real
              { Y | (Y (j₀, C.v r) - Y (j₀, C.u r)) / s < z } :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _r : Fin C.m, β / ((2 : ℝ) ^ k) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hlaw := edge_std_hasLaw μ (fun _ => σ) (fun _ => hσ) (hCne r)
            have hmeas_eq : (gaussianProductMeasure μ (fun _ => σ)).real
                { Y | (Y (j₀, C.v r) - Y (j₀, C.u r)) / s < z } =
                (gaussianReal ((μ (j₀, C.v r) - μ (j₀, C.u r)) / s) 1).real (Set.Iio z) := by
              rw [← hlaw.map_eq]
              simp only [measureReal_def]
              rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
              rfl
            rw [hmeas_eq]
            have hm_ge : Real.sqrt 2 * Δ / σ ≤ (μ (j₀, C.v r) - μ (j₀, C.u r)) / s := by
              rw [hs_eq]
              have h1 : 2 * Δ / (Real.sqrt 2 * σ) ≤ (μ (j₀, C.v r) - μ (j₀, C.u r)) / (Real.sqrt 2 * σ) :=
                div_le_div_of_nonneg_right (hCgap r) (by positivity)
              have h2 : 2 * Δ / (Real.sqrt 2 * σ) = Real.sqrt 2 * Δ / σ := by
                have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
                have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
                field_simp [hs2_ne, hσ.ne']
                nlinarith
              linarith
            have hdiff_ge : Real.sqrt (2 * Real.log ((2 : ℝ) ^ k / β)) ≤
                (μ (j₀, C.v r) - μ (j₀, C.u r)) / s - z := by linarith
            have hzm : z ≤ (μ (j₀, C.v r) - μ (j₀, C.u r)) / s := by
              have : 0 ≤ Real.sqrt (2 * Real.log ((2 : ℝ) ^ k / β)) := Real.sqrt_nonneg _
              linarith
            have hsq : 2 * Real.log ((2 : ℝ) ^ k / β) ≤ ((μ (j₀, C.v r) - μ (j₀, C.u r)) / s - z) ^ 2 := by
              have hlog_nn : 0 ≤ 2 * Real.log ((2 : ℝ) ^ k / β) := by
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
                have hgt1 : 1 < (2 : ℝ) ^ k / β := (one_lt_div hβ0).mpr (by linarith)
                linarith [Real.log_pos hgt1]
              calc 2 * Real.log ((2 : ℝ) ^ k / β)
                  = (Real.sqrt (2 * Real.log ((2 : ℝ) ^ k / β))) ^ 2 := (Real.sq_sqrt hlog_nn).symm
                _ ≤ ((μ (j₀, C.v r) - μ (j₀, C.u r)) / s - z) ^ 2 :=
                    sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * Real.log ((2 : ℝ) ^ k / β))]) hdiff_ge
            calc (gaussianReal ((μ (j₀, C.v r) - μ (j₀, C.u r)) / s) 1).real (Set.Iio z)
                ≤ Real.exp (-((μ (j₀, C.v r) - μ (j₀, C.u r)) / s - z) ^ 2 / 2) :=
                  gaussianReal_Iio_le_exp hzm
              _ ≤ Real.exp (-(2 * Real.log ((2 : ℝ) ^ k / β)) / 2) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = Real.exp (-Real.log ((2 : ℝ) ^ k / β)) := by ring_nf
              _ = β / (2 : ℝ) ^ k := by
                  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ = β := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCm]
            push_cast
            have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
            field_simp [h2k]
  · -- PART 2: LOWER BOUND (LE CAM / CHI-SQUARED MIXTURE)
    exact minimax_lower_bound k hk α β δ_gap hαβ hδ_pos hδ_le1 hδ_lt

end EpistasisDuality
