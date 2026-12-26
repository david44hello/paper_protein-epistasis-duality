/-
Copyright (c) 2026 Philip Hierhager.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0

Adapted from `OptimizationDynamics.Convex.LinearProgramming` (Apache-2.0) to provide
closedness of finitely generated cones, conical Carathéodory reduction, Farkas's lemma
(equality and inequality forms), and Gordan's alternative theorem.
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace BigOperators

namespace EpistasisDuality.Farkas

section FinitelyGeneratedCone

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conic hull (nonnegative linear span) of a finite family of vectors `v : J → E`. -/
def conicSpan [Fintype J] (v : J → E) : Set E :=
  {x | ∃ c : J → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • v j = x}

/-- Conical Carathéodory theorem: every point in a finitely generated cone is a nonnegative
linear combination of a linearly independent subset of generators. -/
theorem exists_linearIndependent_sub_conicSpan [Fintype J] (v : J → E) {x : E}
    (hx : x ∈ conicSpan v) :
    ∃ (S : Finset J), LinearIndependent ℝ (fun j : S ↦ v j) ∧
      ∃ c : S → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j : S, c j • v j = x := by
  classical
  have hgen : ∀ (n : ℕ) (S : Finset J), S.card = n →
      (∃ c : S → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j : S, c j • v j = x) →
      ∃ (T : Finset J), LinearIndependent ℝ (fun j : T ↦ v j) ∧
        ∃ d : T → ℝ, (∀ j, 0 ≤ d j) ∧ ∑ j : T, d j • v j = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro S rfl ⟨c, hc0, hcsum⟩
      by_cases hli : LinearIndependent ℝ (fun j : S ↦ v j)
      · exact ⟨S, hli, c, hc0, hcsum⟩
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨α₀, hα₀sum, j₀, hj₀ne⟩ := hli
        let α : S → ℝ := if 0 < α₀ j₀ then α₀ else -α₀
        have hαsum : ∑ j : S, α j • v j = 0 := by
          by_cases hpos : 0 < α₀ j₀
          · have hEq : α = α₀ := by ext j; simp [α, hpos]
            rw [hEq, hα₀sum]
          · have hEq : α = -α₀ := by ext j; simp [α, hpos]
            rw [hEq]
            simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hα₀sum
        have hj₀pos : 0 < α j₀ := by
          dsimp [α]
          split_ifs with h
          · exact h
          · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hj₀ne)
        let P : Finset S := univ.filter (fun j : S ↦ 0 < α j)
        have hPne : P.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀pos⟩⟩
        obtain ⟨jmin, hjmin_mem, hjmin_le⟩ :=
          P.exists_min_image (fun j : S ↦ c j / α j) hPne
        have hjmin_pos : 0 < α jmin := (mem_filter.mp hjmin_mem).2
        let t : ℝ := c jmin / α jmin
        have ht0 : 0 ≤ t := div_nonneg (hc0 jmin) hjmin_pos.le
        let c' : S → ℝ := fun j ↦ c j - t * α j
        have hc'0 (j : S) : 0 ≤ c' j := by
          dsimp [c']
          by_cases hj : 0 < α j
          · have hle := hjmin_le j (mem_filter.mpr ⟨mem_univ _, hj⟩)
            have hmul : t * α j ≤ c j := (le_div_iff₀ hj).mp hle
            linarith
          · have hle : α j ≤ 0 := not_lt.mp hj
            have hneg : 0 ≤ -(t * α j) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hle)
            linarith [hc0 j]
        have hc'min : c' jmin = 0 := by
          dsimp [c', t]
          rw [div_mul_cancel₀ _ hjmin_pos.ne']
          ring
        have hc'sum : ∑ j : S, c' j • v j = x := by
          calc ∑ j : S, (c j - t * α j) • v j
              = ∑ j : S, (c j • v j - t • (α j • v j)) := by
                  refine sum_congr rfl fun j _ ↦ ?_
                  rw [sub_smul, smul_smul]
            _ = (∑ j : S, c j • v j) - t • ∑ j : S, α j • v j := by
                  rw [sum_sub_distrib, smul_sum]
            _ = x := by rw [hcsum, hαsum, smul_zero, sub_zero]
        let S' : Finset J := S.erase jmin.1
        have hcard : S'.card < S.card := card_erase_lt_of_mem jmin.2
        have hsub : ∀ j : S', j.1 ∈ S := fun j ↦ mem_of_mem_erase j.2
        let d : S' → ℝ := fun j ↦ c' ⟨j.1, hsub j⟩
        have hd0 : ∀ j : S', 0 ≤ d j := fun j ↦ hc'0 ⟨j.1, hsub j⟩
        have hdsum : ∑ j : S', d j • v j = x := by
          rw [← hc'sum]
          have hsplit : ∑ j : S, c' j • v j =
              c' jmin • v jmin + ∑ j ∈ (univ : Finset S).erase jmin, c' j • v j :=
            (add_sum_erase univ (fun j : S ↦ c' j • v j) (mem_univ jmin)).symm
          rw [hsplit, hc'min, zero_smul, zero_add]
          refine Finset.sum_bij (fun (j : S') _ ↦ (⟨j.1, hsub j⟩ : S)) ?_ ?_ ?_ ?_
          · intro j _
            rw [mem_erase]
            exact ⟨fun h ↦ (mem_erase.mp j.2).1 (congrArg Subtype.val h), mem_univ _⟩
          · intro j₁ _ j₂ _ h
            exact Subtype.ext (congrArg (fun (x : S) ↦ x.1) h)
          · intro j hj
            rw [mem_erase] at hj
            exact ⟨⟨j.1, mem_erase.mpr ⟨fun h ↦ hj.1 (Subtype.ext h), j.2⟩⟩, mem_univ _, rfl⟩
          · intro j _
            rfl
        exact ih S'.card hcard S' rfl ⟨d, hd0, hdsum⟩
  obtain ⟨c, hc0, hcsum⟩ := hx
  exact hgen Finset.univ.card Finset.univ rfl ⟨fun j ↦ c j.1, fun j ↦ hc0 j.1, by
    simpa only [Finset.univ_eq_attach] using
      (Finset.sum_coe_sort univ fun j ↦ c j • v j).trans hcsum⟩

private theorem isClosed_conicSpan_of_linearIndependent {ι : Type*} [Fintype ι] (w : ι → E)
    (hw : LinearIndependent ℝ w) :
    IsClosed (conicSpan w) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c ↦ ∑ i, c i • w i
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun r a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_sum, smul_smul] }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    ext i
    exact (Fintype.linearIndependent_iff.mp hw) c hc i
  by_cases hι : IsEmpty ι
  · have hsingle : conicSpan w = {0} := by
      ext x
      simp only [conicSpan, mem_ofPred_eq, mem_singleton_iff, univ_eq_empty, sum_empty]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, fun _ ↦ le_rfl, h.symm⟩⟩
    rw [hsingle]
    exact isClosed_singleton
  have hne : Nonempty ι := not_isEmpty_iff.mp hι
  have hS_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
    obtain ⟨i₀⟩ := hne
    refine ⟨Pi.single i₀ 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  have hLcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne (hLcont.norm.continuousOn)
  let δ : ℝ := ‖L c₀‖
  have hδpos : 0 < δ := by
    dsimp [δ]
    rw [norm_pos_iff]
    intro hc₀_zero
    have hc₀_eq : c₀ = 0 := hLinj (hc₀_zero.trans (map_zero L).symm)
    rw [Metric.mem_sphere, dist_zero_right, hc₀_eq, norm_zero] at hc₀_mem
    norm_num at hc₀_mem
  have hcoercive (c : ι → ℝ) : δ * ‖c‖ ≤ ‖L c‖ := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hmem : (‖c‖⁻¹ • c) ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm.ne']
      have hmin := hc₀_min hmem
      change δ ≤ ‖L (‖c‖⁻¹ • c)‖ at hmin
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hnorm] at hmin
      exact hmin
  rw [← isSeqClosed_iff_isClosed]
  intro y x hy hlim
  choose c hc0 hcsum using hy
  obtain ⟨R, hR⟩ := (hlim.cauchySeq.isBounded_range).exists_norm_le
  have hc_ball (n : ℕ) : c n ∈ Metric.closedBall (0 : ι → ℝ) (R / δ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hcoercive (c n)
    have h2 : ‖L (c n)‖ ≤ R := by
      change ‖∑ i, c n i • w i‖ ≤ R
      rw [hcsum n]
      exact hR (y n) (mem_range_self n)
    exact (le_div_iff₀ hδpos).mpr (by linarith)
  obtain ⟨c_lim, _, φ, hφ, hclim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) (R / δ)).isSeqCompact hc_ball
  refine ⟨c_lim, fun i ↦ ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hclim)
    (fun n ↦ hc0 (φ n) i), ?_⟩
  have hLlim : Tendsto (fun n ↦ L (c (φ n))) atTop (𝓝 (L c_lim)) :=
    hLcont.continuousAt.tendsto.comp hclim
  have hy_sub : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 x) := hlim.comp hφ.tendsto_atTop
  have hEq : (fun n ↦ L (c (φ n))) = (fun n ↦ y (φ n)) := funext fun n ↦ hcsum (φ n)
  rw [hEq] at hLlim
  exact tendsto_nhds_unique hLlim hy_sub

/-- Every finitely generated cone in a finite-dimensional real normed space is closed. -/
theorem isClosed_conicSpan [Fintype J] (v : J → E) : IsClosed (conicSpan v) := by
  classical
  let K : Finset (Finset J) :=
    univ.filter (fun S : Finset J ↦ LinearIndependent ℝ (fun j : S ↦ v j))
  have hunion : conicSpan v = ⋃ S ∈ K, conicSpan (fun j : S ↦ v j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hli, c, hc0, hcsum⟩ := exists_linearIndependent_sub_conicSpan v hx
      exact mem_biUnion (mem_filter.mpr ⟨mem_univ _, hli⟩) ⟨c, hc0, hcsum⟩
    · intro hx
      rw [mem_iUnion₂] at hx
      obtain ⟨S, _, c, hc0, hcsum⟩ := hx
      refine ⟨fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0, fun j ↦ ?_, ?_⟩
      · by_cases hj : j ∈ S <;> simp [hj, hc0]
      · rw [← hcsum]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
        rw [← Finset.sum_attach S (fun j ↦ (if hj : j ∈ S then c ⟨j, hj⟩ else 0) • v j)]
        refine sum_congr rfl fun j _ ↦ ?_
        simp [j.2]
  rw [hunion]
  exact K.finite_toSet.isClosed_biUnion fun S hS ↦
    isClosed_conicSpan_of_linearIndependent _ (mem_filter.mp hS).2

end FinitelyGeneratedCone

section Farkas

variable {I J : Type*} [Fintype I] [Fintype J]

private def conicSpanProperCone (v : J → EuclideanSpace ℝ I) :
    ProperCone ℝ (EuclideanSpace ℝ I) where
  carrier := conicSpan v
  zero_mem' := ⟨0, fun _ ↦ le_rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ + c₂, fun j ↦ add_nonneg (hc₁ j) (hc₂ j), ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
  smul_mem' r _ := by
    rintro ⟨c, hc, rfl⟩
    refine ⟨fun j ↦ (r : ℝ) * c j, fun j ↦ mul_nonneg r.2 (hc j), ?_⟩
    rw [smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_smul]
    rfl
  isClosed' := isClosed_conicSpan v

private theorem dotProduct_mulVec_comm (A : Matrix I J ℝ) (x : J → ℝ) (y : I → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Farkas's lemma (equality form): `A x = b, x ≥ 0` is feasible iff every `y` with `Aᵀ y ≥ 0`
satisfies `b ⬝ᵥ y ≥ 0`. -/
theorem farkas_lemma_eq (A : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ∀ y : I → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ b ⬝ᵥ y := by
  classical
  constructor
  · rintro ⟨x, hx0, rfl⟩ y hy
    rw [dotProduct_mulVec_comm]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy j) (hx0 j)
  · intro hdual
    let v : J → EuclideanSpace ℝ I := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
    let C := conicSpanProperCone v
    let b' : EuclideanSpace ℝ I := WithLp.toLp 2 b
    by_contra! hnot
    have hb_not : b' ∉ C := by
      rintro ⟨x, hx0, hxsum⟩
      apply hnot x hx0
      ext i
      have hi := congrArg (fun z : EuclideanSpace ℝ I ↦ z i) hxsum
      simpa [b', v, mulVec, dotProduct, mul_comm] using hi
    obtain ⟨y', hC, hyb⟩ := C.hyperplane_separation' hb_not
    let y : I → ℝ := WithLp.ofLp y'
    have hAy (j : J) : 0 ≤ (Aᵀ *ᵥ y) j := by
      have hvj : v j ∈ (C : Set (EuclideanSpace ℝ I)) := by
        change v j ∈ conicSpan v
        refine ⟨(Pi.single j (1 : ℝ) : J → ℝ), fun k ↦ ?_, by simp [v]⟩
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      have h := hC (v j) hvj
      simpa [PiLp.inner_apply, v, y, mulVec, dotProduct, mul_comm] using h
    have hby : b ⬝ᵥ y < 0 := by
      simpa [PiLp.inner_apply, b', y, dotProduct, mul_comm] using hyb
    linarith [hdual y hAy]

/-- Farkas's lemma (unrestricted primal form): `A x ≤ b` (for unrestricted `x : J → ℝ`) is
feasible iff every `y ≥ 0` with `Aᵀ y = 0` satisfies `b ⬝ᵥ y ≥ 0`. -/
theorem farkas_lemma_le_free (A : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, ∀ i, (A *ᵥ x) i ≤ b i) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → Aᵀ *ᵥ y = 0 → 0 ≤ b ⬝ᵥ y := by
  classical
  let M : Matrix I ((J ⊕ J) ⊕ I) ℝ := Matrix.of fun i k ↦
    match k with
    | Sum.inl (Sum.inl j) => A i j
    | Sum.inl (Sum.inr j) => -(A i j)
    | Sum.inr i' => if i = i' then 1 else 0
  have hM_mul (z : (J ⊕ J) ⊕ I → ℝ) (i : I) :
      (M *ᵥ z) i = (A *ᵥ (fun j ↦ z (Sum.inl (Sum.inl j)) - z (Sum.inl (Sum.inr j)))) i +
        z (Sum.inr i) := by
    simp only [mulVec, dotProduct, M, Matrix.of_apply, Fintype.sum_sum_type]
    have h1 : ∑ j : J, A i j * z (Sum.inl (Sum.inl j)) +
        ∑ j : J, -(A i j) * z (Sum.inl (Sum.inr j)) =
        ∑ j : J, A i j * (z (Sum.inl (Sum.inl j)) - z (Sum.inl (Sum.inr j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i' : I, (if i = i' then (1 : ℝ) else 0) * z (Sum.inr i') = z (Sum.inr i) := by
      simp
    rw [h1, h2]
  have hMT_mul (y : I → ℝ) :
      (∀ k, 0 ≤ (Mᵀ *ᵥ y) k) ↔ ((∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = 0) := by
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := h (Sum.inr i)
        simpa [mulVec, dotProduct, M] using hi
      · ext j
        have h1 := h (Sum.inl (Sum.inl j))
        have h2 := h (Sum.inl (Sum.inr j))
        have h1' : 0 ≤ (Aᵀ *ᵥ y) j := by simpa [mulVec, dotProduct, M] using h1
        have h2' : 0 ≤ -((Aᵀ *ᵥ y) j) := by
          simpa [mulVec, dotProduct, M, Finset.sum_neg_distrib] using h2
        change (Aᵀ *ᵥ y) j = 0
        linarith
    · rintro ⟨hy0, hATy⟩ k
      rcases k with (j | j) | i
      · have hj := congrFun hATy j
        simpa [mulVec, dotProduct, M] using hj.ge
      · have hj := congrFun hATy j
        have hneg : -((Aᵀ *ᵥ y) j) = 0 := by simp [hj]
        simpa [mulVec, dotProduct, M, Finset.sum_neg_distrib] using hneg.ge
      · simpa [mulVec, dotProduct, M] using hy0 i
  constructor
  · rintro ⟨x, hx⟩ y hy0 hATy
    have hfeas : ∃ z : (J ⊕ J) ⊕ I → ℝ, (∀ k, 0 ≤ z k) ∧ M *ᵥ z = b := by
      refine ⟨fun k ↦ match k with
        | Sum.inl (Sum.inl j) => max (x j) 0
        | Sum.inl (Sum.inr j) => max (-x j) 0
        | Sum.inr i => b i - (A *ᵥ x) i, ?_, ?_⟩
      · rintro ((j | j) | i)
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact sub_nonneg.mpr (hx i)
      · ext i
        rw [hM_mul]
        have hsub : (fun j ↦ max (x j) 0 - max (-x j) 0) = x := by
          ext j; by_cases hxj : 0 ≤ x j
          · simp [max_eq_left hxj, max_eq_right (neg_nonpos.mpr hxj)]
          · have hxj' : x j ≤ 0 := le_of_not_ge hxj
            simp [max_eq_right hxj', max_eq_left (neg_nonneg.mpr hxj')]
        rw [hsub]
        ring
    exact (farkas_lemma_eq M b).mp hfeas y ((hMT_mul y).mpr ⟨hy0, hATy⟩)
  · intro hdual
    have hfeas : ∃ z : (J ⊕ J) ⊕ I → ℝ, (∀ k, 0 ≤ z k) ∧ M *ᵥ z = b :=
      (farkas_lemma_eq M b).mpr (fun y hy ↦ by
        obtain ⟨hy0, hATy⟩ := (hMT_mul y).mp hy
        exact hdual y hy0 hATy)
    obtain ⟨z, hz0, hMz⟩ := hfeas
    refine ⟨fun j ↦ z (Sum.inl (Sum.inl j)) - z (Sum.inl (Sum.inr j)), fun i ↦ ?_⟩
    have hi := congrFun hMz i
    rw [hM_mul] at hi
    linarith [hz0 (Sum.inr i)]

/-- Gordan's alternative theorem: for `A : Matrix I J ℝ`, there is NO `x : J → ℝ` with
`∀ i, 0 < (A *ᵥ x) i` iff there exists `y : I → ℝ` with `y ≥ 0`, `∑ i, y i = 1`, and `Aᵀ *ᵥ y = 0`. -/
theorem gordan_alternative (A : Matrix I J ℝ) :
    (¬ ∃ x : J → ℝ, ∀ i : I, 0 < (A *ᵥ x) i) ↔
      ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧ Aᵀ *ᵥ y = 0 := by
  classical
  have hscale : (∃ x : J → ℝ, ∀ i : I, 0 < (A *ᵥ x) i) ↔
      (∃ x : J → ℝ, ∀ i : I, ((-A) *ᵥ x) i ≤ -1) := by
    constructor
    · rintro ⟨x, hx⟩
      by_cases hI : IsEmpty I
      · exact ⟨0, fun i ↦ (hI.false i).elim⟩
      · have hne : (Finset.univ : Finset I).Nonempty :=
          Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hI)
        let m := Finset.univ.inf' hne (fun i ↦ (A *ᵥ x) i)
        have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hx i
        refine ⟨m⁻¹ • x, fun i ↦ ?_⟩
        have hi : m ≤ (A *ᵥ x) i := Finset.inf'_le _ (Finset.mem_univ i)
        have h1 : 1 ≤ m⁻¹ * (A *ᵥ x) i := by
          rw [← mul_inv_cancel₀ hm.ne', mul_comm m]
          exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hm.le)
        have h2 : ((-A) *ᵥ (m⁻¹ • x)) i = -(m⁻¹ * (A *ᵥ x) i) := by
          simp [Matrix.neg_mulVec, Matrix.mulVec_smul]
        linarith
    · rintro ⟨x, hx⟩
      refine ⟨x, fun i ↦ ?_⟩
      have hi := hx i
      simp only [Matrix.neg_mulVec, Pi.neg_apply] at hi
      linarith
  rw [hscale, farkas_lemma_le_free (-A) (fun _ ↦ -1)]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨y, hy0, hATy, hdot⟩ := hnot
    have hATy' : Aᵀ *ᵥ y = 0 := by
      simpa [Matrix.transpose_neg, Matrix.neg_mulVec] using hATy
    have hsum_pos : 0 < ∑ i : I, y i := by
      have : (fun _ : I ↦ (-1 : ℝ)) ⬝ᵥ y = -(∑ i : I, y i) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      linarith
    refine ⟨(∑ i : I, y i)⁻¹ • y, fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hy0 i), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']
    · rw [Matrix.mulVec_smul, hATy', smul_zero]
  · rintro ⟨y, hy0, hsum, hATy⟩ hall
    have hATy' : (-A)ᵀ *ᵥ y = 0 := by
      simp [Matrix.transpose_neg, Matrix.neg_mulVec, hATy]
    have h := hall y hy0 hATy'
    have hdot : (fun _ : I ↦ (-1 : ℝ)) ⬝ᵥ y = -(∑ i : I, y i) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    linarith

end Farkas

end EpistasisDuality.Farkas
