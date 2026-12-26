-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EpistasisDuality.Defs.Core
public import EpistasisDuality.Proofs.Farkas
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators Matrix

/-! ## Helpers for Interval-Order LP Collapse and FIFO Extraction -/

lemma edgeSet_iff_jIdx_lt_predIdx
    {Ω : Type*} [Fintype Ω]
    {m : ℕ} (B : Fin m → ℝ) (hB : StrictMono B)
    (y σ : Ω → ℝ) (lam : ℝ) [DecidableRel (fun a b : ℝ => a < b)]
    (jIdx : Ω → Fin m) (hjIdx : ∀ u : Ω, B (jIdx u) = y u + lam * σ u)
    (u v : Ω) :
    edgeSet y σ lam u v ↔ (jIdx u).val < predIdx B y σ lam v := by
  unfold edgeSet predIdx
  rw [← hjIdx u]
  let F : Finset (Fin m) := Finset.univ.filter (fun idx : Fin m => B idx < y v - lam * σ v)
  have hF_down : ∀ {a b : Fin m}, a ≤ b → b ∈ F → a ∈ F := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ a, ?_⟩
    exact lt_of_le_of_lt (hB.monotone hab) hb.2
  have hF_eq : F = Finset.univ.filter (fun idx : Fin m => idx.val < F.card) := by
    by_cases hne : F.Nonempty
    · obtain ⟨bmax, hbmax_mem, hbmax_ge⟩ := F.exists_max_image (fun idx : Fin m => idx.val) hne
      have hseg : F = Finset.univ.filter (fun idx : Fin m => idx.val ≤ bmax.val) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact hbmax_ge idx h
        · intro hle; exact hF_down hle hbmax_mem
      have hcard : F.card = bmax.val + 1 := by
        rw [hseg]
        have hbij : (Finset.univ.filter (fun idx : Fin m => idx.val ≤ bmax.val)).card =
            (Finset.range (bmax.val + 1)).card := by
          refine Finset.card_bij (fun idx _ => idx.val) ?_ ?_ ?_
          · intro idx hidx
            rw [Finset.mem_filter] at hidx
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hidx.2)
          · intro a _ b _ hab; exact Fin.ext hab
          · intro n hn
            have hnlt : n < bmax.val + 1 := Finset.mem_range.mp hn
            refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            change n ≤ bmax.val; omega
        rw [hbij, Finset.card_range]
      rw [hcard, hseg]
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      ext idx
      simp
  have hmem : jIdx u ∈ F ↔ B (jIdx u) < y v - lam * σ v := by
    simp [F]
  rw [← hmem, hF_eq]
  simp [F]

lemma monotone_of_step_le {m : ℕ} (M : Fin m → ℝ)
    (hstep : ∀ (j : Fin m) (hj : j.val + 1 < m), M j ≤ M ⟨j.val + 1, hj⟩) :
    Monotone M := by
  intro a b hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction k generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ k ih =>
    have hlt : a.val + k < m := by omega
    have hb_eq : b = ⟨(a.val + k) + 1, by omega⟩ := Fin.ext (by omega)
    have hprev : M a ≤ M ⟨a.val + k, hlt⟩ :=
      ih (b := ⟨a.val + k, hlt⟩) (Fin.le_iff_val_le_val.mpr (by dsimp; omega)) rfl
    have hlast : M ⟨a.val + k, hlt⟩ ≤ M b := by
      have hstep' := hstep ⟨a.val + k, hlt⟩ (by dsimp; omega)
      have hfin : (⟨(⟨a.val + k, hlt⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) = b :=
        Fin.ext (by dsimp; omega)
      rwa [hfin] at hstep'
    exact le_trans hprev hlast

/-- **Theorem 1B(1)** proof: Primal collapse to `≤ 3 |Ω| - 1` constraints. -/
theorem theorem_1B_1_primal_collapse_proof
    {L : ℕ} {A : Fin L → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (embed : Ω → (i : Fin L) → A i) (k : ℕ)
    (y σ : Ω → ℝ) (hσ : ∀ x : Ω, 0 < σ x) (lam : ℝ) (hlam : 0 ≤ lam)
    [DecidableRel (fun a b : ℝ => a < b)] :
    ∃ (m : ℕ) (hm : 0 < m) (B : Fin m → ℝ) (jIdx : Ω → Fin m),
      m ≤ Fintype.card Ω ∧
      StrictMono B ∧
      (∀ u : Ω, B (jIdx u) = y u + lam * σ u) ∧
      (∀ idx : Fin m, ∃ u : Ω, jIdx u = idx) ∧
      ((∃ φ : Ω → ℝ, φ ∈ orderLeSubspace embed k ∧
          ∀ u v : Ω, edgeSet y σ lam u v → φ u < φ v) ↔
        PrimalCollapseFeasible (orderLeSubspace embed k) jIdx (predIdx B y σ lam)) ∧
      ((m - 1) + Fintype.card Ω +
        (Finset.univ.filter (fun v : Ω => 0 < predIdx B y σ lam v)).card ≤
          3 * Fintype.card Ω - 1) := by
  classical
  let S : Finset ℝ := Finset.univ.image (fun u : Ω => y u + lam * σ u)
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  let Lsort : List ℝ := S.sort (· ≤ ·)
  have hLlen : Lsort.length = S.card := Finset.length_sort (· ≤ ·)
  have hm_pos : 0 < Lsort.length := by rw [hLlen]; exact Finset.card_pos.mpr hSne
  have hm_le : Lsort.length ≤ Fintype.card Ω := by
    rw [hLlen]
    exact le_trans Finset.card_image_le (by simp)
  let B : Fin Lsort.length → ℝ := fun idx => Lsort.get idx
  have hB_strict : StrictMono B := by
    have hpw_le : Lsort.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnodup : Lsort.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hpw : Lsort.Pairwise (· < ·) := by
      rw [List.pairwise_iff_get] at hpw_le ⊢
      intro a b hab
      have hle := hpw_le a b hab
      have hne : Lsort.get a ≠ Lsort.get b := fun h =>
        (ne_of_lt hab) ((List.nodup_iff_injective_get.mp hnodup) h)
      exact lt_of_le_of_ne hle hne
    rw [List.pairwise_iff_get] at hpw
    intro a b hab
    exact hpw a b hab
  have hmem_L : ∀ u : Ω, ∃ idx : Fin Lsort.length, B idx = y u + lam * σ u := by
    intro u
    have hmem : y u + lam * σ u ∈ Lsort :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    exact ⟨idx, hidx⟩
  choose jIdx hjIdx using hmem_L
  have hjIdx_surj : ∀ idx : Fin Lsort.length, ∃ u : Ω, jIdx u = idx := by
    intro idx
    have hmem : B idx ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem Lsort idx)
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
    refine ⟨u, hB_strict.injective ?_⟩
    rw [hjIdx u, hu]
  refine ⟨Lsort.length, hm_pos, B, jIdx, hm_le, hB_strict, hjIdx, hjIdx_surj, ?_, ?_⟩
  · constructor
    · rintro ⟨φ, hφ, hord⟩
      let E : Finset (Ω × Ω) := Finset.univ.filter (fun p : Ω × Ω => edgeSet y σ lam p.1 p.2)
      by_cases hE : E.Nonempty
      · let δ : ℝ := E.inf' hE (fun p => φ p.2 - φ p.1)
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hE).mpr fun p hp =>
          sub_pos.mpr (hord p.1 p.2 (Finset.mem_filter.mp hp).2)
        let φ' : Ω → ℝ := δ⁻¹ • φ
        have hφ'_mem : φ' ∈ orderLeSubspace embed k := (orderLeSubspace embed k).smul_mem δ⁻¹ hφ
        have hφ'_gap : ∀ u v : Ω, edgeSet y σ lam u v → φ' u + 1 ≤ φ' v := by
          intro u v huv
          have hmem : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
          have hle : δ ≤ φ v - φ u := Finset.inf'_le (f := fun p : Ω × Ω => φ p.2 - φ p.1) hmem
          have h1 : 1 ≤ δ⁻¹ * (φ v - φ u) := by
            rw [← inv_mul_cancel₀ hδ_pos.ne']
            exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ_pos.le)
          dsimp [φ']
          linarith
        have hfilt_ne : ∀ j : Fin Lsort.length,
            (Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ j.val)).Nonempty := by
          intro j
          obtain ⟨u, hu⟩ := hjIdx_surj j
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hu]⟩⟩
        let M : Fin Lsort.length → ℝ := fun j =>
          (Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ j.val)).sup' (hfilt_ne j) φ'
        refine ⟨φ', M, hφ'_mem, ?_, ?_, ?_⟩
        · intro j hj
          refine Finset.sup'_le (hfilt_ne j) _ fun u hu => ?_
          have hu' : u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ j.val + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.le_succ_of_le (Finset.mem_filter.mp hu).2⟩
          exact Finset.le_sup' (f := φ') hu'
        · intro u
          exact Finset.le_sup' (f := φ') (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.le_refl _⟩)
        · intro v j hp
          have hsup : M j ≤ φ' v - 1 := by
            refine Finset.sup'_le (hfilt_ne j) _ fun u hu => ?_
            have hju : (jIdx u).val < predIdx B y σ lam v := by
              have := (Finset.mem_filter.mp hu).2
              omega
            have huv : edgeSet y σ lam u v :=
              (edgeSet_iff_jIdx_lt_predIdx B hB_strict y σ lam jIdx hjIdx u v).mpr hju
            linarith [hφ'_gap u v huv]
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hE
        let c : ℝ := Finset.univ.sup' Finset.univ_nonempty φ
        refine ⟨φ, fun _ => c, hφ, fun _ _ => le_rfl,
          fun u => Finset.le_sup' φ (Finset.mem_univ u), ?_⟩
        intro v j hp
        obtain ⟨u, hu⟩ := hjIdx_surj j
        have hju : (jIdx u).val < predIdx B y σ lam v := by rw [hu, hp]; omega
        have huv : edgeSet y σ lam u v :=
          (edgeSet_iff_jIdx_lt_predIdx B hB_strict y σ lam jIdx hjIdx u v).mpr hju
        have hmem : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        rw [hE] at hmem
        exact (Finset.notMem_empty _ hmem).elim
    · rintro ⟨φ, M, hφ, hMstep, hφ_le, hφ_ge⟩
      refine ⟨φ, hφ, fun u v huv => ?_⟩
      have hMmono : Monotone M := monotone_of_step_le M hMstep
      have hlt : (jIdx u).val < predIdx B y σ lam v :=
        (edgeSet_iff_jIdx_lt_predIdx B hB_strict y σ lam jIdx hjIdx u v).mp huv
      have hp_le : predIdx B y σ lam v ≤ Lsort.length := by
        unfold predIdx
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      have hp_pos : 0 < predIdx B y σ lam v := by omega
      let j : Fin Lsort.length := ⟨predIdx B y σ lam v - 1, by omega⟩
      have hj_eq : predIdx B y σ lam v = j.val + 1 := by dsimp [j]; omega
      have hju_le : jIdx u ≤ j := by
        rw [Fin.le_iff_val_le_val]; dsimp [j]; omega
      have h1 : φ u ≤ M (jIdx u) := hφ_le u
      have h2 : M (jIdx u) ≤ M j := hMmono hju_le
      have h3 : M j + 1 ≤ φ v := hφ_ge v j hj_eq
      linarith
  · have hfilt_le : (Finset.univ.filter (fun v : Ω => 0 < predIdx B y σ lam v)).card ≤ Fintype.card Ω :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    have hcard_pos : 1 ≤ Fintype.card Ω := Fintype.card_pos
    omega

/-! ## Theorem 1B(2): Farkas Dual Flow Balance and Greedy FIFO Extraction -/

/-- Greedy FIFO transport extraction by strong induction on `|supp(α)| + |supp(β)|`. -/
lemma fifo_transport_extract
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {m : ℕ} (jIdx : Ω → Fin m) (pIdx : Ω → ℕ)
    (α β : Ω → ℝ)
    (hα : ∀ u : Ω, 0 ≤ α u) (hβ : ∀ v : Ω, 0 ≤ β v)
    (hβ0 : ∀ v : Ω, pIdx v = 0 → β v = 0)
    (htot : ∑ u : Ω, α u = ∑ v : Ω, β v)
    (hpos : 0 < ∑ v : Ω, β v)
    (hpref : ∀ k : Fin m,
      ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1), β v ≤
      ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k.val), α u) :
    ∃ L : List (Ω × Ω × ℝ),
      L ≠ [] ∧
      (∀ t ∈ L, 0 < t.2.2 ∧ (jIdx t.1).val < pIdx t.2.1) ∧
      L.length ≤ (Finset.univ.filter (fun u : Ω => α u ≠ 0)).card +
                 (Finset.univ.filter (fun v : Ω => β v ≠ 0)).card - 1 ∧
      (∀ u : Ω, ((L.filter (fun t => decide (t.1 = u))).map (fun t => t.2.2)).sum = α u) ∧
      (∀ v : Ω, ((L.filter (fun t => decide (t.2.1 = v))).map (fun t => t.2.2)).sum = β v) ∧
      ((∃ (αq βq : Ω → ℚ), (∀ u, α u = (αq u : ℝ)) ∧ (∀ v, β v = (βq v : ℝ))) →
        ∀ t ∈ L, ∃ q : ℚ, 0 < q ∧ t.2.2 = (q : ℝ)) := by
  classical
  have hmain : ∀ (N : ℕ) (α β : Ω → ℝ),
      (Finset.univ.filter (fun u : Ω => α u ≠ 0)).card +
        (Finset.univ.filter (fun v : Ω => β v ≠ 0)).card = N →
      (∀ u, 0 ≤ α u) → (∀ v, 0 ≤ β v) →
      (∀ v, pIdx v = 0 → β v = 0) →
      (∑ u : Ω, α u = ∑ v : Ω, β v) →
      (0 < ∑ v : Ω, β v) →
      (∀ k : Fin m,
        ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1), β v ≤
        ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k.val), α u) →
      ∃ L : List (Ω × Ω × ℝ),
        L ≠ [] ∧
        (∀ t ∈ L, 0 < t.2.2 ∧ (jIdx t.1).val < pIdx t.2.1) ∧
        L.length ≤ N - 1 ∧
        (∀ u : Ω, ((L.filter (fun t => decide (t.1 = u))).map (fun t => t.2.2)).sum = α u) ∧
        (∀ v : Ω, ((L.filter (fun t => decide (t.2.1 = v))).map (fun t => t.2.2)).sum = β v) ∧
        ((∃ (αq βq : Ω → ℚ), (∀ u, α u = (αq u : ℝ)) ∧ (∀ v, β v = (βq v : ℝ))) →
          ∀ t ∈ L, ∃ q : ℚ, 0 < q ∧ t.2.2 = (q : ℝ)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro α β hN hα hβ hβ0 htot hpos hpref
      let SA : Finset Ω := Finset.univ.filter (fun u : Ω => α u ≠ 0)
      let SB : Finset Ω := Finset.univ.filter (fun v : Ω => β v ≠ 0)
      have hSB_ne : SB.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : ∑ v : Ω, β v = 0 := Finset.sum_eq_zero fun v _ => by
          by_contra hne
          have hv : v ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
          rw [hempty] at hv; exact Finset.notMem_empty v hv
        linarith
      have hSA_ne : SA.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : ∑ u : Ω, α u = 0 := Finset.sum_eq_zero fun u _ => by
          by_contra hne
          have hu : u ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
          rw [hempty] at hu; exact Finset.notMem_empty u hu
        linarith
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := SA.exists_min_image (fun u : Ω => (jIdx u).val) hSA_ne
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := SB.exists_min_image pIdx hSB_ne
      have hα₀_pos : 0 < α u₀ := lt_of_le_of_ne (hα u₀) (Ne.symm (Finset.mem_filter.mp hu₀_mem).2)
      have hβ₀_pos : 0 < β v₀ := lt_of_le_of_ne (hβ v₀) (Ne.symm (Finset.mem_filter.mp hv₀_mem).2)
      have hpv₀_pos : 0 < pIdx v₀ := by
        by_contra h0
        have hp0 : pIdx v₀ = 0 := by omega
        linarith [hβ0 v₀ hp0]
      -- Show (jIdx u₀).val < pIdx v₀
      have hedge₀ : (jIdx u₀).val < pIdx v₀ := by
        by_cases hle_m : pIdx v₀ ≤ m
        · let k₀ : Fin m := ⟨pIdx v₀ - 1, by omega⟩
          have hk₀_eq : k₀.val + 1 = pIdx v₀ := by dsimp [k₀]; omega
          have hpref₀ := hpref k₀
          have hv₀_in : v₀ ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k₀.val + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩
          have hβle : β v₀ ≤ ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k₀.val + 1), β v :=
            Finset.single_le_sum (fun v _ => hβ v) hv₀_in
          have hαsum_pos : 0 < ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k₀.val), α u := by
            linarith
          have hex_u : ∃ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k₀.val), α u ≠ 0 := by
            by_contra hall
            push Not at hall
            have : ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k₀.val), α u = 0 :=
              Finset.sum_eq_zero hall
            linarith
          obtain ⟨u₁, hu₁_filt, hu₁_ne⟩ := hex_u
          have hu₁_SA : u₁ ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁_ne⟩
          have hle1 : (jIdx u₀).val ≤ (jIdx u₁).val := hu₀_min u₁ hu₁_SA
          have hle2 : (jIdx u₁).val ≤ k₀.val := (Finset.mem_filter.mp hu₁_filt).2
          omega
        · exact lt_trans (jIdx u₀).isLt (by omega)
      -- Greedy FIFO step
      let w₀ : ℝ := min (α u₀) (β v₀)
      have hw₀_pos : 0 < w₀ := lt_min hα₀_pos hβ₀_pos
      let α' : Ω → ℝ := Function.update α u₀ (α u₀ - w₀)
      let β' : Ω → ℝ := Function.update β v₀ (β v₀ - w₀)
      have hα' : ∀ u, 0 ≤ α' u := fun u => by
        dsimp [α']; by_cases hu : u = u₀
        · subst hu; simp [w₀]
        · simp [Function.update_of_ne hu, hα u]
      have hβ' : ∀ v, 0 ≤ β' v := fun v => by
        dsimp [β']; by_cases hv : v = v₀
        · subst hv; simp [w₀]
        · simp [Function.update_of_ne hv, hβ v]
      have hβ'0 : ∀ v, pIdx v = 0 → β' v = 0 := fun v hv => by
        dsimp [β']
        have hne : v ≠ v₀ := fun heq => by subst heq; omega
        rw [Function.update_of_ne hne]; exact hβ0 v hv
      have hsum_α' : ∑ u : Ω, α' u = (∑ u : Ω, α u) - w₀ := by
        dsimp [α']
        rw [Finset.sum_update_of_mem (Finset.mem_univ u₀), Finset.sdiff_singleton_eq_erase]
        have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ u₀)
        linarith
      have hsum_β' : ∑ v : Ω, β' v = (∑ v : Ω, β v) - w₀ := by
        dsimp [β']
        rw [Finset.sum_update_of_mem (Finset.mem_univ v₀), Finset.sdiff_singleton_eq_erase]
        have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ v₀)
        linarith
      have htot' : ∑ u : Ω, α' u = ∑ v : Ω, β' v := by linarith
      have hw₀_rat : (∃ (αq βq : Ω → ℚ), (∀ u, α u = (αq u : ℝ)) ∧ (∀ v, β v = (βq v : ℝ))) →
          ∃ q : ℚ, 0 < q ∧ w₀ = (q : ℝ) := by
        rintro ⟨αq, βq, hαq, hβq⟩
        refine ⟨min (αq u₀) (βq v₀), ?_, ?_⟩
        · have h1 : (0 : ℝ) < (min (αq u₀) (βq v₀) : ℚ) := by
            push_cast; rw [← hαq u₀, ← hβq v₀]; exact hw₀_pos
          exact_mod_cast h1
        · dsimp [w₀]; rw [hαq u₀, hβq v₀]; push_cast; rfl
      -- Check if residual is zero
      by_cases hrem : ∑ v : Ω, β' v = 0
      · have hβ'z : ∀ v : Ω, β' v = 0 := fun v => by
          have := Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hβ' x) |>.mp hrem v (Finset.mem_univ v)
          exact this
        have hα'z : ∀ u : Ω, α' u = 0 := fun u => by
          have hsum0 : ∑ x : Ω, α' x = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hα' x)).mp hsum0 u (Finset.mem_univ u)
        refine ⟨[(u₀, v₀, w₀)], List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht; simp at ht; subst ht; exact ⟨hw₀_pos, hedge₀⟩
        · have hSA1 : 1 ≤ SA.card := Finset.card_pos.mpr hSA_ne
          have hSB1 : 1 ≤ SB.card := Finset.card_pos.mpr hSB_ne
          have hN' : SA.card + SB.card = N := hN
          simp; omega
        · intro u
          have hu0 := hα'z u
          dsimp [α'] at hu0
          by_cases hu : u = u₀
          · subst hu; simp at hu0 ⊢; linarith
          · rw [Function.update_of_ne hu] at hu0
            simp [Ne.symm hu, hu0]
        · intro v
          have hv0 := hβ'z v
          dsimp [β'] at hv0
          by_cases hv : v = v₀
          · subst hv; simp at hv0 ⊢; linarith
          · rw [Function.update_of_ne hv] at hv0
            simp [Ne.symm hv, hv0]
        · intro hrat t ht
          simp at ht; subst ht
          exact hw₀_rat hrat
      · have hpos' : 0 < ∑ v : Ω, β' v :=
          lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hβ' v) (Ne.symm hrem)
        -- Prefix condition preserved
        have hpref' : ∀ k : Fin m,
            ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1), β' v ≤
            ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k.val), α' u := by
          intro k
          by_cases hk : pIdx v₀ ≤ k.val + 1
          · have hv₀_in : v₀ ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hk⟩
            have hu₀_in : u₀ ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k.val) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, by omega⟩
            have hBsum : ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1), β' v =
                (∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1), β v) - w₀ := by
              dsimp [β']
              rw [Finset.sum_update_of_mem hv₀_in, Finset.sdiff_singleton_eq_erase]
              have hadd := Finset.add_sum_erase _ β hv₀_in
              linarith
            have hAsum : ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k.val), α' u =
                (∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ k.val), α u) - w₀ := by
              dsimp [α']
              rw [Finset.sum_update_of_mem hu₀_in, Finset.sdiff_singleton_eq_erase]
              have hadd := Finset.add_sum_erase _ α hu₀_in
              linarith
            linarith [hpref k]
          · have hBzero : ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ k.val + 1), β' v = 0 := by
              refine Finset.sum_eq_zero fun v hv => ?_
              have hv_le : pIdx v ≤ k.val + 1 := (Finset.mem_filter.mp hv).2
              have hne : v ≠ v₀ := fun heq => by subst heq; omega
              dsimp [β']; rw [Function.update_of_ne hne]
              by_contra hbnz
              have hvSB : v ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hbnz⟩
              have := hv₀_min v hvSB
              omega
            rw [hBzero]
            exact Finset.sum_nonneg fun u _ => hα' u
        -- Support cardinality strictly decreases
        let SA' := Finset.univ.filter (fun u : Ω => α' u ≠ 0)
        let SB' := Finset.univ.filter (fun v : Ω => β' v ≠ 0)
        have hSA'_sub : SA' ⊆ SA := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨Finset.mem_univ u, ?_⟩
          by_cases heq : u = u₀
          · subst heq; exact (Finset.mem_filter.mp hu₀_mem).2
          · dsimp [α'] at hu; rw [Function.update_of_ne heq] at hu; exact hu.2
        have hSB'_sub : SB' ⊆ SB := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ v, ?_⟩
          by_cases heq : v = v₀
          · subst heq; exact (Finset.mem_filter.mp hv₀_mem).2
          · dsimp [β'] at hv; rw [Function.update_of_ne heq] at hv; exact hv.2
        have hdrop : SA'.card + SB'.card < N := by
          have hN' : SA.card + SB.card = N := hN
          have hleA : SA'.card ≤ SA.card := Finset.card_le_card hSA'_sub
          have hleB : SB'.card ≤ SB.card := Finset.card_le_card hSB'_sub
          rcases le_total (α u₀) (β v₀) with hle | hle
          · have hu₀_out : u₀ ∉ SA' := by
              simp [SA', α', w₀, min_eq_left hle]
            have hltA : SA'.card < SA.card :=
              Finset.card_lt_card ⟨hSA'_sub, fun hsub => hu₀_out (hsub hu₀_mem)⟩
            omega
          · have hv₀_out : v₀ ∉ SB' := by
              simp [SB', β', w₀, min_eq_right hle]
            have hltB : SB'.card < SB.card :=
              Finset.card_lt_card ⟨hSB'_sub, fun hsub => hv₀_out (hsub hv₀_mem)⟩
            omega
        obtain ⟨L', hL'_ne, hL'_edges, hL'_len, hL'_α, hL'_β, hL'_rat⟩ :=
          ih (SA'.card + SB'.card) hdrop α' β' rfl hα' hβ' hβ'0 htot' hpos' hpref'
        refine ⟨(u₀, v₀, w₀) :: L', List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨hw₀_pos, hedge₀⟩
          · exact hL'_edges t ht'
        · have hposN : 1 ≤ SA'.card + SB'.card := by
            by_contra h0
            have hSB'0 : SB'.card = 0 := by omega
            have hSB'e : SB' = ∅ := Finset.card_eq_zero.mp hSB'0
            have : ∑ v : Ω, β' v = 0 := Finset.sum_eq_zero fun v _ => by
              by_contra hne
              have : v ∈ SB' := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
              rw [hSB'e] at this; exact Finset.notMem_empty v this
            linarith
          simp only [List.length_cons]
          omega
        · intro u
          have hrec := hL'_α u
          by_cases hu : u = u₀
          · subst hu
            simp [List.filter_cons, hrec, α']
          · have hfalse : decide (u₀ = u) = false := decide_eq_false (Ne.symm hu)
            simp [List.filter_cons, hfalse, hrec, α', Function.update_of_ne hu]
        · intro v
          have hrec := hL'_β v
          by_cases hv : v = v₀
          · subst hv
            simp [List.filter_cons, hrec, β']
          · have hfalse : decide (v₀ = v) = false := decide_eq_false (Ne.symm hv)
            simp [List.filter_cons, hfalse, hrec, β', Function.update_of_ne hv]
        · intro hrat t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hw₀_rat hrat
          · rcases hrat with ⟨αq, βq, hαq, hβq⟩
            let wq : ℚ := min (αq u₀) (βq v₀)
            have hwq_eq : w₀ = (wq : ℝ) := by
              dsimp [w₀, wq]; rw [hαq u₀, hβq v₀]; push_cast; rfl
            refine hL'_rat ⟨Function.update αq u₀ (αq u₀ - wq), Function.update βq v₀ (βq v₀ - wq),
              fun u => ?_, fun v => ?_⟩ t ht'
            · dsimp [α']
              by_cases hu : u = u₀
              · subst hu; simp [hαq, hwq_eq]
              · simp [Function.update_of_ne hu, hαq u]
            · dsimp [β']
              by_cases hv : v = v₀
              · subst hv; simp [hβq, hwq_eq]
              · simp [Function.update_of_ne hv, hβq v]
  exact hmain _ α β rfl hα hβ hβ0 htot hpos hpref

/-- **Theorem 1B(2)** proof: Dual flow balance IFF and greedy FIFO rational cycle extraction. -/
theorem theorem_1B_2_dual_fifo_extraction_proof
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
          ∀ r : Fin C.m, ∃ q : ℚ, 0 < q ∧ C.w r = (q : ℝ))) := by
  classical
  set V := orderLeSubspace embed k
  set pIdx := predIdx B y σ lam
  have hpIdx_le : ∀ v : Ω, pIdx v ≤ m := fun v => by
    dsimp [pIdx, predIdx]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  constructor
  · -- Farkas duality for (2.2) vs (2.3)
    let b := Module.finBasis ℝ V
    let d := Module.finrank ℝ V
    -- Row index type: step constraints (Fin (m - 1)) ⊕ upper constraints (Ω) ⊕ lower constraints ({v // 0 < pIdx v})
    let Row := Fin (m - 1) ⊕ (Ω ⊕ { v : Ω // 0 < pIdx v })
    let Col := Fin d ⊕ Fin m
    let Mat : Matrix Row Col ℝ := Matrix.of fun row col =>
      match row, col with
      | Sum.inl j, Sum.inl _ => 0
      | Sum.inl j, Sum.inr q =>
          (if q.val = j.val then (1 : ℝ) else 0) - (if q.val = j.val + 1 then (1 : ℝ) else 0)
      | Sum.inr (Sum.inl u), Sum.inl i => (b i : Ω → ℝ) u
      | Sum.inr (Sum.inl u), Sum.inr q => if q = jIdx u then -1 else 0
      | Sum.inr (Sum.inr v), Sum.inl i => -((b i : Ω → ℝ) v.1)
      | Sum.inr (Sum.inr v), Sum.inr q => if pIdx v.1 = q.val + 1 then 1 else 0
    let rhs : Row → ℝ := fun row =>
      match row with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr _) => -1
    have hprimal_iff : PrimalCollapseFeasible V jIdx pIdx ↔
        ∃ z : Col → ℝ, ∀ row : Row, (Mat *ᵥ z) row ≤ rhs row := by
      constructor
      · rintro ⟨φ, M, hφ, hMstep, hφ_le, hφ_ge⟩
        let θ : Fin d → ℝ := b.repr ⟨φ, hφ⟩
        have hφ_eq : φ = ∑ i : Fin d, θ i • (b i : Ω → ℝ) := by
          conv_lhs => rw [show φ = (⟨φ, hφ⟩ : V).1 from rfl, ← b.sum_repr ⟨φ, hφ⟩]
          rw [AddSubmonoidClass.coe_finsetSum]; rfl
        refine ⟨Sum.elim θ M, fun row => ?_⟩
        rcases row with j | (u | v)
        · have hj1 : j.val < m := by omega
          have hj2 : j.val + 1 < m := by omega
          have hmul : (Mat *ᵥ Sum.elim θ M) (Sum.inl j) =
              M ⟨j.val, hj1⟩ - M ⟨j.val + 1, hj2⟩ := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [Mat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
              Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib]
            have h1 : ∑ q : Fin m, (if q.val = j.val then (1 : ℝ) else 0) * M q = M ⟨j.val, hj1⟩ := by
              rw [Finset.sum_eq_single ⟨j.val, hj1⟩]
              · simp
              · intro q _ hne; have : q.val ≠ j.val := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have h2 : ∑ q : Fin m, (if q.val = j.val + 1 then (1 : ℝ) else 0) * M q = M ⟨j.val + 1, hj2⟩ := by
              rw [Finset.sum_eq_single ⟨j.val + 1, hj2⟩]
              · simp
              · intro q _ hne; have : q.val ≠ j.val + 1 := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [h1, h2]
          rw [hmul]; dsimp [rhs]
          linarith [hMstep ⟨j.val, hj1⟩ hj2]
        · have hmul : (Mat *ᵥ Sum.elim θ M) (Sum.inr (Sum.inl u)) = φ u - M (jIdx u) := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [Mat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
            have h1 : ∑ i : Fin d, (b i : Ω → ℝ) u * θ i = φ u := by
              rw [hφ_eq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            have h2 : ∑ q : Fin m, (if q = jIdx u then (-1 : ℝ) else 0) * M q = -M (jIdx u) := by
              simp
            rw [h1, h2]; ring
          rw [hmul]; dsimp [rhs]; linarith [hφ_le u]
        · have hv_le : pIdx v.1 ≤ m := hpIdx_le v.1
          have hv_pos : 0 < pIdx v.1 := v.2
          let jv : Fin m := ⟨pIdx v.1 - 1, by omega⟩
          have hjv_eq : pIdx v.1 = jv.val + 1 := by dsimp [jv]; omega
          have hmul : (Mat *ᵥ Sum.elim θ M) (Sum.inr (Sum.inr v)) = M jv - φ v.1 := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [Mat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
            have h1 : ∑ i : Fin d, -((b i : Ω → ℝ) v.1) * θ i = -φ v.1 := by
              rw [hφ_eq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
                Finset.sum_neg_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            have h2 : ∑ q : Fin m, (if pIdx v.1 = q.val + 1 then (1 : ℝ) else 0) * M q = M jv := by
              rw [Finset.sum_eq_single jv]
              · simp [hjv_eq]
              · intro q _ hne
                have : pIdx v.1 ≠ q.val + 1 := fun h => hne (Fin.ext (by omega))
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [h1, h2]; ring
          rw [hmul]; dsimp [rhs]; linarith [hφ_ge v.1 jv hjv_eq]
      · rintro ⟨z, hz⟩
        let θ : Fin d → ℝ := z ∘ Sum.inl
        let M : Fin m → ℝ := z ∘ Sum.inr
        let φ : Ω → ℝ := ∑ i : Fin d, θ i • (b i : Ω → ℝ)
        refine ⟨φ, M, Submodule.sum_mem V (fun i _ => V.smul_mem (θ i) (b i).2), ?_, ?_, ?_⟩
        · intro j hj
          have hrow := hz (Sum.inl ⟨j.val, by omega⟩)
          have hmul : (Mat *ᵥ z) (Sum.inl ⟨j.val, by omega⟩) = M j - M ⟨j.val + 1, hj⟩ := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [Mat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, sub_mul,
              Finset.sum_sub_distrib]
            have h1 : ∑ q : Fin m, (if q.val = j.val then (1 : ℝ) else 0) * z (Sum.inr q) = M j := by
              rw [Finset.sum_eq_single j]
              · simp [M]
              · intro q _ hne; have : q.val ≠ j.val := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have h2 : ∑ q : Fin m, (if q.val = j.val + 1 then (1 : ℝ) else 0) * z (Sum.inr q) =
                M ⟨j.val + 1, hj⟩ := by
              rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
              · simp [M]
              · intro q _ hne; have : q.val ≠ j.val + 1 := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [h1, h2]
          dsimp [rhs] at hrow; linarith
        · intro u
          have hrow := hz (Sum.inr (Sum.inl u))
          have hmul : (Mat *ᵥ z) (Sum.inr (Sum.inl u)) = φ u - M (jIdx u) := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [Mat, Matrix.of_apply]
            have h1 : ∑ i : Fin d, (b i : Ω → ℝ) u * z (Sum.inl i) = φ u := by
              simp only [φ, θ, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            have h2 : ∑ q : Fin m, (if q = jIdx u then (-1 : ℝ) else 0) * z (Sum.inr q) = -M (jIdx u) := by
              simp [M]
            rw [h1, h2]; ring
          dsimp [rhs] at hrow; linarith
        · intro v j hp
          have hvpos : 0 < pIdx v := by omega
          have hrow := hz (Sum.inr (Sum.inr ⟨v, hvpos⟩))
          have hmul : (Mat *ᵥ z) (Sum.inr (Sum.inr ⟨v, hvpos⟩)) = M j - φ v := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [Mat, Matrix.of_apply]
            have h1 : ∑ i : Fin d, -((b i : Ω → ℝ) v) * z (Sum.inl i) = -φ v := by
              simp only [φ, θ, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                neg_mul, Finset.sum_neg_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            have h2 : ∑ q : Fin m, (if pIdx v = q.val + 1 then (1 : ℝ) else 0) * z (Sum.inr q) = M j := by
              rw [Finset.sum_eq_single j]
              · simp [hp, M]
              · intro q _ hne
                have : pIdx v ≠ q.val + 1 := fun h => hne (Fin.ext (by omega))
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [h1, h2]; ring
          dsimp [rhs] at hrow; linarith
    rw [hprimal_iff, Farkas.farkas_lemma_le_free Mat rhs]
    constructor
    · intro hnot
      push Not at hnot
      obtain ⟨yDual, hy0, hATy, hdot⟩ := hnot
      -- Extract unnormalized (α₀, β₀, f₀)
      let α₀ : Ω → ℝ := fun u => yDual (Sum.inr (Sum.inl u))
      let β₀ : Ω → ℝ := fun v => if hv : 0 < pIdx v then yDual (Sum.inr (Sum.inr ⟨v, hv⟩)) else 0
      let f₀ : Fin (m + 1) → ℝ := fun q =>
        if hq1 : 1 ≤ q.val then
          if hq2 : q.val < m then yDual (Sum.inl ⟨q.val - 1, by omega⟩) else 0
        else 0
      have hβ₀_sum_pos : 0 < ∑ v : Ω, β₀ v := by
        have hdot_eq : rhs ⬝ᵥ yDual = -(∑ v : Ω, β₀ v) := by
          rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [rhs, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
            Finset.sum_neg_distrib]
          congr 1
          have hfilt : ∑ v : Ω, β₀ v = ∑ v ∈ Finset.univ.filter (fun v : Ω => 0 < pIdx v), β₀ v := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            have hnotp : ¬ (0 < pIdx v) := fun hp => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
            simp [β₀, hnotp]
          rw [hfilt]
          refine Finset.sum_bij (fun (v : { v : Ω // 0 < pIdx v }) _ => v.1) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩
          · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
          · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
          · intro v _; simp [β₀, v.2]
        linarith
      let Sβ : ℝ := ∑ v : Ω, β₀ v
      refine ⟨fun u => α₀ u / Sβ, fun v => β₀ v / Sβ, fun q => f₀ q / Sβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u; exact div_nonneg (hy0 _) hβ₀_sum_pos.le
      · intro v; dsimp [β₀]; split_ifs; exact div_nonneg (hy0 _) hβ₀_sum_pos.le; exact div_nonneg le_rfl hβ₀_sum_pos.le
      · intro q; dsimp [f₀]; split_ifs; exact div_nonneg (hy0 _) hβ₀_sum_pos.le; all_goals exact div_nonneg le_rfl hβ₀_sum_pos.le
      · simp [f₀]
      · simp [f₀]
      · intro v hv; simp [β₀, hv]
      · rw [← Finset.sum_div, div_self hβ₀_sum_pos.ne']
      · intro φ hφ
        have hφ_eq : φ = ∑ i : Fin d, (b.repr ⟨φ, hφ⟩ i) • (b i : Ω → ℝ) := by
          conv_lhs => rw [show φ = (⟨φ, hφ⟩ : V).1 from rfl, ← b.sum_repr ⟨φ, hφ⟩]
          rw [AddSubmonoidClass.coe_finsetSum]; rfl
        rw [hφ_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun hATy (Sum.inl i)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
        simp only [Matrix.transpose_apply, Mat, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
          zero_add, Pi.zero_apply] at hi
        have hβb : ∑ v : { v : Ω // 0 < pIdx v }, -((b i : Ω → ℝ) v.1) * yDual (Sum.inr (Sum.inr v)) =
            -(∑ v : Ω, β₀ v * (b i : Ω → ℝ) v) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
          congr 1
          have hfilt : ∑ v : Ω, β₀ v * (b i : Ω → ℝ) v =
              ∑ v ∈ Finset.univ.filter (fun v : Ω => 0 < pIdx v), β₀ v * (b i : Ω → ℝ) v := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            have hnotp : ¬ (0 < pIdx v) := fun hp => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
            simp [β₀, hnotp]
          rw [hfilt]
          refine Finset.sum_bij (fun (v : { v : Ω // 0 < pIdx v }) _ => v.1) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩
          · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
          · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
          · intro v _; simp [β₀, v.2, mul_comm]
        have hαb : ∑ u : Ω, (b i : Ω → ℝ) u * yDual (Sum.inr (Sum.inl u)) =
            ∑ u : Ω, α₀ u * (b i : Ω → ℝ) u := Finset.sum_congr rfl fun u _ => mul_comm _ _
        have hbal_i : ∑ x : Ω, (β₀ x - α₀ x) * (b i : Ω → ℝ) x = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          linarith
        have hscale_i : ∑ x : Ω, (β₀ x / Sβ - α₀ x / Sβ) * (b.repr ⟨φ, hφ⟩ i * (b i : Ω → ℝ) x) =
            (b.repr ⟨φ, hφ⟩ i / Sβ) * ∑ x : Ω, (β₀ x - α₀ x) * (b i : Ω → ℝ) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hscale_i, hbal_i, mul_zero]
      · intro q
        have hq := congrFun hATy (Sum.inr q)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at hq
        simp only [Matrix.transpose_apply, Mat, Matrix.of_apply, Pi.zero_apply] at hq
        have hterm1 : ∑ j : Fin (m - 1),
            ((if q.val = j.val then (1 : ℝ) else 0) - (if q.val = j.val + 1 then (1 : ℝ) else 0)) *
              yDual (Sum.inl j) =
            f₀ q.succ - f₀ q.castSucc := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          have ha : ∑ j : Fin (m - 1), (if q.val = j.val then (1 : ℝ) else 0) * yDual (Sum.inl j) =
              f₀ q.succ := by
            by_cases hqm : q.val + 1 < m
            · rw [Finset.sum_eq_single ⟨q.val, by omega⟩]
              · simp [f₀, hqm]
              · intro j _ hne; have : q.val ≠ j.val := fun h => hne (Fin.ext h.symm); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have hzero : ∀ j : Fin (m - 1), q.val ≠ j.val := fun j => by omega
              simp [hzero, f₀, hqm]
          have hb : ∑ j : Fin (m - 1), (if q.val = j.val + 1 then (1 : ℝ) else 0) * yDual (Sum.inl j) =
              f₀ q.castSucc := by
            by_cases hq0 : 1 ≤ q.val
            · rw [Finset.sum_eq_single ⟨q.val - 1, by omega⟩]
              · have h1 : q.val - 1 + 1 = q.val := by omega
                have h2 : q.val < m := q.isLt
                simp only [Fin.val_mk, h1, ↓reduceIte, one_mul, f₀, Fin.val_castSucc, hq0, h2, dite_true]
              · intro j _ hne
                have : q.val ≠ j.val + 1 := fun h => hne (Fin.ext (by dsimp; omega))
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have hzero : ∀ j : Fin (m - 1), q.val ≠ j.val + 1 := fun j => by omega
              simp [hzero, f₀, hq0]
          rw [ha, hb]
        have hterm2 : ∑ u : Ω, (if q = jIdx u then (-1 : ℝ) else 0) * yDual (Sum.inr (Sum.inl u)) =
            -(∑ u ∈ Finset.univ.filter (fun u : Ω => jIdx u = q), α₀ u) := by
          simp only [ite_mul, neg_mul, one_mul, zero_mul, ← Finset.sum_filter,
            Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp [eq_comm]
        have hterm3 : ∑ v : { v : Ω // 0 < pIdx v },
            (if pIdx v.1 = q.val + 1 then (1 : ℝ) else 0) * yDual (Sum.inr (Sum.inr v)) =
            ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v = q.val + 1), β₀ v := by
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          refine Finset.sum_bij (fun (v : { v : Ω // 0 < pIdx v }) _ => v.1) ?_ ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, (Finset.mem_filter.mp hv).2⟩
          · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
          · intro v hv
            have hp : pIdx v = q.val + 1 := (Finset.mem_filter.mp hv).2
            refine ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
          · intro v _; simp [β₀, v.2]
        have hbal_q : (∑ u ∈ Finset.univ.filter (fun u : Ω => jIdx u = q), α₀ u) + f₀ q.castSucc =
            (∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v = q.val + 1), β₀ v) + f₀ q.succ := by
          linarith
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div, hbal_q]
    · -- Converse: DualFlowFeasible implies primal infeasible (directly via dot product!)
      rintro ⟨α, β, f, hα, hβ, hf, hf0, hfm, hβ0, hβ1, horth, hflow⟩ hdual_all
      let yDual : Row → ℝ := fun row =>
        match row with
        | Sum.inl j => f ⟨j.val + 1, by omega⟩
        | Sum.inr (Sum.inl u) => α u
        | Sum.inr (Sum.inr v) => β v.1
      have hy0 : ∀ row : Row, 0 ≤ yDual row := by
        rintro (j | (u | v))
        · exact hf _
        · exact hα u
        · exact hβ v.1
      have hATy : Matᵀ *ᵥ yDual = 0 := by
        ext col
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Matrix.transpose_apply, Mat, Matrix.of_apply, Pi.zero_apply]
        rcases col with i | q
        · simp only [zero_mul, Finset.sum_const_zero, zero_add]
          have h1 : ∑ v : { v : Ω // 0 < pIdx v }, -((b i : Ω → ℝ) v.1) * β v.1 =
              -(∑ v : Ω, β v * (b i : Ω → ℝ) v) := by
            simp only [neg_mul, Finset.sum_neg_distrib]
            congr 1
            have hfilt : ∑ v : Ω, β v * (b i : Ω → ℝ) v =
                ∑ v ∈ Finset.univ.filter (fun v : Ω => 0 < pIdx v), β v * (b i : Ω → ℝ) v := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
              have h0 : pIdx v = 0 := by
                by_contra hne
                exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hne⟩)
              simp [hβ0 v h0]
            rw [hfilt]
            refine Finset.sum_bij (fun (v : { v : Ω // 0 < pIdx v }) _ => v.1) ?_ ?_ ?_ ?_
            · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩
            · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
            · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
            · intro v _; exact mul_comm _ _
          have h2 : ∑ u : Ω, (b i : Ω → ℝ) u * α u = ∑ u : Ω, α u * (b i : Ω → ℝ) u :=
            Finset.sum_congr rfl fun u _ => mul_comm _ _
          have hor := horth (b i : Ω → ℝ) (b i).2
          simp only [sub_mul, Finset.sum_sub_distrib] at hor
          dsimp [yDual]; linarith
        · have hterm1 : ∑ j : Fin (m - 1),
              ((if q.val = j.val then (1 : ℝ) else 0) - (if q.val = j.val + 1 then (1 : ℝ) else 0)) *
                yDual (Sum.inl j) = f q.succ - f q.castSucc := by
            simp only [sub_mul, Finset.sum_sub_distrib]
            have ha : ∑ j : Fin (m - 1), (if q.val = j.val then (1 : ℝ) else 0) * yDual (Sum.inl j) =
                f q.succ := by
              by_cases hqm : q.val + 1 < m
              · rw [Finset.sum_eq_single ⟨q.val, by omega⟩]
                · simp [yDual]; rfl
                · intro j _ hne; have : q.val ≠ j.val := fun h => hne (Fin.ext h.symm); simp [this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · have hzero : ∀ j : Fin (m - 1), q.val ≠ j.val := fun j => by omega
                have hqeq : q.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
                simp [hzero, hqeq, hfm]
            have hb : ∑ j : Fin (m - 1), (if q.val = j.val + 1 then (1 : ℝ) else 0) * yDual (Sum.inl j) =
                f q.castSucc := by
              by_cases hq0 : 1 ≤ q.val
              · rw [Finset.sum_eq_single ⟨q.val - 1, by omega⟩]
                · have h1 : q.val - 1 + 1 = q.val := by omega
                  simp only [h1, ↓reduceIte, one_mul, yDual]
                  rfl
                · intro j _ hne
                  have : q.val ≠ j.val + 1 := fun h => hne (Fin.ext (by dsimp; omega))
                  simp [this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · have hzero : ∀ j : Fin (m - 1), q.val ≠ j.val + 1 := fun j => by omega
                have hqeq : q.castSucc = 0 := Fin.ext (by simp; omega)
                simp [hzero, hqeq, hf0]
            rw [ha, hb]
          have hterm2 : ∑ u : Ω, (if q = jIdx u then (-1 : ℝ) else 0) * yDual (Sum.inr (Sum.inl u)) =
              -(∑ u ∈ Finset.univ.filter (fun u : Ω => jIdx u = q), α u) := by
            simp only [yDual, ite_mul, neg_mul, one_mul, zero_mul, ← Finset.sum_filter,
              Finset.sum_neg_distrib]
            congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext u; simp [eq_comm]
          have hterm3 : ∑ v : { v : Ω // 0 < pIdx v },
              (if pIdx v.1 = q.val + 1 then (1 : ℝ) else 0) * yDual (Sum.inr (Sum.inr v)) =
              ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v = q.val + 1), β v := by
            simp only [yDual, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
            refine Finset.sum_bij (fun (v : { v : Ω // 0 < pIdx v }) _ => v.1) ?_ ?_ ?_ ?_
            · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, (Finset.mem_filter.mp hv).2⟩
            · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
            · intro v hv
              have hp : pIdx v = q.val + 1 := (Finset.mem_filter.mp hv).2
              exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
            · intro _ _; rfl
          linarith [hflow q]
      have hdot_neg : rhs ⬝ᵥ yDual = -1 := by
        rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [rhs, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
          Finset.sum_neg_distrib, yDual]
        have hfilt : ∑ v : { v : Ω // 0 < pIdx v }, β v.1 = ∑ v : Ω, β v := by
          have h1 : ∑ v : Ω, β v = ∑ v ∈ Finset.univ.filter (fun v : Ω => 0 < pIdx v), β v := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            have h0 : pIdx v = 0 := by
              by_contra hne
              exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hne⟩)
            exact hβ0 v h0
          rw [h1]
          refine Finset.sum_bij (fun (v : { v : Ω // 0 < pIdx v }) _ => v.1) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩
          · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
          · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hfilt, hβ1]
      linarith [hdual_all yDual hy0 hATy]
  · -- Part (b): Greedy FIFO extraction from any feasible (α, β, f)
    rintro α β f ⟨hα, hβ, hf, hf0, hfm, hβ0, hβ1, horth, hflow⟩
    -- Prefix sum identity from telescoping flow balance (2.3)
    have htele : ∀ r : ℕ, (hr : r ≤ m) →
        (∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val < r), α u) =
        (∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ r), β v) + f ⟨r, by omega⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        have h1 : Finset.univ.filter (fun u : Ω => (jIdx u).val < 0) = ∅ := by ext u; simp
        have h2 : ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ 0), β v = 0 :=
          Finset.sum_eq_zero fun v hv => hβ0 v (Nat.le_zero.mp (Finset.mem_filter.mp hv).2)
        rw [h1, Finset.sum_empty, h2, zero_add]
        exact hf0.symm
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        let q : Fin m := ⟨r, by omega⟩
        have hstep := hflow q
        have hA_split : ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val < r + 1), α u =
            (∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val < r), α u) +
            (∑ u ∈ Finset.univ.filter (fun u : Ω => jIdx u = q), α u) := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, q]; omega
          · rw [Finset.disjoint_left]
            intro u hu1 hu2
            rw [Finset.mem_filter] at hu1 hu2
            have : (jIdx u).val = r := congrArg Fin.val hu2.2
            omega
        have hB_split : ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ r + 1), β v =
            (∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ r), β v) +
            (∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v = q.val + 1), β v) := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, q]; omega
          · rw [Finset.disjoint_left]
            intro v hv1 hv2
            rw [Finset.mem_filter] at hv1 hv2
            dsimp [q] at hv2; omega
        have hcast_eq : q.castSucc = ⟨r, by omega⟩ := Fin.ext rfl
        have hsucc_eq : q.succ = ⟨r + 1, by omega⟩ := Fin.ext rfl
        rw [hcast_eq, hsucc_eq] at hstep
        linarith
    have htot : ∑ u : Ω, α u = ∑ v : Ω, β v := by
      have hm_eq := htele m le_rfl
      have hA_all : Finset.univ.filter (fun u : Ω => (jIdx u).val < m) = Finset.univ := by
        ext u; simp [(jIdx u).isLt]
      have hB_all : Finset.univ.filter (fun v : Ω => pIdx v ≤ m) = Finset.univ := by
        ext v; simp [hpIdx_le v]
      rw [hA_all, hB_all, hfm, add_zero] at hm_eq
      exact hm_eq
    have hpref : ∀ q : Fin m,
        ∑ v ∈ Finset.univ.filter (fun v : Ω => pIdx v ≤ q.val + 1), β v ≤
        ∑ u ∈ Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ q.val), α u := by
      intro q
      have hq_eq := htele (q.val + 1) q.isLt
      have hA_eq : Finset.univ.filter (fun u : Ω => (jIdx u).val ≤ q.val) =
          Finset.univ.filter (fun u : Ω => (jIdx u).val < q.val + 1) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hA_eq, hq_eq]
      linarith [hf ⟨q.val + 1, by omega⟩]
    obtain ⟨Llist, hLne, hLedges, hLlen, hLα, hLβ, hLrat⟩ :=
      fifo_transport_extract jIdx pIdx α β hα hβ hβ0 htot (by linarith) hpref
    -- Package Llist as a BalancedCycle V
    have hlist_sum : ∀ (P : Ω × Ω × ℝ → Bool),
        ∑ r ∈ Finset.univ.filter (fun r : Fin Llist.length => P (Llist.get r) = true),
          (Llist.get r).2.2 =
        ((Llist.filter P).map (fun t => t.2.2)).sum := by
      intro P
      have h1 : ((Llist.filter P).map (fun t => t.2.2)).sum =
          (Llist.map (fun t => if P t then t.2.2 else 0)).sum := by
        clear hLne hLedges hLlen hLα hLβ hLrat
        induction Llist with
        | nil => simp
        | cons x xs ih =>
          by_cases hPx : P x = true
          · simp [hPx, ih]
          · have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
            simp [hfalse, ih]
      have h2 : ∀ (ls : List (Ω × Ω × ℝ)) (g : Ω × Ω × ℝ → ℝ),
          (ls.map g).sum = ∑ r : Fin ls.length, g (ls.get r) := by
        intro ls g
        induction ls with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, ih]
          exact (Fin.sum_univ_succ (fun r : Fin (xs.length + 1) => g ((x :: xs).get r))).symm
      rw [h1, h2 Llist (fun t => if P t then t.2.2 else 0)]
      rw [← Finset.sum_filter]
    have hmarg_v : ∀ v : Ω,
        ∑ r ∈ Finset.univ.filter (fun r : Fin Llist.length => (Llist.get r).2.1 = v),
          (Llist.get r).2.2 = β v := by
      intro v
      have := hlist_sum (fun t => decide (t.2.1 = v))
      simpa [hLβ v] using this
    have hmarg_u : ∀ u : Ω,
        ∑ r ∈ Finset.univ.filter (fun r : Fin Llist.length => (Llist.get r).1 = u),
          (Llist.get r).2.2 = α u := by
      intro u
      have := hlist_sum (fun t => decide (t.1 = u))
      simpa [hLα u] using this
    let C : BalancedCycle V :=
      { m := Llist.length
        hm := List.length_pos_iff.mpr hLne
        u := fun r => (Llist.get r).1
        v := fun r => (Llist.get r).2.1
        w := fun r => (Llist.get r).2.2
        hw := fun r => (hLedges (Llist.get r) (List.get_mem Llist r)).1
        hbal := fun φ hφ => by
          have hv_sum : ∑ r : Fin Llist.length, (Llist.get r).2.2 * φ (Llist.get r).2.1 =
              ∑ v : Ω, β v * φ v := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin Llist.length => (Llist.get r).2.1)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← hmarg_v v, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [(Finset.mem_filter.mp hr).2]
          have hu_sum : ∑ r : Fin Llist.length, (Llist.get r).2.2 * φ (Llist.get r).1 =
              ∑ u : Ω, α u * φ u := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin Llist.length => (Llist.get r).1)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← hmarg_u u, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [(Finset.mem_filter.mp hr).2]
          have hdiff : ∑ r : Fin Llist.length, (Llist.get r).2.2 * (φ (Llist.get r).2.1 - φ (Llist.get r).1) =
              ∑ x : Ω, (β x - α x) * φ x := by
            simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
            rw [hv_sum, hu_sum]
          rw [hdiff]
          exact horth φ hφ }
    have hsupp_le : (Finset.univ.filter (fun u : Ω => α u ≠ 0)).card +
        (Finset.univ.filter (fun v : Ω => β v ≠ 0)).card - 1 ≤ 2 * Fintype.card Ω - 1 := by
      have h1 : (Finset.univ.filter (fun u : Ω => α u ≠ 0)).card ≤ Fintype.card Ω :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have h2 : (Finset.univ.filter (fun v : Ω => β v ≠ 0)).card ≤ Fintype.card Ω :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      omega
    refine ⟨C, fun r => ?_, hLlen, le_trans hLlen hsupp_le, hmarg_v, hmarg_u,
      fun hrat r => hLrat hrat (Llist.get r) (List.get_mem Llist r)⟩
    exact (edgeSet_iff_jIdx_lt_predIdx B hB y σ lam jIdx hjIdx _ _).mpr
      (hLedges (Llist.get r) (List.get_mem Llist r)).2

end EpistasisDuality
