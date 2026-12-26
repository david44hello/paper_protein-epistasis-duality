-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EpistasisDuality.Defs.Core
public import EpistasisDuality.Proofs.Theorem1
public import EpistasisDuality.Proofs.Theorem2
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators

/-! ## Shared Helpers for Order-1 Subspace and Balanced Cycles -/

/-- Constant functions plus single-site sums lie in `orderLeSubspace id 1`. -/
lemma additive_mem_orderLeSubspace_one {L : ℕ} {A : Fin L → Type*}
    (c : ℝ) (f : ∀ i : Fin L, A i → ℝ) :
    (fun x : (i : Fin L) → A i => c + ∑ i : Fin L, f i (x i)) ∈
      orderLeSubspace (id : ((i : Fin L) → A i) → (i : Fin L) → A i) 1 := by
  have hc : (fun _ : (i : Fin L) → A i => c) ∈ orderLeSubspace id 1 := by
    refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le 1) ?_)
    intro _ _ _; rfl
  have hsum : (fun x : (i : Fin L) → A i => ∑ i : Fin L, f i (x i)) ∈ orderLeSubspace id 1 := by
    have hterm : ∀ i : Fin L, (fun x : (i : Fin L) → A i => f i (x i)) ∈ orderLeSubspace id 1 := by
      intro i
      refine Submodule.mem_iSup_of_mem {i} (Submodule.mem_iSup_of_mem (by simp) ?_)
      intro x y hxy
      exact congrArg (f i) (hxy i (Finset.mem_singleton_self i))
    have heq : (fun x : (i : Fin L) → A i => ∑ i : Fin L, f i (x i)) =
        ∑ i : Fin L, (fun x : (i : Fin L) → A i => f i (x i)) := by
      ext x; simp [Finset.sum_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => hterm i
  have hadd : (fun x : (i : Fin L) → A i => c + ∑ i : Fin L, f i (x i)) =
      (fun _ => c) + (fun x => ∑ i : Fin L, f i (x i)) := rfl
  rw [hadd]
  exact Submodule.add_mem _ hc hsum

/-- Sufficient marginal-sum criterion for membership in `H_{≤ 1}(Ω)⊥`: if a signed measure
`c : Ω → ℝ` has total sum `0` and sum `0` over `{x | embed x i = a}` for every site `i` and
allele `a : A i`, then `c ∈ H_{≤ 1}(Ω)⊥`. -/
lemma mem_orthogonalComplement_one_of_marginals
    {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    {Ω : Type*} [Fintype Ω] (embed : Ω → (i : Fin L) → A i)
    (c : Ω → ℝ)
    (h0 : ∑ x : Ω, c x = 0)
    (h1 : ∀ (i : Fin L) (a : A i),
      ∑ x ∈ Finset.univ.filter (fun x : Ω => embed x i = a), c x = 0) :
    c ∈ orthogonalComplement (orderLeSubspace embed 1) := by
  intro φ hφ
  have hsub : orderLeSubspace embed 1 ≤
      { carrier := { ψ : Ω → ℝ | ∑ x : Ω, c x * ψ x = 0 }
        add_mem' := fun {a b} ha hb => by
          change ∑ x : Ω, c x * (a x + b x) = 0
          simp only [mul_add, Finset.sum_add_distrib]
          change (∑ x : Ω, c x * a x) + (∑ x : Ω, c x * b x) = 0
          rw [ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun r {a} ha => by
          change ∑ x : Ω, c x * (r * a x) = 0
          have : ∑ x : Ω, c x * (r * a x) = r * ∑ x : Ω, c x * a x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, ha, mul_zero] } := by
    refine iSup₂_le fun S hS => ?_
    intro ψ hψ
    by_cases hSem : S = ∅
    · by_cases hne : Nonempty Ω
      · obtain ⟨x₀⟩ := hne
        have hconst : ∀ x : Ω, ψ x = ψ x₀ := fun x => hψ x x₀ (by simp [hSem])
        calc ∑ x : Ω, c x * ψ x = ∑ x : Ω, c x * ψ x₀ :=
              Finset.sum_congr rfl fun x _ => by rw [hconst x]
          _ = (∑ x : Ω, c x) * ψ x₀ := (Finset.sum_mul _ _ _).symm
          _ = 0 := by rw [h0, zero_mul]
      · haveI : IsEmpty Ω := not_nonempty_iff.mp hne
        simp
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSem
      have hSi : S = {i} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj => Finset.card_le_one.mp hS j hj i hi, fun hj => hj ▸ hi⟩
      -- Group sum over `a = embed x i`
      classical
      change ∑ x : Ω, c x * ψ x = 0
      let imgs : Finset (A i) := Finset.univ.image (fun x : Ω => embed x i)
      rw [← Finset.sum_fiberwise_of_maps_to (t := imgs)
        (g := fun x : Ω => embed x i) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp ha
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Ω => embed x i = a), ψ x = ψ x₀ := by
        intro x hx
        refine hψ x x₀ fun j hj => ?_
        rw [hSi, Finset.mem_singleton] at hj
        subst hj
        rw [(Finset.mem_filter.mp hx).2, hx₀]
      calc ∑ x ∈ Finset.univ.filter (fun x : Ω => embed x i = a), c x * ψ x
          = ∑ x ∈ Finset.univ.filter (fun x : Ω => embed x i = a), c x * ψ x₀ :=
            Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
        _ = (∑ x ∈ Finset.univ.filter (fun x : Ω => embed x i = a), c x) * ψ x₀ :=
            (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [h1 i a, zero_mul]
  exact hsub hφ

/-- Direct balance checker for a finite unit-weight collection of edges `(u_r → v_r)` in `H_{≤ 1}`:
if every site `i` has identical multiset of alleles on `u` and `v`, the cycle is `H_{≤ 1}`-balanced. -/
lemma balanced_unit_edges_one {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    {m : ℕ} (u v : Fin m → (i : Fin L) → A i)
    (hsite : ∀ (i : Fin L) (a : A i),
      (Finset.univ.filter (fun r : Fin m => v r i = a)).card =
      (Finset.univ.filter (fun r : Fin m => u r i = a)).card) :
    ∀ φ ∈ orderLeSubspace (id : ((i : Fin L) → A i) → (i : Fin L) → A i) 1,
      ∑ r : Fin m, (1 : ℝ) * (φ (v r) - φ (u r)) = 0 := by
  intro φ hφ
  have hsub : orderLeSubspace (id : ((i : Fin L) → A i) → (i : Fin L) → A i) 1 ≤
      { carrier := { ψ | ∑ r : Fin m, (1 : ℝ) * (ψ (v r) - ψ (u r)) = 0 }
        add_mem' := fun {a b} ha hb => by
          change ∑ r : Fin m, (1 : ℝ) * ((a (v r) + b (v r)) - (a (u r) + b (u r))) = 0
          have : ∑ r : Fin m, (1 : ℝ) * ((a (v r) + b (v r)) - (a (u r) + b (u r))) =
              (∑ r : Fin m, (1 : ℝ) * (a (v r) - a (u r))) +
              (∑ r : Fin m, (1 : ℝ) * (b (v r) - b (u r))) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [this]; change (∑ r : Fin m, (1 : ℝ) * (a (v r) - a (u r))) +
            (∑ r : Fin m, (1 : ℝ) * (b (v r) - b (u r))) = 0
          rw [ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by
          change ∑ r : Fin m, (1 : ℝ) * (c * a (v r) - c * a (u r)) = 0
          have : ∑ r : Fin m, (1 : ℝ) * (c * a (v r) - c * a (u r)) =
              c * ∑ r : Fin m, (1 : ℝ) * (a (v r) - a (u r)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [this, ha, mul_zero] } := by
    refine iSup₂_le fun S hS => ?_
    intro ψ hψ
    by_cases hSem : S = ∅
    · refine Finset.sum_eq_zero fun r _ => ?_
      have heq : ψ (v r) = ψ (u r) := hψ (v r) (u r) (by simp [hSem])
      rw [heq, sub_self, mul_zero]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSem
      have hSi : S = {i} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj => Finset.card_le_one.mp hS j hj i hi, fun hj => hj ▸ hi⟩
      classical
      change ∑ r : Fin m, (1 : ℝ) * (ψ (v r) - ψ (u r)) = 0
      let imgs : Finset (A i) :=
        Finset.univ.image (fun r : Fin m => v r i) ∪ Finset.univ.image (fun r : Fin m => u r i)
      simp only [one_mul, Finset.sum_sub_distrib]
      have hV : ∑ r : Fin m, ψ (v r) =
          ∑ a ∈ imgs, ∑ r ∈ Finset.univ.filter (fun r : Fin m => v r i = a), ψ (v r) :=
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imgs) (g := fun r => v r i)
          (f := fun r => ψ (v r))
          (fun r _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))).symm
      have hU : ∑ r : Fin m, ψ (u r) =
          ∑ a ∈ imgs, ∑ r ∈ Finset.univ.filter (fun r : Fin m => u r i = a), ψ (u r) :=
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imgs) (g := fun r => u r i)
          (f := fun r => ψ (u r))
          (fun r _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))).symm
      rw [hV, hU, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hexV : (Finset.univ.filter (fun r : Fin m => v r i = a)).Nonempty
      · obtain ⟨r₀, hr₀⟩ := hexV
        have hr₀_eq : v r₀ i = a := (Finset.mem_filter.mp hr₀).2
        have hV_c : ∑ r ∈ Finset.univ.filter (fun r : Fin m => v r i = a), ψ (v r) =
            ((Finset.univ.filter (fun r : Fin m => v r i = a)).card : ℝ) * ψ (v r₀) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun r hr => hψ (v r) (v r₀) fun j hj => ?_
          rw [hSi, Finset.mem_singleton] at hj; subst hj
          dsimp only [id]
          rw [(Finset.mem_filter.mp hr).2, hr₀_eq]
        have hU_c : ∑ r ∈ Finset.univ.filter (fun r : Fin m => u r i = a), ψ (u r) =
            ((Finset.univ.filter (fun r : Fin m => u r i = a)).card : ℝ) * ψ (v r₀) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun r hr => hψ (u r) (v r₀) fun j hj => ?_
          rw [hSi, Finset.mem_singleton] at hj; subst hj
          dsimp only [id]
          rw [(Finset.mem_filter.mp hr).2, hr₀_eq]
        rw [hV_c, hU_c, hsite i a, sub_self]
      · rw [Finset.not_nonempty_iff_eq_empty] at hexV
        have hexU : Finset.univ.filter (fun r : Fin m => u r i = a) = ∅ := by
          rw [← Finset.card_eq_zero, ← hsite i a, hexV, Finset.card_empty]
        rw [hexV, hexU, Finset.sum_empty, Finset.sum_empty, sub_self]
  exact hsub hφ

/-- Helper to prove `lambdaStar V y σ = target` from a cycle lower bound and a primal upper bound. -/
lemma lambdaStar_eq_of_bounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {V : Submodule ℝ (Ω → ℝ)} (y σ : Ω → ℝ) (hσ : ∀ x, 0 < σ x)
    (target : ℝ) (C : BalancedCycle V) (hC : target ≤ cycleMargin y σ C)
    (φ : Ω → ℝ) (hφ : φ ∈ V) (g : ℝ → ℝ) (hg : Monotone g)
    (hup : maxNormErr y σ (g ∘ φ) ≤ target) :
    lambdaStar V y σ = target := by
  have hlb : ∀ r ∈ achievableResiduals V y σ, target ≤ r := by
    rintro r ⟨φ', g', hφ', hg', rfl⟩
    exact le_trans hC (cycleMargin_le_maxNormErr y σ hσ hφ' hg' C)
  unfold lambdaStar
  apply le_antisymm
  · exact le_trans (csInf_le ⟨target, hlb⟩ ⟨φ, g, hφ, hg, rfl⟩) hup
  · exact le_csInf ⟨maxNormErr y σ (g ∘ φ), φ, g, hφ, hg, rfl⟩ hlb

/-! ## Theorem 3(1): Binary `L = 3` Witness and 2-Site Concordance Converse -/

/-- Exact distortion `λ_1^*(y, σ) = 0` when `y` is realized exactly by `g ∘ φ`. -/
lemma lambdaStar_eq_zero_of_exact {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {V : Submodule ℝ (Ω → ℝ)} (y σ : Ω → ℝ) (hσ : ∀ x, 0 < σ x)
    (φ : Ω → ℝ) (hφ : φ ∈ V) (g : ℝ → ℝ) (hg : Monotone g)
    (heq : ∀ x : Ω, y x = g (φ x)) :
    lambdaStar V y σ = 0 := by
  have herr0 : maxNormErr y σ (g ∘ φ) = 0 := by
    apply le_antisymm
    · rw [maxNormErr_le_iff _ _ _ hσ 0]; intro x; simp [heq x]
    · exact maxNormErr_nonneg _ _ _ hσ
  have hlb : ∀ r ∈ achievableResiduals V y σ, 0 ≤ r := by
    rintro r ⟨φ', g', _, _, rfl⟩; exact maxNormErr_nonneg _ _ _ hσ
  unfold lambdaStar
  apply le_antisymm
  · rw [← herr0]; exact csInf_le ⟨0, hlb⟩ ⟨φ, g, hφ, hg, rfl⟩
  · exact le_csInf ⟨0, φ, g, hφ, hg, herr0.symm⟩ hlb

/-- Construct a monotone function `g : ℝ → ℝ` matching `y` on a finite set whenever `φ` is
strictly monotone on strict `y`-increases (i.e. `y u < y v → φ u < φ v`). -/
lemma exists_exact_monotone_of_order {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (y φ : Ω → ℝ) (hord : ∀ u v : Ω, y u < y v → φ u < φ v) :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∀ x : Ω, y x = g (φ x) := by
  have hedge : ∀ u v : Ω, edgeSet y (fun _ => 1) 0 u v → φ u < φ v := by
    intro u v huv
    unfold edgeSet at huv
    simp only [zero_mul, add_zero, sub_zero] at huv
    exact hord u v huv
  obtain ⟨g, hg, herr⟩ := exists_monotone_of_edge_order y (fun _ => 1) (fun _ => zero_lt_one) 0 φ hedge
  refine ⟨g, hg, fun x => ?_⟩
  have hx := (maxNormErr_le_iff y (fun _ => 1) (g ∘ φ) (fun _ => zero_lt_one) 0).mp herr x
  simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at hx
  exact hx

/-- Re-orienting each bit `i` by `s i : Bool` (`x ↦ fun i => xor (x i) (s i)`) preserves
`orderLeSubspace id k` and `BackgroundConcordant m`. -/
lemma bitflip_preserves_orderLeSubspace {L : ℕ} (s : Fin L → Bool) (k : ℕ)
    (φ : (Fin L → Bool) → ℝ) (hφ : φ ∈ orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k) :
    (fun x : Fin L → Bool => φ (fun i => xor (x i) (s i))) ∈
      orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k := by
  let T : ((Fin L → Bool) → ℝ) →ₗ[ℝ] ((Fin L → Bool) → ℝ) :=
    { toFun := fun ψ x => ψ (fun i => xor (x i) (s i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k ≤
      Submodule.comap T (orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k) := by
    refine iSup₂_le fun S hS => ?_
    intro ψ hψ
    refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS ?_)
    intro x y hxy
    exact hψ _ _ fun i hi => by dsimp only [id] at hxy ⊢; rw [hxy i hi]
  exact hle hφ

lemma perm_preserves_orderLeSubspace {L : ℕ} (p : Equiv.Perm (Fin L)) (k : ℕ)
    (φ : (Fin L → Bool) → ℝ) (hφ : φ ∈ orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k) :
    (fun x : Fin L → Bool => φ (fun i => x (p i))) ∈
      orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k := by
  let T : ((Fin L → Bool) → ℝ) →ₗ[ℝ] ((Fin L → Bool) → ℝ) :=
    { toFun := fun ψ x => ψ (fun i => x (p i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k ≤
      Submodule.comap T (orderLeSubspace (id : (Fin L → Bool) → (Fin L → Bool)) k) := by
    refine iSup₂_le fun S hS => ?_
    intro ψ hψ
    let S' : Finset (Fin L) := S.image p
    have hS'card : S'.card ≤ k := le_trans Finset.card_image_le hS
    refine Submodule.mem_iSup_of_mem S' (Submodule.mem_iSup_of_mem hS'card ?_)
    intro x y hxy
    exact hψ _ _ fun i hi => by
      dsimp only [id] at hxy ⊢
      exact hxy (p i) (Finset.mem_image_of_mem p hi)
  exact hle hφ

lemma bitflip_preserves_concordant {L : ℕ} (s : Fin L → Bool) (m : ℕ)
    (y : (Fin L → Bool) → ℝ) (hy : BackgroundConcordant m y) :
    BackgroundConcordant m (fun x => y (fun i => xor (x i) (s i))) := by
  intro S hS a b z z' hrev
  have hpatch : ∀ (u v : Fin L → Bool),
      (fun i => xor (patchAt S u v i) (s i)) =
      patchAt S (fun i => xor (u i) (s i)) (fun i => xor (v i) (s i)) := by
    intro u v; ext i; unfold patchAt; split_ifs <;> rfl
  dsimp only at hrev
  rw [hpatch, hpatch, hpatch, hpatch] at hrev
  exact hy S hS _ _ _ _ hrev

lemma perm_preserves_concordant {L : ℕ} (p : Equiv.Perm (Fin L)) (m : ℕ)
    (y : (Fin L → Bool) → ℝ) (hy : BackgroundConcordant m y) :
    BackgroundConcordant m (fun x : Fin L → Bool => y (fun i => x (p i))) := by
  intro S hS a b z z' hrev
  let S' : Finset (Fin L) := S.image p.symm
  have hS'card : S'.card ≤ m := le_trans Finset.card_image_le hS
  have hpatch : ∀ (u v : Fin L → Bool),
      (fun i : Fin L => patchAt (A := fun _ => Bool) S u v (p i)) =
      patchAt (A := fun _ => Bool) S' (fun i => u (p i)) (fun i => v (p i)) := by
    intro u v; ext i; unfold patchAt
    have hiff : p i ∈ S ↔ i ∈ S' := by
      simp only [S', Finset.mem_image]
      constructor
      · intro h; exact ⟨p i, h, p.symm_apply_apply i⟩
      · rintro ⟨j, hj, hjeq⟩; rw [← p.apply_symm_apply j, hjeq] at hj; exact hj
    by_cases h : p i ∈ S
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  dsimp only at hrev
  rw [hpatch, hpatch, hpatch, hpatch] at hrev
  exact hy S' hS'card _ _ _ _ hrev

/-- Under `BackgroundConcordant 1 y` on `{0, 1}^L`, there exists a bitflip orientation `s` such that
`y'(x) := y(x ⊕ s)` is coordinate-wise non-decreasing (`0 → 1`). -/
lemma exists_oriented_nondecreasing {L : ℕ} (y : (Fin L → Bool) → ℝ)
    (hy : BackgroundConcordant 1 y) :
    ∃ s : Fin L → Bool,
      ∀ (x : Fin L → Bool) (i : Fin L), x i = false →
        y (fun j => xor (x j) (s j)) ≤ y (fun j => xor (Function.update x i true j) (s j)) := by
  classical
  let s : Fin L → Bool := fun i =>
    decide (∃ z : Fin L → Bool, y (Function.update z i true) < y (Function.update z i false))
  refine ⟨s, fun x i hxi => ?_⟩
  by_contra hlt
  push Not at hlt
  by_cases hsi : s i = true
  · have hex : ∃ z : Fin L → Bool, y (Function.update z i true) < y (Function.update z i false) := by
      simpa [s] using hsi
    obtain ⟨z, hz⟩ := hex
    -- At x, flipping false -> true flips (xor false true = true) -> (xor true true = false)
    let z' : Fin L → Bool := fun j => xor (x j) (s j)
    have h1 : (fun j => xor (x j) (s j)) = patchAt {i} (fun _ => true) z' := by
      ext j; unfold patchAt; by_cases hj : j = i
      · subst hj; simp [hxi, hsi]
      · simp [hj, z']
    have h2 : (fun j => xor (Function.update x i true j) (s j)) = patchAt {i} (fun _ => false) z' := by
      ext j; unfold patchAt; by_cases hj : j = i
      · subst hj; simp [hsi]
      · simp [hj, Function.update_of_ne hj, z']
    have h3 : Function.update z i true = patchAt {i} (fun _ => true) z := by
      ext j; unfold patchAt; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Function.update_of_ne hj]
    have h4 : Function.update z i false = patchAt {i} (fun _ => false) z := by
      ext j; unfold patchAt; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Function.update_of_ne hj]
    rw [h1, h2] at hlt
    rw [h3, h4] at hz
    exact hy {i} (by simp) (fun _ => true) (fun _ => false) z z' ⟨hz, hlt⟩
  · have hsi_f : s i = false := Bool.eq_false_iff.mpr hsi
    have hno : ¬ ∃ z : Fin L → Bool, y (Function.update z i true) < y (Function.update z i false) := by
      simpa [s] using hsi_f
    apply hno
    refine ⟨fun j => xor (x j) (s j), ?_⟩
    have h1 : Function.update (fun j => xor (x j) (s j)) i true =
        fun j => xor (Function.update x i true j) (s j) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hsi_f]
      · simp [Function.update_of_ne hj]
    have h2 : Function.update (fun j => xor (x j) (s j)) i false =
        fun j => xor (x j) (s j) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hxi, hsi_f]
      · simp [Function.update_of_ne hj]
    rw [h1, h2]
    exact hlt

/-- Core Hasse-order argument on `{0, 1}^3`: if `y` is non-decreasing along all 1-site edges
and satisfies `BackgroundConcordant 2 y`, then `y` is exactly realizable by `g ∘ φ` (`φ ∈ H_{≤ 1}`). -/
lemma realizable_of_concordant2_L3_oriented (y : (Fin 3 → Bool) → ℝ)
    (hmono : ∀ (x : Fin 3 → Bool) (i : Fin 3), x i = false → y x ≤ y (Function.update x i true))
    (hconc2 : BackgroundConcordant 2 y) :
    ∃ (φ : (Fin 3 → Bool) → ℝ) (g : ℝ → ℝ),
      φ ∈ orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1 ∧
      Monotone g ∧ ∀ x : Fin 3 → Bool, y x = g (φ x) := by
  -- Helper: single-mutant and co-single-mutant vertices
  let e : Fin 3 → (Fin 3 → Bool) := fun i j => decide (j = i)
  let c : Fin 3 → (Fin 3 → Bool) := fun i j => decide (j ≠ i)
  -- Pick a permutation `p` of `Fin 3` sorting sites by `(y (e i), -y (c i))`
  let key : Fin 3 → Fin 3 → Prop := fun i j =>
    y (e i) < y (e j) ∨ (y (e i) = y (e j) ∧ y (c j) ≤ y (c i))
  have hkey_total : ∀ i j : Fin 3, key i j ∨ key j i := fun i j => by
    dsimp [key]
    rcases lt_trichotomy (y (e i)) (y (e j)) with h | h | h
    · left; left; exact h
    · rcases le_total (y (c j)) (y (c i)) with hc | hc
      · left; right; exact ⟨h, hc⟩
      · right; right; exact ⟨h.symm, hc⟩
    · right; left; exact h
  -- On a 3-element set, find a permutation `p : Equiv.Perm (Fin 3)` with `key (p 0) (p 1)` and `key (p 1) (p 2)`
  have hex_perm : ∃ p : Equiv.Perm (Fin 3),
      y (e (p 0)) ≤ y (e (p 1)) ∧ y (e (p 1)) ≤ y (e (p 2)) ∧
      y (c (p 2)) ≤ y (c (p 1)) ∧ y (c (p 1)) ≤ y (c (p 0)) := by
    have himp : ∀ i j : Fin 3, key i j → y (e i) ≤ y (e j) ∧ y (c j) ≤ y (c i) := by
      intro i j hij
      rcases hij with hlt | ⟨heq, hcle⟩
      · refine ⟨hlt.le, ?_⟩
        by_contra hclt
        push Not at hclt
        -- Apply BackgroundConcordant 2 on S = {i, j}
        have hij_ne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
        have he_i : e i = patchAt {i, j} (e i) (fun _ => false) := by
          ext k; unfold patchAt e
          by_cases h1 : k = i
          · subst h1; simp
          · by_cases h2 : k = j <;> simp [h1, h2]
        have he_j : e j = patchAt {i, j} (e j) (fun _ => false) := by
          ext k; unfold patchAt e
          by_cases h1 : k = i
          · subst h1; simp [hij_ne]
          · by_cases h2 : k = j <;> simp [h1, h2]
        have hc_j : c j = patchAt {i, j} (e i) (fun _ => true) := by
          ext k; unfold patchAt c e
          by_cases h1 : k = i
          · subst h1; simp [hij_ne]
          · by_cases h2 : k = j
            · subst h2; simp [hij_ne.symm]
            · simp [h1, h2]
        have hc_i : c i = patchAt {i, j} (e j) (fun _ => true) := by
          ext k; unfold patchAt c e
          by_cases h1 : k = i
          · subst h1; simp [hij_ne]
          · by_cases h2 : k = j
            · subst h2; simp [hij_ne.symm]
            · simp [h1, h2]
        have hS2 : ({i, j} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
        rw [he_i, he_j] at hlt
        rw [hc_i, hc_j] at hclt
        exact hconc2 {i, j} hS2 (e i) (e j) (fun _ => false) (fun _ => true) ⟨hlt, hclt⟩
      · exact ⟨heq.le, hcle⟩
    -- Exhaustively test the 6 permutations using `hkey_total`
    rcases hkey_total 0 1 with h01 | h10
    · rcases hkey_total 1 2 with h12 | h21
      · refine ⟨Equiv.refl _, (himp 0 1 h01).1, (himp 1 2 h12).1, (himp 1 2 h12).2, (himp 0 1 h01).2⟩
      · rcases hkey_total 0 2 with h02 | h20
        · let p : Equiv.Perm (Fin 3) := Equiv.swap 1 2
          have hp0 : p 0 = 0 := by decide
          have hp1 : p 1 = 2 := by decide
          have hp2 : p 2 = 1 := by decide
          exact ⟨p, by rw [hp0, hp1]; exact (himp 0 2 h02).1,
            by rw [hp1, hp2]; exact (himp 2 1 h21).1,
            by rw [hp2, hp1]; exact (himp 2 1 h21).2,
            by rw [hp1, hp0]; exact (himp 0 2 h02).2⟩
        · let p : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
          have hp0 : p 0 = 2 := by decide
          have hp1 : p 1 = 0 := by decide
          have hp2 : p 2 = 1 := by decide
          exact ⟨p, by rw [hp0, hp1]; exact (himp 2 0 h20).1,
            by rw [hp1, hp2]; exact (himp 0 1 h01).1,
            by rw [hp2, hp1]; exact (himp 0 1 h01).2,
            by rw [hp1, hp0]; exact (himp 2 0 h20).2⟩
    · rcases hkey_total 0 2 with h02 | h20
      · let p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have hp0 : p 0 = 1 := by decide
        have hp1 : p 1 = 0 := by decide
        have hp2 : p 2 = 2 := by decide
        exact ⟨p, by rw [hp0, hp1]; exact (himp 1 0 h10).1,
          by rw [hp1, hp2]; exact (himp 0 2 h02).1,
          by rw [hp2, hp1]; exact (himp 0 2 h02).2,
          by rw [hp1, hp0]; exact (himp 1 0 h10).2⟩
      · rcases hkey_total 1 2 with h12 | h21
        · let p : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
          have hp0 : p 0 = 1 := by decide
          have hp1 : p 1 = 2 := by decide
          have hp2 : p 2 = 0 := by decide
          exact ⟨p, by rw [hp0, hp1]; exact (himp 1 2 h12).1,
            by rw [hp1, hp2]; exact (himp 2 0 h20).1,
            by rw [hp2, hp1]; exact (himp 2 0 h20).2,
            by rw [hp1, hp0]; exact (himp 1 2 h12).2⟩
        · let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2
          have hp0 : p 0 = 2 := by decide
          have hp1 : p 1 = 1 := by decide
          have hp2 : p 2 = 0 := by decide
          exact ⟨p, by rw [hp0, hp1]; exact (himp 2 1 h21).1,
            by rw [hp1, hp2]; exact (himp 1 0 h10).1,
            by rw [hp2, hp1]; exact (himp 1 0 h10).2,
            by rw [hp1, hp0]; exact (himp 2 1 h21).2⟩
  obtain ⟨p, hp01, hp12, hc21, hc10⟩ := hex_perm
  -- Work with y' x := y (x ∘ p⁻¹) so sites are in sorted order 0, 1, 2
  let y' : (Fin 3 → Bool) → ℝ := fun x => y (fun i => x (p.symm i))
  have hmono' : ∀ (x : Fin 3 → Bool) (i : Fin 3), x i = false → y' x ≤ y' (Function.update x i true) := by
    intro x i hxi
    have h := hmono (fun j => x (p.symm j)) (p i) (by simp [hxi])
    have heq : Function.update (fun j => x (p.symm j)) (p i) true =
        fun j => Function.update x i true (p.symm j) := by
      ext j; by_cases hj : j = p i
      · subst hj; simp
      · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
        simp [Function.update_of_ne hj, Function.update_of_ne hne]
    rwa [heq] at h
  -- Evaluate y' on the 8 vertices using explicit 3-tuples
  let v000 := y' ![false, false, false]
  let v100 := y' ![true,  false, false]
  let v010 := y' ![false, true,  false]
  let v001 := y' ![false, false, true]
  let v110 := y' ![true,  true,  false]
  let v101 := y' ![true,  false, true]
  let v011 := y' ![false, true,  true]
  let v111 := y' ![true,  true,  true]
  have heq_e : ∀ r : Fin 3, y' (e r) = y (e (p r)) := fun r => by
    dsimp [y', e]; congr 1; ext j
    simp [Equiv.symm_apply_eq]
  have heq_c : ∀ r : Fin 3, y' (c r) = y (c (p r)) := fun r => by
    dsimp [y', c]; congr 1; ext j
    simp [Equiv.symm_apply_eq]
  have h000_100 : v000 ≤ v100 := by
    have h := hmono' ![false, false, false] 0 rfl
    have heq : Function.update ![false, false, false] 0 true = ![true, false, false] := by
      ext j; fin_cases j <;> rfl
    rwa [heq] at h
  have h100_010 : v100 ≤ v010 := by
    have h1 : ![true, false, false] = e 0 := by ext j; fin_cases j <;> rfl
    have h2 : ![false, true, false] = e 1 := by ext j; fin_cases j <;> rfl
    dsimp [v100, v010]; rw [h1, h2, heq_e 0, heq_e 1]; exact hp01
  have h010_001 : v010 ≤ v001 := by
    have h1 : ![false, true, false] = e 1 := by ext j; fin_cases j <;> rfl
    have h2 : ![false, false, true] = e 2 := by ext j; fin_cases j <;> rfl
    dsimp [v010, v001]; rw [h1, h2, heq_e 1, heq_e 2]; exact hp12
  have h010_110 : v010 ≤ v110 := by
    have h := hmono' ![false, true, false] 0 rfl
    have heq : Function.update ![false, true, false] 0 true = ![true, true, false] := by
      ext j; fin_cases j <;> rfl
    rwa [heq] at h
  have h001_101 : v001 ≤ v101 := by
    have h := hmono' ![false, false, true] 0 rfl
    have heq : Function.update ![false, false, true] 0 true = ![true, false, true] := by
      ext j; fin_cases j <;> rfl
    rwa [heq] at h
  have h110_101 : v110 ≤ v101 := by
    have h1 : ![true, true, false] = c 2 := by ext j; fin_cases j <;> rfl
    have h2 : ![true, false, true] = c 1 := by ext j; fin_cases j <;> rfl
    dsimp [v110, v101]; rw [h1, h2, heq_c 2, heq_c 1]; exact hc21
  have h101_011 : v101 ≤ v011 := by
    have h1 : ![true, false, true] = c 1 := by ext j; fin_cases j <;> rfl
    have h2 : ![false, true, true] = c 0 := by ext j; fin_cases j <;> rfl
    dsimp [v101, v011]; rw [h1, h2, heq_c 1, heq_c 0]; exact hc10
  have h011_111 : v011 ≤ v111 := by
    have h := hmono' ![false, true, true] 0 rfl
    have heq : Function.update ![false, true, true] 0 true = ![true, true, true] := by
      ext j; fin_cases j <;> rfl
    rwa [heq] at h
  -- Choose additive φ' based on whether v001 ≤ v110 or v110 ≤ v001
  have hex_y' : ∃ (φ' : (Fin 3 → Bool) → ℝ) (g : ℝ → ℝ),
      φ' ∈ orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1 ∧
      Monotone g ∧ ∀ x : Fin 3 → Bool, y' x = g (φ' x) := by
    rcases le_total v001 v110 with hcmp | hcmp
    · let φ' : (Fin 3 → Bool) → ℝ := fun x =>
        (if x 0 then 2 else 0) + (if x 1 then 3 else 0) + (if x 2 then 4 else 0)
      have hφ'_mem : φ' ∈ orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1 := by
        have := additive_mem_orderLeSubspace_one (L := 3) (A := fun _ => Bool) 0
          (fun i b => match i with
            | ⟨0, _⟩ => if b then 2 else 0
            | ⟨1, _⟩ => if b then 3 else 0
            | ⟨2, _⟩ => if b then 4 else 0)
        convert this using 1; ext x; simp [φ', Fin.sum_univ_three]
      obtain ⟨g, hg, heq⟩ := exists_exact_monotone_of_order y' φ' (by
        intro u v huv
        have hu_eq : u = ![u 0, u 1, u 2] := by ext j; fin_cases j <;> rfl
        have hv_eq : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
        rw [hu_eq, hv_eq] at huv ⊢
        cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hu2 : u 2 <;>
        cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
          simp only [hu0, hu1, hu2, hv0, hv1, hv2, φ', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Bool.false_eq_true, ↓reduceIte] at huv ⊢ <;>
          try norm_num
        all_goals (exfalso; linarith))
      exact ⟨φ', g, hφ'_mem, hg, heq⟩
    · let φ' : (Fin 3 → Bool) → ℝ := fun x =>
        (if x 0 then 2 else 0) + (if x 1 then 3 else 0) + (if x 2 then 6 else 0)
      have hφ'_mem : φ' ∈ orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1 := by
        have := additive_mem_orderLeSubspace_one (L := 3) (A := fun _ => Bool) 0
          (fun i b => match i with
            | ⟨0, _⟩ => if b then 2 else 0
            | ⟨1, _⟩ => if b then 3 else 0
            | ⟨2, _⟩ => if b then 6 else 0)
        convert this using 1; ext x; simp [φ', Fin.sum_univ_three]
      obtain ⟨g, hg, heq⟩ := exists_exact_monotone_of_order y' φ' (by
        intro u v huv
        have hu_eq : u = ![u 0, u 1, u 2] := by ext j; fin_cases j <;> rfl
        have hv_eq : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
        rw [hu_eq, hv_eq] at huv ⊢
        cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hu2 : u 2 <;>
        cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
          simp only [hu0, hu1, hu2, hv0, hv1, hv2, φ', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Bool.false_eq_true, ↓reduceIte] at huv ⊢ <;>
          try norm_num
        all_goals (exfalso; linarith))
      exact ⟨φ', g, hφ'_mem, hg, heq⟩
  obtain ⟨φ', g, hφ'_mem, hg, heq'⟩ := hex_y'
  refine ⟨fun x => φ' (fun i => x (p i)), g, perm_preserves_orderLeSubspace p 1 φ' hφ'_mem, hg, fun x => ?_⟩
  have hx := heq' (fun i => x (p i))
  simpa [y'] using hx

/-- **Theorem 3(1)** proof. -/
theorem theorem_3_1_binary_L3_proof :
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
      lambdaStar (orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1) y σ = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: all 12 single-site edges increase by ≥ 1
    intro x i hxi
    have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
    fin_cases i
    · have h0 : x 0 = false := hxi
      cases h1 : x 1 <;> cases h2 : x 2 <;>
        simp [witnessThm3_1, Function.update, h0, h1, h2] <;> norm_num
    · have h1 : x 1 = false := hxi
      cases h0 : x 0 <;> cases h2 : x 2 <;>
        simp [witnessThm3_1, Function.update, h0, h1, h2] <;> norm_num
    · have h2 : x 2 = false := hxi
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [witnessThm3_1, Function.update, h0, h1, h2] <;> norm_num
  · -- Part 2: exact distortion δ_1^*(witnessThm3_1) = 1
    let uC : Fin 2 → (Fin 3 → Bool) := ![ ![true, false, false], ![false, true, true] ]
    let vC : Fin 2 → (Fin 3 → Bool) := ![ ![false, false, true], ![true, true, false] ]
    let C : BalancedCycle (orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1) :=
      { m := 2, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
        hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> cases a <;> decide) }
    have hC : (1 : ℝ) ≤ cycleMargin witnessThm3_1 (fun _ => 1) C := by
      unfold cycleMargin
      refine Finset.le_inf' _ _ fun r _ => ?_
      fin_cases r <;> simp [C, uC, vC, witnessThm3_1] <;> norm_num
    let φ : (Fin 3 → Bool) → ℝ := fun x =>
      (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)
    have hφ_mem : φ ∈ orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1 := by
      have := additive_mem_orderLeSubspace_one (L := 3) (A := fun _ => Bool) 0
        (fun _ b => if b then (1 : ℝ) else 0)
      convert this using 1
      ext x
      dsimp [φ]
      rw [zero_add, Fin.sum_univ_three]
    let g : ℝ → ℝ := fun t => if t ≤ 0 then 0 else if t ≤ 1 then 2 else if t ≤ 2 then 5 else 7
    have hg_mono : Monotone g := by
      intro a b hab
      dsimp [g]
      split_ifs <;> linarith
    have hup : maxNormErr witnessThm3_1 (fun _ => 1) (g ∘ φ) ≤ 1 := by
      rw [maxNormErr_le_iff _ _ _ (fun _ => zero_lt_one) 1]
      intro x
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
        simp [witnessThm3_1, φ, g, h0, h1, h2] <;> norm_num
    exact lambdaStar_eq_of_bounds witnessThm3_1 (fun _ => 1) (fun _ => zero_lt_one) 1 C hC φ hφ_mem g hg_mono hup
  · -- Part 2b: explicit certifying cycle {(100→001), (011→110)} with margin 1
    let uC : Fin 2 → (Fin 3 → Bool) := ![ ![true, false, false], ![false, true, true] ]
    let vC : Fin 2 → (Fin 3 → Bool) := ![ ![false, false, true], ![true, true, false] ]
    let C : BalancedCycle (orderLeSubspace (id : (Fin 3 → Bool) → (Fin 3 → Bool)) 1) :=
      { m := 2, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
        hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> cases a <;> decide) }
    refine ⟨C, rfl, ?_, ?_⟩
    · intro r; fin_cases r <;> rfl
    · apply le_antisymm
      · have hle := Finset.inf'_le (f := fun r : Fin C.m =>
            (witnessThm3_1 (C.v r) - witnessThm3_1 (C.u r)) / (1 + 1)) (Finset.mem_univ (0 : Fin 2))
        change cycleMargin witnessThm3_1 (fun _ => 1) C ≤ _
        refine le_trans hle ?_
        simp [C, uC, vC, witnessThm3_1]; norm_num
      · unfold cycleMargin
        refine Finset.le_inf' _ _ fun r _ => ?_
        fin_cases r <;> simp [C, uC, vC, witnessThm3_1] <;> norm_num
  · -- Part 3: BackgroundConcordant 2 y → lambdaStar = 0
    intro y σ hσ hconc2
    have hconc1 : BackgroundConcordant 1 y := fun S hS => hconc2 S (le_trans hS (by decide))
    obtain ⟨s, hs⟩ := exists_oriented_nondecreasing y hconc1
    let y' : (Fin 3 → Bool) → ℝ := fun x => y (fun j => xor (x j) (s j))
    have hconc2' : BackgroundConcordant 2 y' := bitflip_preserves_concordant s 2 y hconc2
    obtain ⟨φ', g, hφ'_mem, hg, heq'⟩ := realizable_of_concordant2_L3_oriented y' hs hconc2'
    refine lambdaStar_eq_zero_of_exact y σ hσ (fun x => φ' (fun j => xor (x j) (s j)))
      (bitflip_preserves_orderLeSubspace s 1 φ' hφ'_mem) g hg (fun x => ?_)
    have h := heq' (fun j => xor (x j) (s j))
    have hinv : (fun j => xor (xor (x j) (s j)) (s j)) = x := by
      ext j; cases x j <;> cases s j <;> rfl
    simpa [y', hinv] using h

/-! ## Theorem 3(2): `3 × 3` DMS Matrix, `{0, 1}^4` Witness, `{0, 1}^5` KPS, and `{0, 1}^3` Attribution -/

/-- Exact 32-element Kraft-Pratt-Seidenberg `{0, 1}^5` witness: `10 * w(x) + δ(x)` with
`w = (1, 2, 3, 4, 8)` and `δ(x) ∈ {-1, 0, +1}`. -/
def kps5Nat (m : Fin 32) : ℕ :=
  match m.val with
  | 0  => 0   | 1  => 10  | 2  => 20  | 3  => 31
  | 4  => 29  | 5  => 41  | 6  => 49  | 7  => 61
  | 8  => 39  | 9  => 51  | 10 => 59  | 11 => 71
  | 12 => 69  | 13 => 79  | 14 => 91  | 15 => 99
  | 16 => 81  | 17 => 89  | 18 => 101 | 19 => 111
  | 20 => 109 | 21 => 121 | 22 => 129 | 23 => 141
  | 24 => 119 | 25 => 131 | 26 => 139 | 27 => 151
  | 28 => 149 | 29 => 160 | 30 => 170 | _  => 180

def bitmask5 (x : Fin 5 → Bool) : Fin 32 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
   (if x 3 then 8 else 0) + (if x 4 then 16 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide⟩

def kps5Weight (m : Fin 32) : ℕ :=
  (if (m.val &&& 1) != 0 then 1 else 0) +
  (if (m.val &&& 2) != 0 then 2 else 0) +
  (if (m.val &&& 4) != 0 then 3 else 0) +
  (if (m.val &&& 8) != 0 then 4 else 0) +
  (if (m.val &&& 16) != 0 then 8 else 0)

def witnessKPS5 (x : Fin 5 → Bool) : ℝ := (kps5Nat (bitmask5 x) : ℝ)

lemma kps5Nat_bound : ∀ m : Fin 32,
    10 * kps5Weight m ≤ kps5Nat m + 1 ∧ kps5Nat m ≤ 10 * kps5Weight m + 1 := by
  decide

/-- The 13 unordered tied-weight pairs in `Fin 32` under `w = (1, 2, 3, 4, 8)`. -/
def kps5TiedPairs : List (Fin 32 × Fin 32) :=
  [(3, 4), (5, 8), (6, 9), (7, 10), (11, 12), (13, 16),
   (14, 17), (15, 18), (19, 20), (21, 24), (22, 25), (23, 26), (27, 28)]

lemma kps5_all_tied_in_list : ∀ m1 m2 : Fin 32,
    kps5Weight m1 = kps5Weight m2 → m1 ≠ m2 →
      (m1, m2) ∈ kps5TiedPairs ∨ (m2, m1) ∈ kps5TiedPairs := by
  decide

def checkKps5TiedPair (p q : Fin 32 × Fin 32) : Bool :=
  let ok (a b c d : Fin 32) : Bool :=
    !(((a.val ^^^ b.val) == (c.val ^^^ d.val)) &&
      ((a.val &&& (a.val ^^^ b.val)) == (c.val &&& (c.val ^^^ d.val))) &&
      (kps5Nat a < kps5Nat b) && (kps5Nat d < kps5Nat c))
  ok p.1 p.2 q.1 q.2 && ok p.1 p.2 q.2 q.1 && ok p.2 p.1 q.1 q.2 && ok p.2 p.1 q.2 q.1

lemma checkKps5Tied_true :
    kps5TiedPairs.all (fun p => kps5TiedPairs.all (fun q => checkKps5TiedPair p q)) = true := by
  decide

lemma kps5_tied_list_concordant :
    ∀ p ∈ kps5TiedPairs, ∀ q ∈ kps5TiedPairs,
      let m1 := p.1; let m2 := p.2; let m3 := q.1; let m4 := q.2
      (((m1.val ^^^ m2.val) = (m3.val ^^^ m4.val) ∧
        (m1.val &&& (m1.val ^^^ m2.val)) = (m3.val &&& (m3.val ^^^ m4.val))) →
          ¬ (kps5Nat m1 < kps5Nat m2 ∧ kps5Nat m4 < kps5Nat m3)) ∧
      (((m1.val ^^^ m2.val) = (m4.val ^^^ m3.val) ∧
        (m1.val &&& (m1.val ^^^ m2.val)) = (m4.val &&& (m4.val ^^^ m3.val))) →
          ¬ (kps5Nat m1 < kps5Nat m2 ∧ kps5Nat m3 < kps5Nat m4)) ∧
      (((m2.val ^^^ m1.val) = (m3.val ^^^ m4.val) ∧
        (m2.val &&& (m2.val ^^^ m1.val)) = (m3.val &&& (m3.val ^^^ m4.val))) →
          ¬ (kps5Nat m2 < kps5Nat m1 ∧ kps5Nat m4 < kps5Nat m3)) ∧
      (((m2.val ^^^ m1.val) = (m4.val ^^^ m3.val) ∧
        (m2.val &&& (m2.val ^^^ m1.val)) = (m4.val &&& (m4.val ^^^ m3.val))) →
          ¬ (kps5Nat m2 < kps5Nat m1 ∧ kps5Nat m3 < kps5Nat m4)) := by
  intro p hp q hq
  have hall := List.all_eq_true.mp (List.all_eq_true.mp checkKps5Tied_true p hp) q hq
  simp only [checkKps5TiedPair, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_false_iff_not] at hall
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  · rcases hall.1.1.1 with ((h | h) | h) | h <;> exact h (by assumption)
  · rcases hall.1.1.2 with ((h | h) | h) | h <;> exact h (by assumption)
  · rcases hall.1.2 with ((h | h) | h) | h <;> exact h (by assumption)
  · rcases hall.2 with ((h | h) | h) | h <;> exact h (by assumption)

lemma bitmask5_testBit (x : Fin 5 → Bool) (k : ℕ) :
    (bitmask5 x).val.testBit k =
      if h : k < 5 then x ⟨k, h⟩ else false := by
  have hfn : ∀ (a0 a1 a2 a3 a4 : Bool),
      let n : ℕ := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
        (if a3 then 8 else 0) + (if a4 then 16 else 0)
      n.testBit 0 = a0 ∧ n.testBit 1 = a1 ∧ n.testBit 2 = a2 ∧
      n.testBit 3 = a3 ∧ n.testBit 4 = a4 ∧ n < 32 := by decide
  have h := hfn (x 0) (x 1) (x 2) (x 3) (x 4)
  by_cases hk : k < 5
  · rw [dif_pos hk]
    interval_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
  · rw [dif_neg hk]
    have hpow : 32 ≤ 2 ^ k := by
      have : (2 : ℕ) ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact this
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h.2.2.2.2.2 hpow)

lemma witnessKPS5_concordant5 : BackgroundConcordant 5 witnessKPS5 := by
  intro S _ a b z z' hrev
  unfold witnessKPS5 at hrev
  set m1 := bitmask5 (patchAt S a z)
  set m2 := bitmask5 (patchAt S b z)
  set m3 := bitmask5 (patchAt S a z')
  set m4 := bitmask5 (patchAt S b z')
  have hnat : kps5Nat m1 < kps5Nat m2 ∧ kps5Nat m4 < kps5Nat m3 := by
    exact ⟨by exact_mod_cast hrev.1, by exact_mod_cast hrev.2⟩
  have hwt_bit : ∀ x : Fin 5 → Bool,
      kps5Weight (bitmask5 x) =
        (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 3 else 0) +
        (if x 3 then 4 else 0) + (if x 4 then 8 else 0) := by
    intro x
    have hfn : ∀ (a0 a1 a2 a3 a4 : Bool),
        let m : Fin 32 := ⟨(if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
          (if a3 then 8 else 0) + (if a4 then 16 else 0), by
            cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide⟩
        kps5Weight m =
          (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 3 else 0) +
          (if a3 then 4 else 0) + (if a4 then 8 else 0) := by decide
    exact hfn (x 0) (x 1) (x 2) (x 3) (x 4)
  have hwt_eq : kps5Weight m1 + kps5Weight m4 = kps5Weight m2 + kps5Weight m3 := by
    dsimp [m1, m2, m3, m4]
    simp only [hwt_bit, patchAt]
    have hite : ∀ (i : Fin 5) (c : ℕ),
        (if (if i ∈ S then a i else z i) = true then c else 0) +
        (if (if i ∈ S then b i else z' i) = true then c else 0) =
        (if (if i ∈ S then b i else z i) = true then c else 0) +
        (if (if i ∈ S then a i else z' i) = true then c else 0) := by
      intro i c; by_cases hi : i ∈ S <;> simp [hi, add_comm]
    have h0 := hite 0 1; have h1 := hite 1 2; have h2 := hite 2 3
    have h3 := hite 3 4; have h4 := hite 4 8
    have hadd : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 : ℕ,
        a0 + b0 = c0 + d0 → a1 + b1 = c1 + d1 → a2 + b2 = c2 + d2 →
        a3 + b3 = c3 + d3 → a4 + b4 = c4 + d4 →
        ((((a0 + a1) + a2) + a3) + a4) + ((((b0 + b1) + b2) + b3) + b4) =
        ((((c0 + c1) + c2) + c3) + c4) + ((((d0 + d1) + d2) + d3) + d4) := by omega
    exact hadd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4
  have hb1 := kps5Nat_bound m1
  have hb2 := kps5Nat_bound m2
  have hb3 := kps5Nat_bound m3
  have hb4 := kps5Nat_bound m4
  have hw_eq1 : kps5Weight m1 = kps5Weight m2 := by omega
  have hw_eq2 : kps5Weight m3 = kps5Weight m4 := by omega
  have hne1 : m1 ≠ m2 := fun h => by rw [h] at hnat; exact lt_irrefl _ hnat.1
  have hne2 : m3 ≠ m4 := fun h => by rw [h] at hnat; exact lt_irrefl _ hnat.2
  have hxor : (m1.val ^^^ m2.val) = (m3.val ^^^ m4.val) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor, Nat.testBit_xor, bitmask5_testBit, bitmask5_testBit,
      bitmask5_testBit, bitmask5_testBit]
    by_cases hk : k < 5
    · simp only [hk, dite_true, patchAt]
      by_cases hi : (⟨k, hk⟩ : Fin 5) ∈ S <;> simp [hi]
    · simp [hk]
  have hand : (m1.val &&& (m1.val ^^^ m2.val)) = (m3.val &&& (m3.val ^^^ m4.val)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      bitmask5_testBit, bitmask5_testBit, bitmask5_testBit, bitmask5_testBit]
    by_cases hk : k < 5
    · simp only [hk, dite_true, patchAt]
      by_cases hi : (⟨k, hk⟩ : Fin 5) ∈ S <;> simp [hi]
    · simp [hk]
  rcases kps5_all_tied_in_list m1 m2 hw_eq1 hne1 with hp1 | hp1 <;>
  rcases kps5_all_tied_in_list m3 m4 hw_eq2 hne2 with hp2 | hp2
  · exact (kps5_tied_list_concordant _ hp1 _ hp2).1 ⟨hxor, hand⟩ hnat
  · exact (kps5_tied_list_concordant _ hp1 _ hp2).2.1 ⟨hxor, hand⟩ hnat
  · exact (kps5_tied_list_concordant _ hp1 _ hp2).2.2.1 ⟨hxor, hand⟩ hnat
  · exact (kps5_tied_list_concordant _ hp1 _ hp2).2.2.2 ⟨hxor, hand⟩ hnat

private def h4Int (b0 b1 b2 b3 : Bool) : ℤ :=
  match b0, b1, b2, b3 with
  | true,  false, false, false => 61
  | false, true,  true,  false => 59
  | false, true,  true,  true  => 69
  | true,  false, false, true  => 67
  | _,     _,     _,     _     =>
      (if b0 then 60 else 0) + (if b1 then 40 else 0) +
      (if b2 then 20 else 0) + (if b3 then 8 else 0)

private lemma witnessHypercube4_eq (x : Fin 4 → Bool) :
    witnessHypercube4 x = (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) / 20 := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [witnessHypercube4, h4Int, h0, h1, h2, h3] <;> norm_num

private lemma h4Int_flip : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
    ![b0, b1, b2, b3] i = false →
    6 ≤ h4Int (Function.update ![b0, b1, b2, b3] i true 0)
      (Function.update ![b0, b1, b2, b3] i true 1)
      (Function.update ![b0, b1, b2, b3] i true 2)
      (Function.update ![b0, b1, b2, b3] i true 3) - h4Int b0 b1 b2 b3 := by
  decide

private lemma h4Int_swap : ∀ (b0 b1 b2 b3 : Bool) (i j : Fin 4),
    i < j → ![b0, b1, b2, b3] i = false → ![b0, b1, b2, b3] j = true →
    10 ≤ h4Int (Function.update (Function.update ![b0, b1, b2, b3] i true) j false 0)
      (Function.update (Function.update ![b0, b1, b2, b3] i true) j false 1)
      (Function.update (Function.update ![b0, b1, b2, b3] i true) j false 2)
      (Function.update (Function.update ![b0, b1, b2, b3] i true) j false 3) - h4Int b0 b1 b2 b3 := by
  decide

private lemma h4Int_approx : ∀ (b0 b1 b2 b3 : Bool),
    (-1 : ℤ) ≤ h4Int b0 b1 b2 b3 - ((if b0 then 60 else 0) + (if b1 then 40 else 0) +
      (if b2 then 20 else 0) + (if b3 then 8 else 0)) ∧
    h4Int b0 b1 b2 b3 - ((if b0 then 60 else 0) + (if b1 then 40 else 0) +
      (if b2 then 20 else 0) + (if b3 then 8 else 0)) ≤ 1 := by
  decide

private lemma witnessHypercube4_props :
    (∀ (x : Fin 4 → Bool) (i : Fin 4), x i = false →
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
      cycleMargin witnessHypercube4 (fun _ => 1) Cyc = (1 / 20 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i hxi
    have hx : x = ![x 0, x 1, x 2, x 3] := by ext k; fin_cases k <;> rfl
    rw [hx] at hxi ⊢
    rw [witnessHypercube4_eq, witnessHypercube4_eq]
    have hR : (6 : ℝ) ≤ (h4Int (Function.update ![x 0, x 1, x 2, x 3] i true 0)
        (Function.update ![x 0, x 1, x 2, x 3] i true 1)
        (Function.update ![x 0, x 1, x 2, x 3] i true 2)
        (Function.update ![x 0, x 1, x 2, x 3] i true 3) : ℝ) -
        (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) := by
      exact_mod_cast h4Int_flip (x 0) (x 1) (x 2) (x 3) i hxi
    change (3 / 10 : ℝ) ≤ _ / 20 - (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) / 20
    linarith
  · intro x i j hij hxi hxj
    have hx : x = ![x 0, x 1, x 2, x 3] := by ext k; fin_cases k <;> rfl
    rw [hx] at hxi hxj ⊢
    rw [witnessHypercube4_eq, witnessHypercube4_eq]
    have hR : (10 : ℝ) ≤ (h4Int (Function.update (Function.update ![x 0, x 1, x 2, x 3] i true) j false 0)
        (Function.update (Function.update ![x 0, x 1, x 2, x 3] i true) j false 1)
        (Function.update (Function.update ![x 0, x 1, x 2, x 3] i true) j false 2)
        (Function.update (Function.update ![x 0, x 1, x 2, x 3] i true) j false 3) : ℝ) -
        (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) := by
      exact_mod_cast h4Int_swap (x 0) (x 1) (x 2) (x 3) i j hij hxi hxj
    change (1 / 2 : ℝ) ≤ _ / 20 - (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) / 20
    linarith
  · let uC : Fin 2 → (Fin 4 → Bool) := ![ ![false, true, true, false], ![true, false, false, true] ]
    let vC : Fin 2 → (Fin 4 → Bool) := ![ ![true, false, false, false], ![false, true, true, true] ]
    let Cyc : BalancedCycle (orderLeSubspace (id : (Fin 4 → Bool) → (Fin 4 → Bool)) 1) :=
      { m := 2, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
        hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> cases a <;> decide) }
    have hCyc : (1 / 20 : ℝ) ≤ cycleMargin witnessHypercube4 (fun _ => 1) Cyc := by
      unfold cycleMargin
      refine Finset.le_inf' _ _ fun r _ => ?_
      fin_cases r <;> simp [Cyc, uC, vC, witnessHypercube4] <;> norm_num
    let φ : (Fin 4 → Bool) → ℝ := fun x =>
      (if x 0 then 3 else 0) + (if x 1 then 2 else 0) +
      (if x 2 then 1 else 0) + (if x 3 then 0.4 else 0)
    have hφ_mem : φ ∈ orderLeSubspace (id : (Fin 4 → Bool) → (Fin 4 → Bool)) 1 := by
      have := additive_mem_orderLeSubspace_one (L := 4) (A := fun _ => Bool) 0
        (fun i b => match i with
          | ⟨0, _⟩ => if b then 3 else 0
          | ⟨1, _⟩ => if b then 2 else 0
          | ⟨2, _⟩ => if b then 1 else 0
          | ⟨3, _⟩ => if b then 0.4 else 0)
      convert this using 1; ext x; dsimp [φ]; rw [zero_add, Fin.sum_univ_four]
    have hup : maxNormErr witnessHypercube4 (fun _ => 1) (id ∘ φ) ≤ (1 / 20 : ℝ) := by
      rw [maxNormErr_le_iff _ _ _ (fun _ => zero_lt_one)]
      intro x
      have hd := h4Int_approx (x 0) (x 1) (x 2) (x 3)
      have hφ_eq : φ x = (((if x 0 then 60 else 0) + (if x 1 then 40 else 0) +
          (if x 2 then 20 else 0) + (if x 3 then 8 else 0) : ℤ) : ℝ) / 20 := by
        cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
          simp [φ, h0, h1, h2, h3] <;> norm_num
      rw [witnessHypercube4_eq x, Function.id_comp, hφ_eq, abs_le]
      have hd1 : (-1 : ℝ) ≤ (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) -
          (((if x 0 then 60 else 0) + (if x 1 then 40 else 0) +
            (if x 2 then 20 else 0) + (if x 3 then 8 else 0) : ℤ) : ℝ) := by exact_mod_cast hd.1
      have hd2 : (h4Int (x 0) (x 1) (x 2) (x 3) : ℝ) -
          (((if x 0 then 60 else 0) + (if x 1 then 40 else 0) +
            (if x 2 then 20 else 0) + (if x 3 then 8 else 0) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hd.2
      constructor <;> linarith
    exact lambdaStar_eq_of_bounds witnessHypercube4 (fun _ => 1) (fun _ => zero_lt_one)
      (1 / 20 : ℝ) Cyc hCyc φ hφ_mem id monotone_id hup
  · let uC : Fin 2 → (Fin 4 → Bool) := ![ ![false, true, true, false], ![true, false, false, true] ]
    let vC : Fin 2 → (Fin 4 → Bool) := ![ ![true, false, false, false], ![false, true, true, true] ]
    let Cyc : BalancedCycle (orderLeSubspace (id : (Fin 4 → Bool) → (Fin 4 → Bool)) 1) :=
      { m := 2, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
        hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> cases a <;> decide) }
    refine ⟨Cyc, rfl, ?_, ?_⟩
    · intro r; fin_cases r <;> rfl
    · apply le_antisymm
      · have hle := Finset.inf'_le (f := fun r : Fin Cyc.m =>
            (witnessHypercube4 (Cyc.v r) - witnessHypercube4 (Cyc.u r)) / (1 + 1))
            (Finset.mem_univ (0 : Fin 2))
        change cycleMargin witnessHypercube4 (fun _ => 1) Cyc ≤ _
        refine le_trans hle ?_
        simp [Cyc, uC, vC, witnessHypercube4]; norm_num
      · unfold cycleMargin
        refine Finset.le_inf' _ _ fun r _ => ?_
        fin_cases r <;> simp [Cyc, uC, vC, witnessHypercube4] <;> norm_num

private lemma binaryCube2_concordant1_deltaStar_zero
    (y : BinaryCube 2 → ℝ) (hconc1 : BackgroundConcordant 1 y) : deltaStar 2 y = 0 := by
  obtain ⟨s, hs⟩ := exists_oriented_nondecreasing y hconc1
  let y' : BinaryCube 2 → ℝ := fun x => y (fun j => xor (x j) (s j))
  have hdelta_y' : deltaStar 2 y' = 0 := by
    have hth21 := (theorem_2_1_parity_bottleneck_proof 2 (by decide) y' (fun _ => 1) (fun _ => zero_lt_one)).1
    unfold deltaStar
    rw [hth21]
    unfold parityBottleneckRHS
    have hmin000 : ∀ x : BinaryCube 2, y' ![false, false, false] ≤ y' x := by
      intro x
      have hstep : ∀ (a : BinaryCube 2) (i : Fin 3), a i = false → y' a ≤ y' (Function.update a i true) := hs
      have h0 : y' ![false, false, false] ≤ y' ![x 0, false, false] := by
        cases hx0 : x 0
        · exact le_rfl
        · have h := hstep ![false, false, false] 0 rfl
          have heq : Function.update ![false, false, false] 0 true = ![true, false, false] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
      have h1 : y' ![x 0, false, false] ≤ y' ![x 0, x 1, false] := by
        cases hx1 : x 1
        · exact le_rfl
        · have h := hstep ![x 0, false, false] 1 rfl
          have heq : Function.update ![x 0, false, false] 1 true = ![x 0, true, false] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
      have h2 : y' ![x 0, x 1, false] ≤ y' ![x 0, x 1, x 2] := by
        cases hx2 : x 2
        · exact le_rfl
        · have h := hstep ![x 0, x 1, false] 2 rfl
          have heq : Function.update ![x 0, x 1, false] 2 true = ![x 0, x 1, true] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
      have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
      rw [hx_eq]; linarith
    have hBwd_le : ∀ π : EvenCube 2 ≃ OddCube 2, matchingBackwardMargin 2 y' (fun _ => 1) π ≤ 0 := by
      intro π
      rw [matchingBackwardMargin_eq_inf']
      let u0 : EvenCube 2 := ⟨![false, false, false], by decide⟩
      have h := Finset.inf'_le (f := fun u : EvenCube 2 => (y' u.1 - y' (π u).1) / (1 + 1)) (Finset.mem_univ u0)
      have hle := hmin000 (π u0).1
      dsimp [u0] at h hle
      linarith
    have hFwd_le : ∀ π : EvenCube 2 ≃ OddCube 2, matchingForwardMargin 2 y' (fun _ => 1) π ≤ 0 := by
      intro π
      rw [matchingForwardMargin_eq_inf']
      let o1 : OddCube 2 := ⟨![true, false, false], by decide⟩
      let o2 : OddCube 2 := ⟨![false, true, false], by decide⟩
      let o3 : OddCube 2 := ⟨![false, false, true], by decide⟩
      let o7 : OddCube 2 := ⟨![true, true, true], by decide⟩
      let e3 : EvenCube 2 := ⟨![true, true, false], by decide⟩
      let e5 : EvenCube 2 := ⟨![true, false, true], by decide⟩
      let e6 : EvenCube 2 := ⟨![false, true, true], by decide⟩
      have ho_all : ∀ v : OddCube 2, v = o1 ∨ v = o2 ∨ v = o3 ∨ v = o7 := by
        intro ⟨x, hx⟩
        have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
        revert hx; rw [hx_eq]
        cases x 0 <;> cases x 1 <;> cases x 2 <;> intro hx <;>
          (try (exfalso; revert hx; decide)) <;>
          simp [o1, o2, o3, o7]
      have hstep1 : y' o1.1 ≤ y' e3.1 ∧ y' o1.1 ≤ y' e5.1 := by
        constructor
        · have h := hs ![true, false, false] 1 rfl
          have heq : Function.update ![true, false, false] 1 true = ![true, true, false] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
        · have h := hs ![true, false, false] 2 rfl
          have heq : Function.update ![true, false, false] 2 true = ![true, false, true] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
      have hstep2 : y' o2.1 ≤ y' e3.1 ∧ y' o2.1 ≤ y' e6.1 := by
        constructor
        · have h := hs ![false, true, false] 0 rfl
          have heq : Function.update ![false, true, false] 0 true = ![true, true, false] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
        · have h := hs ![false, true, false] 2 rfl
          have heq : Function.update ![false, true, false] 2 true = ![false, true, true] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
      have hstep3 : y' o3.1 ≤ y' e5.1 ∧ y' o3.1 ≤ y' e6.1 := by
        constructor
        · have h := hs ![false, false, true] 0 rfl
          have heq : Function.update ![false, false, true] 0 true = ![true, false, true] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
        · have h := hs ![false, false, true] 1 rfl
          have heq : Function.update ![false, false, true] 1 true = ![false, true, true] := by
            ext j; fin_cases j <;> rfl
          rwa [heq] at h
      have hpair_bad : ∀ (a b : EvenCube 2), a ≠ b →
          (∀ v : OddCube 2, v ≠ o7 → y' v.1 ≤ y' a.1 ∧ y' v.1 ≤ y' b.1) →
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (evenCube_nonempty 2))
            (fun u : EvenCube 2 => (y' (π u).1 - y' u.1) / (1 + 1)) ≤ 0 := by
        intro a b hab hdom
        by_cases ha : π a = o7
        · have hb : π b ≠ o7 := fun hb => hab (π.injective (ha.trans hb.symm))
          have hle := (hdom (π b) hb).2
          have hinf := Finset.inf'_le (f := fun u : EvenCube 2 => (y' (π u).1 - y' u.1) / (1 + 1)) (Finset.mem_univ b)
          linarith
        · have hle := (hdom (π a) ha).1
          have hinf := Finset.inf'_le (f := fun u : EvenCube 2 => (y' (π u).1 - y' u.1) / (1 + 1)) (Finset.mem_univ a)
          linarith
      rcases le_total (y' o1.1) (y' o2.1) with h12 | h21
      · rcases le_total (y' o2.1) (y' o3.1) with h23 | h32
        · refine hpair_bad e5 e6 (by decide) fun v hv => ?_
          rcases ho_all v with rfl | rfl | rfl | rfl
          · exact ⟨by linarith [hstep3.1], by linarith [hstep3.2]⟩
          · exact ⟨by linarith [hstep3.1], by linarith [hstep3.2]⟩
          · exact hstep3
          · exact (hv rfl).elim
        · refine hpair_bad e3 e6 (by decide) fun v hv => ?_
          rcases ho_all v with rfl | rfl | rfl | rfl
          · exact ⟨by linarith [hstep2.1], by linarith [hstep2.2]⟩
          · exact hstep2
          · exact ⟨by linarith [hstep2.1], by linarith [hstep2.2]⟩
          · exact (hv rfl).elim
      · rcases le_total (y' o1.1) (y' o3.1) with h13 | h31
        · refine hpair_bad e5 e6 (by decide) fun v hv => ?_
          rcases ho_all v with rfl | rfl | rfl | rfl
          · exact ⟨by linarith [hstep3.1], by linarith [hstep3.2]⟩
          · exact ⟨by linarith [hstep3.1], by linarith [hstep3.2]⟩
          · exact hstep3
          · exact (hv rfl).elim
        · refine hpair_bad e3 e5 (by decide) fun v hv => ?_
          rcases ho_all v with rfl | rfl | rfl | rfl
          · exact hstep1
          · exact ⟨by linarith [hstep1.1], by linarith [hstep1.2]⟩
          · exact ⟨by linarith [hstep1.1], by linarith [hstep1.2]⟩
          · exact (hv rfl).elim
    have hFwd_sup_le : sSup (Set.range (matchingForwardMargin 2 y' (fun _ => 1))) ≤ 0 :=
      csSup_le ⟨_, ⟨evenOddFlipEquiv 2, rfl⟩⟩ (by rintro _ ⟨π, rfl⟩; exact hFwd_le π)
    have hBwd_sup_le : sSup (Set.range (matchingBackwardMargin 2 y' (fun _ => 1))) ≤ 0 :=
      csSup_le ⟨_, ⟨evenOddFlipEquiv 2, rfl⟩⟩ (by rintro _ ⟨π, rfl⟩; exact hBwd_le π)
    exact max_eq_left (max_le hFwd_sup_le hBwd_sup_le)
  have h1V : (fun _ : BinaryCube 2 => (1 : ℝ)) ∈
      orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 2 := by
    refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le 2) ?_)
    intro _ _ _; rfl
  obtain ⟨φ', g, hφ', hg, herr'⟩ :=
    (theorem_1_1_minimax_duality_proof _ h1V y' (fun _ => 1) (fun _ => zero_lt_one)).1
  change lambdaStar _ y' (fun _ => 1) = 0 at hdelta_y'
  rw [hdelta_y'] at herr'
  refine lambdaStar_eq_zero_of_exact y (fun _ => 1) (fun _ => zero_lt_one)
    (fun x => φ' (fun j => xor (x j) (s j)))
    (bitflip_preserves_orderLeSubspace s 2 φ' hφ') g hg (fun x => ?_)
  have hx := (maxNormErr_le_iff y' (fun _ => 1) (g ∘ φ') (fun _ => zero_lt_one) 0).mp herr'.le
    (fun j => xor (x j) (s j))
  simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at hx
  have hinv : (fun j => xor (xor (x j) (s j)) (s j)) = x := by
    ext j; cases x j <;> cases s j <;> rfl
  simpa [y', hinv] using hx

private lemma orderAttribution_binaryCube2 :
    (∀ y : BinaryCube 2 → ℝ, BackgroundConcordant 1 y → deltaStar 2 y = 0) ∧
    (∃ y : BinaryCube 2 → ℝ,
      ¬ BackgroundConcordant 1 y ∧
      0 < lambdaStar (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1) y (fun _ => 1) ∧
      deltaStar 2 y = 0) ∧
    (∃ y : BinaryCube 2 → ℝ,
      BackgroundConcordant 1 y ∧
      0 < lambdaStar (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1) y (fun _ => 1) ∧
      deltaStar 2 y = 0) ∧
    (∃ y : BinaryCube 2 → ℝ, 0 < deltaStar 2 y) := by
  refine ⟨binaryCube2_concordant1_deltaStar_zero, ?_, ?_, ?_⟩
  · -- Purely pairwise WITH sign epistasis: XOR of bits 0, 1
    let yXor : BinaryCube 2 → ℝ := fun x => if xor (x 0) (x 1) then 1 else 0
    refine ⟨yXor, ?_, ?_, ?_⟩
    · intro hconc
      have h := hconc {0} (by simp) ![false, false, false] ![true, false, false]
        ![false, false, false] ![false, true, false]
      apply h
      simp [patchAt, yXor]
    · let uC : Fin 2 → BinaryCube 2 := ![ ![false, false, false], ![true, true, false] ]
      let vC : Fin 2 → BinaryCube 2 := ![ ![true, false, false], ![false, true, false] ]
      let Cyc : BalancedCycle (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1) :=
        { m := 2, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
          hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> cases a <;> decide) }
      have hCyc : (1 / 2 : ℝ) ≤ cycleMargin yXor (fun _ => 1) Cyc := by
        unfold cycleMargin
        refine Finset.le_inf' _ _ fun r _ => ?_
        fin_cases r <;> simp [Cyc, uC, vC, yXor] <;> norm_num
      have h1V : (fun _ : BinaryCube 2 => (1 : ℝ)) ∈
          orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1 := by
        refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le 1) ?_)
        intro _ _ _; rfl
      have hne : (achievableResiduals (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1)
          yXor (fun _ => 1)).Nonempty :=
        ⟨maxNormErr yXor (fun _ => 1) (id ∘ (fun _ => 1)), fun _ => 1, id, h1V, monotone_id, rfl⟩
      have hge : (1 / 2 : ℝ) ≤ lambdaStar (orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 1)
          yXor (fun _ => 1) :=
        le_csInf hne (by
          rintro r ⟨φ, g, hφ, hg, rfl⟩
          exact le_trans hCyc (cycleMargin_le_maxNormErr _ _ (fun _ => zero_lt_one) hφ hg Cyc))
      linarith
    · have hmem : yXor ∈ orderLeSubspace (id : BinaryCube 2 → BinaryCube 2) 2 := by
        refine Submodule.mem_iSup_of_mem {0, 1} (Submodule.mem_iSup_of_mem (by decide) ?_)
        intro x y hxy
        have h0 : x 0 = y 0 := hxy 0 (by decide)
        have h1 : x 1 = y 1 := hxy 1 (by decide)
        simp [yXor, h0, h1]
      exact lambdaStar_eq_zero_of_exact yXor (fun _ => 1) (fun _ => zero_lt_one) yXor hmem id monotone_id (fun _ => rfl)
  · -- Purely pairwise WITHOUT sign epistasis: witnessThm3_1
    have hconc1 : BackgroundConcordant 1 witnessThm3_1 := by
      intro S hS a b z z' hrev
      rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨k, hk⟩
      by_cases hSem : S = ∅
      · have h1 : patchAt S a z = z := by ext i; simp [patchAt, hSem]
        have h2 : patchAt S b z = z := by ext i; simp [patchAt, hSem]
        rw [h1, h2] at hrev; exact lt_irrefl _ hrev.1
      · have hSk : S = {k} := by
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hSem
          have := Finset.mem_singleton.mp (hk hj); subst this
          exact Finset.Subset.antisymm hk (Finset.singleton_subset_iff.mpr hj)
        have hinc := theorem_3_1_binary_L3_proof.1
        have hmono_k : ∀ v : Fin 3 → Bool,
            witnessThm3_1 (patchAt S (fun _ => false) v) <
            witnessThm3_1 (patchAt S (fun _ => true) v) := by
          intro v
          let v0 := patchAt S (fun _ => false) v
          have hv0 : v0 k = false := by simp [v0, patchAt, hSk]
          have hupd : Function.update v0 k true = patchAt S (fun _ => true) v := by
            ext j; by_cases hj : j = k
            · subst hj; simp [patchAt, hSk]
            · simp [v0, patchAt, hSk, hj]
          have := hinc v0 k hv0
          rw [hupd] at this
          linarith
        cases ha : a k <;> cases hb : b k
        · have h1 : patchAt S a z = patchAt S b z := by
            ext j; unfold patchAt; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]; rw [hSk, Finset.mem_singleton] at hj; subst hj; rw [ha, hb]
            · simp [hj]
          rw [h1] at hrev; exact lt_irrefl _ hrev.1
        · have h1 : patchAt S a z' = patchAt S (fun _ => false) z' := by
            ext j; unfold patchAt; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]; rw [hSk, Finset.mem_singleton] at hj; subst hj; exact ha
            · simp [hj]
          have h2 : patchAt S b z' = patchAt S (fun _ => true) z' := by
            ext j; unfold patchAt; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]; rw [hSk, Finset.mem_singleton] at hj; subst hj; exact hb
            · simp [hj]
          rw [h1, h2] at hrev
          exact lt_asymm (hmono_k z') hrev.2
        · have h1 : patchAt S a z = patchAt S (fun _ => true) z := by
            ext j; unfold patchAt; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]; rw [hSk, Finset.mem_singleton] at hj; subst hj; exact ha
            · simp [hj]
          have h2 : patchAt S b z = patchAt S (fun _ => false) z := by
            ext j; unfold patchAt; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]; rw [hSk, Finset.mem_singleton] at hj; subst hj; exact hb
            · simp [hj]
          rw [h1, h2] at hrev
          exact lt_asymm (hmono_k z) hrev.1
        · have h1 : patchAt S a z = patchAt S b z := by
            ext j; unfold patchAt; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte]; rw [hSk, Finset.mem_singleton] at hj; subst hj; rw [ha, hb]
            · simp [hj]
          rw [h1] at hrev; exact lt_irrefl _ hrev.1
    refine ⟨witnessThm3_1, hconc1, ?_, binaryCube2_concordant1_deltaStar_zero witnessThm3_1 hconc1⟩
    rw [theorem_3_1_binary_L3_proof.2.1]; norm_num
  · -- Irreducible order-2 witness: parityChar 2
    refine ⟨parityChar 2, ?_⟩
    have hth21 := (theorem_2_1_parity_bottleneck_proof 2 (by decide) (parityChar 2) (fun _ => 1) (fun _ => zero_lt_one)).1
    unfold deltaStar
    rw [hth21]
    unfold parityBottleneckRHS
    have hfwd : matchingForwardMargin 2 (parityChar 2) (fun _ => 1) (evenOddFlipEquiv 2) = 1 := by
      rw [matchingForwardMargin_eq_inf']
      apply le_antisymm
      · have h := Finset.inf'_le (f := fun u : EvenCube 2 =>
          (parityChar 2 (evenOddFlipEquiv 2 u).1 - parityChar 2 u.1) / (1 + 1))
          (Finset.mem_univ (Classical.choice (evenCube_nonempty 2)))
        have hO : parityChar 2 (evenOddFlipEquiv 2 (Classical.choice (evenCube_nonempty 2))).1 = 1 := by
          simp [parityChar, (evenOddFlipEquiv 2 (Classical.choice (evenCube_nonempty 2))).2]
        have hE : parityChar 2 (Classical.choice (evenCube_nonempty 2)).1 = -1 := by
          have hne : ¬ Odd (hammingWeight (Classical.choice (evenCube_nonempty 2)).1) :=
            Nat.not_odd_iff_even.mpr (Classical.choice (evenCube_nonempty 2)).2
          simp [parityChar, hne]
        rw [hO, hE] at h; linarith
      · refine Finset.le_inf' _ _ fun u _ => ?_
        have hO : parityChar 2 (evenOddFlipEquiv 2 u).1 = 1 := by
          simp [parityChar, (evenOddFlipEquiv 2 u).2]
        have hE : parityChar 2 u.1 = -1 := by
          simp [parityChar, Nat.not_odd_iff_even.mpr u.2]
        rw [hO, hE]; norm_num
    have hFin : (Set.range (matchingForwardMargin 2 (parityChar 2) (fun _ => 1))).Finite :=
      Set.finite_range _
    have hle : (1 : ℝ) ≤ sSup (Set.range (matchingForwardMargin 2 (parityChar 2) (fun _ => 1))) :=
      calc (1 : ℝ) = matchingForwardMargin 2 (parityChar 2) (fun _ => 1) (evenOddFlipEquiv 2) := hfwd.symm
        _ ≤ sSup (Set.range (matchingForwardMargin 2 (parityChar 2) (fun _ => 1))) :=
          le_csSup hFin.bddAbove ⟨evenOddFlipEquiv 2, rfl⟩
    have hle2 : (1 : ℝ) ≤ max 0 (max (sSup (Set.range (matchingForwardMargin 2 (parityChar 2) (fun _ => 1))))
        (sSup (Set.range (matchingBackwardMargin 2 (parityChar 2) (fun _ => 1))))) :=
      le_trans hle (le_trans (le_max_left _ _) (le_max_right 0 _))
    linarith

private lemma witnessKPS5_props :
    ∃ y : (Fin 5 → Bool) → ℝ,
      BackgroundConcordant 5 y ∧
      0 < lambdaStar (orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1) y (fun _ => 1) := by
  refine ⟨witnessKPS5, witnessKPS5_concordant5, ?_⟩
  let uC : Fin 4 → (Fin 5 → Bool) :=
    ![ ![false, false, false, true, false],   -- 8
       ![false, true,  true,  false, false],  -- 6
       ![true,  false, true,  true, false],   -- 13
       ![true,  false, false, false, true] ]  -- 17
  let vC : Fin 4 → (Fin 5 → Bool) :=
    ![ ![true,  false, true,  false, false],  -- 5
       ![true,  false, false, true, false],   -- 9
       ![false, false, false, false, true],   -- 16
       ![false, true,  true,  true, false] ]  -- 14
  let Cyc : BalancedCycle (orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1) :=
    { m := 4, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
      hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> cases a <;> decide) }
  have hCyc : (1 : ℝ) ≤ cycleMargin witnessKPS5 (fun _ => 1) Cyc := by
    unfold cycleMargin
    refine Finset.le_inf' _ _ fun r _ => ?_
    fin_cases r <;> simp [Cyc, uC, vC, witnessKPS5, bitmask5, kps5Nat] <;> norm_num
  have hlb : ∀ r ∈ achievableResiduals (orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1)
      witnessKPS5 (fun _ => 1), (1 : ℝ) ≤ r := by
    rintro r ⟨φ, g, hφ, hg, rfl⟩
    exact le_trans hCyc (cycleMargin_le_maxNormErr _ _ (fun _ => zero_lt_one) hφ hg Cyc)
  have h1V : (fun _ : Fin 5 → Bool => (1 : ℝ)) ∈
      orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1 := by
    refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le 1) ?_)
    intro _ _ _; rfl
  have hne : (achievableResiduals (orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1)
      witnessKPS5 (fun _ => 1)).Nonempty :=
    ⟨maxNormErr witnessKPS5 (fun _ => 1) (id ∘ (fun _ => 1)), fun _ => 1, id, h1V, monotone_id, rfl⟩
  have hge1 : (1 : ℝ) ≤ lambdaStar (orderLeSubspace (id : (Fin 5 → Bool) → (Fin 5 → Bool)) 1)
      witnessKPS5 (fun _ => 1) := le_csInf hne hlb
  linarith

/-- **Theorem 3(2)** proof. -/
theorem theorem_3_2_separation_proof :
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
      (∃ y : BinaryCube 2 → ℝ, 0 < deltaStar 2 y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bullet 1: 3 × 3 DMS matrix
    intro C hC
    have hrow : ∀ (i j₁ j₂ : Fin 3), j₁ < j₂ →
        witnessDMS3x3 C ![i, j₁] < witnessDMS3x3 C ![i, j₂] := by
      intro i j₁ j₂ hlt
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [witnessDMS3x3] <;> nlinarith
    have hcol : ∀ (i₁ i₂ j : Fin 3), i₁ < i₂ →
        witnessDMS3x3 C ![i₁, j] < witnessDMS3x3 C ![i₂, j] := by
      intro i₁ i₂ j hlt
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all [witnessDMS3x3] <;> nlinarith
    refine ⟨hrow, hcol, ?_, ?_, ?_⟩
    · -- BackgroundConcordant 1
      intro S hS a b z z' hrev
      rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨k, hk⟩
      by_cases hSem : S = ∅
      · have h1 : patchAt S a z = z := by ext i; simp [patchAt, hSem]
        have h2 : patchAt S b z = z := by ext i; simp [patchAt, hSem]
        rw [h1, h2] at hrev; exact lt_irrefl _ hrev.1
      · have hSk : S = {k} := by
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hSem
          have := Finset.mem_singleton.mp (hk hj); subst this
          exact Finset.Subset.antisymm hk (Finset.singleton_subset_iff.mpr hj)
        fin_cases k
        · -- S = {0}: compare a 0 vs b 0 via strict column monotonicity
          have hp : ∀ (u v : Fin 2 → Fin 3), patchAt S u v = ![u 0, v 1] := fun u v => by
            ext i; fin_cases i <;> simp [patchAt, hSk]
          rw [hp, hp, hp, hp] at hrev
          rcases lt_trichotomy (a 0) (b 0) with h | h | h
          · exact lt_asymm (hcol (a 0) (b 0) (z' 1) h) hrev.2
          · rw [h] at hrev; exact lt_irrefl _ hrev.1
          · exact lt_asymm (hcol (b 0) (a 0) (z 1) h) hrev.1
        · -- S = {1}: compare a 1 vs b 1 via strict row monotonicity
          have hp : ∀ (u v : Fin 2 → Fin 3), patchAt S u v = ![v 0, u 1] := fun u v => by
            ext i; fin_cases i <;> simp [patchAt, hSk]
          rw [hp, hp, hp, hp] at hrev
          rcases lt_trichotomy (a 1) (b 1) with h | h | h
          · exact lt_asymm (hrow (z' 0) (a 1) (b 1) h) hrev.2
          · rw [h] at hrev; exact lt_irrefl _ hrev.1
          · exact lt_asymm (hrow (z 0) (b 1) (a 1) h) hrev.1
    · -- Exact distortion δ_1^*(Y) = 0.25 * C
      let uC : Fin 3 → (Fin 2 → Fin 3) := ![ ![1, 0], ![2, 1], ![0, 2] ]
      let vC : Fin 3 → (Fin 2 → Fin 3) := ![ ![0, 1], ![1, 2], ![2, 0] ]
      let Cyc : BalancedCycle (orderLeSubspace (id : (Fin 2 → Fin 3) → (Fin 2 → Fin 3)) 1) :=
        { m := 3, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
          hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> fin_cases a <;> decide) }
      have hCyc : (1 / 4 : ℝ) * C ≤ cycleMargin (witnessDMS3x3 C) (fun _ => 1) Cyc := by
        unfold cycleMargin
        refine Finset.le_inf' _ _ fun r _ => ?_
        fin_cases r <;> simp [Cyc, uC, vC, witnessDMS3x3] <;> nlinarith
      let aSc : Fin 3 → ℝ := ![0, 1, 4]
      let bSc : Fin 3 → ℝ := ![0, 2, 5.1]
      let φ : (Fin 2 → Fin 3) → ℝ := fun x => aSc (x 0) + bSc (x 1)
      have hφ_mem : φ ∈ orderLeSubspace (id : (Fin 2 → Fin 3) → (Fin 2 → Fin 3)) 1 := by
        have := additive_mem_orderLeSubspace_one (L := 2) (A := fun _ => Fin 3) 0
          (fun i v => match i with | ⟨0, _⟩ => aSc v | ⟨1, _⟩ => bSc v)
        convert this using 1; ext x; simp [φ, Fin.sum_univ_two]
      let g : ℝ → ℝ := fun t =>
        C * (if t ≤ 0 then 0 else if t ≤ 1 then 1 else if t ≤ 2 then 2 else
             if t ≤ 5.1 then 4.25 else if t ≤ 6 then 6 else if t ≤ 6.1 then 7 else 8)
      have hg_mono : Monotone g := by
        intro t₁ t₂ hle
        dsimp [g]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        split_ifs <;> linarith
      have hup : maxNormErr (witnessDMS3x3 C) (fun _ => 1) (g ∘ φ) ≤ (1 / 4 : ℝ) * C := by
        rw [maxNormErr_le_iff _ _ _ (fun _ => zero_lt_one)]
        intro x
        have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]
        have hcase : ∀ (a b : Fin 3),
            |witnessDMS3x3 C ![a, b] - (g ∘ φ) ![a, b]| ≤ (1 / 4 : ℝ) * C * 1 := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            dsimp [witnessDMS3x3, φ, aSc, bSc, g] <;>
            norm_num <;>
            (try rw [abs_le]; constructor) <;> nlinarith
        exact hcase (x 0) (x 1)
      exact lambdaStar_eq_of_bounds (witnessDMS3x3 C) (fun _ => 1) (fun _ => zero_lt_one)
        ((1 / 4 : ℝ) * C) Cyc hCyc φ hφ_mem g hg_mono hup
    · -- Explicit certifying double-cancellation cycle {(1,0)→(0,1), (2,1)→(1,2), (0,2)→(2,0)}
      let uC : Fin 3 → (Fin 2 → Fin 3) := ![ ![1, 0], ![2, 1], ![0, 2] ]
      let vC : Fin 3 → (Fin 2 → Fin 3) := ![ ![0, 1], ![1, 2], ![2, 0] ]
      let Cyc : BalancedCycle (orderLeSubspace (id : (Fin 2 → Fin 3) → (Fin 2 → Fin 3)) 1) :=
        { m := 3, hm := by decide, u := uC, v := vC, w := fun _ => 1, hw := fun _ => zero_lt_one
          hbal := balanced_unit_edges_one uC vC (fun i a => by fin_cases i <;> fin_cases a <;> decide) }
      refine ⟨Cyc, rfl, ?_, ?_⟩
      · intro r; fin_cases r <;> rfl
      · apply le_antisymm
        · have hle := Finset.inf'_le (f := fun r : Fin Cyc.m =>
              (witnessDMS3x3 C (Cyc.v r) - witnessDMS3x3 C (Cyc.u r)) / (1 + 1))
              (Finset.mem_univ (2 : Fin 3))
          change cycleMargin (witnessDMS3x3 C) (fun _ => 1) Cyc ≤ _
          refine le_trans hle ?_
          simp [Cyc, uC, vC, witnessDMS3x3]; nlinarith
        · unfold cycleMargin
          refine Finset.le_inf' _ _ fun r _ => ?_
          fin_cases r <;> simp [Cyc, uC, vC, witnessDMS3x3] <;> nlinarith
  · -- Bullet 2: {0, 1}^4 witness (via exact integer scaling by 20)
    exact witnessHypercube4_props
  · -- Bullet 3: {0, 1}^5 Kraft-Pratt-Seidenberg witness
    exact witnessKPS5_props
  · -- Bullet 4: Order attribution on {0, 1}^3
    exact orderAttribution_binaryCube2

/-! ## Theorem 3(3): Complete Double-Mutant Ball `B_2` Cycle Basis and Cross-Pair Four-Cycles -/

lemma hammingDist_self {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    (x : (i : Fin L) → A i) : hammingDist x x = 0 := by
  unfold hammingDist; simp

lemma hammingDist_singleMut {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    (x0 : (i : Fin L) → A i) (i : Fin L) (a : A i) (ha : a ≠ x0 i) :
    hammingDist (singleMut x0 i a) x0 = 1 := by
  unfold hammingDist singleMut
  have heq : Finset.univ.filter (fun k : Fin L => Function.update x0 i a k ≠ x0 k) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hk : k = i
    · subst hk; simp [ha]
    · simp [Function.update_of_ne hk, hk]
  rw [heq, Finset.card_singleton]

lemma hammingDist_doubleMut {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    (x0 : (i : Fin L) → A i) {i j : Fin L} (hij : i ≠ j)
    (a : A i) (b : A j) (ha : a ≠ x0 i) (hb : b ≠ x0 j) :
    hammingDist (doubleMut x0 i j a b) x0 = 2 := by
  unfold hammingDist doubleMut
  have heq : Finset.univ.filter (fun k : Fin L => Function.update (Function.update x0 i a) j b k ≠ x0 k) = {i, j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    by_cases hkj : k = j
    · subst hkj; simp [hb]
    · by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hkj, ha]
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hki, hkj]
  rw [heq, Finset.card_pair hij]

lemma doubleMut_eq_iff {L : ℕ} {A : Fin L → Type*} [∀ i, DecidableEq (A i)]
    (x0 : (i : Fin L) → A i) {i₁ j₁ i₂ j₂ : Fin L} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    {a₁ : A i₁} {b₁ : A j₁} {a₂ : A i₂} {b₂ : A j₂}
    (ha₁ : a₁ ≠ x0 i₁) (hb₁ : b₁ ≠ x0 j₁) (ha₂ : a₂ ≠ x0 i₂) (hb₂ : b₂ ≠ x0 j₂) :
    doubleMut x0 i₁ j₁ a₁ b₁ = doubleMut x0 i₂ j₂ a₂ b₂ →
      i₁ = i₂ ∧ j₁ = j₂ := by
  intro heq
  have hsupp : ({i₁, j₁} : Finset (Fin L)) = {i₂, j₂} := by
    have hS : ∀ {i j : Fin L} {a : A i} {b : A j}, i ≠ j → a ≠ x0 i → b ≠ x0 j →
        Finset.univ.filter (fun k : Fin L => doubleMut x0 i j a b k ≠ x0 k) = {i, j} := by
      intro i j a b hij ha hb
      ext k
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, doubleMut]
      by_cases hkj : k = j
      · subst hkj; simp [hb]
      · by_cases hki : k = i
        · subst hki; simp [Function.update_of_ne hkj, ha]
        · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hki, hkj]
    rw [← hS h₁.ne ha₁ hb₁, ← hS h₂.ne ha₂ hb₂, heq]
  have hi₁_mem : i₁ ∈ ({i₂, j₂} : Finset (Fin L)) := hsupp ▸ Finset.mem_insert_self i₁ {j₁}
  have hj₁_mem : j₁ ∈ ({i₂, j₂} : Finset (Fin L)) := hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁_mem hj₁_mem
  rcases hi₁_mem with rfl | rfl <;> rcases hj₁_mem with rfl | rfl
  · exact (lt_irrefl _ h₁).elim
  · exact ⟨rfl, rfl⟩
  · exact (lt_asymm h₁ h₂).elim
  · exact (lt_irrefl _ h₁).elim

/-- **Theorem 3(3)** proof. -/
theorem theorem_3_3_B2_basis_proof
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
          orthogonalComplement (orderLeSubspace (Subtype.val : ↥Ω → (i : Fin L) → A i) 1)) := by
  classical
  dsimp only
  set B2 := doubleMutantBall x0
  let Idx := Σ (p : { p : Fin L × Fin L // p.1 < p.2 }),
    { a : A p.1.1 // a ≠ x0 p.1.1 } × { b : A p.1.2 // b ≠ x0 p.1.2 }
  let fam : Idx → ↥B2 → ℝ := fun idx =>
    b2CycleBasisVec x0 idx.1.1.1 idx.1.1.2 idx.2.1.1 idx.2.2.1
  -- Membership helpers in B2
  have hx0_mem : x0 ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hammingDist_self]; decide⟩
  have hsingle_mem : ∀ (i : Fin L) (a : A i), a ≠ x0 i → singleMut x0 i a ∈ B2 := fun i a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hammingDist_singleMut x0 i a ha]; decide⟩
  have hdouble_mem : ∀ {i j : Fin L} (hij : i ≠ j) (a : A i) (b : A j),
      a ≠ x0 i → b ≠ x0 j → doubleMut x0 i j a b ∈ B2 := fun hij a b ha hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hammingDist_doubleMut x0 hij a b ha hb]⟩
  -- Every b2CycleBasisVec for i ≠ j, a ≠ x0 i, b ≠ x0 j lies in orthogonalComplement
  have hvec_orth : ∀ {i j : Fin L} (hij : i ≠ j) (a : A i) (b : A j),
      a ≠ x0 i → b ≠ x0 j →
      b2CycleBasisVec x0 i j a b ∈
        orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) := by
    intro i j hij a b ha hb
    refine mem_orthogonalComplement_one_of_marginals Subtype.val _ ?_ ?_
    · -- Total sum = 0
      have hsum_ind : ∀ (y : (i : Fin L) → A i), y ∈ B2 →
          ∑ x : ↥B2, (if x.1 = y then (1 : ℝ) else 0) = 1 := fun y hy => by
        rw [Finset.sum_eq_single ⟨y, hy⟩]
        · simp
        · intro x _ hne; have : x.1 ≠ y := fun h => hne (Subtype.ext h); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      unfold b2CycleBasisVec
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_ind _ (hdouble_mem hij a b ha hb), hsum_ind _ (hsingle_mem i a ha),
          hsum_ind _ (hsingle_mem j b hb), hsum_ind _ hx0_mem]
      ring
    · -- Site marginal sum = 0
      intro l c
      have hsum_filt : ∀ (y : (i : Fin L) → A i), y ∈ B2 →
          ∑ x ∈ Finset.univ.filter (fun x : ↥B2 => x.1 l = c), (if x.1 = y then (1 : ℝ) else 0) =
            if y l = c then 1 else 0 := fun y hy => by
        by_cases hyl : y l = c
        · rw [if_pos hyl, Finset.sum_eq_single ⟨y, hy⟩]
          · simp
          · intro x _ hne; have : x.1 ≠ y := fun h => hne (Subtype.ext h); simp [this]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyl⟩)).elim
        · rw [if_neg hyl]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : x.1 ≠ y := fun h => hyl (h ▸ (Finset.mem_filter.mp hx).2)
          simp [hne]
      unfold b2CycleBasisVec
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_filt _ (hdouble_mem hij a b ha hb), hsum_filt _ (hsingle_mem i a ha),
          hsum_filt _ (hsingle_mem j b hb), hsum_filt _ hx0_mem]
      by_cases hlj : l = j
      · subst hlj
        simp [doubleMut, singleMut, Function.update_of_ne hij.symm]
      · by_cases hli : l = i
        · subst hli
          simp [doubleMut, singleMut, Function.update_of_ne hij]
        · simp [doubleMut, singleMut, Function.update_of_ne hlj, Function.update_of_ne hli]
  -- Evaluation of fam idx at double mutant of idx' is Kronecker delta!
  have hfam_delta : ∀ (idx idx' : Idx),
      fam idx ⟨doubleMut x0 idx'.1.1.1 idx'.1.1.2 idx'.2.1.1 idx'.2.2.1,
        hdouble_mem idx'.1.2.ne idx'.2.1.1 idx'.2.2.1 idx'.2.1.2 idx'.2.2.2⟩ =
      if idx = idx' then 1 else 0 := by
    intro idx idx'
    have hne_s1 : doubleMut x0 idx'.1.1.1 idx'.1.1.2 idx'.2.1.1 idx'.2.2.1 ≠
        singleMut x0 idx.1.1.1 idx.2.1.1 := by
      intro h
      have h1 := hammingDist_doubleMut x0 idx'.1.2.ne idx'.2.1.1 idx'.2.2.1 idx'.2.1.2 idx'.2.2.2
      have h2 := hammingDist_singleMut x0 idx.1.1.1 idx.2.1.1 idx.2.1.2
      rw [h] at h1; omega
    have hne_s2 : doubleMut x0 idx'.1.1.1 idx'.1.1.2 idx'.2.1.1 idx'.2.2.1 ≠
        singleMut x0 idx.1.1.2 idx.2.2.1 := by
      intro h
      have h1 := hammingDist_doubleMut x0 idx'.1.2.ne idx'.2.1.1 idx'.2.2.1 idx'.2.1.2 idx'.2.2.2
      have h2 := hammingDist_singleMut x0 idx.1.1.2 idx.2.2.1 idx.2.2.2
      rw [h] at h1; omega
    have hne_0 : doubleMut x0 idx'.1.1.1 idx'.1.1.2 idx'.2.1.1 idx'.2.2.1 ≠ x0 := by
      intro h
      have h1 := hammingDist_doubleMut x0 idx'.1.2.ne idx'.2.1.1 idx'.2.2.1 idx'.2.1.2 idx'.2.2.2
      have h2 := hammingDist_self x0
      rw [h] at h1; omega
    dsimp [fam, b2CycleBasisVec]
    simp only [hne_s1, hne_s2, hne_0, ↓reduceIte, sub_zero, add_zero]
    by_cases heq : idx = idx'
    · subst heq; simp
    · rw [if_neg heq, if_neg]
      intro hdm
      apply heq
      rcases idx with ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩⟩
      rcases idx' with ⟨⟨⟨i', j'⟩, hij'⟩, ⟨⟨a', ha''⟩, ⟨b', hb''⟩⟩⟩
      dsimp at hdm
      obtain ⟨rfl, rfl⟩ := doubleMut_eq_iff x0 hij' hij ha'' hb'' ha' hb' hdm
      have ha : a' = a := by
        have := congrFun hdm i'
        simp [doubleMut, Function.update_of_ne hij.ne] at this
        exact this
      have hb : b' = b := by
        have := congrFun hdm j'
        simp [doubleMut] at this
        exact this
      subst ha hb
      rfl
  -- 1. Linear independence
  have hli : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg idx'
    have heval := congrFun hg ⟨doubleMut x0 idx'.1.1.1 idx'.1.1.2 idx'.2.1.1 idx'.2.2.1,
      hdouble_mem idx'.1.2.ne idx'.2.1.1 idx'.2.2.1 idx'.2.1.2 idx'.2.2.2⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfam_delta,
      mul_ite, mul_one, mul_zero] at heval
    rw [Finset.sum_eq_single idx'] at heval
    · simpa using heval
    · intro x _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- 2. Spanning orthogonalComplement
  have hspan : Submodule.span ℝ (Set.range fam) =
      orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      exact hvec_orth idx.1.2.ne idx.2.1.1 idx.2.2.1 idx.2.1.2 idx.2.2.2
    · intro c hc
      let c_proj : ↥B2 → ℝ := ∑ idx : Idx,
        c ⟨doubleMut x0 idx.1.1.1 idx.1.1.2 idx.2.1.1 idx.2.2.1,
          hdouble_mem idx.1.2.ne idx.2.1.1 idx.2.2.1 idx.2.1.2 idx.2.2.2⟩ • fam idx
      have hc_proj_mem : c_proj ∈ Submodule.span ℝ (Set.range fam) :=
        Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
      have hc_proj_orth : c_proj ∈
          orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) :=
        Submodule.sum_mem _ fun idx _ =>
          Submodule.smul_mem _ _ (hvec_orth idx.1.2.ne idx.2.1.1 idx.2.2.1 idx.2.1.2 idx.2.2.2)
      let r : ↥B2 → ℝ := c - c_proj
      have hr_orth : r ∈
          orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) :=
        Submodule.sub_mem _ hc hc_proj_orth
      have hr_double : ∀ x : ↥B2, hammingDist x.1 x0 = 2 → r x = 0 := by
        intro x hx2
        -- Extract the two differing coordinates i < j
        let D : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => x.1 k ≠ x0 k)
        have hDcard : D.card = 2 := hx2
        obtain ⟨i, j, hij_ne, hDij⟩ := Finset.card_eq_two.mp hDcard
        have hpair : ∃ (p : { p : Fin L × Fin L // p.1 < p.2 }), D = {p.1.1, p.1.2} := by
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · exact ⟨⟨(i, j), hlt⟩, hDij⟩
          · exact ⟨⟨(j, i), hgt⟩, by rw [hDij, Finset.pair_comm]⟩
        obtain ⟨p, hDp⟩ := hpair
        have hp1 : p.1.1 ∈ D := hDp ▸ Finset.mem_insert_self p.1.1 {p.1.2}
        have hp2 : p.1.2 ∈ D := hDp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.1.2)
        have ha : x.1 p.1.1 ≠ x0 p.1.1 := (Finset.mem_filter.mp hp1).2
        have hb : x.1 p.1.2 ≠ x0 p.1.2 := (Finset.mem_filter.mp hp2).2
        have hx_eq : x.1 = doubleMut x0 p.1.1 p.1.2 (x.1 p.1.1) (x.1 p.1.2) := by
          ext k
          by_cases hkj : k = p.1.2
          · subst hkj; simp [doubleMut]
          · by_cases hki : k = p.1.1
            · subst hki; simp [doubleMut, Function.update_of_ne hkj]
            · simp only [doubleMut, Function.update_of_ne hkj, Function.update_of_ne hki]
              by_contra hne
              have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hDp] at hkD
              simp [hki, hkj] at hkD
        let idx' : Idx := ⟨p, ⟨⟨x.1 p.1.1, ha⟩, ⟨x.1 p.1.2, hb⟩⟩⟩
        have hx_sub : x = ⟨doubleMut x0 idx'.1.1.1 idx'.1.1.2 idx'.2.1.1 idx'.2.2.1,
            hdouble_mem idx'.1.2.ne idx'.2.1.1 idx'.2.2.1 idx'.2.1.2 idx'.2.2.2⟩ :=
          Subtype.ext hx_eq
        rw [hx_sub]
        dsimp [r, c_proj]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfam_delta, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single idx']
        · simp
        · intro y _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hr_single : ∀ x : ↥B2, hammingDist x.1 x0 = 1 → r x = 0 := by
        intro x hx1
        set D : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => x.1 k ≠ x0 k) with hD_def
        have hDcard : D.card = 1 := hx1
        obtain ⟨i, hDi⟩ := Finset.card_eq_one.mp hDcard
        have hiD : i ∈ D := hDi ▸ Finset.mem_singleton_self i
        have ha : x.1 i ≠ x0 i := (Finset.mem_filter.mp hiD).2
        -- Test r against indicator `φ z := if z.1 i = x.1 i then 1 else 0` ∈ H_{≤ 1}
        let φ : ↥B2 → ℝ := fun z => if z.1 i = x.1 i then 1 else 0
        have hφ_mem : φ ∈ orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1 := by
          refine Submodule.mem_iSup_of_mem {i} (Submodule.mem_iSup_of_mem (by simp) ?_)
          intro u v huv
          dsimp [φ]
          rw [huv i (Finset.mem_singleton_self i)]
        have hor := hr_orth φ hφ_mem
        have hsum_single : ∑ z : ↥B2, r z * φ z = r x := by
          rw [Finset.sum_eq_single x]
          · simp [φ]
          · intro z _ hzx
            by_cases hzi : z.1 i = x.1 i
            · -- z differs from x0 at i, and z ≠ x, so hammingDist z.1 x0 = 2!
              have hz_le : hammingDist z.1 x0 ≤ 2 := (Finset.mem_filter.mp z.2).2
              have hz_ge : 2 ≤ hammingDist z.1 x0 := by
                have hdiff : ∃ k : Fin L, z.1 k ≠ x.1 k := by
                  by_contra hall; push Not at hall
                  exact hzx (Subtype.ext (funext hall))
                obtain ⟨k, hkz⟩ := hdiff
                have hki : k ≠ i := fun h => hkz (h ▸ hzi)
                have hxk : x.1 k = x0 k := by
                  by_contra hne
                  have : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
                  rw [hDi, Finset.mem_singleton] at this
                  exact hki this
                have hzk : z.1 k ≠ x0 k := by rwa [← hxk]
                have hsub : ({i, k} : Finset (Fin L)) ⊆ Finset.univ.filter (fun l : Fin L => z.1 l ≠ x0 l) := by
                  intro l hl
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
                  rcases hl with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzi]; exact ha⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzk⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hki.symm] at this
                exact this
              have hz2 : hammingDist z.1 x0 = 2 := by omega
              rw [hr_double z hz2, zero_mul]
            · simp [φ, hzi]
          · intro h; exact (h (Finset.mem_univ x)).elim
        linarith
      have hr_zero : r = 0 := by
        -- Show r ⟨x0, hx0_mem⟩ = 0 by testing against constant 1
        have h1_mem : (fun _ : ↥B2 => (1 : ℝ)) ∈
            orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1 := by
          refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le 1) ?_)
          intro _ _ _; rfl
        have hor1 := hr_orth (fun _ => 1) h1_mem
        have hr_x0 : r ⟨x0, hx0_mem⟩ = 0 := by
          have hsum : ∑ z : ↥B2, r z * 1 = r ⟨x0, hx0_mem⟩ := by
            rw [Finset.sum_eq_single ⟨x0, hx0_mem⟩]
            · ring
            · intro z _ hzx0
              have hz_le : hammingDist z.1 x0 ≤ 2 := (Finset.mem_filter.mp z.2).2
              have hz_pos : 0 < hammingDist z.1 x0 := by
                by_contra h0
                have hd0 : hammingDist z.1 x0 = 0 := by omega
                have hzeq : z.1 = x0 := by
                  ext k; by_contra hne
                  have : 0 < hammingDist z.1 x0 :=
                    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
                  omega
                exact hzx0 (Subtype.ext hzeq)
              have : hammingDist z.1 x0 = 1 ∨ hammingDist z.1 x0 = 2 := by omega
              rcases this with h1 | h2
              · rw [hr_single z h1, zero_mul]
              · rw [hr_double z h2, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          linarith
        ext z
        have hz_le : hammingDist z.1 x0 ≤ 2 := (Finset.mem_filter.mp z.2).2
        have : hammingDist z.1 x0 = 0 ∨ hammingDist z.1 x0 = 1 ∨ hammingDist z.1 x0 = 2 := by omega
        rcases this with h0 | h1 | h2
        · have hzeq : z = ⟨x0, hx0_mem⟩ := by
            apply Subtype.ext; ext k; by_contra hne
            have : 0 < hammingDist z.1 x0 :=
              Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          rw [hzeq, hr_x0]; rfl
        · rw [hr_single z h1]; rfl
        · rw [hr_double z h2]; rfl
      have hceq : c = c_proj := sub_eq_zero.mp hr_zero
      rw [hceq]
      exact hc_proj_mem
  -- 3. Dimension formula
  have hdim : Module.finrank ℝ
      (orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1)) =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j),
        (Fintype.card (A i) - 1) * (Fintype.card (A j) - 1) := by
    let famO : Idx → orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1) :=
      fun idx => ⟨fam idx, hvec_orth idx.1.2.ne idx.2.1.1 idx.2.2.1 idx.2.1.2 idx.2.2.2⟩
    have hliO : LinearIndependent ℝ famO :=
      LinearIndependent.of_comp (orthogonalComplement _).subtype hli
    have hspO : ⊤ ≤ Submodule.span ℝ (Set.range famO) := by
      rintro ⟨c, hc⟩ _
      rw [← hspan] at hc
      rw [Submodule.mem_span_range_iff_exists_fun] at hc ⊢
      obtain ⟨g, hg⟩ := hc
      refine ⟨g, Subtype.ext ?_⟩
      simpa [famO, AddSubmonoidClass.coe_finsetSum] using hg
    let bas : Module.Basis Idx ℝ
        (orthogonalComplement (orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1)) :=
      Module.Basis.mk hliO hspO
    rw [Module.finrank_eq_card_basis bas]
    dsimp [Idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_unique]
    -- Reindex sum over `{p : Fin L × Fin L // p.1 < p.2}` into double sum `∑ i, ∑ j > i`
    let S_lt : Finset (Fin L × Fin L) := Finset.univ.filter (fun p : Fin L × Fin L => p.1 < p.2)
    have h1 : ∑ p : { p : Fin L × Fin L // p.1 < p.2 },
        (Fintype.card (A p.1.1) - 1) * (Fintype.card (A p.1.2) - 1) =
        ∑ p ∈ S_lt, (Fintype.card (A p.1) - 1) * (Fintype.card (A p.2) - 1) := by
      refine Finset.sum_bij (fun (p : { p : Fin L × Fin L // p.1 < p.2 }) _ => p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro p₁ _ p₂ _ heq; exact Subtype.ext heq
      · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (s := S_lt) (t := Finset.univ) (g := Prod.fst)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_bij (fun (p : Fin L × Fin L) _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp.2]; exact hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro j hj
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩, rfl⟩
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      rw [h1]
  refine ⟨hli, hspan, hdim, ?_, ?_⟩
  · -- 4. Cross-pair four-cycle identity
    intro i j k hij hjk hik a b c ha hb hc
    constructor
    · ext x
      unfold b2CycleBasisVec
      ring
    · exact Submodule.sub_mem _ (hvec_orth hij a b ha hb) (hvec_orth hjk b c hb hc)
  · -- 5. Subset inheritance
    intro Ω hΩ c hc hsupp φ hφ
    have hsub : orderLeSubspace (Subtype.val : ↥Ω → (i : Fin L) → A i) 1 ≤
        { carrier := { ψ : ↥Ω → ℝ | ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * ψ x = 0 }
          add_mem' := fun {a b} ha hb => by
            change ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * (a x + b x) = 0
            simp only [mul_add, Finset.sum_add_distrib]
            change (∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * a x) + (∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * b x) = 0
            rw [ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun r {a} ha => by
            change ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * (r * a x) = 0
            have : ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * (r * a x) = r * ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * a x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            rw [this, ha, mul_zero] } := by
      refine iSup₂_le fun S hS => ?_
      intro ψ hψ
      -- Extend ψ to B2 keeping coordSubspace membership!
      let ψExt : ↥B2 → ℝ := fun z =>
        if h : ∃ y : ↥Ω, ∀ l ∈ S, y.1 l = z.1 l then ψ (Classical.choose h) else 0
      have hψExt_mem : ψExt ∈ orderLeSubspace (Subtype.val : ↥B2 → (i : Fin L) → A i) 1 := by
        refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS ?_)
        intro u v huv
        dsimp [ψExt]
        have hiff : (∃ y : ↥Ω, ∀ l ∈ S, y.1 l = u.1 l) ↔ (∃ y : ↥Ω, ∀ l ∈ S, y.1 l = v.1 l) := by
          constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, fun l hl => ?_⟩
          · rw [← huv l hl]; exact hy l hl
          · rw [huv l hl]; exact hy l hl
        by_cases hu : ∃ y : ↥Ω, ∀ l ∈ S, y.1 l = u.1 l
        · have hv : ∃ y : ↥Ω, ∀ l ∈ S, y.1 l = v.1 l := hiff.mp hu
          simp only [hu, hv, dite_true]
          refine hψ (Classical.choose hu) (Classical.choose hv) fun l hl => ?_
          rw [Classical.choose_spec hu l hl, huv l hl, ← Classical.choose_spec hv l hl]
        · have hv : ¬ ∃ y : ↥Ω, ∀ l ∈ S, y.1 l = v.1 l := mt hiff.mpr hu
          simp only [hu, hv, dite_false]
      have hψExt_eq : ∀ x : ↥Ω, ψExt ⟨x.1, hΩ x.2⟩ = ψ x := fun x => by
        have hex : ∃ y : ↥Ω, ∀ l ∈ S, y.1 l = x.1 l := ⟨x, fun _ _ => rfl⟩
        simp only [ψExt, hex, dite_true]
        exact hψ (Classical.choose hex) x (Classical.choose_spec hex)
      have hsum_eq : ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * ψ x = ∑ z : ↥B2, c z * ψExt z := by
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun z : ↥B2 => z.1 ∈ Ω)) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun (z : ↥B2) hz => (⟨z.1, (Finset.mem_filter.mp hz).2⟩ : ↥Ω))
            ?_ ?_ ?_ ?_
          · intro z _; exact Finset.mem_univ _
          · intro z₁ _ z₂ _ heq; exact Subtype.ext (congrArg (Subtype.val : ↥Ω → (i : Fin L) → A i) heq)
          · intro x _; exact ⟨⟨x.1, hΩ x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.eta x x.2⟩
          · intro z hz
            have hmem : z.1 ∈ Ω := (Finset.mem_filter.mp hz).2
            rw [hψExt_eq ⟨z.1, hmem⟩]
        · intro z _ hz
          have hnot : z.1 ∉ Ω := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hsupp z hnot, zero_mul]
      change ∑ x : ↥Ω, c ⟨x.1, hΩ x.2⟩ * ψ x = 0
      rw [hsum_eq]
      exact hc ψExt hψExt_mem
    exact hsub hφ

end EpistasisDuality
