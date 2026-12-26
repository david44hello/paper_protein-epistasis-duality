-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EpistasisDuality.Defs.Core
public import EpistasisDuality.Proofs.Theorem1
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

noncomputable section

namespace EpistasisDuality

open scoped BigOperators

/-! ## Parity Structure of `{0, 1}^{k+1}` -/

/-- Flip bit `i` of a binary sequence `x : Fin L → Bool`. -/
def flipBit {L : ℕ} (i : Fin L) (x : Fin L → Bool) : Fin L → Bool :=
  Function.update x i (!x i)

lemma flipBit_involutive {L : ℕ} (i : Fin L) (x : Fin L → Bool) :
    flipBit i (flipBit i x) = x := by
  ext j
  unfold flipBit
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma hammingWeight_flipBit {L : ℕ} (i : Fin L) (x : Fin L → Bool) :
    (x i = false → hammingWeight (flipBit i x) = hammingWeight x + 1) ∧
    (x i = true → hammingWeight x = hammingWeight (flipBit i x) + 1) := by
  unfold hammingWeight flipBit
  constructor
  · intro hfalse
    have hnot : i ∉ Finset.univ.filter (fun j : Fin L => x j = true) := by simp [hfalse]
    have heq : Finset.univ.filter (fun j : Fin L => Function.update x i (!x i) j = true) =
        insert i (Finset.univ.filter (fun j : Fin L => x j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = i
      · subst hj; simp [hfalse]
      · simp [Function.update_of_ne hj, hj]
    rw [heq, Finset.card_insert_of_notMem hnot]
  · intro htrue
    have hnot : i ∉ Finset.univ.filter (fun j : Fin L => Function.update x i (!x i) j = true) := by
      simp [htrue]
    have heq : Finset.univ.filter (fun j : Fin L => x j = true) =
        insert i (Finset.univ.filter (fun j : Fin L => Function.update x i (!x i) j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = i
      · subst hj; simp [htrue]
      · simp [Function.update_of_ne hj, hj]
    rw [heq, Finset.card_insert_of_notMem hnot]

lemma parity_flipBit {L : ℕ} (i : Fin L) (x : Fin L → Bool) :
    (Even (hammingWeight (flipBit i x)) ↔ Odd (hammingWeight x)) ∧
    (Odd (hammingWeight (flipBit i x)) ↔ Even (hammingWeight x)) := by
  have h := hammingWeight_flipBit i x
  cases hxi : x i
  · have heq := h.1 hxi
    rw [heq]
    exact ⟨Nat.even_add_one.trans (by rw [Nat.not_even_iff_odd]),
           Nat.odd_add_one.trans (by rw [Nat.not_odd_iff_even])⟩
  · have heq := h.2 hxi
    rw [heq]
    exact ⟨(Nat.odd_add_one.trans (by rw [Nat.not_odd_iff_even])).symm,
           (Nat.even_add_one.trans (by rw [Nat.not_even_iff_odd])).symm⟩

/-- Explicit bijection between `EvenCube k` and `OddCube k` given by flipping bit `0`. -/
def evenOddFlipEquiv (k : ℕ) : EvenCube k ≃ OddCube k where
  toFun x := ⟨flipBit ⟨0, Nat.succ_pos k⟩ x.1, (parity_flipBit ⟨0, Nat.succ_pos k⟩ x.1).2.mpr x.2⟩
  invFun y := ⟨flipBit ⟨0, Nat.succ_pos k⟩ y.1, (parity_flipBit ⟨0, Nat.succ_pos k⟩ y.1).1.mpr y.2⟩
  left_inv x := Subtype.ext (flipBit_involutive _ x.1)
  right_inv y := Subtype.ext (flipBit_involutive _ y.1)

lemma evenCube_nonempty (k : ℕ) : Nonempty (EvenCube k) :=
  ⟨⟨fun _ => false, by unfold hammingWeight; simp⟩⟩

lemma oddCube_nonempty (k : ℕ) : Nonempty (OddCube k) :=
  ⟨evenOddFlipEquiv k (Classical.choice (evenCube_nonempty k))⟩

lemma card_evenCube (k : ℕ) : Fintype.card (EvenCube k) = 2 ^ k := by
  classical
  have h1 : Fintype.card (EvenCube k) = Fintype.card (OddCube k) :=
    Fintype.card_congr (evenOddFlipEquiv k)
  have hsum : Fintype.card (EvenCube k) + Fintype.card (OddCube k) = Fintype.card (BinaryCube k) := by
    have hE : Fintype.card (EvenCube k) = (Finset.univ.filter (fun x : BinaryCube k => Even (hammingWeight x))).card :=
      Fintype.card_subtype _
    have hO : Fintype.card (OddCube k) = (Finset.univ.filter (fun x : BinaryCube k => ¬ Even (hammingWeight x))).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp [Nat.not_even_iff_odd]
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : BinaryCube k => Even (hammingWeight x)))
        (Finset.univ.filter (fun x : BinaryCube k => ¬ Even (hammingWeight x))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : (Finset.univ.filter (fun x : BinaryCube k => Even (hammingWeight x))) ∪
        (Finset.univ.filter (fun x : BinaryCube k => ¬ Even (hammingWeight x))) = Finset.univ := by
      ext x; simp [Nat.not_even_iff_odd, Nat.even_or_odd]
    rw [hE, hO, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have htot : Fintype.card (BinaryCube k) = 2 ^ (k + 1) := by
    simp [BinaryCube, Fintype.card_pi]
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

lemma card_oddCube (k : ℕ) : Fintype.card (OddCube k) = 2 ^ k := by
  rw [← Fintype.card_congr (evenOddFlipEquiv k), card_evenCube]

/-! ## Walsh-Fourier Characterization of `H_{≤ k}({0, 1}^{k+1})⊥` -/

/-- The top-order parity character `χ(x) = +1` on `O`, `-1` on `E`. -/
def parityChar (k : ℕ) (x : BinaryCube k) : ℝ :=
  if Odd (hammingWeight x) then 1 else -1

lemma parityChar_flipBit (k : ℕ) (i : Fin (k + 1)) (x : BinaryCube k) :
    parityChar k (flipBit i x) = -parityChar k x := by
  unfold parityChar
  have h := (parity_flipBit i x).2
  by_cases hodd : Odd (hammingWeight x)
  · have hnot : ¬ Odd (hammingWeight (flipBit i x)) := by
      rw [h]; exact Nat.not_even_iff_odd.mpr hodd
    rw [if_neg hnot, if_pos hodd]
  · have hev : Even (hammingWeight x) := Nat.not_odd_iff_even.mp hodd
    have hodd' : Odd (hammingWeight (flipBit i x)) := h.mpr hev
    rw [if_pos hodd', if_neg hodd]; ring

/-- `parityChar k` lies in `H_{≤ k}({0,1}^{k+1})⊥`. -/
lemma parityChar_mem_orthogonalComplement (k : ℕ) :
    parityChar k ∈ orthogonalComplement (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) := by
  intro φ hφ
  -- Show orthogonality on each generator `coordSubspace id S` with `S.card ≤ k`
  have hsub : orderLeSubspace (id : BinaryCube k → BinaryCube k) k ≤
      Submodule.comap (LinearMap.id : (BinaryCube k → ℝ) →ₗ[ℝ] (BinaryCube k → ℝ))
        { carrier := { ψ | ∑ x : BinaryCube k, parityChar k x * ψ x = 0 }
          add_mem' := fun {a b} ha hb => by
            change ∑ x : BinaryCube k, parityChar k x * (a x + b x) = 0
            simp only [mul_add, Finset.sum_add_distrib]
            change (∑ x : BinaryCube k, parityChar k x * a x) + (∑ x : BinaryCube k, parityChar k x * b x) = 0
            rw [ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun r {a} ha => by
            change ∑ x : BinaryCube k, parityChar k x * (r * a x) = 0
            have : ∑ x : BinaryCube k, parityChar k x * (r * a x) =
                r * ∑ x : BinaryCube k, parityChar k x * a x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            rw [this, ha, mul_zero] } := by
    refine iSup₂_le fun S hS => ?_
    intro ψ hψ
    have hlt : S.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      simp; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let eFlip : BinaryCube k ≃ BinaryCube k :=
      ⟨flipBit i₀, flipBit i₀, flipBit_involutive i₀, flipBit_involutive i₀⟩
    have hneg : ∑ x : BinaryCube k, parityChar k x * ψ x =
        -(∑ x : BinaryCube k, parityChar k x * ψ x) := by
      conv_lhs => rw [← Equiv.sum_comp eFlip (fun x => parityChar k x * ψ x)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hψeq : ψ (flipBit i₀ x) = ψ x := hψ (flipBit i₀ x) x fun j hj => by
        have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
        exact Function.update_of_ne hne (!x i₀) x
      dsimp [eFlip]
      rw [parityChar_flipBit, hψeq]
      ring
    change ∑ x : BinaryCube k, parityChar k x * ψ x = 0
    linarith
  exact hsub hφ

/-- Every `c ∈ H_{≤ k}({0,1}^{k+1})⊥` is a scalar multiple of `parityChar k`. -/
lemma mem_orthogonalComplement_eq_smul_parityChar (k : ℕ) (c : BinaryCube k → ℝ)
    (hc : c ∈ orthogonalComplement (orderLeSubspace (id : BinaryCube k → BinaryCube k) k)) :
    ∃ α : ℝ, c = α • parityChar k := by
  classical
  have hflip : ∀ (i : Fin (k + 1)) (x : BinaryCube k), c (flipBit i x) = -c x := by
    intro i x
    let S : Finset (Fin (k + 1)) := Finset.univ.erase i
    have hScard : S.card ≤ k := by simp [S]
    let ψ : BinaryCube k → ℝ := fun z => if ∀ j ∈ S, z j = x j then 1 else 0
    have hψ_mem : ψ ∈ orderLeSubspace (id : BinaryCube k → BinaryCube k) k := by
      refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hScard ?_)
      intro a b hab
      dsimp only [id] at hab
      dsimp [ψ]
      have hiff : (∀ j ∈ S, a j = x j) ↔ (∀ j ∈ S, b j = x j) := by
        constructor <;> intro h j hj
        · rw [← hab j hj]; exact h j hj
        · rw [hab j hj]; exact h j hj
      simp [hiff]
    have horth := hc ψ hψ_mem
    have hpair : Finset.univ.filter (fun z : BinaryCube k => ∀ j ∈ S, z j = x j) =
        {x, flipBit i x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hz
        by_cases hzi : z i = x i
        · left; ext j
          by_cases hji : j = i
          · subst hji; exact hzi
          · exact hz j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        · right; ext j
          by_cases hji : j = i
          · subst hji; unfold flipBit; simp
            cases h1 : z j <;> cases h2 : x j <;> simp_all
          · unfold flipBit; rw [Function.update_of_ne hji]
            exact hz j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      · rintro (rfl | rfl) j hj
        · rfl
        · unfold flipBit; exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    have hne : x ≠ flipBit i x := by
      intro heq
      have hi := congrFun heq i
      unfold flipBit at hi; simp at hi
    have hsum : ∑ z : BinaryCube k, c z * ψ z = c x + c (flipBit i x) := by
      simp only [ψ, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hpair]
      rw [Finset.sum_pair hne]
    linarith
  let x₀ : BinaryCube k := fun _ => false
  refine ⟨-c x₀, ?_⟩
  -- Prove by induction on Hamming weight
  have hrec : ∀ (n : ℕ) (x : BinaryCube k), hammingWeight x = n → c x = (-c x₀) * parityChar k x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx0 : x = x₀ := by
        ext i
        by_contra hne
        have htrue : x i = true := by cases h : x i <;> simp_all [x₀]
        have hpos : 0 < hammingWeight x := Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩⟩
        omega
      subst hx0
      have hnotodd : ¬ Odd (hammingWeight x₀) := by
        have : hammingWeight x₀ = 0 := by unfold hammingWeight x₀; simp
        rw [this]; decide
      simp [parityChar, hnotodd]
    | succ n ih =>
      intro x hx
      have hpos : 0 < hammingWeight x := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have htrue : x i = true := (Finset.mem_filter.mp hi).2
      have hprev_w : hammingWeight (flipBit i x) = n := by
        have := (hammingWeight_flipBit i x).2 htrue
        omega
      have hprev := ih (flipBit i x) hprev_w
      rw [hflip i x, parityChar_flipBit] at hprev
      linarith
  ext x
  exact hrec (hammingWeight x) x rfl

/-! ## Direct Reachability-Cut Hall Marriage for Transitive Flows -/

/-- Any nonnegative flow supported on a transitive relation `E` with net boundary `+1` on `B`
and `-1` on `A` (`A, B` disjoint of equal cardinality) yields a perfect matching `A ≃ B` in `E`. -/
lemma exists_bijection_of_transitive_flow
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E]
    (hE_trans : ∀ a b c : V, E a b → E b c → E a c)
    (A B : Finset V) (hdisj : Disjoint A B) (hcard : A.card = B.card)
    (f : V → V → ℝ) (hf0 : ∀ x y : V, 0 ≤ f x y)
    (hsupp : ∀ x y : V, 0 < f x y → E x y)
    (hbal : ∀ v : V, (∑ x : V, f x v) - (∑ y : V, f v y) =
      (if v ∈ B then (1 : ℝ) else 0) - (if v ∈ A then (1 : ℝ) else 0)) :
    ∃ π : ↥A ≃ ↥B, ∀ a : ↥A, E a.1 (π a).1 := by
  classical
  -- Neighborhood of a ∈ A in B
  let N : ↥A → Finset ↥B := fun a => Finset.univ.filter (fun b : ↥B => E a.1 b.1)
  have hHall : ∀ S : Finset ↥A, S.card ≤ (S.biUnion N).card := by
    intro S
    let SA : Finset V := S.image Subtype.val
    let R : Finset V := SA ∪ Finset.univ.filter (fun v : V => ∃ a ∈ SA, E a v)
    -- No flow leaves R
    have hno_out : ∀ v ∈ R, ∀ y : V, y ∉ R → f v y = 0 := by
      intro v hv y hy
      by_contra hne
      have hpos : 0 < f v y := lt_of_le_of_ne (hf0 v y) (Ne.symm hne)
      have hEvy : E v y := hsupp v y hpos
      apply hy
      rw [Finset.mem_union] at hv ⊢
      right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ y, ?_⟩
      rcases hv with hvSA | hvReach
      · exact ⟨v, hvSA, hEvy⟩
      · obtain ⟨a, haSA, hEav⟩ := (Finset.mem_filter.mp hvReach).2
        exact ⟨a, haSA, hE_trans a v y hEav hEvy⟩
    -- Sum balance over R
    have hsum_nonneg : 0 ≤ ∑ v ∈ R, ((∑ x : V, f x v) - (∑ y : V, f v y)) := by
      rw [Finset.sum_sub_distrib]
      have hout : ∑ v ∈ R, ∑ y : V, f v y = ∑ v ∈ R, ∑ y ∈ R, f v y := by
        refine Finset.sum_congr rfl fun v hv => ?_
        symm
        refine Finset.sum_subset (Finset.subset_univ R) fun y _ hy => hno_out v hv y hy
      have hin : ∑ v ∈ R, ∑ x ∈ R, f x v ≤ ∑ v ∈ R, ∑ x : V, f x v := by
        refine Finset.sum_le_sum fun v _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) (fun x _ _ => hf0 x v)
      have hswap : ∑ v ∈ R, ∑ x ∈ R, f x v = ∑ v ∈ R, ∑ y ∈ R, f v y := Finset.sum_comm
      linarith
    have hsum_rhs : ∑ v ∈ R, ((if v ∈ B then (1 : ℝ) else 0) - (if v ∈ A then (1 : ℝ) else 0)) =
        ((R ∩ B).card : ℝ) - ((R ∩ A).card : ℝ) := by
      rw [Finset.sum_sub_distrib]
      have hB : ∑ v ∈ R, (if v ∈ B then (1 : ℝ) else 0) = ((R ∩ B).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      have hA : ∑ v ∈ R, (if v ∈ A then (1 : ℝ) else 0) = ((R ∩ A).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      rw [hB, hA]
    have hcard_RA_RB : (R ∩ A).card ≤ (R ∩ B).card := by
      have hbalR : ∑ v ∈ R, ((∑ x : V, f x v) - (∑ y : V, f v y)) =
          ∑ v ∈ R, ((if v ∈ B then (1 : ℝ) else 0) - (if v ∈ A then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun v _ => hbal v
      have : ((R ∩ A).card : ℝ) ≤ ((R ∩ B).card : ℝ) := by linarith
      exact_mod_cast this
    have hSA_sub : SA ⊆ R ∩ A := by
      intro x hx
      rw [Finset.mem_inter]
      refine ⟨Finset.mem_union_left _ hx, ?_⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.2
    have hS_le_RA : S.card ≤ (R ∩ A).card := by
      have hS_eq : S.card = SA.card := (Finset.card_image_of_injective S Subtype.val_injective).symm
      rw [hS_eq]
      exact Finset.card_le_card hSA_sub
    have hRB_eq : (R ∩ B).card = (S.biUnion N).card := by
      refine Finset.card_bij (fun (b : V) (hb : b ∈ R ∩ B) => (⟨b, (Finset.mem_inter.mp hb).2⟩ : ↥B))
        ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_inter] at hb
        rw [Finset.mem_biUnion]
        have hbNotSA : b ∉ SA := by
          intro hmem
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.disjoint_left.mp hdisj a.2 hb.2
        have hbReach : b ∈ Finset.univ.filter (fun v : V => ∃ a ∈ SA, E a v) := by
          rcases Finset.mem_union.mp hb.1 with h | h
          · exact (hbNotSA h).elim
          · exact h
        obtain ⟨a, haSA, hEab⟩ := (Finset.mem_filter.mp hbReach).2
        obtain ⟨a', ha'S, rfl⟩ := Finset.mem_image.mp haSA
        exact ⟨a', ha'S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEab⟩⟩
      · intro b₁ _ b₂ _ heq; exact congrArg Subtype.val heq
      · intro b hb
        obtain ⟨a, haS, hbN⟩ := Finset.mem_biUnion.mp hb
        have hEab : E a.1 b.1 := (Finset.mem_filter.mp hbN).2
        refine ⟨b.1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a.1, Finset.mem_image_of_mem _ haS, hEab⟩⟩),
          b.2⟩, Subtype.eta b b.2⟩
    omega
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, ?_⟩
    simp [hcard]
  exact ⟨Equiv.ofBijective g hbij, fun a => (Finset.mem_filter.mp (hg_mem a)).2⟩

/-! ## Theorem 2(1): Parity Bottleneck Matching for Arbitrary `σ_x > 0` -/

lemma matchingForwardMargin_eq_inf' (k : ℕ) (y σ : BinaryCube k → ℝ) (π : EvenCube k ≃ OddCube k) :
    matchingForwardMargin k y σ π =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (evenCube_nonempty k))
        (fun u : EvenCube k => (y (π u).1 - y u.1) / (σ (π u).1 + σ u.1)) := by
  unfold matchingForwardMargin
  have hne : (Finset.univ : Finset (EvenCube k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (evenCube_nonempty k)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne
    (fun u : EvenCube k => (y (π u).1 - y u.1) / (σ (π u).1 + σ u.1))
  have hlb : ∀ r ∈ Set.range (fun u : EvenCube k => (y (π u).1 - y u.1) / (σ (π u).1 + σ u.1)),
      Finset.univ.inf' hne (fun u : EvenCube k => (y (π u).1 - y u.1) / (σ (π u).1 + σ u.1)) ≤ r := by
    rintro r ⟨u, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ u)
  apply le_antisymm
  · rw [hu₀]
    exact csInf_le ⟨_, hlb⟩ ⟨u₀, rfl⟩
  · exact le_csInf ⟨_, ⟨u₀, rfl⟩⟩ hlb

lemma matchingBackwardMargin_eq_inf' (k : ℕ) (y σ : BinaryCube k → ℝ) (π : EvenCube k ≃ OddCube k) :
    matchingBackwardMargin k y σ π =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (evenCube_nonempty k))
        (fun u : EvenCube k => (y u.1 - y (π u).1) / (σ (π u).1 + σ u.1)) := by
  unfold matchingBackwardMargin
  have hne : (Finset.univ : Finset (EvenCube k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (evenCube_nonempty k)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne
    (fun u : EvenCube k => (y u.1 - y (π u).1) / (σ (π u).1 + σ u.1))
  have hlb : ∀ r ∈ Set.range (fun u : EvenCube k => (y u.1 - y (π u).1) / (σ (π u).1 + σ u.1)),
      Finset.univ.inf' hne (fun u : EvenCube k => (y u.1 - y (π u).1) / (σ (π u).1 + σ u.1)) ≤ r := by
    rintro r ⟨u, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ u)
  apply le_antisymm
  · rw [hu₀]
    exact csInf_le ⟨_, hlb⟩ ⟨u₀, rfl⟩
  · exact le_csInf ⟨_, ⟨u₀, rfl⟩⟩ hlb

/-- Construct a balanced cycle from a bijection `π : EvenCube k ≃ OddCube k` (`E → O`). -/
def forwardMatchingCycle (k : ℕ) (π : EvenCube k ≃ OddCube k) :
    BalancedCycle (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) :=
  let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
  { m := 2 ^ k
    hm := Nat.two_pow_pos k
    u := fun r => (eqv r).1
    v := fun r => (π (eqv r)).1
    w := fun _ => 1
    hw := fun _ => zero_lt_one
    hbal := fun φ hφ => by
      have hsum : ∑ r : Fin (2 ^ k), (1 : ℝ) * (φ (π (eqv r)).1 - φ (eqv r).1) =
          ∑ x : BinaryCube k, parityChar k x * φ x := by
        simp only [one_mul, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp eqv (fun u : EvenCube k => φ (π u).1),
            Equiv.sum_comp eqv (fun u : EvenCube k => φ u.1),
            Equiv.sum_comp π (fun v : OddCube k => φ v.1)]
        have hO : ∑ v : OddCube k, φ v.1 =
            ∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => Odd (hammingWeight x)), φ x := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun x : BinaryCube k => Odd (hammingWeight x)))
            (fun x => by simp)]
        have hE : ∑ u : EvenCube k, φ u.1 =
            ∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => ¬ Odd (hammingWeight x)), φ x := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun x : BinaryCube k => ¬ Odd (hammingWeight x)))
            (fun x => by simp [Nat.not_odd_iff_even])]
        rw [hO, hE]
        have hsplit : ∑ x : BinaryCube k, parityChar k x * φ x =
            (∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => Odd (hammingWeight x)), parityChar k x * φ x) +
            (∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => ¬ Odd (hammingWeight x)), parityChar k x * φ x) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
        rw [hsplit]
        have h1 : ∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => Odd (hammingWeight x)), parityChar k x * φ x =
            ∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => Odd (hammingWeight x)), φ x := by
          refine Finset.sum_congr rfl fun x hx => by
            simp [parityChar, (Finset.mem_filter.mp hx).2]
        have h2 : ∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => ¬ Odd (hammingWeight x)), parityChar k x * φ x =
            -(∑ x ∈ Finset.univ.filter (fun x : BinaryCube k => ¬ Odd (hammingWeight x)), φ x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => by
            simp [parityChar, (Finset.mem_filter.mp hx).2]
        rw [h1, h2]; ring
      rw [hsum]
      exact parityChar_mem_orthogonalComplement k φ hφ }

/-- Construct a balanced cycle from a bijection `π : EvenCube k ≃ OddCube k` (`O → E`). -/
def backwardMatchingCycle (k : ℕ) (π : EvenCube k ≃ OddCube k) :
    BalancedCycle (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) :=
  let C := forwardMatchingCycle k π
  { m := C.m
    hm := C.hm
    u := C.v
    v := C.u
    w := C.w
    hw := C.hw
    hbal := fun φ hφ => by
      have hneg : ∑ r : Fin C.m, C.w r * (φ (C.u r) - φ (C.v r)) =
          -(∑ r : Fin C.m, C.w r * (φ (C.v r) - φ (C.u r))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hneg, C.hbal φ hφ, neg_zero] }

/-- **Theorem 2(1)** proof. -/
theorem theorem_2_1_parity_bottleneck_proof
    (k : ℕ) (hk : 1 ≤ k) (y σ : BinaryCube k → ℝ) (hσ : ∀ x : BinaryCube k, 0 < σ x) :
    lambdaStar (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) y σ =
      parityBottleneckRHS k y σ ∧
    (∃ π : EvenCube k ≃ OddCube k,
      matchingForwardMargin k y σ π = sSup (Set.range (matchingForwardMargin k y σ))) ∧
    (∃ π : EvenCube k ≃ OddCube k,
      matchingBackwardMargin k y σ π = sSup (Set.range (matchingBackwardMargin k y σ))) := by
  classical
  set V := orderLeSubspace (id : BinaryCube k → BinaryCube k) k
  have h1V : (fun _ : BinaryCube k => (1 : ℝ)) ∈ V := by
    refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le k) ?_)
    intro _ _ _; rfl
  -- Attainment of forward and backward sSup (finite nonempty type `EvenCube k ≃ OddCube k`)
  have hEqNe : Nonempty (EvenCube k ≃ OddCube k) := ⟨evenOddFlipEquiv k⟩
  have hFwd_fin : (Set.range (matchingForwardMargin k y σ)).Finite := Set.finite_range _
  have hBwd_fin : (Set.range (matchingBackwardMargin k y σ)).Finite := Set.finite_range _
  have hFwd_ne : (Set.range (matchingForwardMargin k y σ)).Nonempty :=
    ⟨matchingForwardMargin k y σ (evenOddFlipEquiv k), ⟨evenOddFlipEquiv k, rfl⟩⟩
  have hBwd_ne : (Set.range (matchingBackwardMargin k y σ)).Nonempty :=
    ⟨matchingBackwardMargin k y σ (evenOddFlipEquiv k), ⟨evenOddFlipEquiv k, rfl⟩⟩
  obtain ⟨π_f, hπ_f⟩ := Set.Nonempty.csSup_mem hFwd_ne hFwd_fin
  obtain ⟨π_b, hπ_b⟩ := Set.Nonempty.csSup_mem hBwd_ne hBwd_fin
  -- Theorem 1(1) duality
  obtain ⟨⟨φ_opt, g_opt, hφ_opt, hg_opt, herr_opt⟩, _, hduality, _, _⟩ :=
    theorem_1_1_minimax_duality_proof V h1V y σ hσ
  have hlam_nonneg : 0 ≤ lambdaStar V y σ := by
    rw [← herr_opt]; exact maxNormErr_nonneg y σ (g_opt ∘ φ_opt) hσ
  -- Lower bound: parityBottleneckRHS ≤ lambdaStar
  have hle : parityBottleneckRHS k y σ ≤ lambdaStar V y σ := by
    unfold parityBottleneckRHS
    refine max_le hlam_nonneg (max_le ?_ ?_)
    · rw [← hπ_f]
      have hcm : cycleMargin y σ (forwardMatchingCycle k π_f) = matchingForwardMargin k y σ π_f := by
        rw [matchingForwardMargin_eq_inf']
        unfold cycleMargin forwardMatchingCycle
        let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
        apply le_antisymm
        · refine Finset.le_inf' _ _ fun u _ => ?_
          have h := Finset.inf'_le (f := fun r : Fin (2 ^ k) =>
            (y (π_f (eqv r)).1 - y (eqv r).1) / (σ (π_f (eqv r)).1 + σ (eqv r).1))
            (Finset.mem_univ (eqv.symm u))
          simp only [Equiv.apply_symm_apply] at h
          exact h
        · refine Finset.le_inf' _ _ fun r _ => ?_
          exact Finset.inf'_le _ (Finset.mem_univ (eqv r))
      rw [← hcm, ← herr_opt]
      exact cycleMargin_le_maxNormErr y σ hσ hφ_opt hg_opt (forwardMatchingCycle k π_f)
    · rw [← hπ_b]
      have hcm : cycleMargin y σ (backwardMatchingCycle k π_b) = matchingBackwardMargin k y σ π_b := by
        rw [matchingBackwardMargin_eq_inf']
        unfold cycleMargin backwardMatchingCycle forwardMatchingCycle
        let eqv : Fin (2 ^ k) ≃ EvenCube k := (Fintype.equivFinOfCardEq (card_evenCube k)).symm
        apply le_antisymm
        · refine Finset.le_inf' _ _ fun u _ => ?_
          have h := Finset.inf'_le (f := fun r : Fin (2 ^ k) =>
            (y (eqv r).1 - y (π_b (eqv r)).1) / (σ (eqv r).1 + σ (π_b (eqv r)).1))
            (Finset.mem_univ (eqv.symm u))
          simp only [Equiv.apply_symm_apply] at h
          rwa [add_comm (σ u.1)] at h
        · refine Finset.le_inf' _ _ fun r _ => ?_
          have h := Finset.inf'_le (f := fun u : EvenCube k =>
            (y u.1 - y (π_b u).1) / (σ (π_b u).1 + σ u.1)) (Finset.mem_univ (eqv r))
          rwa [add_comm (σ (π_b (eqv r)).1)] at h
      rw [← hcm, ← herr_opt]
      exact cycleMargin_le_maxNormErr y σ hσ hφ_opt hg_opt (backwardMatchingCycle k π_b)
  -- Upper bound: lambdaStar ≤ parityBottleneckRHS
  have hge : lambdaStar V y σ ≤ parityBottleneckRHS k y σ := by
    by_contra hlt
    push Not at hlt
    set lam := parityBottleneckRHS k y σ
    have hlam0 : 0 ≤ lam := le_max_left 0 _
    -- Since lam < lambdaStar, there is no φ ∈ V ordering E_lam, so by Gordan there is a balanced cycle in E_lam
    have hno_ord : ¬ ∃ φ : BinaryCube k → ℝ, φ ∈ V ∧ ∀ u v, edgeSet y σ lam u v → φ u < φ v := by
      rintro ⟨φ, hφ, hord⟩
      obtain ⟨g, hg, herr⟩ := exists_monotone_of_edge_order y σ hσ lam φ hord
      have hbdd : BddBelow (achievableResiduals V y σ) :=
        ⟨0, by rintro r ⟨_, _, _, _, rfl⟩; exact maxNormErr_nonneg y σ _ hσ⟩
      have hlam_le : lambdaStar V y σ ≤ maxNormErr y σ (g ∘ φ) :=
        csInf_le hbdd ⟨φ, g, hφ, hg, rfl⟩
      linarith
    obtain ⟨C, hC_edge⟩ := (no_edge_order_iff_exists_cycle_in_edgeSet V y σ lam).mp hno_ord
    -- Raw flow `f₀ a b := ∑ r with (u r, v r) = (a, b), w r`
    let f₀ : BinaryCube k → BinaryCube k → ℝ := fun a b =>
      ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.u r = a ∧ C.v r = b), C.w r
    let c : BinaryCube k → ℝ := fun x => (∑ a : BinaryCube k, f₀ a x) - (∑ b : BinaryCube k, f₀ x b)
    have hc_orth : c ∈ orthogonalComplement V := by
      intro φ hφ
      have hin : ∑ x : BinaryCube k, (∑ a : BinaryCube k, f₀ a x) * φ x =
          ∑ r : Fin C.m, C.w r * φ (C.v r) := by
        have h1 : ∀ x : BinaryCube k, ∑ a : BinaryCube k, f₀ a x =
            ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.v r = x), C.w r := by
          intro x
          dsimp [f₀]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun r : Fin C.m => C.v r = x))
            (g := fun r => C.u r) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext r; simp [and_comm]
        simp_rw [h1]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin C.m => C.v r) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      have hout : ∑ x : BinaryCube k, (∑ b : BinaryCube k, f₀ x b) * φ x =
          ∑ r : Fin C.m, C.w r * φ (C.u r) := by
        have h1 : ∀ x : BinaryCube k, ∑ b : BinaryCube k, f₀ x b =
            ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.u r = x), C.w r := by
          intro x
          dsimp [f₀]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun r : Fin C.m => C.u r = x))
            (g := fun r => C.v r) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext r; simp
        simp_rw [h1]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin C.m => C.u r) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      calc ∑ x : BinaryCube k, c x * φ x
          = (∑ x : BinaryCube k, (∑ a : BinaryCube k, f₀ a x) * φ x) -
            (∑ x : BinaryCube k, (∑ b : BinaryCube k, f₀ x b) * φ x) := by
              simp only [c, sub_mul, Finset.sum_sub_distrib]
        _ = ∑ r : Fin C.m, C.w r * (φ (C.v r) - φ (C.u r)) := by
              rw [hin, hout, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := C.hbal φ hφ
    obtain ⟨α, hα_eq⟩ := mem_orthogonalComplement_eq_smul_parityChar k c hc_orth
    -- α ≠ 0 because ∑ c x * y x = ∑ w r * (y (v r) - y (u r)) > 0
    have hα_ne : α ≠ 0 := by
      intro hα0
      have hc0 : c = 0 := by rw [hα_eq, hα0, zero_smul]
      have hcy : ∑ x : BinaryCube k, c x * y x = ∑ r : Fin C.m, C.w r * (y (C.v r) - y (C.u r)) := by
        -- Same identity as above with φ = y
        have hin : ∑ x : BinaryCube k, (∑ a : BinaryCube k, f₀ a x) * y x =
            ∑ r : Fin C.m, C.w r * y (C.v r) := by
          have h1 : ∀ x : BinaryCube k, ∑ a : BinaryCube k, f₀ a x =
              ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.v r = x), C.w r := by
            intro x; dsimp [f₀]
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun r : Fin C.m => C.v r = x))
              (g := fun r => C.u r) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext r; simp [and_comm]
          simp_rw [h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin C.m => C.v r) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        have hout : ∑ x : BinaryCube k, (∑ b : BinaryCube k, f₀ x b) * y x =
            ∑ r : Fin C.m, C.w r * y (C.u r) := by
          have h1 : ∀ x : BinaryCube k, ∑ b : BinaryCube k, f₀ x b =
              ∑ r ∈ Finset.univ.filter (fun r : Fin C.m => C.u r = x), C.w r := by
            intro x; dsimp [f₀]
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun r : Fin C.m => C.u r = x))
              (g := fun r => C.v r) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext r; simp
          simp_rw [h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin C.m => C.u r) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        calc ∑ x : BinaryCube k, c x * y x
            = (∑ x : BinaryCube k, (∑ a : BinaryCube k, f₀ a x) * y x) -
              (∑ x : BinaryCube k, (∑ b : BinaryCube k, f₀ x b) * y x) := by
                simp only [c, sub_mul, Finset.sum_sub_distrib]
          _ = ∑ r : Fin C.m, C.w r * (y (C.v r) - y (C.u r)) := by
                rw [hin, hout, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun r _ => by ring
      have hpos : 0 < ∑ r : Fin C.m, C.w r * (y (C.v r) - y (C.u r)) := by
        refine Finset.sum_pos (fun r _ => mul_pos (C.hw r) ?_)
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.hm))
        have he : y (C.u r) + lam * σ (C.u r) < y (C.v r) - lam * σ (C.v r) := hC_edge r
        have h1 : 0 ≤ lam * σ (C.u r) := mul_nonneg hlam0 (hσ _).le
        have h2 : 0 ≤ lam * σ (C.v r) := mul_nonneg hlam0 (hσ _).le
        linarith
      rw [hc0] at hcy
      simp at hcy
      linarith
    -- Transitivity of E_lam
    have hE_trans : ∀ a z b : BinaryCube k,
        edgeSet y σ lam a z → edgeSet y σ lam z b → edgeSet y σ lam a b := by
      intro a z b haz hzb
      unfold edgeSet at haz hzb ⊢
      have h1 : 0 ≤ lam * σ z := mul_nonneg hlam0 (hσ z).le
      linarith
    have hf0_nonneg : ∀ a b, 0 ≤ f₀ a b := fun a b => Finset.sum_nonneg fun r _ => (C.hw r).le
    have hf0_supp : ∀ a b, 0 < f₀ a b → edgeSet y σ lam a b := by
      intro a b hpos
      have hex : ∃ r ∈ Finset.univ.filter (fun r : Fin C.m => C.u r = a ∧ C.v r = b), 0 < C.w r := by
        by_contra hall
        push Not at hall
        have : f₀ a b ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨r, hr, _⟩ := hex
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hr).2
      rw [← ha, ← hb]
      exact hC_edge r
    let Eset : Finset (BinaryCube k) := Finset.univ.filter (fun x => Even (hammingWeight x))
    let Oset : Finset (BinaryCube k) := Finset.univ.filter (fun x => Odd (hammingWeight x))
    have hdisj : Disjoint Eset Oset := by
      rw [Finset.disjoint_left]
      intro x hxE hxO
      exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hxE).2) (Finset.mem_filter.mp hxO).2
    have hcardEO : Eset.card = Oset.card := by
      have h1 : Eset.card = Fintype.card (EvenCube k) := (Fintype.card_subtype _).symm
      have h2 : Oset.card = Fintype.card (OddCube k) := (Fintype.card_subtype _).symm
      rw [h1, h2, card_evenCube, card_oddCube]
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · -- α < 0: flow from Oset to Eset, yielding backward matching > lam
      let f : BinaryCube k → BinaryCube k → ℝ := fun a b => f₀ a b / (-α)
      have hnegα_pos : 0 < -α := neg_pos.mpr hα_neg
      obtain ⟨π_OE, hπ_OE⟩ := exists_bijection_of_transitive_flow (edgeSet y σ lam) hE_trans
        Oset Eset hdisj.symm hcardEO.symm f
        (fun a b => div_nonneg (hf0_nonneg a b) hnegα_pos.le)
        (fun a b hpos => hf0_supp a b (by
          have : 0 < f₀ a b / (-α) := hpos
          rwa [div_pos_iff_of_pos_right hnegα_pos] at this))
        (fun v => by
          have h1 : (∑ a, f a v) - (∑ b, f v b) = c v / (-α) := by
            dsimp [f, c]; rw [← Finset.sum_div, ← Finset.sum_div, sub_div]
          rw [h1, congrFun hα_eq v]
          simp only [Pi.smul_apply, smul_eq_mul, parityChar, Eset, Oset, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hodd : Odd (hammingWeight v)
          · have hnotE : ¬ Even (hammingWeight v) := Nat.not_even_iff_odd.mpr hodd
            simp only [hodd, hnotE, ↓reduceIte, mul_one, zero_sub]
            field_simp [hnegα_pos.ne']
          · have hE : Even (hammingWeight v) := Nat.not_odd_iff_even.mp hodd
            simp only [hodd, hE, ↓reduceIte, mul_neg_one, sub_zero]
            field_simp [hnegα_pos.ne'])
      -- Convert π_OE : ↥Oset ≃ ↥Eset to π : EvenCube k ≃ OddCube k
      let eE : EvenCube k ≃ ↥Eset :=
        ⟨fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩,
         fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩, fun _ => rfl, fun _ => rfl⟩
      let eO : OddCube k ≃ ↥Oset :=
        ⟨fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩,
         fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩, fun _ => rfl, fun _ => rfl⟩
      let π : EvenCube k ≃ OddCube k := (eE.trans π_OE.symm).trans eO.symm
      have hgt : lam < matchingBackwardMargin k y σ π := by
        rw [matchingBackwardMargin_eq_inf']
        rw [Finset.lt_inf'_iff]
        intro u _
        have hedge : edgeSet y σ lam (π u).1 u.1 := by
          have h := hπ_OE (eO (π u))
          have hval : (π_OE (eO (π u))).1 = u.1 := by
            dsimp [π, eO, eE]; simp
          rw [hval] at h
          exact h
        have hden : 0 < σ (π u).1 + σ u.1 := add_pos (hσ _) (hσ _)
        rw [lt_div_iff₀ hden]
        unfold edgeSet at hedge
        linarith
      have hle_lam : matchingBackwardMargin k y σ π ≤ lam :=
        le_trans (le_csSup hBwd_fin.bddAbove ⟨π, rfl⟩)
          (le_trans (le_max_right _ _) (le_max_right 0 _))
      linarith
    · -- α > 0: flow from Eset to Oset, yielding forward matching > lam
      let f : BinaryCube k → BinaryCube k → ℝ := fun a b => f₀ a b / α
      obtain ⟨π_EO, hπ_EO⟩ := exists_bijection_of_transitive_flow (edgeSet y σ lam) hE_trans
        Eset Oset hdisj hcardEO f
        (fun a b => div_nonneg (hf0_nonneg a b) hα_pos.le)
        (fun a b hpos => hf0_supp a b (by
          have : 0 < f₀ a b / α := hpos
          rwa [div_pos_iff_of_pos_right hα_pos] at this))
        (fun v => by
          have h1 : (∑ a, f a v) - (∑ b, f v b) = c v / α := by
            dsimp [f, c]; rw [← Finset.sum_div, ← Finset.sum_div, sub_div]
          rw [h1, congrFun hα_eq v]
          simp only [Pi.smul_apply, smul_eq_mul, parityChar, Eset, Oset, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hodd : Odd (hammingWeight v)
          · have hnotE : ¬ Even (hammingWeight v) := Nat.not_even_iff_odd.mpr hodd
            simp only [hodd, hnotE, ↓reduceIte, mul_one, sub_zero]
            field_simp [hα_pos.ne']
          · have hE : Even (hammingWeight v) := Nat.not_odd_iff_even.mp hodd
            simp only [hodd, hE, ↓reduceIte, mul_neg_one, zero_sub]
            field_simp [hα_pos.ne'])
      let eE : EvenCube k ≃ ↥Eset :=
        ⟨fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩,
         fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩, fun _ => rfl, fun _ => rfl⟩
      let eO : OddCube k ≃ ↥Oset :=
        ⟨fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩,
         fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩, fun _ => rfl, fun _ => rfl⟩
      let π : EvenCube k ≃ OddCube k := (eE.trans π_EO).trans eO.symm
      have hgt : lam < matchingForwardMargin k y σ π := by
        rw [matchingForwardMargin_eq_inf']
        rw [Finset.lt_inf'_iff]
        intro u _
        have hedge : edgeSet y σ lam u.1 (π u).1 := hπ_EO (eE u)
        have hden : 0 < σ (π u).1 + σ u.1 := add_pos (hσ _) (hσ _)
        rw [lt_div_iff₀ hden]
        unfold edgeSet at hedge
        linarith
      have hle_lam : matchingForwardMargin k y σ π ≤ lam :=
        le_trans (le_csSup hFwd_fin.bddAbove ⟨π, rfl⟩)
          (le_trans (le_max_left _ _) (le_max_right 0 _))
      linarith
  exact ⟨le_antisymm hge hle, ⟨π_f, hπ_f⟩, ⟨π_b, hπ_b⟩⟩

/-! ## Theorem 2(2): Unweighted Sorted Order-Statistic Formula and Exact Tie IFF Law -/

/-- Monotone-rearrangement bottleneck lemma: for monotone `u, v : Fin N → ℝ` (`N > 0`),
`max_{τ : Equiv.Perm (Fin N)} min_r (v (τ r) - u r) = min_r (v r - u r)`. -/
lemma perm_min_sub_le_sorted {N : ℕ} (hN : 0 < N) (u v : Fin N → ℝ)
    (hu : Monotone u) (hv : Monotone v) (τ : Equiv.Perm (Fin N)) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      (fun r : Fin N => v (τ r) - u r) ≤
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      (fun r : Fin N => v r - u r) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  set m := Finset.univ.inf' hne (fun r : Fin N => v (τ r) - u r)
  refine Finset.le_inf' hne _ fun r _ => ?_
  -- Pigeonhole: {i : Fin N | r ≤ i} has size N - r; its image under τ cannot be contained in {j | r < j}
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => r ≤ i)
  let T : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => r < j)
  have hS_card : S.card = N - r.val := by
    have hbij : S.card = (Finset.Ico r.val N).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        have hle : r.val ≤ i.val := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨hle, i.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hT_card : T.card = N - (r.val + 1) := by
    have hbij : T.card = (Finset.Ico (r.val + 1) N).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        have hlt : r.val < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨hlt, j.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hlt_card : T.card < (S.image τ).card := by
    rw [Finset.card_image_of_injective S τ.injective, hS_card, hT_card]
    omega
  obtain ⟨j, hj_im, hj_notT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨i, hi_S, rfl⟩ := Finset.mem_image.mp hj_im
  have hri : r ≤ i := (Finset.mem_filter.mp hi_S).2
  have hτi_le : τ i ≤ r := by
    by_contra hnot
    push Not at hnot
    exact hj_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have hm_le : m ≤ v (τ i) - u i := Finset.inf'_le _ (Finset.mem_univ i)
  have hu_le : u r ≤ u i := hu hri
  have hv_le : v (τ i) ≤ v r := hv hτi_le
  linarith

/-- **Theorem 2(2)** proof. -/
theorem theorem_2_2_unweighted_tie_iff_proof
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
      (¬ (∀ r : Fin (2 ^ k), uSort r < vSort r) ∧ ¬ (∀ r : Fin (2 ^ k), vSort r < uSort r))) := by
  classical
  obtain ⟨hu_mono, eE, heE⟩ := hu
  obtain ⟨hv_mono, eO, heO⟩ := hv
  have hne : (Finset.univ : Finset (Fin (2 ^ k))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.two_pow_pos k))
  set mFwd := Finset.univ.inf' hne (fun r : Fin (2 ^ k) => vSort r - uSort r)
  set mBwd := Finset.univ.inf' hne (fun r : Fin (2 ^ k) => uSort r - vSort r)
  have hth21 := theorem_2_1_parity_bottleneck_proof k hk y (fun _ => 1) (fun _ => zero_lt_one)
  have hFwd_sup : sSup (Set.range (matchingForwardMargin k y (fun _ => 1))) = (1 / 2 : ℝ) * mFwd := by
    obtain ⟨π_f, hπ_f⟩ := hth21.2.1
    have hFin : (Set.range (matchingForwardMargin k y (fun _ => 1))).Finite := Set.finite_range _
    apply le_antisymm
    · rw [← hπ_f, matchingForwardMargin_eq_inf']
      let τ : Equiv.Perm (Fin (2 ^ k)) := (eE.trans π_f).trans eO.symm
      have hreidx : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (evenCube_nonempty k))
          (fun u : EvenCube k => (y (π_f u).1 - y u.1) / (1 + 1)) =
          (1 / 2 : ℝ) * Finset.univ.inf' hne (fun r : Fin (2 ^ k) => vSort (τ r) - uSort r) := by
        apply le_antisymm
        · have h1 : ∀ r : Fin (2 ^ k),
              Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (evenCube_nonempty k))
                (fun u : EvenCube k => (y (π_f u).1 - y u.1) / (1 + 1)) ≤
              (1 / 2 : ℝ) * (vSort (τ r) - uSort r) := by
            intro r
            have h := Finset.inf'_le (f := fun u : EvenCube k => (y (π_f u).1 - y u.1) / (1 + 1))
              (Finset.mem_univ (eE r))
            have hv_eq : vSort (τ r) = y (π_f (eE r)).1 := by
              rw [heO (τ r)]; simp [τ]
            rw [hv_eq, heE r]; linarith
          obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne (fun r : Fin (2 ^ k) => vSort (τ r) - uSort r)
          rw [hr₀]; exact h1 r₀
        · refine Finset.le_inf' _ _ fun u _ => ?_
          have h := Finset.inf'_le (f := fun r : Fin (2 ^ k) => vSort (τ r) - uSort r)
            (Finset.mem_univ (eE.symm u))
          have hv_eq : vSort (τ (eE.symm u)) = y (π_f u).1 := by
            rw [heO]; simp [τ]
          have hu_eq : uSort (eE.symm u) = y u.1 := by rw [heE]; simp
          rw [hv_eq, hu_eq] at h; linarith
      rw [hreidx]
      exact mul_le_mul_of_nonneg_left (perm_min_sub_le_sorted (Nat.two_pow_pos k) uSort vSort hu_mono hv_mono τ) (by norm_num)
    · let π₀ : EvenCube k ≃ OddCube k := eE.symm.trans eO
      have h0 : matchingForwardMargin k y (fun _ => 1) π₀ = (1 / 2 : ℝ) * mFwd := by
        rw [matchingForwardMargin_eq_inf']
        apply le_antisymm
        · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne (fun r : Fin (2 ^ k) => vSort r - uSort r)
          have h := Finset.inf'_le (f := fun u : EvenCube k => (y (π₀ u).1 - y u.1) / (1 + 1))
            (Finset.mem_univ (eE r₀))
          have hv_eq : y (π₀ (eE r₀)).1 = vSort r₀ := by simp [π₀, heO]
          have hu_eq : y (eE r₀).1 = uSort r₀ := (heE r₀).symm
          rw [hv_eq, hu_eq] at h
          dsimp [mFwd]; rw [hr₀]; linarith
        · refine Finset.le_inf' _ _ fun u _ => ?_
          have h := Finset.inf'_le (f := fun r : Fin (2 ^ k) => vSort r - uSort r)
            (Finset.mem_univ (eE.symm u))
          have hv_eq : vSort (eE.symm u) = y (π₀ u).1 := by simp [π₀, heO]
          have hu_eq : uSort (eE.symm u) = y u.1 := by rw [heE]; simp
          rw [hv_eq, hu_eq] at h; linarith
      rw [← h0]
      exact le_csSup hFin.bddAbove ⟨π₀, rfl⟩
  have hBwd_sup : sSup (Set.range (matchingBackwardMargin k y (fun _ => 1))) = (1 / 2 : ℝ) * mBwd := by
    obtain ⟨π_b, hπ_b⟩ := hth21.2.2
    have hFin : (Set.range (matchingBackwardMargin k y (fun _ => 1))).Finite := Set.finite_range _
    apply le_antisymm
    · rw [← hπ_b, matchingBackwardMargin_eq_inf']
      let τ : Equiv.Perm (Fin (2 ^ k)) := (eO.trans π_b.symm).trans eE.symm
      have hreidx : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (evenCube_nonempty k))
          (fun u : EvenCube k => (y u.1 - y (π_b u).1) / (1 + 1)) =
          (1 / 2 : ℝ) * Finset.univ.inf' hne (fun r : Fin (2 ^ k) => uSort (τ r) - vSort r) := by
        apply le_antisymm
        · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne (fun r : Fin (2 ^ k) => uSort (τ r) - vSort r)
          have h := Finset.inf'_le (f := fun u : EvenCube k => (y u.1 - y (π_b u).1) / (1 + 1))
            (Finset.mem_univ (π_b.symm (eO r₀)))
          have hu_eq : uSort (τ r₀) = y (π_b.symm (eO r₀)).1 := by rw [heE]; simp [τ]
          have hv_eq : vSort r₀ = y (eO r₀).1 := heO r₀
          simp only [Equiv.apply_symm_apply] at h
          rw [hr₀, hu_eq, hv_eq]; linarith
        · refine Finset.le_inf' _ _ fun u _ => ?_
          have h := Finset.inf'_le (f := fun r : Fin (2 ^ k) => uSort (τ r) - vSort r)
            (Finset.mem_univ (eO.symm (π_b u)))
          have hu_eq : uSort (τ (eO.symm (π_b u))) = y u.1 := by rw [heE]; simp [τ]
          have hv_eq : vSort (eO.symm (π_b u)) = y (π_b u).1 := by rw [heO]; simp
          rw [hu_eq, hv_eq] at h; linarith
      rw [hreidx]
      exact mul_le_mul_of_nonneg_left (perm_min_sub_le_sorted (Nat.two_pow_pos k) vSort uSort hv_mono hu_mono τ) (by norm_num)
    · let π₀ : EvenCube k ≃ OddCube k := eE.symm.trans eO
      have h0 : matchingBackwardMargin k y (fun _ => 1) π₀ = (1 / 2 : ℝ) * mBwd := by
        rw [matchingBackwardMargin_eq_inf']
        apply le_antisymm
        · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne (fun r : Fin (2 ^ k) => uSort r - vSort r)
          have h := Finset.inf'_le (f := fun u : EvenCube k => (y u.1 - y (π₀ u).1) / (1 + 1))
            (Finset.mem_univ (eE r₀))
          have hv_eq : y (π₀ (eE r₀)).1 = vSort r₀ := by simp [π₀, heO]
          have hu_eq : y (eE r₀).1 = uSort r₀ := (heE r₀).symm
          rw [hv_eq, hu_eq] at h
          dsimp [mBwd]; rw [hr₀]; linarith
        · refine Finset.le_inf' _ _ fun u _ => ?_
          have h := Finset.inf'_le (f := fun r : Fin (2 ^ k) => uSort r - vSort r)
            (Finset.mem_univ (eE.symm u))
          have hv_eq : vSort (eE.symm u) = y (π₀ u).1 := by simp [π₀, heO]
          have hu_eq : uSort (eE.symm u) = y u.1 := by rw [heE]; simp
          rw [hv_eq, hu_eq] at h; linarith
      rw [← h0]
      exact le_csSup hFin.bddAbove ⟨π₀, rfl⟩
  have hdelta_eq : deltaStar k y = (1 / 2 : ℝ) * max 0 (max mFwd mBwd) := by
    unfold deltaStar
    rw [hth21.1]
    unfold parityBottleneckRHS
    rw [hFwd_sup, hBwd_sup]
    symm
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero,
      mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  -- Tie IFF characterization
  have hzero_iff : deltaStar k y = 0 ↔
      (¬ (∀ r : Fin (2 ^ k), uSort r < vSort r) ∧ ¬ (∀ r : Fin (2 ^ k), vSort r < uSort r)) := by
    rw [hdelta_eq]
    have h1 : (1 / 2 : ℝ) * max 0 (max mFwd mBwd) = 0 ↔ max mFwd mBwd ≤ 0 := by
      constructor
      · intro h
        have hmax0 : max 0 (max mFwd mBwd) = 0 := by linarith
        exact le_trans (le_max_right 0 _) hmax0.le
      · intro h
        rw [max_eq_left h, mul_zero]
    rw [h1, max_le_iff]
    have hmf : mFwd ≤ 0 ↔ ¬ (∀ r : Fin (2 ^ k), uSort r < vSort r) := by
      constructor
      · intro hle hall
        have hpos : 0 < mFwd := (Finset.lt_inf'_iff hne).mpr fun r _ => sub_pos.mpr (hall r)
        linarith
      · intro hnot
        by_contra hpos
        push Not at hpos
        apply hnot
        intro r
        have := le_trans hpos.le (Finset.inf'_le (f := fun r : Fin (2 ^ k) => vSort r - uSort r) (Finset.mem_univ r))
        have hlt : 0 < vSort r - uSort r := lt_of_lt_of_le hpos (Finset.inf'_le _ (Finset.mem_univ r))
        linarith
    have hmb : mBwd ≤ 0 ↔ ¬ (∀ r : Fin (2 ^ k), vSort r < uSort r) := by
      constructor
      · intro hle hall
        have hpos : 0 < mBwd := (Finset.lt_inf'_iff hne).mpr fun r _ => sub_pos.mpr (hall r)
        linarith
      · intro hnot
        by_contra hpos
        push Not at hpos
        apply hnot
        intro r
        have hlt : 0 < uSort r - vSort r := lt_of_lt_of_le hpos (Finset.inf'_le _ (Finset.mem_univ r))
        linarith
    exact and_congr hmf hmb
  have h1V : (fun _ : BinaryCube k => (1 : ℝ)) ∈ orderLeSubspace (id : BinaryCube k → BinaryCube k) k := by
    refine Submodule.mem_iSup_of_mem ∅ (Submodule.mem_iSup_of_mem (Nat.zero_le k) ?_)
    intro _ _ _; rfl
  obtain ⟨⟨φ_opt, g_opt, hφ_opt, hg_opt, herr_opt⟩, hstrict_eq, _, _, _⟩ :=
    theorem_1_1_minimax_duality_proof _ h1V y (fun _ => 1) (fun _ => zero_lt_one)
  have hreal_iff : (∃ (φ : BinaryCube k → ℝ) (g : ℝ → ℝ),
      φ ∈ orderLeSubspace (id : BinaryCube k → BinaryCube k) k ∧
      Monotone g ∧ ∀ x : BinaryCube k, y x = g (φ x)) ↔ deltaStar k y = 0 := by
    constructor
    · rintro ⟨φ, g, hφ, hg, hyeq⟩
      have herr0 : maxNormErr y (fun _ => 1) (g ∘ φ) = 0 := by
        apply le_antisymm
        · rw [maxNormErr_le_iff _ _ _ (fun _ => zero_lt_one)]
          intro x; simp [hyeq x]
        · exact maxNormErr_nonneg _ _ _ (fun _ => zero_lt_one)
      have hbdd : BddBelow (achievableResiduals (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) y (fun _ => 1)) :=
        ⟨0, by rintro r ⟨_, _, _, _, rfl⟩; exact maxNormErr_nonneg _ _ _ (fun _ => zero_lt_one)⟩
      have hle0 : deltaStar k y ≤ 0 := by
        unfold deltaStar lambdaStar
        rw [← herr0]
        exact csInf_le hbdd ⟨φ, g, hφ, hg, rfl⟩
      have hge0 : 0 ≤ deltaStar k y := by
        unfold deltaStar
        rw [← herr_opt]; exact maxNormErr_nonneg _ _ _ (fun _ => zero_lt_one)
      linarith
    · intro h0
      refine ⟨φ_opt, g_opt, hφ_opt, hg_opt, fun x => ?_⟩
      change lambdaStar (orderLeSubspace (id : BinaryCube k → BinaryCube k) k) y (fun _ => 1) = 0 at h0
      rw [h0] at herr_opt
      have hx := (maxNormErr_le_iff y (fun _ => 1) (g_opt ∘ φ_opt) (fun _ => zero_lt_one) 0).mp herr_opt.le x
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at hx
      exact hx
  refine ⟨hdelta_eq, hreal_iff.trans hzero_iff, ?_⟩
  rw [← hstrict_eq]
  exact hzero_iff

end EpistasisDuality
