import Mathlib
import HadwigerAndPlane.FrameMinusPrescription
import HadwigerAndPlane.FrameComponents

set_option autoImplicit false

/-!
# The image cap at one component, both signs

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:frame-images (c) (Section 4): the plus prescription
costs a bounded factor times `2 ^ (-t₊ N)`; conditioned on all plus frames, prescribed minus images
cost a bounded factor times `2 ^ (-(N - 2(d + h)) t₋)`; the argument is performed componentwise with
a fixed conditioning factor. Definitions and proofs are ours, from mathlib alone; the Lean code of
the claim is not used.

* `plus_prescription_card_le`, `minus_prescription_card_raw_le`: the count forms of
  `plus_prescription_le` and `minus_prescription_le`.
* `frameEquiv`, `plusInj_iff_matInj`: a plus frame `(P, X)` is the matrix `fromCols P X`.
* `component_prescription_le`: at one component, the raw frames of both endpoints with prescribed
  plus images (`A₊`, rank `|t₊|`) and prescribed minus images (`A₋`, rank `|t₋|`), times
  `|K| ^ (|t₊| N + (N - 2(d + h)) |t₋|)`, are at most `16` times all raw frames (the raw law of a
  component is the sum over injective plus frames of the product of their completions).

The hypothesis `2 |K| ^ (d + h) ≤ |K| ^ (N - 2(d + h))` is ours (the paper's "for large N"); its
witness is `component_prescription_witness` (regression guard), with the left inverses.
-/

namespace HadwigerAndPlane

open Matrix

section CountForms

variable {K : Type*} [Field K] {d h N : ℕ}

/-- Count form of `plus_prescription_le`. -/
theorem plus_prescription_card_le [Finite K] {k t : Type*} [Fintype k] [Fintype t] [DecidableEq t]
    (A : Matrix (k ⊕ k) t K) (A' : Matrix t (k ⊕ k) K) (hA : A' * A = 1) (B : Matrix (Fin N) t K)
    (hN : 2 * Nat.card K ^ Fintype.card k ≤ Nat.card K ^ N) :
    Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K //
        MatInj Z.1 ∧ MatInj Z.2 ∧ Matrix.fromCols Z.1 Z.2 * A = B} *
        Nat.card K ^ (Fintype.card t * N) ≤
      4 * Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K // MatInj Z.1 ∧ MatInj Z.2} := by
  classical
  have hr := plus_prescription_le A A' hA B hN
  set e := Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K //
    MatInj Z.1 ∧ MatInj Z.2 ∧ Matrix.fromCols Z.1 Z.2 * A = B}
  set g := Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K // MatInj Z.1 ∧ MatInj Z.2}
  set Q := Nat.card K ^ (Fintype.card t * N) with hQ
  have hKpos : (0 : ℝ) < (Q : ℝ) := by
    have : 0 < Nat.card K := Nat.card_pos
    rw [hQ]
    positivity
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · have heg : e ≤ g := Nat.card_le_card_of_injective (fun z => ⟨z.1, z.2.1, z.2.2.1⟩)
      fun z z' hz => Subtype.ext (by simpa using hz)
    have he : e = 0 := by omega
    rw [he, zero_mul]
    exact Nat.zero_le _
  · rw [div_le_iff₀ (by exact_mod_cast hpos)] at hr
    have hreal : (e : ℝ) * Q ≤ 4 * g := by
      calc (e : ℝ) * Q ≤ 4 * (Q : ℝ)⁻¹ * g * Q := by
            push_cast [hQ] at hr ⊢
            exact mul_le_mul_of_nonneg_right hr (by positivity)
        _ = 4 * g := by
            rw [mul_right_comm (4 * (Q : ℝ)⁻¹), mul_assoc 4, inv_mul_cancel₀ hKpos.ne', mul_one]
    exact_mod_cast hreal

/-- Count form of `minus_prescription_le`. -/
theorem minus_prescription_card_raw_le [Finite K] (E₁ E₂ : Matrix (Fin d) (Fin d) K)
    {P₁ P₂ : Matrix (Fin N) (Fin d) K} {X₁ X₂ : Matrix (Fin N) (Fin h) K}
    (h₁ : PlusInj (P₁, X₁)) (h₂ : PlusInj (P₂, X₂))
    (hN : 2 * Nat.card K ^ (d + h) ≤ Nat.card K ^ (N - 2 * (d + h))) {t : Type*} [Fintype t]
    [DecidableEq t] (A : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) t K)
    (A' : Matrix t ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) K) (hA : A' * A = 1) (b : t → Fin N → K) :
    Nat.card {y : RawCompletions E₁ P₁ X₁ × RawCompletions E₂ P₂ X₂ //
        colComb A (Sum.elim (minusCols (y.1 : PlusFrame K d h N))
          (minusCols (y.2 : PlusFrame K d h N))) = b} *
        Nat.card K ^ ((N - 2 * (d + h)) * Fintype.card t) ≤
      4 * (Nat.card (RawCompletions E₁ P₁ X₁) * Nat.card (RawCompletions E₂ P₂ X₂)) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hr := minus_prescription_le E₁ E₂ h₁ h₂ hN A A' hA b
  set F := Nat.card {y : RawCompletions E₁ P₁ X₁ × RawCompletions E₂ P₂ X₂ //
    colComb A (Sum.elim (minusCols (y.1 : PlusFrame K d h N))
      (minusCols (y.2 : PlusFrame K d h N))) = b}
  set g := Nat.card (RawCompletions E₁ P₁ X₁) * Nat.card (RawCompletions E₂ P₂ X₂) with hg
  set Q := Nat.card K ^ ((N - 2 * (d + h)) * Fintype.card t) with hQ
  have hKpos : (0 : ℝ) < (Q : ℝ) := by
    have : 0 < Nat.card K := Nat.card_pos
    rw [hQ]
    positivity
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · have hFg : F ≤ g := by
      rw [hg, ← Nat.card_prod]
      exact Finite.card_subtype_le _
    have hF : F = 0 := by omega
    rw [hF, zero_mul]
    exact Nat.zero_le _
  · have hg' : ((Nat.card (RawCompletions E₁ P₁ X₁) : ℝ) * Nat.card (RawCompletions E₂ P₂ X₂)) =
        (g : ℝ) := by rw [hg, Nat.cast_mul]
    rw [hg', div_le_iff₀ (by exact_mod_cast hpos)] at hr
    have hreal : (F : ℝ) * Q ≤ 4 * g := by
      calc (F : ℝ) * Q ≤ 4 * (Q : ℝ)⁻¹ * g * Q := by
            push_cast [hQ] at hr ⊢
            exact mul_le_mul_of_nonneg_right hr (by positivity)
        _ = 4 * g := by
            rw [mul_right_comm (4 * (Q : ℝ)⁻¹), mul_assoc 4, inv_mul_cancel₀ hKpos.ne', mul_one]
    exact_mod_cast hreal

end CountForms

section Component

variable {K : Type*} [Field K] {d h N : ℕ}

/-- A plus frame `(P, X)` as the matrix `fromCols P X`. -/
def frameEquiv : PlusFrame K d h N ≃ Matrix (Fin N) (Fin d ⊕ Fin h) K where
  toFun a := Matrix.fromCols a.1 a.2
  invFun M := (M.toCols₁, M.toCols₂)
  left_inv a := by simp
  right_inv M := by simp

theorem plusInj_iff_matInj (a : PlusFrame K d h N) : PlusInj a ↔ MatInj (frameEquiv a) := by
  have e : (fun uv : (Fin d → K) × (Fin h → K) => a.1 *ᵥ uv.1 + a.2 *ᵥ uv.2) =
      (fun v => frameEquiv a *ᵥ v) ∘ (Equiv.sumArrowEquivProdArrow (Fin d) (Fin h) K).symm := by
    funext uv
    change _ = Matrix.fromCols a.1 a.2 *ᵥ Sum.elim uv.1 uv.2
    rw [Matrix.fromCols_mulVec_sumElim]
  unfold PlusInj MatInj
  rw [e, Equiv.injective_comp]

/-- The plus event of a component: prescribed images `B` of a nominal basis `A` of the joint plus
index of both endpoints. -/
def PlusEv {t : Type*} (A : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) t K)
    (B : Matrix (Fin N) t K) (a : PlusFrame K d h N × PlusFrame K d h N) : Prop :=
  Matrix.fromCols (frameEquiv a.1) (frameEquiv a.2) * A = B

/-- The minus event of a component: prescribed images `b` of a nominal basis `A` of the joint
minus index of both endpoints. -/
def MinusEv {t : Type*} (A : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) t K)
    (b : t → Fin N → K) (c : PlusFrame K d h N × PlusFrame K d h N) : Prop :=
  colComb A (Sum.elim (minusCols c.1) (minusCols c.2)) = b

/-- (lem:frame-images (c) at one component, both signs; Section 4): the raw frames of both endpoints
with prescribed plus images (nominal basis `A₊` of rank `|t₊|`) and prescribed minus images (nominal
basis `A₋` of rank `|t₋|`), times `|K| ^ (|t₊| N + (N - 2(d + h)) |t₋|)`, are at most `16` times all
raw frames of the component. -/
theorem component_prescription_le [Finite K] (E₁ E₂ : Matrix (Fin d) (Fin d) K)
    {tp tm : Type*} [Fintype tp] [DecidableEq tp] [Fintype tm] [DecidableEq tm]
    (Ap : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) tp K)
    (Ap' : Matrix tp ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) K) (hAp : Ap' * Ap = 1)
    (B : Matrix (Fin N) tp K) (Am : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) tm K)
    (Am' : Matrix tm ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) K) (hAm : Am' * Am = 1)
    (b : tm → Fin N → K) (hN : 2 * Nat.card K ^ (d + h) ≤ Nat.card K ^ (N - 2 * (d + h))) :
    Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
        (PlusFrame K d h N × PlusFrame K d h N) //
          IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2 ∧ PlusEv Ap B (z.1.1, z.2.1) ∧
            MinusEv Am b (z.1.2, z.2.2)} *
        Nat.card K ^ (Fintype.card tp * N + (N - 2 * (d + h)) * Fintype.card tm) ≤
      16 * Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
        (PlusFrame K d h N × PlusFrame K d h N) // IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2} := by
  classical
  have : Fintype K := Fintype.ofFinite K
  -- the raw law of the component is the sum over injective plus frames of the completions
  have card_component_eq_sum : ∀ S Q : PlusFrame K d h N × PlusFrame K d h N → Prop,
      Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
        (PlusFrame K d h N × PlusFrame K d h N) //
          IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2 ∧ S (z.1.1, z.2.1) ∧ Q (z.1.2, z.2.2)} =
      ∑ a ∈ Finset.univ.filter
          (fun a : PlusFrame K d h N × PlusFrame K d h N => PlusInj a.1 ∧ PlusInj a.2 ∧ S a),
        Nat.card {y : RawCompletions E₁ a.1.1 a.1.2 × RawCompletions E₂ a.2.1 a.2.2 //
          Q ((y.1 : PlusFrame K d h N), (y.2 : PlusFrame K d h N))} := by
    intro S Q
    let P : PlusFrame K d h N × PlusFrame K d h N → PlusFrame K d h N × PlusFrame K d h N →
        Prop :=
      fun a c => IsRawPair E₁ (a.1, c.1) ∧ IsRawPair E₂ (a.2, c.2) ∧ S a ∧ Q c
    have h1 : Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
        (PlusFrame K d h N × PlusFrame K d h N) //
          IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2 ∧ S (z.1.1, z.2.1) ∧ Q (z.1.2, z.2.2)} =
        Nat.card (Σ a, {c // P a c}) :=
      Nat.card_congr (((Equiv.prodProdProdComm _ _ _ _).subtypeEquiv
        (q := fun w => P w.1 w.2) fun _ => Iff.rfl).trans (Equiv.subtypeProdEquivSigmaSubtype P))
    rw [h1, Nat.card_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · exact Nat.card_congr
        { toFun := fun c => ⟨(⟨c.1.1, c.2.1⟩, ⟨c.1.2, c.2.2.1⟩), c.2.2.2.2⟩
          invFun := fun y => ⟨((y.1.1 : PlusFrame K d h N), (y.1.2 : PlusFrame K d h N)),
            y.1.1.2, y.1.2.2, ha.2.2, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨c, hc1, hc2, hS, -⟩
      exact ha ⟨hc1.plus_inj, hc2.plus_inj, hS⟩
  have card_component_total :
      Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
        (PlusFrame K d h N × PlusFrame K d h N) // IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2} =
      ∑ a ∈ Finset.univ.filter
          (fun a : PlusFrame K d h N × PlusFrame K d h N => PlusInj a.1 ∧ PlusInj a.2),
        Nat.card (RawCompletions E₁ a.1.1 a.1.2) * Nat.card (RawCompletions E₂ a.2.1 a.2.2) := by
    have h1 : Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
        (PlusFrame K d h N × PlusFrame K d h N) // IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2} =
        Nat.card {z : (PlusFrame K d h N × PlusFrame K d h N) ×
          (PlusFrame K d h N × PlusFrame K d h N) //
            IsRawPair E₁ z.1 ∧ IsRawPair E₂ z.2 ∧ (fun _ => True) (z.1.1, z.2.1) ∧
              (fun _ => True) (z.1.2, z.2.2)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [h1, card_component_eq_sum (fun _ => True) (fun _ => True)]
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_prod]
  rw [card_component_eq_sum (PlusEv Ap B) (MinusEv Am b), card_component_total, pow_add]
  set f : PlusFrame K d h N × PlusFrame K d h N → ℕ := fun a =>
    Nat.card (RawCompletions E₁ a.1.1 a.1.2) * Nat.card (RawCompletions E₂ a.2.1 a.2.2) with hf
  set I := Finset.univ.filter
    (fun a : PlusFrame K d h N × PlusFrame K d h N => PlusInj a.1 ∧ PlusInj a.2) with hI
  set SA := Finset.univ.filter
    (fun a : PlusFrame K d h N × PlusFrame K d h N => PlusInj a.1 ∧ PlusInj a.2 ∧ PlusEv Ap B a)
    with hSA
  set Qp := Nat.card K ^ (Fintype.card tp * N)
  set Qm := Nat.card K ^ ((N - 2 * (d + h)) * Fintype.card tm)
  -- the minus prescription on each fibre
  have hminus : (∑ a ∈ SA, Nat.card {y : RawCompletions E₁ a.1.1 a.1.2 ×
      RawCompletions E₂ a.2.1 a.2.2 //
        MinusEv Am b ((y.1 : PlusFrame K d h N), (y.2 : PlusFrame K d h N))}) * Qm ≤
      4 * ∑ a ∈ SA, f a := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    simp only [hSA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact minus_prescription_card_raw_le E₁ E₂ (P₁ := a.1.1) (X₁ := a.1.2) (P₂ := a.2.1)
      (X₂ := a.2.2) ha.1 ha.2.1 hN Am Am' hAm b
  -- the plus prescription
  have hk : Fintype.card (Fin d ⊕ Fin h) = d + h := by simp
  have hNp : 2 * Nat.card K ^ Fintype.card (Fin d ⊕ Fin h) ≤ Nat.card K ^ N := by
    rw [hk]
    exact hN.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le _ _))
  have hplus : SA.card * Qp ≤ 4 * I.card := by
    have hp := plus_prescription_card_le (N := N) Ap Ap' hAp B hNp
    have eSA : SA.card = Nat.card {Z : Matrix (Fin N) (Fin d ⊕ Fin h) K ×
        Matrix (Fin N) (Fin d ⊕ Fin h) K //
          MatInj Z.1 ∧ MatInj Z.2 ∧ Matrix.fromCols Z.1 Z.2 * Ap = B} := by
      rw [hSA, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ((frameEquiv.prodCongr frameEquiv).subtypeEquiv fun a => by
        rw [plusInj_iff_matInj, plusInj_iff_matInj]
        rfl)
    have eI : I.card = Nat.card {Z : Matrix (Fin N) (Fin d ⊕ Fin h) K ×
        Matrix (Fin N) (Fin d ⊕ Fin h) K // MatInj Z.1 ∧ MatInj Z.2} := by
      rw [hI, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ((frameEquiv.prodCongr frameEquiv).subtypeEquiv fun a => by
        rw [plusInj_iff_matInj, plusInj_iff_matInj]
        rfl)
    rw [eSA, eI]
    exact hp
  -- the completion counts are constant on injective plus frames
  have hsub : SA ⊆ I := fun a ha => by
    simp only [hSA, hI, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  have hconst : ∀ a ∈ I, ∀ a' ∈ I, f a = f a' := fun a ha a' ha' => by
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
    simp only [hf]
    rw [card_rawFrame_eq E₁ ha.1 ha'.1, card_rawFrame_eq E₂ ha.2 ha'.2]
  have hcard := sum_mul_card_of_const SA I f hsub hconst
  have hSQ : (∑ a ∈ SA, f a) * Qp ≤ 4 * ∑ a ∈ I, f a := by
    rcases Nat.eq_zero_or_pos I.card with h0 | hpos
    · have hSA0 : SA = ∅ := by
        rw [Finset.card_eq_zero] at h0
        exact Finset.subset_empty.mp (h0 ▸ hsub)
      rw [hSA0, Finset.sum_empty, zero_mul]
      exact Nat.zero_le _
    · refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc (∑ a ∈ SA, f a) * Qp * I.card = SA.card * Qp * ∑ a ∈ I, f a := by
            rw [mul_right_comm, hcard]
            ring
        _ ≤ 4 * I.card * ∑ a ∈ I, f a := Nat.mul_le_mul_right _ hplus
        _ = 4 * (∑ a ∈ I, f a) * I.card := by ring
  calc (∑ a ∈ SA, Nat.card {y : RawCompletions E₁ a.1.1 a.1.2 ×
      RawCompletions E₂ a.2.1 a.2.2 //
        MinusEv Am b ((y.1 : PlusFrame K d h N), (y.2 : PlusFrame K d h N))}) * (Qp * Qm)
      = (∑ a ∈ SA, Nat.card {y : RawCompletions E₁ a.1.1 a.1.2 ×
          RawCompletions E₂ a.2.1 a.2.2 //
            MinusEv Am b ((y.1 : PlusFrame K d h N), (y.2 : PlusFrame K d h N))}) * Qm * Qp := by
        ring
    _ ≤ 4 * (∑ a ∈ SA, f a) * Qp := Nat.mul_le_mul_right _ hminus
    _ = 4 * ((∑ a ∈ SA, f a) * Qp) := by ring
    _ ≤ 4 * (4 * ∑ a ∈ I, f a) := Nat.mul_le_mul_left _ hSQ
    _ = 16 * ∑ a ∈ I, f a := by ring

/-- Satisfiability witness of the hypotheses of `component_prescription_le` (regression guard, one
fixed instance): over `ZMod 2` with `d = 0`, `h = 1`, `N = 4`, the identity bases of both signs
have left inverses and `2 · 2 ^ 1 ≤ 2 ^ (4 - 2)`; the injective plus frame of
`minus_prescription_witness` makes the raw law of the component nonempty. -/
theorem component_prescription_witness :
    (1 : Matrix ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1)) ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1))
        (ZMod 2)) * 1 = 1 ∧
      2 * Nat.card (ZMod 2) ^ (0 + 1) ≤ Nat.card (ZMod 2) ^ (4 - 2 * (0 + 1)) :=
  minus_prescription_witness.2

end Component

end HadwigerAndPlane
