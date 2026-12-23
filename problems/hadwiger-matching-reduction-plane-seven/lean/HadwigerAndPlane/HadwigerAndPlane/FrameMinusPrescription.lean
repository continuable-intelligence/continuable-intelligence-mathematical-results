import Mathlib
import HadwigerAndPlane.FrameMinusLaw

set_option autoImplicit false

/-!
# The minus prescription given the plus frames

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:frame-images (c), minus part, and (a) (Section 4):
condition on all plus frames; at a component let `S` be the span of both endpoints' plus columns,
`dim S ≤ 2(d + h)`; every minus column is affine with a translation space containing `S^⊥`;
prescribed minus images of a rank-`t₋` tuple have probability at most `2 ^ (-(N - 2(d + h)) t₋)`,
and the conditioning on minus injectivity costs a bounded factor. Definitions and proofs are ours,
from mathlib alone; the Lean code of the claim is not used.

* `minus_prescription_card_le`: on the affine completions of both endpoints, the tuples with
  prescribed images of a nominal basis `A` (left inverse `A'`), times `|W| ^ |t|`, are at most all
  completions, for every `W` inside both annihilators.
* `minus_prescription_le`: on the raw completions of two injective plus frames, the prescribed minus
  images have probability at most `4 |K| ^ (-(N - 2(d + h)) |t|)`.

The hypothesis `2 |K| ^ (d + h) ≤ |K| ^ (N - 2(d + h))` is ours (the paper's "for large N"); its
witness is `minus_prescription_witness` (regression guard), with injective plus frames and a
nominal basis with a left inverse.
-/

namespace HadwigerAndPlane

open Matrix Module

section MinusPrescription

variable {K : Type*} [Field K] {d h N : ℕ}

/-- One tuple of `W`-columns on the joint index `k ⊕ k` translates the minus columns of both
endpoints. -/
def jointShift (W : Submodule K (Fin N → K)) :
    ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h) → W) →+ PlusFrame K d h N × PlusFrame K d h N where
  toFun v := (colsToPair W (v ∘ Sum.inl), colsToPair W (v ∘ Sum.inr))
  map_zero' := Prod.ext (map_zero (colsToPair W)) (map_zero (colsToPair W))
  map_add' v v' := Prod.ext (map_add (colsToPair W) (v ∘ Sum.inl) (v' ∘ Sum.inl))
    (map_add (colsToPair W) (v ∘ Sum.inr) (v' ∘ Sum.inr))

theorem minusCols_jointShift (W : Submodule K (Fin N → K))
    (x : PlusFrame K d h N × PlusFrame K d h N) (v : (Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h) → W) :
    Sum.elim (minusCols (x + jointShift W v).1) (minusCols (x + jointShift W v).2) =
      Sum.elim (minusCols x.1) (minusCols x.2) + fun i => (v i : Fin N → K) := by
  have h1 : (x + jointShift W v).1 = x.1 + colsToPair W (v ∘ Sum.inl) := rfl
  have h2 : (x + jointShift W v).2 = x.2 + colsToPair W (v ∘ Sum.inr) := rfl
  rw [h1, h2, minusCols_add_colsToPair, minusCols_add_colsToPair]
  funext i
  cases i <;> rfl

/-- (lem:frame-images (c), minus part, Section 4): for `W` inside the annihilators of both plus
frames and a nominal basis `A` of the joint minus index with a left inverse, the affine completions
of both endpoints with prescribed minus images `b`, times `|W| ^ |t|`, are at most all affine
completions. -/
theorem minus_prescription_card_le [Finite K] (E₁ E₂ : Matrix (Fin d) (Fin d) K)
    {P₁ P₂ : Matrix (Fin N) (Fin d) K} {X₁ X₂ : Matrix (Fin N) (Fin h) K}
    (W : Submodule K (Fin N → K)) (hW₁ : ∀ w ∈ W, P₁ᵀ *ᵥ w = 0 ∧ X₁ᵀ *ᵥ w = 0)
    (hW₂ : ∀ w ∈ W, P₂ᵀ *ᵥ w = 0 ∧ X₂ᵀ *ᵥ w = 0) {t : Type*} [Fintype t] [DecidableEq t]
    (A : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) t K)
    (A' : Matrix t ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) K) (hA : A' * A = 1) (b : t → Fin N → K) :
    Nat.card {y : (MinusSet E₁ P₁ X₁ ×ˢ MinusSet E₂ P₂ X₂ :
        Set (PlusFrame K d h N × PlusFrame K d h N)) //
          colComb A (Sum.elim (minusCols (y : PlusFrame K d h N × PlusFrame K d h N).1)
            (minusCols (y : PlusFrame K d h N × PlusFrame K d h N).2)) = b} *
        Nat.card W ^ Fintype.card t ≤
      Nat.card (MinusSet E₁ P₁ X₁ ×ˢ MinusSet E₂ P₂ X₂ :
        Set (PlusFrame K d h N × PlusFrame K d h N)) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hfib : ∀ x ∈ (MinusSet E₁ P₁ X₁ ×ˢ MinusSet E₂ P₂ X₂ :
      Set (PlusFrame K d h N × PlusFrame K d h N)),
      Nat.card {v : (Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h) → W //
        colComb A (Sum.elim (minusCols (x + jointShift W v).1)
          (minusCols (x + jointShift W v).2)) = b} * Nat.card W ^ Fintype.card t ≤
        1 * Nat.card ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h) → W) := by
    intro x _
    have e : {v : (Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h) → W //
        colComb A (Sum.elim (minusCols (x + jointShift W v).1)
          (minusCols (x + jointShift W v).2)) = b} ≃
        {c : (Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h) → W //
          colComb A (Sum.elim (minusCols x.1) (minusCols x.2) + fun i => (c i : Fin N → K)) = b} :=
      Equiv.subtypeEquivRight fun v => by rw [minusCols_jointShift]
    rw [Nat.card_congr e, one_mul, Nat.card_fun,
      Nat.card_eq_fintype_card (α := (Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h))]
    exact card_colComb_fiber_le W A A' hA _ b
  have key := card_filter_mul_le_of_translate (jointShift W)
    (MinusSet E₁ P₁ X₁ ×ˢ MinusSet E₂ P₂ X₂ : Set (PlusFrame K d h N × PlusFrame K d h N))
    (fun x hx v => ⟨minusSet_add E₁ W hW₁ _ hx.1 _, minusSet_add E₂ W hW₂ _ hx.2 _⟩)
    (fun y => colComb A (Sum.elim (minusCols y.1) (minusCols y.2)) = b)
    (Nat.card W ^ Fintype.card t) 1 hfib
  rw [one_mul] at key
  exact key

/-- The span of both endpoints' plus columns (Section 4). -/
def plusSpan (P₁ P₂ : Matrix (Fin N) (Fin d) K) (X₁ X₂ : Matrix (Fin N) (Fin h) K) :
    Submodule K (Fin N → K) :=
  Submodule.span K (Set.range (Sum.elim (minusCols (P₁, X₁)) (minusCols (P₂, X₂))))

theorem finrank_plusSpan_le (P₁ P₂ : Matrix (Fin N) (Fin d) K) (X₁ X₂ : Matrix (Fin N) (Fin h) K) :
    finrank K (plusSpan P₁ P₂ X₁ X₂) ≤ 2 * (d + h) := by
  have h0 : finrank K (plusSpan P₁ P₂ X₁ X₂) ≤ Fintype.card ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) :=
    finrank_range_le_card (R := K) (Sum.elim (minusCols (P₁, X₁)) (minusCols (P₂, X₂)))
  simp only [Fintype.card_sum, Fintype.card_fin] at h0
  omega

theorem mem_plusSpan (P₁ P₂ : Matrix (Fin N) (Fin d) K) (X₁ X₂ : Matrix (Fin N) (Fin h) K)
    (i : (Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) :
    Sum.elim (minusCols (P₁, X₁)) (minusCols (P₂, X₂)) i ∈ plusSpan P₁ P₂ X₁ X₂ :=
  Submodule.subset_span (Set.mem_range_self i)

theorem transpose_mulVec_eq_zero_of_mem_dotPerp {S : Submodule K (Fin N → K)} {m : ℕ}
    (R : Matrix (Fin N) (Fin m) K) (hR : ∀ a, (fun j => R j a) ∈ S) {w : Fin N → K}
    (hw : w ∈ dotPerp S) : Rᵀ *ᵥ w = 0 := by
  funext a
  have h0 := mem_dotPerp.mp hw _ (hR a)
  change (fun j => R j a) ⬝ᵥ w = 0
  rw [dotProduct_comm]
  exact h0

theorem dotPerp_plusSpan_left (P₁ P₂ : Matrix (Fin N) (Fin d) K)
    (X₁ X₂ : Matrix (Fin N) (Fin h) K) :
    ∀ w ∈ dotPerp (plusSpan P₁ P₂ X₁ X₂), P₁ᵀ *ᵥ w = 0 ∧ X₁ᵀ *ᵥ w = 0 := fun _ hw =>
  ⟨transpose_mulVec_eq_zero_of_mem_dotPerp P₁
      (fun a => mem_plusSpan P₁ P₂ X₁ X₂ (Sum.inl (Sum.inl a))) hw,
    transpose_mulVec_eq_zero_of_mem_dotPerp X₁
      (fun b => mem_plusSpan P₁ P₂ X₁ X₂ (Sum.inl (Sum.inr b))) hw⟩

theorem dotPerp_plusSpan_right (P₁ P₂ : Matrix (Fin N) (Fin d) K)
    (X₁ X₂ : Matrix (Fin N) (Fin h) K) :
    ∀ w ∈ dotPerp (plusSpan P₁ P₂ X₁ X₂), P₂ᵀ *ᵥ w = 0 ∧ X₂ᵀ *ᵥ w = 0 := fun _ hw =>
  ⟨transpose_mulVec_eq_zero_of_mem_dotPerp P₂
      (fun a => mem_plusSpan P₁ P₂ X₁ X₂ (Sum.inr (Sum.inl a))) hw,
    transpose_mulVec_eq_zero_of_mem_dotPerp X₂
      (fun b => mem_plusSpan P₁ P₂ X₁ X₂ (Sum.inr (Sum.inr b))) hw⟩

theorem rawCompletions_subset_minusSet (E : Matrix (Fin d) (Fin d) K) (P : Matrix (Fin N) (Fin d) K)
    (X : Matrix (Fin N) (Fin h) K) : RawCompletions E P X ⊆ MinusSet E P X :=
  fun _ hy => ⟨hy.gram, hy.chan_left, hy.chan_right⟩

/-- (lem:frame-images (c), minus part, with (a); Section 4): given two injective plus frames, on the
raw completions of both endpoints the prescribed images `b` of a nominal basis `A` of the joint
minus index have probability at most `4 |K| ^ (-(N - 2(d + h)) |t|)` (`W = S^⊥`, `S` the span of the
plus columns). -/
theorem minus_prescription_le [Finite K] (E₁ E₂ : Matrix (Fin d) (Fin d) K)
    {P₁ P₂ : Matrix (Fin N) (Fin d) K} {X₁ X₂ : Matrix (Fin N) (Fin h) K}
    (h₁ : PlusInj (P₁, X₁)) (h₂ : PlusInj (P₂, X₂))
    (hN : 2 * Nat.card K ^ (d + h) ≤ Nat.card K ^ (N - 2 * (d + h))) {t : Type*} [Fintype t]
    [DecidableEq t] (A : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) t K)
    (A' : Matrix t ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) K) (hA : A' * A = 1) (b : t → Fin N → K) :
    (Nat.card {y : RawCompletions E₁ P₁ X₁ × RawCompletions E₂ P₂ X₂ //
        colComb A (Sum.elim (minusCols (y.1 : PlusFrame K d h N))
          (minusCols (y.2 : PlusFrame K d h N))) = b} : ℝ) /
        (Nat.card (RawCompletions E₁ P₁ X₁) * Nat.card (RawCompletions E₂ P₂ X₂)) ≤
      4 * ((Nat.card K : ℝ) ^ ((N - 2 * (d + h)) * Fintype.card t))⁻¹ := by
  classical
  have : Fintype K := Fintype.ofFinite K
  set W := dotPerp (plusSpan P₁ P₂ X₁ X₂) with hWdef
  have hW₁ := dotPerp_plusSpan_left P₁ P₂ X₁ X₂
  have hW₂ := dotPerp_plusSpan_right P₁ P₂ X₁ X₂
  have hWc : Nat.card K ^ (N - 2 * (d + h)) ≤ Nat.card W :=
    pow_le_natCard_dotPerp _ (finrank_plusSpan_le P₁ P₂ X₁ X₂)
  have core := minus_prescription_card_le E₁ E₂ W hW₁ hW₂ A A' hA b
  have hM₁ := minus_inj_factor E₁ h₁ W hW₁ (hN.trans hWc)
  have hM₂ := minus_inj_factor E₂ h₂ W hW₂ (hN.trans hWc)
  have hprod : Nat.card (MinusSet E₁ P₁ X₁ ×ˢ MinusSet E₂ P₂ X₂ :
      Set (PlusFrame K d h N × PlusFrame K d h N)) =
        Nat.card (MinusSet E₁ P₁ X₁) * Nat.card (MinusSet E₂ P₂ X₂) := by
    rw [Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
  set R₁ := Nat.card (RawCompletions E₁ P₁ X₁)
  set R₂ := Nat.card (RawCompletions E₂ P₂ X₂)
  set F := Nat.card {y : RawCompletions E₁ P₁ X₁ × RawCompletions E₂ P₂ X₂ //
    colComb A (Sum.elim (minusCols (y.1 : PlusFrame K d h N))
      (minusCols (y.2 : PlusFrame K d h N))) = b}
  have hFM : F ≤ Nat.card {y : (MinusSet E₁ P₁ X₁ ×ˢ MinusSet E₂ P₂ X₂ :
      Set (PlusFrame K d h N × PlusFrame K d h N)) //
        colComb A (Sum.elim (minusCols (y : PlusFrame K d h N × PlusFrame K d h N).1)
          (minusCols (y : PlusFrame K d h N × PlusFrame K d h N).2)) = b} := by
    refine Nat.card_le_card_of_injective (fun y => ⟨⟨((y.1.1 : PlusFrame K d h N),
        (y.1.2 : PlusFrame K d h N)), rawCompletions_subset_minusSet E₁ P₁ X₁ y.1.1.2,
        rawCompletions_subset_minusSet E₂ P₂ X₂ y.1.2.2⟩, y.2⟩) fun y y' hyy => ?_
    have hv := congrArg (fun z => (z.1 : PlusFrame K d h N × PlusFrame K d h N)) hyy
    simp only [Prod.mk.injEq] at hv
    exact Subtype.ext (Prod.ext (Subtype.ext hv.1) (Subtype.ext hv.2))
  have hnat : F * Nat.card K ^ ((N - 2 * (d + h)) * Fintype.card t) ≤ 4 * (R₁ * R₂) := by
    calc F * Nat.card K ^ ((N - 2 * (d + h)) * Fintype.card t)
        ≤ F * Nat.card W ^ Fintype.card t := by
          rw [pow_mul]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWc _)
      _ ≤ _ * Nat.card W ^ Fintype.card t := Nat.mul_le_mul_right _ hFM
      _ ≤ _ := core
      _ = Nat.card (MinusSet E₁ P₁ X₁) * Nat.card (MinusSet E₂ P₂ X₂) := hprod
      _ ≤ (2 * R₁) * (2 * R₂) := Nat.mul_le_mul hM₁ hM₂
      _ = 4 * (R₁ * R₂) := by ring
  have hKpos : (0 : ℝ) < (Nat.card K : ℝ) ^ ((N - 2 * (d + h)) * Fintype.card t) := by
    have : 0 < Nat.card K := Nat.card_pos
    positivity
  rcases Nat.eq_zero_or_pos (R₁ * R₂) with h0 | hpos
  · rw [← Nat.cast_mul, h0, Nat.cast_zero, div_zero]
    positivity
  have hreal : (F : ℝ) * (Nat.card K : ℝ) ^ ((N - 2 * (d + h)) * Fintype.card t) ≤
      4 * ((R₁ : ℝ) * R₂) := by exact_mod_cast hnat
  rw [div_le_iff₀ (by rw [← Nat.cast_mul]; exact_mod_cast hpos), mul_comm 4, mul_assoc,
    ← div_eq_inv_mul, le_div_iff₀ hKpos]
  linarith

/-- Satisfiability witness of the hypotheses of `minus_prescription_le` (regression guard, one
fixed instance): over `ZMod 2` with `d = 0`, `h = 1`, `N = 4`, the first unit column is an
injective plus frame, the identity basis has a left inverse, and `2 · 2 ^ 1 ≤ 2 ^ (4 - 2)`. -/
theorem minus_prescription_witness :
    PlusInj ((0 : Matrix (Fin 4) (Fin 0) (ZMod 2)),
        (Matrix.of fun (j : Fin 4) (_ : Fin 1) => if j = 0 then (1 : ZMod 2) else 0)) ∧
      (1 : Matrix ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1)) ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1))
        (ZMod 2)) * 1 = 1 ∧
      2 * Nat.card (ZMod 2) ^ (0 + 1) ≤ Nat.card (ZMod 2) ^ (4 - 2 * (0 + 1)) := by
  refine ⟨?_, Matrix.one_mul 1, ?_⟩
  · rintro ⟨u, v⟩ ⟨u', v'⟩ huv
    have h0 : v 0 = v' 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun huv 0
    refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h0
  · rw [Nat.card_zmod]
    norm_num

end MinusPrescription

end HadwigerAndPlane
