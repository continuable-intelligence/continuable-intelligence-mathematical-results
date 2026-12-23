import Mathlib
import HadwigerAndPlane.FramePlus
import HadwigerAndPlane.FrameAnnihilator

set_option autoImplicit false

/-!
# Averaging over translations and the minus injectivity factor

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:frame-images (a) and (c) (Section 4): every minus
column is uniform on an affine space containing the common translation space `ann(im [P, X])`;
splitting off the translation part and conditioning on the rest, a union over nonzero coefficient
vectors bounds the dependent tuples. Definitions and proofs are ours, from mathlib alone; the Lean
code of the claim is not used.

* `card_filter_mul_le_of_translate`: a fibre bound over every translate `x + ι V` gives the same
  bound on a translation-stable finite set (double count of `(x, v) ↦ (x + ι v, v)`).
* `MinusSet E P X`: the completions without minus injectivity; `minusSet_add`: it is stable under
  columns from any `W ⊆ ann(im [P, X])`.
* `minus_inj_factor`: given an injective plus frame and `2 |K| ^ (d + h) ≤ |W|`,
  `|MinusSet E P X| ≤ 2 |RawCompletions E P X|`.

The hypotheses on `W` are ours (the paper takes `W = ann(im [P, X])` and large `N`); their
witness is `minus_inj_factor_witness` (regression guard).
-/

namespace HadwigerAndPlane

open Matrix

section Averaging

/-- (averaging over a translation group; Section 4: "split off an independent uniform S^⊥-part of
each column and condition on the remaining parts"): if `Ω` is stable under the translations `ι v`
and every translate fibre satisfies the bound, so does `Ω`. -/
theorem card_filter_mul_le_of_translate {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Finite V]
    (ι : V →+ G) (Ω : Set G) [Finite Ω] (hΩ : ∀ x ∈ Ω, ∀ v, x + ι v ∈ Ω) (p : G → Prop)
    (D C : ℕ) (h : ∀ x ∈ Ω, Nat.card {v : V // p (x + ι v)} * D ≤ C * Nat.card V) :
    Nat.card {y : Ω // p y} * D ≤ C * Nat.card Ω := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype Ω := Fintype.ofFinite Ω
  have hV : 0 < Nat.card V := Nat.card_pos
  let e : {q : Ω × V // p ((q.1 : G) + ι q.2)} ≃ {y : Ω // p y} × V :=
    { toFun := fun q => (⟨⟨(q.1.1 : G) + ι q.1.2, hΩ _ q.1.1.2 _⟩, q.2⟩, q.1.2)
      invFun := fun r => ⟨(⟨(r.1.1 : G) - ι r.2, by
          have := hΩ _ r.1.1.2 (-r.2)
          rwa [map_neg, ← sub_eq_add_neg] at this⟩, r.2), by simpa using r.1.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (Subtype.ext (by simp)) rfl)
      right_inv := fun r => Prod.ext (Subtype.ext (Subtype.ext (by simp))) rfl }
  have hsum : Nat.card {q : Ω × V // p ((q.1 : G) + ι q.2)} =
      ∑ x : Ω, Nat.card {v : V // p ((x : G) + ι v)} := by
    rw [Nat.card_congr
      (Equiv.subtypeProdEquivSigmaSubtype fun (x : Ω) (v : V) => p ((x : G) + ι v)), Nat.card_sigma]
  have key : Nat.card {y : Ω // p y} * D * Nat.card V ≤ C * Nat.card Ω * Nat.card V := by
    calc Nat.card {y : Ω // p y} * D * Nat.card V
        = Nat.card {q : Ω × V // p ((q.1 : G) + ι q.2)} * D := by
          rw [Nat.card_congr e, Nat.card_prod]
          ring
      _ = ∑ x : Ω, Nat.card {v : V // p ((x : G) + ι v)} * D := by rw [hsum, Finset.sum_mul]
      _ ≤ ∑ _x : Ω, C * Nat.card V := Finset.sum_le_sum fun x _ => h x x.2
      _ = C * Nat.card Ω * Nat.card V := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
          ring
  exact Nat.le_of_mul_le_mul_right key hV

end Averaging

section MinusFactor

variable {K : Type*} [Field K] {d h N : ℕ}

/-- Completions of a plus frame without minus injectivity (the affine column spaces of
eq:raw-frame-law). -/
def MinusSet (E : Matrix (Fin d) (Fin d) K) (P : Matrix (Fin N) (Fin d) K)
    (X : Matrix (Fin N) (Fin h) K) : Set (Matrix (Fin N) (Fin d) K × Matrix (Fin N) (Fin h) K) :=
  {QY | Pᵀ * QY.1 = E ∧ Xᵀ * QY.1 = 0 ∧ Pᵀ * QY.2 = 0}

/-- The minus columns of `(Q, Y)`, indexed by `Fin d ⊕ Fin h`. -/
def minusCols (QY : Matrix (Fin N) (Fin d) K × Matrix (Fin N) (Fin h) K) :
    Fin d ⊕ Fin h → Fin N → K :=
  Sum.elim (fun a j => QY.1 j a) (fun b j => QY.2 j b)

/-- A tuple of columns in `W` as a pair of matrices. -/
def colsToPair (W : Submodule K (Fin N → K)) :
    (Fin d ⊕ Fin h → W) →+ (Matrix (Fin N) (Fin d) K × Matrix (Fin N) (Fin h) K) where
  toFun v := (Matrix.of fun j a => (v (Sum.inl a) : Fin N → K) j,
    Matrix.of fun j b => (v (Sum.inr b) : Fin N → K) j)
  map_zero' := by
    ext <;> simp
  map_add' v v' := by
    ext <;> simp

theorem minusCols_add_colsToPair (W : Submodule K (Fin N → K))
    (QY : Matrix (Fin N) (Fin d) K × Matrix (Fin N) (Fin h) K) (v : Fin d ⊕ Fin h → W) :
    minusCols (QY + colsToPair W v) = minusCols QY + fun i => (v i : Fin N → K) := by
  funext i j
  cases i <;> simp [minusCols, colsToPair]

theorem mulVec_add_mulVec_eq_sum (Q : Matrix (Fin N) (Fin d) K) (Y : Matrix (Fin N) (Fin h) K)
    (u : Fin d → K) (v : Fin h → K) :
    Q *ᵥ u + Y *ᵥ v = ∑ i, Sum.elim u v i • minusCols (Q, Y) i := by
  rw [Fintype.sum_sum_type, ← sum_smul_col Q u, ← sum_smul_col Y v]
  rfl

theorem not_minusInj_iff (Q : Matrix (Fin N) (Fin d) K) (Y : Matrix (Fin N) (Fin h) K) :
    ¬ Function.Injective (fun uv : (Fin d → K) × (Fin h → K) => Q *ᵥ uv.1 + Y *ᵥ uv.2) ↔
      ∃ a : Fin d ⊕ Fin h → K, a ≠ 0 ∧ ∑ i, a i • minusCols (Q, Y) i = 0 := by
  have e : (⇑(plusMap Q Y)) = fun uv : (Fin d → K) × (Fin h → K) => Q *ᵥ uv.1 + Y *ᵥ uv.2 :=
    funext (plusMap_apply Q Y)
  rw [← e, injective_iff_map_eq_zero]
  constructor
  · intro hn
    simp only [not_forall] at hn
    obtain ⟨uv, h0, hne⟩ := hn
    refine ⟨Sum.elim uv.1 uv.2, fun hz => hne ?_, ?_⟩
    · exact Prod.ext (funext fun i => congrFun hz (Sum.inl i))
        (funext fun i => congrFun hz (Sum.inr i))
    · rw [← mulVec_add_mulVec_eq_sum, ← plusMap_apply]
      exact h0
  · rintro ⟨a, ha, hs⟩ hall
    apply ha
    have h0 := hall (a ∘ Sum.inl, a ∘ Sum.inr) (by
      rw [plusMap_apply, mulVec_add_mulVec_eq_sum, Sum.elim_comp_inl_inr]
      exact hs)
    funext i
    cases i with
    | inl i => exact congrFun (congrArg Prod.fst h0) i
    | inr i => exact congrFun (congrArg Prod.snd h0) i

theorem mul_of_cols_eq_zero (W : Submodule K (Fin N → K)) {m : ℕ} (R : Matrix (Fin N) (Fin m) K)
    (hW : ∀ w ∈ W, Rᵀ *ᵥ w = 0) {n : Type*} (v : n → W) :
    Rᵀ * Matrix.of (fun j a => (v a : Fin N → K) j) = 0 := by
  ext i a
  have := congrFun (hW _ (v a).2) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

theorem minusSet_add (E : Matrix (Fin d) (Fin d) K) {P : Matrix (Fin N) (Fin d) K}
    {X : Matrix (Fin N) (Fin h) K} (W : Submodule K (Fin N → K))
    (hW : ∀ w ∈ W, Pᵀ *ᵥ w = 0 ∧ Xᵀ *ᵥ w = 0) :
    ∀ x ∈ MinusSet E P X, ∀ v, x + colsToPair W v ∈ MinusSet E P X := by
  rintro x ⟨h1, h2, h3⟩ v
  refine ⟨?_, ?_, ?_⟩
  · change Pᵀ * (x.1 + Matrix.of fun j a => (v (Sum.inl a) : Fin N → K) j) = E
    rw [Matrix.mul_add, h1, mul_of_cols_eq_zero W P (fun w hw => (hW w hw).1), add_zero]
  · change Xᵀ * (x.1 + Matrix.of fun j a => (v (Sum.inl a) : Fin N → K) j) = 0
    rw [Matrix.mul_add, h2, mul_of_cols_eq_zero W X (fun w hw => (hW w hw).2), add_zero]
  · change Pᵀ * (x.2 + Matrix.of fun j b => (v (Sum.inr b) : Fin N → K) j) = 0
    rw [Matrix.mul_add, h3, mul_of_cols_eq_zero W P (fun w hw => (hW w hw).1), add_zero]

/-- (lem:frame-images (a), Section 4): given an injective plus frame and a translation space `W`
inside `ann(im [P, X])` with `2 |K| ^ (d + h) ≤ |W|`, at least half of the affine minus completions
are injective. -/
theorem minus_inj_factor [Finite K] (E : Matrix (Fin d) (Fin d) K) {P : Matrix (Fin N) (Fin d) K}
    {X : Matrix (Fin N) (Fin h) K} (hPX : PlusInj (P, X)) (W : Submodule K (Fin N → K))
    (hW : ∀ w ∈ W, Pᵀ *ᵥ w = 0 ∧ Xᵀ *ᵥ w = 0) (hcard : 2 * Nat.card K ^ (d + h) ≤ Nat.card W) :
    Nat.card (MinusSet E P X) ≤ 2 * Nat.card (RawCompletions E P X) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let p : Matrix (Fin N) (Fin d) K × Matrix (Fin N) (Fin h) K → Prop := fun y =>
    ¬ Function.Injective (fun uv : (Fin d → K) × (Fin h → K) => y.1 *ᵥ uv.1 + y.2 *ᵥ uv.2)
  have hk : Fintype.card (Fin d ⊕ Fin h) = d + h := by simp
  have havg := card_filter_mul_le_of_translate (colsToPair W) (MinusSet E P X)
    (minusSet_add E W hW) p (Nat.card W) (Nat.card K ^ (d + h) - 1) (fun x _ => by
      have hdep := card_dep_le W (minusCols x)
      rw [hk] at hdep
      have e : Nat.card {v : Fin d ⊕ Fin h → W // p (x + colsToPair W v)} =
          Nat.card {v : Fin d ⊕ Fin h → W // ColDep (minusCols x) v} := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
        change ¬ Function.Injective _ ↔ _
        rw [not_minusInj_iff]
        simp only [Prod.mk.eta, minusCols_add_colsToPair]
        rfl
      rw [e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d ⊕ Fin h), hk]
      exact hdep)
  have hsplit : Nat.card (MinusSet E P X) =
      Nat.card {y : MinusSet E P X // p y} + Nat.card {y : MinusSet E P X // ¬ p y} := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl fun y : MinusSet E P X => p y)]
  have hind : Nat.card {y : MinusSet E P X // ¬ p y} ≤ Nat.card (RawCompletions E P X) := by
    refine Nat.card_le_card_of_injective
      (fun y => ⟨y.1.1, ⟨hPX, not_not.mp y.2, y.1.2.1, y.1.2.2.1, y.1.2.2.2⟩⟩) fun y y' hyy => ?_
    have hv := congrArg Subtype.val hyy
    exact Subtype.ext (Subtype.ext hv)
  have hq : 1 ≤ Nat.card K ^ (d + h) := Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨q, hq'⟩ : ∃ q, Nat.card K ^ (d + h) = q + 1 := ⟨_, (Nat.sub_add_cancel hq).symm⟩
  rw [hq'] at havg hcard
  simp only [Nat.add_sub_cancel] at havg
  have h2 : 2 * Nat.card {y : MinusSet E P X // p y} ≤ Nat.card (MinusSet E P X) := by
    nlinarith
  omega

/-- Satisfiability witness of the hypotheses of `minus_inj_factor` (regression guard, one fixed
instance): over `ZMod 2` with `d = h = 0`, `N = 1` and `W = ⊤`. -/
theorem minus_inj_factor_witness :
    PlusInj ((0 : Matrix (Fin 1) (Fin 0) (ZMod 2)), (0 : Matrix (Fin 1) (Fin 0) (ZMod 2))) ∧
      (∀ w ∈ (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)),
        (0 : Matrix (Fin 1) (Fin 0) (ZMod 2))ᵀ *ᵥ w = 0 ∧
          (0 : Matrix (Fin 1) (Fin 0) (ZMod 2))ᵀ *ᵥ w = 0) ∧
      2 * Nat.card (ZMod 2) ^ (0 + 0) ≤ Nat.card (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) := by
  refine ⟨fun a b _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0),
    fun w _ => ⟨by simp, by simp⟩, ?_⟩
  rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    ZMod.card]
  simp

end MinusFactor

end HadwigerAndPlane
