import Mathlib
import HadwigerAndPlane.FrameTransport
import HadwigerAndPlane.FrameInjective
import HadwigerAndPlane.FrameImage

set_option autoImplicit false

/-!
# The plus marginal of the raw law and the plus prescription

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:frame-images (a) and (c) and their proofs (Section 4): the plus
frame is uniform among injective maps, and starting from independent uniform plus columns and then
imposing individual injectivity, the plus prescription costs at most a bounded factor times
`2 ^ (-t₊ N)`. Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is
not used.

* `card_rawFrame_plus_marginal`: for every event `S` on plus frames,
  `|raw frames with S| · |injective plus frames| = |injective plus frames with S| · |raw frames|`
  (raw frames are the sum over injective plus frames of their completions, all equinumerous by
  `card_rawFrame_eq`).
* `card_mat_le_two_inj`: when `2 |K| ^ |k| ≤ |K| ^ N`, at least half of the frame matrices are
  injective (`card_indep_ge` with `W = ⊤`, `c₀ = 0`).
* `plus_prescription_le`: two endpoints' plus frames, uniform on individually injective frames;
  prescribed images of a nominal basis of the joint direct sum have probability at most
  `4 |K| ^ (-|t| N)`.

The hypothesis `2 |K| ^ |k| ≤ |K| ^ N` is ours (the paper's "for all large n"); its witness is
`plus_prescription_witness` (regression guard), together with the left-inverse hypothesis.
-/

namespace HadwigerAndPlane

open Matrix

section PlusMarginal

variable {K : Type*} [Field K] {d h N : ℕ}

/-- A plus frame `(P, X)` at one component. -/
abbrev PlusFrame (K : Type*) (d h N : ℕ) := Matrix (Fin N) (Fin d) K × Matrix (Fin N) (Fin h) K

/-- Injectivity of the plus map `(u, v) ↦ P u + X v`. -/
def PlusInj (PX : PlusFrame K d h N) : Prop :=
  Function.Injective fun uv : (Fin d → K) × (Fin h → K) => PX.1 *ᵥ uv.1 + PX.2 *ᵥ uv.2

/-- A raw frame written as a pair (plus frame, completion). -/
def IsRawPair (E : Matrix (Fin d) (Fin d) K) (z : PlusFrame K d h N × PlusFrame K d h N) : Prop :=
  IsRawFrame E z.1.1 z.2.1 z.1.2 z.2.2

/-- Sums of a function that is constant on `I`, over `A ⊆ I`, scale with the cardinality. -/
theorem sum_mul_card_of_const {α : Type*} (A I : Finset α) (f : α → ℕ) (hA : A ⊆ I)
    (hf : ∀ a ∈ I, ∀ a' ∈ I, f a = f a') :
    (∑ a ∈ A, f a) * I.card = A.card * ∑ a ∈ I, f a := by
  rw [Finset.card_eq_sum_ones I, Finset.card_eq_sum_ones A, Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
  rw [mul_one, one_mul, hf a (hA ha) a' ha']

/-- (lem:frame-images (a), Section 4): the plus marginal of the uniform raw law is uniform on
injective plus frames, as an identity of counts for every event `S`. -/
theorem card_rawFrame_plus_marginal [Finite K] (E : Matrix (Fin d) (Fin d) K)
    (S : PlusFrame K d h N → Prop) :
    Nat.card {z : PlusFrame K d h N × PlusFrame K d h N // IsRawPair E z ∧ S z.1} *
        Nat.card {a : PlusFrame K d h N // PlusInj a} =
      Nat.card {a : PlusFrame K d h N // PlusInj a ∧ S a} *
        Nat.card {z : PlusFrame K d h N × PlusFrame K d h N // IsRawPair E z} := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have card_rawPair_filter : ∀ S : PlusFrame K d h N → Prop,
      Nat.card {z : PlusFrame K d h N × PlusFrame K d h N // IsRawPair E z ∧ S z.1} =
        ∑ a ∈ Finset.univ.filter (fun a => PlusInj a ∧ S a),
          Nat.card (RawCompletions E a.1 a.2) := by
    intro S
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b => IsRawPair E (a, b) ∧ S a),
      Nat.card_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by
        simp [IsRawPair, RawCompletions, ha.2])
    · rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨b, hR, hS⟩
      exact ha ⟨hR.plus_inj, hS⟩
  have hT : Nat.card {z : PlusFrame K d h N × PlusFrame K d h N // IsRawPair E z} =
      ∑ a ∈ Finset.univ.filter (fun a : PlusFrame K d h N => PlusInj a),
        Nat.card (RawCompletions E a.1 a.2) := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight fun z => (and_true (IsRawPair E z)).to_iff),
      card_rawPair_filter fun _ => True]
    simp only [and_true]
  rw [card_rawPair_filter S, hT, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine sum_mul_card_of_const _ _ _ (fun a ha => ?_) fun a ha a' ha' => ?_
  · simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  · simp only [Finset.mem_filter] at ha ha'
    exact card_rawFrame_eq E ha.2 ha'.2

end PlusMarginal

section PlusPrescription

variable {K : Type*} [Field K] {N : ℕ} {k : Type*} [Fintype k]

/-- Injectivity of a frame matrix. -/
def MatInj (Z : Matrix (Fin N) k K) : Prop := Function.Injective (Z *ᵥ ·)

theorem sum_smul_col (Z : Matrix (Fin N) k K) (a : k → K) :
    ∑ i, a i • (fun j => Z j i) = Z *ᵥ a := by
  funext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The columns of `Z` as a tuple in the top submodule. -/
def topCols (Z : Matrix (Fin N) k K) : k → (⊤ : Submodule K (Fin N → K)) :=
  fun i => ⟨fun j => Z j i, Submodule.mem_top⟩

theorem matInj_iff_not_colDep (Z : Matrix (Fin N) k K) :
    MatInj Z ↔ ¬ ColDep (0 : k → Fin N → K) (topCols Z) := by
  have hinj : MatInj Z ↔ ∀ a, Z *ᵥ a = 0 → a = 0 := injective_iff_map_eq_zero Z.mulVecLin
  rw [hinj]
  simp only [ColDep, topCols, Pi.zero_apply, zero_add, sum_smul_col, not_exists, not_and]
  constructor
  · intro h a ha h0
    exact ha (h a h0)
  · intro h a h0
    by_contra ha
    exact h a ha h0

/-- The frame matrices are the column tuples in the top submodule. -/
def matTopEquiv : Matrix (Fin N) k K ≃ (k → (⊤ : Submodule K (Fin N → K))) where
  toFun := topCols
  invFun w := Matrix.of fun j i => (w i : Fin N → K) j
  left_inv _ := rfl
  right_inv _ := rfl

/-- When `2 |K| ^ |k| ≤ |K| ^ N`, at least half of the frame matrices are injective (`card_indep_ge`
with `W = ⊤`, `c₀ = 0`; Section 4). -/
theorem card_mat_le_two_inj [Finite K] (hN : 2 * Nat.card K ^ Fintype.card k ≤ Nat.card K ^ N) :
    Nat.card (Matrix (Fin N) k K) ≤ 2 * Nat.card {Z : Matrix (Fin N) k K // MatInj Z} := by
  have htop : Nat.card (⊤ : Submodule K (Fin N → K)) = Nat.card K ^ N := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin]
  have h := card_indep_ge (⊤ : Submodule K (Fin N → K)) (0 : k → Fin N → K) (by rw [htop]; exact hN)
  have e : Nat.card {Z : Matrix (Fin N) k K // MatInj Z} =
      Nat.card {w : k → (⊤ : Submodule K (Fin N → K)) // ¬ ColDep (0 : k → Fin N → K) w} :=
    Nat.card_congr (matTopEquiv.subtypeEquiv fun Z => matInj_iff_not_colDep Z)
  rw [htop] at h
  rw [e, Nat.card_congr matTopEquiv, Nat.card_fun, htop, Nat.card_eq_fintype_card (α := k)]
  exact h

/-- Pairs of frame matrices are the matrices on the joint index `k ⊕ k`. -/
def pairColsEquiv : Matrix (Fin N) k K × Matrix (Fin N) k K ≃ Matrix (Fin N) (k ⊕ k) K where
  toFun Z := Matrix.fromCols Z.1 Z.2
  invFun M := (M.toCols₁, M.toCols₂)
  left_inv Z := by simp
  right_inv M := by simp

/-- (lem:frame-images (c), plus part, Section 4): two endpoints' plus frames, uniform on
individually injective frames; the images of a nominal basis `A` (left inverse `A'`) of the joint
direct sum equal prescribed vectors `B` with probability at most `4 |K| ^ (-|t| N)`. -/
theorem plus_prescription_le [Finite K] {t : Type*} [Fintype t] [DecidableEq t]
    (A : Matrix (k ⊕ k) t K) (A' : Matrix t (k ⊕ k) K) (hA : A' * A = 1) (B : Matrix (Fin N) t K)
    (hN : 2 * Nat.card K ^ Fintype.card k ≤ Nat.card K ^ N) :
    (Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K //
        MatInj Z.1 ∧ MatInj Z.2 ∧ Matrix.fromCols Z.1 Z.2 * A = B} : ℝ) /
      Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K // MatInj Z.1 ∧ MatInj Z.2} ≤
        4 * ((Nat.card K : ℝ) ^ (Fintype.card t * N))⁻¹ := by
  classical
  have : Fintype K := Fintype.ofFinite K
  set g := Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K // MatInj Z.1 ∧ MatInj Z.2}
  set m := Nat.card (Matrix (Fin N) k K) with hmdef
  set f := Fintype.card {M : Matrix (Fin N) (k ⊕ k) K // M * A = B} with hfdef
  have hg : g = Nat.card {Z : Matrix (Fin N) k K // MatInj Z} ^ 2 := by
    rw [sq, ← Nat.card_prod]
    exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := MatInj) (q := MatInj))
  have hm := card_mat_le_two_inj (K := K) (k := k) hN
  have hmg : m * m ≤ 4 * g := by
    rw [hg]
    nlinarith
  have hfib := card_image_fiber (m := Fin N) A A' hA B
  have hT : Fintype.card (Matrix (Fin N) t K) = Nat.card K ^ (Fintype.card t * N) := by
    rw [show Fintype.card (Matrix (Fin N) t K) = Fintype.card (Fin N → t → K) from rfl,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, ← pow_mul]
  have hJ : Fintype.card (Matrix (Fin N) (k ⊕ k) K) = m * m := by
    rw [← Fintype.card_congr pairColsEquiv, Fintype.card_prod, hmdef, Nat.card_eq_fintype_card]
  have hEG : Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K //
      MatInj Z.1 ∧ MatInj Z.2 ∧ Matrix.fromCols Z.1 Z.2 * A = B} ≤ f := by
    rw [hfdef, ← Nat.card_eq_fintype_card]
    calc _ ≤ Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K //
            Matrix.fromCols Z.1 Z.2 * A = B} :=
          Nat.card_mono (Set.toFinite _) fun Z hZ => hZ.2.2
      _ = _ := Nat.card_congr (pairColsEquiv.subtypeEquiv fun Z => Iff.rfl)
  have hKpos : (0 : ℝ) < (Nat.card K : ℝ) ^ (Fintype.card t * N) := by
    have : 0 < Nat.card K := Nat.card_pos
    positivity
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  have hfT : (f : ℝ) * (Nat.card K : ℝ) ^ (Fintype.card t * N) ≤ 4 * g := by
    have : f * Nat.card K ^ (Fintype.card t * N) ≤ 4 * g := by
      rw [← hT, hfib, hJ]
      exact hmg
    exact_mod_cast this
  rw [div_le_iff₀ (by exact_mod_cast hpos)]
  calc (Nat.card {Z : Matrix (Fin N) k K × Matrix (Fin N) k K //
        MatInj Z.1 ∧ MatInj Z.2 ∧ Matrix.fromCols Z.1 Z.2 * A = B} : ℝ) ≤ f := by
        exact_mod_cast hEG
    _ ≤ 4 * ((Nat.card K : ℝ) ^ (Fintype.card t * N))⁻¹ * g := by
        rw [mul_comm 4, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hKpos]
        linarith

/-- Satisfiability witness of the hypotheses of `plus_prescription_le` and `card_mat_le_two_inj`
(regression guard, one fixed instance): over `ZMod 2` with one column per endpoint and `N = 2`, the
identity basis has a left inverse and `2 · 2 ^ 1 ≤ 2 ^ 2`. -/
theorem plus_prescription_witness :
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 2)) * 1 = 1 ∧
      2 * Nat.card (ZMod 2) ^ Fintype.card (Fin 1) ≤ Nat.card (ZMod 2) ^ 2 := by
  refine ⟨Matrix.one_mul 1, ?_⟩
  rw [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  norm_num

end PlusPrescription

end HadwigerAndPlane
