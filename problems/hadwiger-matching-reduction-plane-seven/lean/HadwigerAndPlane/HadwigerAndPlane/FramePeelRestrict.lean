import Mathlib
import HadwigerAndPlane.FramePeelSecond
import HadwigerAndPlane.RawFrame

set_option autoImplicit false

/-!
# Restrictions of the peeled frame law and the split before the second peeling

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:peeling (Section 4), parts (b) and (c). Definitions and proofs
are ours, from mathlib alone; the Lean code of the claim is not used.

* `restrict_minentropy`, `restrict_density`, `restrict_discard_le`: one restriction `F` of a leaf
  that keeps at least `2 ^ (-ζ N)` of the leaf's mass keeps eq:final-leaf-minentropy
  (`2 ^ (-(1 - 2 ζ) t N)`, `t ≥ 1`) and the density up to `2 ^ (ζ N)`; the leaves that keep less
  carry at most `2 ^ (-ζ N)` of the total leaf mass.
* `frame_leaf_restrict`, `frame_peel_restrict` (lem:peeling (b) on the frame law): the leaves of
  `frame_peel_partition` under every restriction `F`; successive restrictions are `F = F₁ ∩ ⋯ ∩ Fᵣ`.
* `splitLaw`, `frame_split_second` (lem:peeling (c) on the frame law): a retained part `Λ'` of a
  leaf `Λ` with relative mass at least `2 ^ (-(u₀ + 1) N)` is peeled again; the fresh leaves have
  total pins at most `K = ⌈10 (D + K₁ + u₀ + 10) / ζ⌉`, eq:leaf-minentropy for every tuple
  constraint, and normalized density at most `2 ^ ((D + K₁ + u₀ + 5 + K + 1) N) frameNu`.
* Satisfiability of the retention conditions: `restrict_hF_self`, `split_hret_self` (all leaves);
  a leaf exists at one fixed instance: `frameSpace_nonempty`, `frame_leaf_witness` (regression
  guard, not evidence).
-/

namespace HadwigerAndPlane

open Matrix

section RestrictCore

/-- Lemma lem:peeling (b), eq:final-leaf-minentropy (Section 4): an event of leaf mass at most
`2 ^ (-(1 - ζ) t N)` inside a restriction that keeps at least `2 ^ (-ζ N)` of the leaf has mass at
most `2 ^ (-(1 - 2 ζ) t N)` of the restriction, `t ≥ 1`. -/
theorem restrict_minentropy {X : Type*} [DecidableEq X] {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    {S F E : Finset X} {ζ t N : ℝ} (hN : 0 ≤ N) (hζ : 0 ≤ ζ) (ht : 1 ≤ t)
    (hE : ∑ x ∈ S ∩ E, σ x ≤ (2 : ℝ) ^ (-(1 - ζ) * t * N) * ∑ x ∈ S, σ x)
    (hF : (2 : ℝ) ^ (-ζ * N) * ∑ x ∈ S, σ x ≤ ∑ x ∈ S ∩ F, σ x) :
    ∑ x ∈ S ∩ F ∩ E, σ x ≤ (2 : ℝ) ^ (-(1 - 2 * ζ) * t * N) * ∑ x ∈ S ∩ F, σ x := by
  have hsub : S ∩ F ∩ E ⊆ S ∩ E := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  have hsplit : (2 : ℝ) ^ (-(1 - ζ) * t * N) =
      (2 : ℝ) ^ (-(1 - ζ) * t * N + ζ * N) * (2 : ℝ) ^ (-ζ * N) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hexp : -(1 - ζ) * t * N + ζ * N ≤ -(1 - 2 * ζ) * t * N := by
    nlinarith [mul_nonneg (mul_nonneg hζ hN) (sub_nonneg.2 ht)]
  calc ∑ x ∈ S ∩ F ∩ E, σ x ≤ ∑ x ∈ S ∩ E, σ x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hσ x
    _ ≤ (2 : ℝ) ^ (-(1 - ζ) * t * N) * ∑ x ∈ S, σ x := hE
    _ = (2 : ℝ) ^ (-(1 - ζ) * t * N + ζ * N) * ((2 : ℝ) ^ (-ζ * N) * ∑ x ∈ S, σ x) := by
        rw [hsplit, mul_assoc]
    _ ≤ (2 : ℝ) ^ (-(1 - ζ) * t * N + ζ * N) * ∑ x ∈ S ∩ F, σ x :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ (2 : ℝ) ^ (-(1 - 2 * ζ) * t * N) * ∑ x ∈ S ∩ F, σ x :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
          (Finset.sum_nonneg fun x _ => hσ x)

/-- Lemma lem:peeling (b), the density of a restriction (Section 4): a restriction keeping at least
`2 ^ (-ζ N)` of a leaf of density `2 ^ (a N) ν` has density `2 ^ ((a + ζ) N) ν`. -/
theorem restrict_density {X : Type*} [DecidableEq X] {σ ν : X → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (hν : ∀ x, 0 ≤ ν x) {S F : Finset X} {a ζ N : ℝ}
    (hdens : ∀ x ∈ S, σ x / ∑ y ∈ S, σ y ≤ (2 : ℝ) ^ (a * N) * ν x)
    (hF : (2 : ℝ) ^ (-ζ * N) * ∑ x ∈ S, σ x ≤ ∑ x ∈ S ∩ F, σ x) :
    ∀ x ∈ S ∩ F, σ x / ∑ y ∈ S ∩ F, σ y ≤ (2 : ℝ) ^ ((a + ζ) * N) * ν x := by
  intro x hx
  have hxS : x ∈ S := (Finset.mem_inter.1 hx).1
  rcases (Finset.sum_nonneg fun y (_ : y ∈ S) => hσ y).eq_or_lt with h0 | hpos
  · have hx0 : σ x = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hσ y).1 h0.symm x hxS
    rw [hx0, zero_div]
    exact mul_nonneg (by positivity) (hν x)
  · have h := split_density_le (σ := σ) (ν := ν) (Λ := S) (Λ' := S ∩ F) (a := a) (N := N)
      (θ := (2 : ℝ) ^ (-ζ * N)) (by positivity) hpos hF (fun y _ => hσ y)
      (fun y hy => hdens y (Finset.mem_inter.1 hy).1) x hx
    have e : ((2 : ℝ) ^ (-ζ * N))⁻¹ * ((2 : ℝ) ^ (a * N) * ν x) =
        (2 : ℝ) ^ ((a + ζ) * N) * ν x := by
      rw [← Real.rpow_neg two_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
      congr 2
      ring
    rw [e] at h
    exact h

/-- Lemma lem:peeling (b), the discard (Section 4): the leaves of a list that keep less than `θ` of
their mass under the restriction `F` carry at most `θ` times the total leaf mass. -/
theorem restrict_discard_le {X P : Type*} [DecidableEq X] {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (F : Finset X) (θ : ℝ) (hθ : 0 ≤ θ) (L : List (Finset X × P)) :
    ((L.filter (fun l => decide (∑ x ∈ l.1 ∩ F, σ x < θ * ∑ x ∈ l.1, σ x))).map
        (fun l => ∑ x ∈ l.1 ∩ F, σ x)).sum ≤ θ * (L.map (fun l => ∑ x ∈ l.1, σ x)).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, mul_add]
    by_cases hl : ∑ x ∈ l.1 ∩ F, σ x < θ * ∑ x ∈ l.1, σ x
    · rw [List.filter_cons_of_pos (by simpa using hl), List.map_cons, List.sum_cons]
      exact add_le_add hl.le ih
    · rw [List.filter_cons_of_neg (by simpa using hl)]
      have : 0 ≤ θ * ∑ x ∈ l.1, σ x := mul_nonneg hθ (Finset.sum_nonneg fun x _ => hσ x)
      linarith

/-- Satisfiability of the retention condition of `restrict_minentropy` and `restrict_density`:
the trivial restriction `F = S` keeps the whole leaf. -/
theorem restrict_hF_self {X : Type*} [DecidableEq X] {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (S : Finset X) {ζ N : ℝ} (hζN : 0 ≤ ζ * N) :
    (2 : ℝ) ^ (-ζ * N) * ∑ x ∈ S, σ x ≤ ∑ x ∈ S ∩ S, σ x := by
  rw [Finset.inter_self]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => hσ x)
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith))

/-- Satisfiability of the retention condition of `frame_split_second`: the part `Λ' = Λ` keeps the
whole leaf. -/
theorem split_hret_self {X : Type*} {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x) (Λ : Finset X) {u₀ N : ℝ}
    (hu : 0 ≤ u₀) (hN : 0 ≤ N) :
    (2 : ℝ) ^ (-(u₀ + 1) * N) * ∑ y ∈ Λ, σ y ≤ ∑ y ∈ Λ, σ y :=
  mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => hσ x)
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith))

/-- The normalized law of a retained part `Λ'` (Section 4, "after splitting... and discarding"):
`σ / σ(Λ')` on `Λ'`, zero outside. -/
noncomputable def splitLaw {X : Type*} [DecidableEq X] (σ : X → ℝ) (Λ' : Finset X) (x : X) : ℝ :=
  if x ∈ Λ' then σ x / ∑ y ∈ Λ', σ y else 0

theorem splitLaw_nonneg {X : Type*} [DecidableEq X] {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    (Λ' : Finset X) (x : X) : 0 ≤ splitLaw σ Λ' x := by
  unfold splitLaw
  split_ifs
  · exact div_nonneg (hσ x) (Finset.sum_nonneg fun y _ => hσ y)
  · exact le_rfl

end RestrictCore

section FrameRestrict

variable {ι : Type*} {d h N : ℕ}

/-- Lemma lem:peeling (b) on one leaf of the frame law (Section 4): a restriction `F` keeping at
least `2 ^ (-ζ N)` of the leaf has density `2 ^ ((a + ζ) N) frameNu` and eq:final-leaf-minentropy
for every exact-image tuple constraint of rank `≥ 1` modulo the pins. -/
theorem frame_leaf_restrict [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] {σ : FrameSpace h N E₁ E₂ → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) {S F : Finset (FrameSpace h N E₁ E₂)} {p : FramePin ι d h N}
    (hleaf : IsPeelLeaf σ framePinRank (framePin E₁ E₂) (frameConstraints E₁ E₂) ζ N S p)
    (hdens : ∀ x ∈ S, σ x / ∑ y ∈ S, σ y ≤ (2 : ℝ) ^ (a * N) * frameNu h N E₁ E₂ x)
    (hF : (2 : ℝ) ^ (-ζ * N) * ∑ x ∈ S, σ x ≤ ∑ x ∈ S ∩ F, σ x) :
    (∀ x ∈ S ∩ F, σ x / ∑ y ∈ S ∩ F, σ y ≤ (2 : ℝ) ^ ((a + ζ) * N) * frameNu h N E₁ E₂ x) ∧
      ∀ (up um : ι → Type) [∀ e, Finite (up e)] [∀ e, Finite (um e)]
        (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
        (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
        (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
        (bc : ∀ e, um e → Fin N → ZMod 2),
        1 ≤ tupleRank p Cp Cm →
        ∑ x ∈ S ∩ F ∩ tupleEv E₁ E₂ Cp Bc Cm bc, σ x ≤
          (2 : ℝ) ^ (-(1 - 2 * ζ) * (tupleRank p Cp Cm : ℝ) * N) * ∑ x ∈ S ∩ F, σ x := by
  refine ⟨restrict_density hσ (frameNu_nonneg E₁ E₂) hdens hF, ?_⟩
  intro up um _ _ Cp Bc Cm bc ht
  exact restrict_minentropy hσ (Nat.cast_nonneg N) hζ (by exact_mod_cast ht)
    (leaf_minentropy_tuple E₁ E₂ hσ hleaf Cp Bc Cm bc) hF

/-- Lemma lem:peeling (b) on the frame law (Section 4): the leaves of `frame_peel_partition`; for
every restriction `F` (successive restrictions: `F = F₁ ∩ ⋯ ∩ Fᵣ`) the leaves keeping less than
`2 ^ (-ζ N)` of their mass carry at most `2 ^ (-ζ N)` of the total leaf mass, and every other leaf
restriction has density `2 ^ ((D + K₁ + 1 + ζ) N) frameNu` and eq:final-leaf-minentropy. -/
theorem frame_peel_restrict [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] {σ : FrameSpace h N E₁ E₂ → ℝ} {D ζ ε : ℝ} {K₁ : ℕ}
    (hε : 0 < ε)
    (hNε : (2 * ((2 * (d + h) : ℕ) : ℝ) + 8 * (Fintype.card ι : ℝ)) / ε ≤ (N : ℝ))
    (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h))) (hεζ : ε < ζ) (hζ1 : ζ ≤ 1)
    (hK : D + ζ ≤ (ζ - ε) * K₁) (hσ : ∀ x, 0 ≤ σ x)
    (hcap : ∀ x, σ x ≤ (2 : ℝ) ^ (D * N) * frameNu h N E₁ E₂ x)
    (R : Finset (FrameSpace h N E₁ E₂)) :
    ∃ L : List (Finset (FrameSpace h N E₁ E₂) × FramePin ι d h N),
      (∀ l ∈ L, l.1 ⊆ R ∧ framePinRank l.2 ≤ K₁ ∧
        IsPeelLeaf σ framePinRank (framePin E₁ E₂) (frameConstraints E₁ E₂) ζ N l.1 l.2 ∧
        (∀ x ∈ l.1, σ x / ∑ y ∈ l.1, σ y ≤
          (2 : ℝ) ^ ((D + K₁ + 1) * N) * frameNu h N E₁ E₂ x) ∧
        ∀ (up um : ι → Type) [∀ e, Finite (up e)] [∀ e, Finite (um e)]
        (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
        (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
        (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
        (bc : ∀ e, um e → Fin N → ZMod 2),
          ∑ x ∈ l.1 ∩ tupleEv E₁ E₂ Cp Bc Cm bc, σ x ≤
            (2 : ℝ) ^ (-(1 - ζ) * (tupleRank l.2 Cp Cm : ℝ) * N) * ∑ x ∈ l.1, σ x) ∧
      L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      ∑ x ∈ R.filter (fun x => ∀ l ∈ L, x ∉ l.1), σ x ≤ (2 : ℝ) ^ (-ζ * N) ∧
      ∀ F : Finset (FrameSpace h N E₁ E₂),
        ((L.filter (fun l => decide (∑ x ∈ l.1 ∩ F, σ x <
            (2 : ℝ) ^ (-ζ * N) * ∑ x ∈ l.1, σ x))).map (fun l => ∑ x ∈ l.1 ∩ F, σ x)).sum ≤
          (2 : ℝ) ^ (-ζ * N) * (L.map (fun l => ∑ x ∈ l.1, σ x)).sum ∧
        ∀ l ∈ L, (2 : ℝ) ^ (-ζ * N) * ∑ x ∈ l.1, σ x ≤ ∑ x ∈ l.1 ∩ F, σ x →
          (∀ x ∈ l.1 ∩ F, σ x / ∑ y ∈ l.1 ∩ F, σ y ≤
            (2 : ℝ) ^ ((D + K₁ + 1 + ζ) * N) * frameNu h N E₁ E₂ x) ∧
          ∀ (up um : ι → Type) [∀ e, Finite (up e)] [∀ e, Finite (um e)]
        (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
        (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
        (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
        (bc : ∀ e, um e → Fin N → ZMod 2),
            1 ≤ tupleRank l.2 Cp Cm →
            ∑ x ∈ l.1 ∩ F ∩ tupleEv E₁ E₂ Cp Bc Cm bc, σ x ≤
              (2 : ℝ) ^ (-(1 - 2 * ζ) * (tupleRank l.2 Cp Cm : ℝ) * N) * ∑ x ∈ l.1 ∩ F, σ x := by
  obtain ⟨L, hL, hpw, hres⟩ :=
    frame_peel_partition E₁ E₂ hε hNε hN hεζ hζ1 hK hσ hcap R
  have hζ0 : 0 ≤ ζ := hε.le.trans hεζ.le
  refine ⟨L, hL, hpw, hres, fun F => ⟨restrict_discard_le hσ F _ (by positivity) L, ?_⟩⟩
  intro l hl hF
  obtain ⟨-, -, hleaf, hdens, -⟩ := hL l hl
  exact frame_leaf_restrict E₁ E₂ hσ hζ0 hleaf hdens hF

/-- Lemma lem:peeling (c) on the frame law (Section 4): a part `Λ'` of a first-run leaf `Λ` keeping
at least `2 ^ (-(u₀ + 1) N)` of its mass, normalized (`splitLaw`), is peeled again; the fresh leaves
have total pins at most `K = ⌈10 (D + K₁ + u₀ + 10) / ζ⌉`, a uniform density bound
`2 ^ ((D + K₁ + u₀ + 5 + K + 1) N) frameNu`, and eq:leaf-minentropy for every tuple constraint;
`frame_leaf_restrict` then gives eq:final-leaf-minentropy after restrictions. -/
theorem frame_split_second [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] {σ : FrameSpace h N E₁ E₂ → ℝ} {D ζ ε : ℝ}
    {K₁ u₀ old : ℕ} (hε : 0 < ε)
    (hNε : (2 * ((2 * (d + h) : ℕ) : ℝ) + 8 * (Fintype.card ι : ℝ)) / ε ≤ (N : ℝ))
    (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h))) (hζ1 : ζ ≤ 1) (hεζ : ε < ζ / 4)
    (hD : 0 ≤ D) (hσ : ∀ x, 0 ≤ σ x) {Λ Λ' : Finset (FrameSpace h N E₁ E₂)}
    {p : FramePin ι d h N}
    (hleaf : IsPeelLeaf σ framePinRank (framePin E₁ E₂) (frameConstraints E₁ E₂) ζ N Λ p)
    (hdens : ∀ x ∈ Λ, σ x / ∑ y ∈ Λ, σ y ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * frameNu h N E₁ E₂ x)
    (hsub : Λ' ⊆ Λ)
    (hret : (2 : ℝ) ^ (-((u₀ : ℝ) + 1) * N) * ∑ y ∈ Λ, σ y ≤ ∑ y ∈ Λ', σ y)
    (hold : old ≤ K₁ + u₀) :
    ∃ L : List (Finset (FrameSpace h N E₁ E₂) × FramePin ι d h N),
      (∀ l ∈ L, l.1 ⊆ Λ' ∧ old + framePinRank l.2 ≤ ⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ ∧
        IsPeelLeaf (splitLaw σ Λ') framePinRank (framePin E₁ E₂) (frameConstraints E₁ E₂) ζ N
          l.1 l.2 ∧
        (∀ x ∈ l.1, splitLaw σ Λ' x / ∑ y ∈ l.1, splitLaw σ Λ' y ≤
          (2 : ℝ) ^ ((D + K₁ + u₀ + 5 + ⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ + 1) * N) *
            frameNu h N E₁ E₂ x) ∧
        ∀ (up um : ι → Type) [∀ e, Finite (up e)] [∀ e, Finite (um e)]
        (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
        (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
        (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
        (bc : ∀ e, um e → Fin N → ZMod 2),
          ∑ x ∈ l.1 ∩ tupleEv E₁ E₂ Cp Bc Cm bc, splitLaw σ Λ' x ≤
            (2 : ℝ) ^ (-(1 - ζ) * (tupleRank l.2 Cp Cm : ℝ) * N) *
              ∑ x ∈ l.1, splitLaw σ Λ' x) ∧
      L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      ∑ x ∈ Λ'.filter (fun x => ∀ l ∈ L, x ∉ l.1), splitLaw σ Λ' x ≤ (2 : ℝ) ^ (-ζ * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast frame_N_pos hN
  have hζ0 : 0 < ζ := by linarith
  have hpos : 0 < ∑ y ∈ Λ, σ y := lt_trans (by positivity) hleaf.2.1
  have hcap : ∀ x, splitLaw σ Λ' x ≤
      (2 : ℝ) ^ ((D + K₁ + u₀ + 5) * N) * frameNu h N E₁ E₂ x := by
    intro x
    unfold splitLaw
    split_ifs with hx
    · exact second_start_density hN0.le (frameNu_nonneg E₁ E₂) hpos hret (fun y _ => hσ y)
        (fun y hy => hdens y (hsub hy)) x hx
    · exact mul_nonneg (by positivity) (frameNu_nonneg E₁ E₂ x)
  obtain ⟨L, hL, hpw, hres⟩ :=
    frame_peel_second E₁ E₂ hε hNε hN hζ1 hεζ hD (splitLaw_nonneg hσ Λ') hcap hold Λ'
  refine ⟨L, fun l hl => ?_, hpw, hres⟩
  obtain ⟨h1, h2, h3, h4⟩ := hL l hl
  have hu : (framePinRank l.2 : ℝ) ≤ (⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ : ℕ) := by
    exact_mod_cast le_trans (Nat.le_add_left _ _) h2
  exact ⟨h1, h2, h3, leaf_density_le hN0.le hζ0.le hζ1 (Nat.cast_nonneg _) hu
    (fun x _ => frameNu_nonneg E₁ E₂ x) (fun x _ => hcap x) h3.2.1, h4⟩

/-- The frame space is nonempty once `2 (d + h) ≤ N` (`rawFrame_nonempty` at every component). -/
theorem frameSpace_nonempty (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    (hN : 2 * (d + h) ≤ N) : Nonempty (FrameSpace h N E₁ E₂) := by
  have hc : ∀ e, Nonempty (CompRaw h N (E₁ e) (E₂ e)) := by
    intro e
    obtain ⟨P₁, Q₁, X₁, Y₁, h₁⟩ := rawFrame_nonempty (E₁ e) hN
    obtain ⟨P₂, Q₂, X₂, Y₂, h₂⟩ := rawFrame_nonempty (E₂ e) hN
    exact ⟨⟨(((P₁, X₁), (Q₁, Y₁)), ((P₂, X₂), (Q₂, Y₂))), h₁, h₂⟩⟩
  exact ⟨fun e => (hc e).some⟩

end FrameRestrict

open Classical in
/-- A first-run leaf exists at one fixed instance (regression guard, not evidence): `d = 0`,
`h = 1`, one component, `N = 24`, `ε = 1/2`, `ζ = 3/4`, `D = 0`, `K₁ = 3`, `σ = frameNu`, `R` the
whole space. So the hypotheses `hleaf`, `hdens` of `frame_split_second` and of
`frame_leaf_restrict` (with `a = D + K₁ + 1`) are satisfiable, and `restrict_hF_self`,
`split_hret_self` give the retention conditions on that leaf. -/
theorem frame_leaf_witness :
    ∃ l : Finset (FrameSpace 1 24 (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
        (fun _ => 0)) × FramePin Unit 0 1 24,
      IsPeelLeaf (frameNu 1 24 _ _) framePinRank (framePin _ _) (frameConstraints _ _) (3 / 4)
        ((24 : ℕ) : ℝ) l.1 l.2 ∧
      ∀ x ∈ l.1, frameNu 1 24 _ _ x / ∑ y ∈ l.1, frameNu 1 24 _ _ y ≤
        (2 : ℝ) ^ (((0 : ℝ) + ((3 : ℕ) : ℝ) + 1) * ((24 : ℕ) : ℝ)) * frameNu 1 24 _ _ x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := frame_peel_partition_witness
  have : Fintype (FrameSpace 1 24 (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
      (fun _ => 0)) := Fintype.ofFinite _
  have := frameSpace_nonempty (h := 1) (N := 24)
    (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2))) (fun _ => 0) (by norm_num)
  obtain ⟨L, hL, -, hres⟩ := frame_peel_partition (σ := frameNu 1 24 _ _) (D := 0) (K₁ := 3)
    (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2))) (fun _ => 0) h1 h2 h3 h4 h5 h6
    (fun x => (h7 x).1) (fun x => (h7 x).2) Finset.univ
  cases L with
  | nil =>
    exfalso
    have hsum : ∑ x ∈ (Finset.univ : Finset (FrameSpace 1 24
        (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2))) (fun _ => 0))),
        frameNu 1 24 _ _ x = 1 := by
      simp only [frameNu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
    rw [Finset.filter_true_of_mem (fun x _ => by simp), hsum] at hres
    have hlt : (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((24 : ℕ) : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    linarith
  | cons l L =>
    obtain ⟨-, -, hleaf, hdens, -⟩ := hL l List.mem_cons_self
    exact ⟨l, hleaf, hdens⟩

end HadwigerAndPlane
