import Mathlib
import HadwigerAndPlane.FramePinMove

set_option autoImplicit false

/-!
# The first peeling on the frame law

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:peeling (a) and its procedure (Section 4), eq:pin-budgets.
Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `frame_peel_partition`: the residual support of a law `σ` with density cap `σ ≤ 2 ^ (D N) frameNu`
  splits into pairwise disjoint leaves of pin rank at most `K₁`, the rest having mass at most
  `2 ^ (-ζ N)`; every leaf has normalized density at most `2 ^ ((D + K₁ + 1) N) frameNu` and
  satisfies eq:leaf-minentropy for every exact-image tuple constraint of the paper, with the paper's
  nominal rank modulo the pins.
* Fixed instances (regression guards, not evidence): `frame_peel_partition_witness` and
  `tupleRank_witness`.
-/

namespace HadwigerAndPlane

open Matrix

section FramePeelPartition

variable {ι : Type*} {d h N : ℕ}

theorem frame_N_pos (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h))) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    have h1 : 1 ≤ 2 ^ (d + h) := Nat.one_le_two_pow
    rw [Nat.zero_sub, pow_zero] at hN
    generalize 2 ^ (d + h) = m at hN h1
    omega
  · exact h0

/-- (Lemma lem:peeling (a) on the frame law, Section 4): pairwise disjoint leaves of pin rank at
most `K₁` inside `R`, the rest of mass at most `2 ^ (-ζ N)`; each leaf has the density bound and
eq:leaf-minentropy for every exact-image tuple constraint. -/
theorem frame_peel_partition [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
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
      ∑ x ∈ R.filter (fun x => ∀ l ∈ L, x ∉ l.1), σ x ≤ (2 : ℝ) ^ (-ζ * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast frame_N_pos hN
  obtain ⟨L, hL, hpw, hres⟩ := peel_partition_density (ν := frameNu h N E₁ E₂)
    (p₀ := framePinRoot) hN0 hεζ (by linarith) hζ1 hK (frameNu_nonneg E₁ E₂) hcap
    (frame_peelConstraints E₁ E₂ hε hNε hN) framePinRank_root R
    (fun x _ => mem_framePin_root E₁ E₂ x)
  refine ⟨L, fun l hl => ?_, hpw, hres⟩
  obtain ⟨h1, h2, h3, h4⟩ := hL l hl
  exact ⟨h1, h2, h3, h4, fun up um _ _ Cp Bc Cm bc => leaf_minentropy_tuple E₁ E₂ hσ h3 Cp Bc Cm bc⟩

/-- Satisfiability witness of the hypotheses of `frame_peel_partition` (regression guard, one fixed
instance): `d = 0`, `h = 1`, one component, `N = 24`, `ε = 1/2`, `ζ = 3/4`, `D = 0`, `K₁ = 3`,
`σ = frameNu`. -/
theorem frame_peel_partition_witness :
    (0 : ℝ) < 1 / 2 ∧
      (2 * ((2 * (0 + 1) : ℕ) : ℝ) + 8 * (Fintype.card Unit : ℝ)) / (1 / 2) ≤ ((24 : ℕ) : ℝ) ∧
      2 * 2 ^ (0 + 1) ≤ 2 ^ (24 - 2 * (0 + 1)) ∧ (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1 ∧
      (0 : ℝ) + 3 / 4 ≤ (3 / 4 - 1 / 2) * ((3 : ℕ) : ℝ) ∧
      ∀ x : FrameSpace 1 24 (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2))) (fun _ => 0),
        0 ≤ frameNu 1 24 _ _ x ∧
          frameNu 1 24 _ _ x ≤ (2 : ℝ) ^ ((0 : ℝ) * ((24 : ℕ) : ℝ)) * frameNu 1 24 _ _ x := by
  refine ⟨frame_peelConstraints_witness.1, frame_peelConstraints_witness.2.1,
    frame_peelConstraints_witness.2.2, by norm_num, by norm_num, by norm_num, fun x => ?_⟩
  refine ⟨frameNu_nonneg _ _ x, ?_⟩
  rw [zero_mul, Real.rpow_zero, one_mul]

/-- A tuple of no directions has rank `0` modulo any pins. -/
theorem rankModPins_of_isEmpty {K : Type*} [Field K] {k : Type*} {r : ℕ} {u : Type*} [IsEmpty u]
    (A : Matrix k (Fin r) K) (C : Matrix k u K) : rankModPins A C = 0 := by
  unfold rankModPins
  rw [Set.range_comp, Set.range_eq_empty C.col, Set.image_empty, Submodule.span_empty, finrank_bot]

/-- One nonzero direction has rank `1` modulo no pins. -/
theorem rankModPins_single {K : Type*} [Field K] {k : Type*} {r : ℕ} (A : Matrix k (Fin r) K)
    (hr : r = 0) (C : Matrix k Unit K) (hv : C.col () ≠ 0) : rankModPins A C = 1 := by
  subst hr
  unfold rankModPins
  rw [Set.range_comp, Set.range_unique (f := C.col), Set.image_singleton]
  refine finrank_span_singleton ?_
  intro h0
  apply hv
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.range_eq_empty A.col,
    Submodule.span_empty, Submodule.mem_bot] at h0
  exact h0

theorem tupleRank_witness :
    tupleRank (framePinRoot : FramePin Unit 0 1 24) (up := fun _ => Unit) (um := fun _ => Empty)
        (fun _ => Matrix.of fun j _ => (Pi.single (Sum.inl (Sum.inr 0)) 1 :
          (Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1) → ZMod 2) j) (fun _ => 0) = 1 ∧
      tupleRank (framePinRoot : FramePin Unit 0 1 24) (up := fun _ => Empty)
        (um := fun _ => Empty) (fun _ => 0) (fun _ => 0) = 0 := by
  constructor
  · simp only [tupleRank, Fintype.sum_unique]
    rw [rankModPins_of_isEmpty (framePinRoot.Am default),
      rankModPins_single (framePinRoot.Ap default) rfl]
    intro h0
    have := congrFun h0 (Sum.inl (Sum.inr 0))
    simp [Matrix.col] at this
  · simp only [tupleRank, Fintype.sum_unique]
    rw [rankModPins_of_isEmpty (framePinRoot.Ap default),
      rankModPins_of_isEmpty (framePinRoot.Am default)]

end FramePeelPartition

end HadwigerAndPlane
