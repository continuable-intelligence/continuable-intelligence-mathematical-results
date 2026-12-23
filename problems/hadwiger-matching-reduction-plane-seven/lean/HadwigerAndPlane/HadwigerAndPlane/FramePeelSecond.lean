import Mathlib
import HadwigerAndPlane.FramePeelPartition
import HadwigerAndPlane.PeelTwice

set_option autoImplicit false

/-!
# The second peeling on the frame law

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the procedure (Section 4) and eq:pin-budgets. Definitions and proofs are
ours, from mathlib alone; the Lean code of the claim is not used.

* `frame_peel_second`: `peel_second` at the frame law; every leaf of the second run also
  satisfies eq:leaf-minentropy for every exact-image tuple constraint of the paper.
* `frame_peel_second_witness`: one fixed instance of the hypotheses (regression guard).
-/

namespace HadwigerAndPlane

open Matrix

section FramePeelSecond

variable {ι : Type*} {d h N : ℕ}

/-- Lemma lem:peeling (b), (c) on the frame law (Section 4): the second run of the peeling with the
law `Q ≤ 2 ^ ((D + K₁ + u₀ + 5) N) frameNu` gives pairwise disjoint leaves whose total pin rank,
with `old ≤ K₁ + u₀`, stays below `⌈10 (D + K₁ + u₀ + 10) / ζ⌉`, the rest of mass at most
`2 ^ (-ζ N)`; every leaf has eq:leaf-minentropy for every exact-image tuple constraint. -/
theorem frame_peel_second [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] {Q : FrameSpace h N E₁ E₂ → ℝ} {D ζ ε : ℝ}
    {K₁ u₀ old : ℕ} (hε : 0 < ε)
    (hNε : (2 * ((2 * (d + h) : ℕ) : ℝ) + 8 * (Fintype.card ι : ℝ)) / ε ≤ (N : ℝ))
    (hN : 2 * 2 ^ (d + h) ≤ 2 ^ (N - 2 * (d + h))) (hζ1 : ζ ≤ 1) (hεζ : ε < ζ / 4)
    (hD : 0 ≤ D) (hQ : ∀ x, 0 ≤ Q x)
    (hcap : ∀ x, Q x ≤ (2 : ℝ) ^ ((D + K₁ + u₀ + 5) * N) * frameNu h N E₁ E₂ x)
    (hold : old ≤ K₁ + u₀) (R : Finset (FrameSpace h N E₁ E₂)) :
    ∃ L : List (Finset (FrameSpace h N E₁ E₂) × FramePin ι d h N),
      (∀ l ∈ L, l.1 ⊆ R ∧ old + framePinRank l.2 ≤ ⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ ∧
        IsPeelLeaf Q framePinRank (framePin E₁ E₂) (frameConstraints E₁ E₂) ζ N l.1 l.2 ∧
        ∀ (up um : ι → Type) [∀ e, Finite (up e)] [∀ e, Finite (um e)]
          (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
          (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
          (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
          (bc : ∀ e, um e → Fin N → ZMod 2),
          ∑ x ∈ l.1 ∩ tupleEv E₁ E₂ Cp Bc Cm bc, Q x ≤
            (2 : ℝ) ^ (-(1 - ζ) * (tupleRank l.2 Cp Cm : ℝ) * N) * ∑ x ∈ l.1, Q x) ∧
      L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      ∑ x ∈ R.filter (fun x => ∀ l ∈ L, x ∉ l.1), Q x ≤ (2 : ℝ) ^ (-ζ * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast frame_N_pos hN
  obtain ⟨L, hL, hpw, hres⟩ := peel_second (ν := frameNu h N E₁ E₂) (p₀ := framePinRoot)
    hN0 (by linarith) hζ1 hεζ hD (frameNu_nonneg E₁ E₂) hcap
    (frame_peelConstraints E₁ E₂ hε hNε hN) framePinRank_root hold R
    (fun x _ => mem_framePin_root E₁ E₂ x)
  refine ⟨L, fun l hl => ?_, hpw, hres⟩
  obtain ⟨h1, h2, h3⟩ := hL l hl
  exact ⟨h1, h2, h3, fun up um _ _ Cp Bc Cm bc => leaf_minentropy_tuple E₁ E₂ hQ h3 Cp Bc Cm bc⟩

/-- Satisfiability witness of the hypotheses of `frame_peel_second` (regression guard, one fixed
instance): `d = 0`, `h = 1`, one component, `N = 96`, `ε = 1/8`, `ζ = 1`, `D = 0`,
`K₁ = u₀ = old = 0`, `Q = frameNu`. -/
theorem frame_peel_second_witness :
    (0 : ℝ) < 1 / 8 ∧
      (2 * ((2 * (0 + 1) : ℕ) : ℝ) + 8 * (Fintype.card Unit : ℝ)) / (1 / 8) ≤ ((96 : ℕ) : ℝ) ∧
      2 * 2 ^ (0 + 1) ≤ 2 ^ (96 - 2 * (0 + 1)) ∧ (1 : ℝ) ≤ 1 ∧ (1 / 8 : ℝ) < 1 / 4 ∧
      (0 : ℝ) ≤ 0 ∧ 0 ≤ 0 + 0 ∧
      ∀ x : FrameSpace 1 96 (fun _ : Unit => (0 : Matrix (Fin 0) (Fin 0) (ZMod 2))) (fun _ => 0),
        0 ≤ frameNu 1 96 _ _ x ∧
          frameNu 1 96 _ _ x ≤
            (2 : ℝ) ^ ((0 + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 5) * ((96 : ℕ) : ℝ)) *
              frameNu 1 96 _ _ x := by
  refine ⟨by norm_num, by norm_num [Fintype.card_unit], by norm_num, le_rfl, by norm_num, le_rfl,
    le_rfl, fun x => ⟨frameNu_nonneg _ _ x, ?_⟩⟩
  exact le_mul_of_one_le_left (frameNu_nonneg _ _ x)
    (Real.one_le_rpow (by norm_num) (by positivity))

end FramePeelSecond

end HadwigerAndPlane
