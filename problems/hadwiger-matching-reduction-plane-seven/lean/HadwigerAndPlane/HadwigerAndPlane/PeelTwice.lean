import Mathlib
import HadwigerAndPlane.PeelSecond

set_option autoImplicit false

/-!
# The second peeling with the total pin bound

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:peeling (c) (Section 4). Definitions and proofs are
ours, from mathlib alone; the Lean code of the claim is not used. All data are arguments.

* `peel_second`: a retained part with density at most `2 ^ (D' N) ν`, `D' = D + K₁ + u₀ + 5`
  (`second_start_density`), carrying at most `K₁ + u₀` old pins, is peeled again with the rank of
  the new directions modulo the stored pins and the unconditioned reference cap; every new leaf
  has at most `K = ⌈10 (D + K₁ + u₀ + 10) / ζ⌉` pins in total, and the residual has mass at most
  `2 ^ (-ζ N)`.
* Fixed instance (regression guard, not evidence): `peel_second_witness`.
-/

namespace HadwigerAndPlane

open Real

section PeelTwice

variable {X P : Type*} [DecidableEq X]

/-- Lemma lem:peeling (c), the second procedure (Section 4): the first procedure run on a retained
part of density at most `2 ^ ((D + K₁ + u₀ + 5) N) ν`, with `rk` the rank of the new directions
modulo the stored pins, gives leaves whose old and new pins together number at most
`⌈10 (D + K₁ + u₀ + 10) / ζ⌉` (eq:law-budgets). -/
theorem peel_second {Q ν : X → ℝ} {rk : P → ℕ} {Pin : P → Finset X}
    {C : P → Set (Finset X × ℕ × P)} {D ζ ε N : ℝ} {K₁ u₀ old : ℕ} {p₀ : P} (hN : 0 < N)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : ε < ζ / 4) (hD : 0 ≤ D) (hν : ∀ x, 0 ≤ ν x)
    (hcap : ∀ x, Q x ≤ (2 : ℝ) ^ ((D + K₁ + u₀ + 5) * N) * ν x)
    (hC : PeelConstraints ν rk Pin C ε N) (hroot : rk p₀ = 0) (hold : old ≤ K₁ + u₀)
    (R : Finset X) (hR : R ⊆ Pin p₀) :
    ∃ L : List (Finset X × P),
      (∀ l ∈ L, l.1 ⊆ R ∧ old + rk l.2 ≤ ⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ ∧
        IsPeelLeaf Q rk Pin C ζ N l.1 l.2) ∧
      L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      ∑ x ∈ R.filter (fun x => ∀ l ∈ L, x ∉ l.1), Q x ≤ (2 : ℝ) ^ (-ζ * N) := by
  have hK := budget_hK (D := D + K₁ + u₀ + 5) hζ hζ1 hε (by positivity)
  obtain ⟨L, hL, hpw, hres⟩ :=
    peel_partition hN (by linarith) hK hν hcap hC hroot R hR
  have htot := law_budget_le hζ hζ1 hD K₁ u₀
  refine ⟨L, fun l hl => ?_, hpw, hres⟩
  obtain ⟨h1, h2, h3⟩ := hL l hl
  exact ⟨h1, by omega, h3⟩

/-- Fixed instance (regression guard, not evidence): the hypotheses of `peel_second` beyond those
of `peel_partition` (met by `peel_hyps_witness`) hold at `ζ = 1 / 2`, `ε = D = 0`, `K₁ = u₀ = 0`,
`old = 0`, `N = 1`, on one point with `Q = ν = 1`. -/
theorem peel_second_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 / 4 ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 0 + 0 ∧
      ∀ _x : Fin 1, (1 : ℝ) ≤ (2 : ℝ) ^ ((0 + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 5) * 1) * 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, le_rfl, fun _ => ?_⟩
  norm_num

end PeelTwice

end HadwigerAndPlane
