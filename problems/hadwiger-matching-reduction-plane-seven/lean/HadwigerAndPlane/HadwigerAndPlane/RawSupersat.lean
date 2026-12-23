import Mathlib
import HadwigerAndPlane.Supersaturation

set_option autoImplicit false

/-!
# Raw supersaturation: the formula, where it is used, and the closing arithmetic

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "For the construction parameters [...], for all sufficiently large n, every
probability law σ on units satisfying σ₁ ≤ Mμ, σ₂ ≤ Mμ, σ ≤ 2^{DN} μ² has the following property:
two independent units drawn from σ have all four cross holes with probability at least 2^{-100gN}"
(thm:raw-supersaturation, Section 3); the closing arithmetic of its proof (Section 14). Definitions
and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `ledger_margin`: `100 g - 56 (g - 1) - .03 = 44 g + 55.97 > 0` (Section 14).
* `assembly_margin`: `e < (100 g - k - c) N ⇒ 2^(-100 g N) < 2^(-((k + c) N + e))`, the
  contradiction step of Section 14 with the `o(N)` term as `e`.
* `rawSupersatAt_witness`: on the two-element hole datum of `supersaturation_units_witness`,
  `rawSupersatAt` holds at `M = D = 1`, `g = N = 1` (regression guard, not evidence).

No `decide`, `fin_cases` or `omega` in this module.

Used by: `exists_cm_lt_of_supersaturation_units`, `HoleSparseFamily`,
`counterexampleFamily_of_sparse` and the first conjunct of `Statement`.
-/

namespace HadwigerAndPlane

open Module

section RawSupersat

variable {X V Ω : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V]
  [Module (ZMod 2) V]

/-- Raw supersaturation at one `n` (thm:raw-supersaturation, Section 3 of the preprint): every
probability law `σ` on units with `σ₁ ≤ M μ`, `σ₂ ≤ M μ`, `σ ≤ 2^(D N) μ ⊗ μ` has four-cross-hole
probability at least `2^(-100 g N)`. -/
def rawSupersatAt [Fintype Ω] (a : Dual (ZMod 2) X) (T : LinearMap.BilinForm (ZMod 2) X)
    (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V) (μ : Ω → ℝ) (M D : ℝ) (g N : ℕ) :
    Prop :=
  ∀ σ, IsCappedLaw μ (unitSet a T U u) M ((2 : ℝ) ^ (D * N)) σ →
    (2 : ℝ) ^ (-(100 * g * N : ℝ)) ≤ conflictMass (holeConflict a T U u) σ

open Real in
/-- Raw supersaturation at one `n` with `μ` uniform feeds the container step: with the count
condition at `A = M`, `B = 2^(D N)`, `ε = 2^(-100 g N)`, some list has `cm < m / 100`. -/
theorem exists_cm_lt_of_rawSupersatAt [Fintype Ω] [Nonempty Ω] {a : Dual (ZMod 2) X}
    {T : LinearMap.BilinForm (ZMod 2) X} {U : Ω → X →ₗ[ZMod 2] V} {u : Ω → Dual (ZMod 2) V}
    {M D : ℝ} {g N : ℕ} (hM : 0 < M) (hD : 0 ≤ D) (hgN : 0 < g * N)
    (h : rawSupersatAt a T U u (fun _ => 1 / (Fintype.card Ω : ℝ)) M D g N)
    {m : ℕ} (hm : 2 ≤ m)
    (hcount : ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log ((2 : ℝ) ^ (D * N)) /
          (-log (1 - (2 : ℝ) ^ (-(100 * g * N : ℝ))))⌉₊).card : ℝ) *
        ((m.choose ⌈(m : ℚ) / 200⌉₊ : ℝ) / M ^ ⌈(m : ℚ) / 200⌉₊ +
          (m : ℝ) ^ (2 * ⌈(m : ℚ) / 200⌉₊) / ((2 : ℝ) ^ (D * N)) ^ ⌈(m : ℚ) / 200⌉₊) < 1) :
    ∃ o : Fin m → Ω, (connectedMatchingNumber (holeGraph a T U u o) : ℚ) < (m : ℚ) / 100 := by
  have hgN' : (0 : ℝ) < 100 * g * N := by
    have : (0 : ℝ) < (g * N : ℕ) := by exact_mod_cast hgN
    push_cast at this
    nlinarith
  exact exists_cm_lt_of_supersaturation_units (a := a) (T := T) (U := U) (u := u) (hA := hM)
    (hB := Real.one_le_rpow (by norm_num) (by positivity))
    (hε := Real.rpow_pos_of_pos two_pos _)
    (hε1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)) (hconf := h) (hm := hm)
    (hcount := hcount)

end RawSupersat

/-- The ledger of Section 14: with `k_max = 56 (g - 1)`, `100 g - k_max - .03 = 44 g + 55.97 > 0`
for `g ≥ 0`. -/
theorem ledger_margin (g : ℝ) (hg : 0 ≤ g) :
    100 * g - 56 * (g - 1) - 0.03 = 44 * g + 55.97 ∧ 0 < 100 * g - 56 * (g - 1) - 0.03 := by
  constructor
  · norm_num
    ring
  · norm_num
    linarith

/-- The contradiction step of Section 14: when the `o(N)` term `e` is below `(100 g - k - c) N`, the
lower bound `2^(-((k + c) N + e))` exceeds `2^(-100 g N)`. -/
theorem assembly_margin {g k c N e : ℝ} (he : e < (100 * g - k - c) * N) :
    (2 : ℝ) ^ (-(100 * g * N)) < (2 : ℝ) ^ (-((k + c) * N + e)) := by
  rw [Real.rpow_lt_rpow_left_iff one_lt_two]
  nlinarith

/-- Satisfiability of `rawSupersatAt` (regression guard, not evidence): on the two-element hole
datum, `μ` uniform, `M = D = 1`, `g = N = 1` (`2^(D N) = 2`, `2^(-100) ≤ 1 / 4`). -/
theorem rawSupersatAt_witness :
    rawSupersatAt wA wT wU wu (fun _ : Fin 2 => 1 / (Fintype.card (Fin 2) : ℝ)) 1 1 1 1 := by
  intro σ hσ
  have h2 : (2 : ℝ) ^ ((1 : ℝ) * ((1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h2] at hσ
  refine le_trans ?_ (supersaturation_units_witness σ hσ)
  have h100 : (2 : ℝ) ^ (-(100 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) = ((2 : ℝ) ^ (100 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
    norm_num
  rw [h100]
  norm_num

end HadwigerAndPlane
