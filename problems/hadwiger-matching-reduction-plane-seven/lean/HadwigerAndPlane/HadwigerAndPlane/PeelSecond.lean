import Mathlib
import HadwigerAndPlane.PeelProc

set_option autoImplicit false

/-!
# The budgets and the second start of the peeling

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: eq:pin-budgets and eq:law-budgets (Section 4) and the proof of Lemma
lem:peeling (c). Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is
not used. All parameters are arguments.

* `budget_hK`: for `0 < ζ ≤ 1`, `ε < ζ / 4`, `0 ≤ D`, the rank budget `⌈4 (D + 1) / ζ⌉` meets the
  condition `D + ζ ≤ (ζ - ε) K₁` of `peel_partition` (used at `D` for part (a) and at `D'` for
  part (c)).
* `law_budget_le`: `K₁ + u₀ + ⌈4 (D' + 1) / ζ⌉ ≤ ⌈10 (D + K₁ + u₀ + 10) / ζ⌉ = K` with
  `D' = D + K₁ + u₀ + 5` (the total pin dimension of part (c) stays within `K`).
* `split_discard_le`: the parts of a leaf with mass below `θ M` carry at most `|parts| θ M`.
* `split_density_le` and `second_start_density`: a retained part of relative mass at least
  `2 ^ (-(u₀ + 1) N)` of a leaf with density `2 ^ ((D + K₁ + 1) N) ν` has density at most
  `2 ^ ((D + K₁ + u₀ + 5) N) ν` (eq:second-peeling-start).
* Fixed instance (regression guard, not evidence): `peel_budget_witness`.
-/

namespace HadwigerAndPlane

open Real

section PeelSecond

/-- eq:pin-budgets (Section 4): the rank budget `⌈4 (D + 1) / ζ⌉` satisfies the condition
`D + ζ ≤ (ζ - ε) K₁` of `peel_partition` when `ε < ζ / 4`. -/
theorem budget_hK {D ζ ε : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : ε < ζ / 4) (hD : 0 ≤ D) :
    D + ζ ≤ (ζ - ε) * (⌈4 * (D + 1) / ζ⌉₊ : ℝ) := by
  set y := 4 * (D + 1) / ζ with hy
  have hy0 : 0 ≤ y := by positivity
  have hyζ : y * ζ = 4 * (D + 1) := div_mul_cancel₀ _ hζ.ne'
  have hc : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hpos : 0 ≤ ζ - ε := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hc hpos, mul_le_mul_of_nonneg_right hε.le hy0]

/-- eq:law-budgets (Section 4) with eq:second-peeling-start: the old pins `K₁ + u₀` and the second
budget `⌈4 (D' + 1) / ζ⌉`, `D' = D + K₁ + u₀ + 5`, stay within `K = ⌈10 (D + K₁ + u₀ + 10) / ζ⌉`. -/
theorem law_budget_le {D ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hD : 0 ≤ D) (K₁ u₀ : ℕ) :
    K₁ + u₀ + ⌈4 * (D + K₁ + u₀ + 5 + 1) / ζ⌉₊ ≤ ⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ := by
  set s : ℝ := (K₁ : ℝ) + u₀ with hs
  have hs0 : 0 ≤ s := by positivity
  set x := 4 * (D + K₁ + u₀ + 5 + 1) / ζ with hx
  have hx0 : 0 ≤ x := by positivity
  have hxζ : x * ζ = 4 * (D + K₁ + u₀ + 5 + 1) := div_mul_cancel₀ _ hζ.ne'
  have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hmain : s + 1 + x ≤ 10 * (D + K₁ + u₀ + 10) / ζ := by
    rw [le_div_iff₀ hζ]
    nlinarith [mul_nonneg (sub_nonneg.2 hζ1) (by linarith : (0 : ℝ) ≤ s + 1)]
  have hfin : ((K₁ + u₀ + ⌈x⌉₊ : ℕ) : ℝ) ≤ (⌈10 * (D + K₁ + u₀ + 10) / ζ⌉₊ : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (10 * (D + K₁ + u₀ + 10) / ζ)]
  exact_mod_cast hfin

/-- Lemma lem:peeling (c), the discard after splitting (Section 4): the parts whose mass is below
`θ M` carry at most `|parts| θ M`. -/
theorem split_discard_le {ι : Type*} (s : Finset ι) (m : ι → ℝ) {θ M : ℝ} (hθM : 0 ≤ θ * M) :
    ∑ i ∈ s.filter (fun i => m i < θ * M), m i ≤ s.card * (θ * M) := by
  calc ∑ i ∈ s.filter (fun i => m i < θ * M), m i
      ≤ ∑ _i ∈ s.filter (fun i => m i < θ * M), θ * M := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact (Finset.mem_filter.1 hi).2.le
    _ = (s.filter (fun i => m i < θ * M)).card * (θ * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ s.card * (θ * M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hθM

variable {X : Type*}

/-- Lemma lem:peeling (c), the density of a retained part (Section 4): a part `Λ'` retaining at
least `θ` of the mass of a leaf `Λ` with density `2 ^ (a N) ν` has density at most
`θ⁻¹ 2 ^ (a N) ν`. -/
theorem split_density_le {σ ν : X → ℝ} {Λ Λ' : Finset X} {a θ N : ℝ} (hθ : 0 < θ)
    (hpos : 0 < ∑ y ∈ Λ, σ y) (hret : θ * ∑ y ∈ Λ, σ y ≤ ∑ y ∈ Λ', σ y)
    (hσ : ∀ x ∈ Λ', 0 ≤ σ x)
    (hdens : ∀ x ∈ Λ', σ x / ∑ y ∈ Λ, σ y ≤ (2 : ℝ) ^ (a * N) * ν x) :
    ∀ x ∈ Λ', σ x / ∑ y ∈ Λ', σ y ≤ θ⁻¹ * ((2 : ℝ) ^ (a * N) * ν x) := by
  intro x hx
  have hθS : 0 < θ * ∑ y ∈ Λ, σ y := mul_pos hθ hpos
  have e : σ x / (θ * ∑ y ∈ Λ, σ y) = θ⁻¹ * (σ x / ∑ y ∈ Λ, σ y) := by
    field_simp
  calc σ x / ∑ y ∈ Λ', σ y ≤ σ x / (θ * ∑ y ∈ Λ, σ y) :=
        div_le_div_of_nonneg_left (hσ x hx) hθS hret
    _ = θ⁻¹ * (σ x / ∑ y ∈ Λ, σ y) := e
    _ ≤ θ⁻¹ * ((2 : ℝ) ^ (a * N) * ν x) :=
        mul_le_mul_of_nonneg_left (hdens x hx) (inv_nonneg.2 hθ.le)

/-- eq:second-peeling-start (Section 4): a retained part of relative mass at least
`2 ^ (-(u₀ + 1) N)` of a leaf of density `2 ^ ((D + K₁ + 1) N) ν` (`peel_partition_density`) has
density at most `2 ^ (D' N) ν`, `D' = D + K₁ + u₀ + 5`. -/
theorem second_start_density {σ ν : X → ℝ} {Λ Λ' : Finset X} {D K₁ u₀ N : ℝ} (hN : 0 ≤ N)
    (hν : ∀ x, 0 ≤ ν x) (hpos : 0 < ∑ y ∈ Λ, σ y)
    (hret : (2 : ℝ) ^ (-(u₀ + 1) * N) * ∑ y ∈ Λ, σ y ≤ ∑ y ∈ Λ', σ y)
    (hσ : ∀ x ∈ Λ', 0 ≤ σ x)
    (hdens : ∀ x ∈ Λ', σ x / ∑ y ∈ Λ, σ y ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x) :
    ∀ x ∈ Λ', σ x / ∑ y ∈ Λ', σ y ≤ (2 : ℝ) ^ ((D + K₁ + u₀ + 5) * N) * ν x := by
  intro x hx
  have h := split_density_le (by positivity) hpos hret hσ hdens x hx
  have e : ((2 : ℝ) ^ (-(u₀ + 1) * N))⁻¹ * ((2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x) =
      (2 : ℝ) ^ ((D + K₁ + u₀ + 2) * N) * ν x := by
    rw [← Real.rpow_neg two_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
    congr 2
    ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (hν x))

/-- Fixed instance (regression guard, not evidence): the hypotheses of `budget_hK` and
`law_budget_le` hold at `ζ = 1 / 2`, `ε = 0`, `D = 0`, and those of `split_density_le` on one point
with `σ = ν = 1`, `θ = 1`, `a = N = 0`. -/
theorem peel_budget_witness :
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 / 4 ∧ (0 : ℝ) ≤ 0) ∧
      ((0 : ℝ) < 1 ∧ (0 : ℝ) < ∑ _y ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) ∧
        1 * ∑ _y ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) ≤
          ∑ _y ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) ∧
        ∀ _x ∈ (Finset.univ : Finset (Fin 1)),
          (1 : ℝ) / ∑ _y ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) ≤
            (2 : ℝ) ^ ((0 : ℝ) * 0) * 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, le_rfl⟩, by norm_num, by simp, by simp,
    fun _ _ => by simp⟩

end PeelSecond

end HadwigerAndPlane
