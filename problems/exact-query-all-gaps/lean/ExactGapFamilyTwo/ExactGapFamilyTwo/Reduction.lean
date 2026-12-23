import ExactGapFamilyTwo.Small
import ExactGapFamilyTwo.Minority
import ExactGapFamilyTwo.Sanity

/-!
# What the kernel gives for `Statement`

* `main_six_seven`: `Statement` at `n = 6` and `n = 7` (both halves).
* `U_top_of_B2`: for an even gap `d ≥ 2` the main routine `U(d + 4, d + 1)` (the upper half
  at `n = d + 4`) follows from one base of the subroutine, `R(d + 4, γ, d)` with `γ ≤ 1`, by
  one step of the main routine (`U_succ`) over `U(d + 2, d)` (`U_minority`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- **`Statement` at `n = 6, 7`.** -/
theorem main_six_seven (n : ℕ) (h6 : 6 ≤ n) (h7 : n ≤ 7) :
    IsLeast {T | ComputesExactly (exactFn n 2 (n - 2)) T} (n - 3) :=
  ⟨upper_six_seven n h6 h7, lower_half n h6⟩

/-- For an even gap `d`, the top step of the main routine needs only the base `R(d + 4, γ, d)`. -/
theorem U_top_of_B2 [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hd : 2 ≤ d) (hev : Even d) (hf : IsUnb χ f d) {γ : ℝ} (hγ : γ ≤ 1)
    (hR : R χ f (d + 4) γ d) : U χ f (d + 4) (d + 1) := by
  have hU := U_minority hχ hd hev hf
  rw [show d + 2 = d + 4 - 2 by omega] at hU
  exact U_succ hχ (m := d + 4) (by omega) hγ hR hU

end ExactGapFamilyTwo
