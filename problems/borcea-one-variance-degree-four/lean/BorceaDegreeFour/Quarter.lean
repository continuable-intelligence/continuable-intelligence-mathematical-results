import BorceaDegreeFour.BoxTests

set_option autoImplicit false

/-!
# The quarter slice, one test for all of `K4cBoxR`

Walsh's coincidence theorem in the normal form (`box_of_apolar`) with the triple `(1/4, k, k)`.
In the normal form `F = t (t - 1)(t - b)(t - d)` the polar form of `F'` on this triple is a
quadratic in `k`:
`2 apolarForm 1 b d (1/4) k k = qA k² + qB k + qC` with `qA = -6 (b + d)`,
`qB = 5 (b + d) + 8 b d - 3`, `qC = (b + d) - 5 b d` (`apolarForm_quarter`). The point `1/4` lies in
the closed disk of radius `R = (1 + ‖y‖)/4` about `0`, so a zero `k` of the quadratic with
`‖k‖ ≤ R` gives a critical point `w` with `4 ‖w‖ ≤ 1 + ‖y‖`. Rouché in degree two
(`exists_root_of_rouche_two`) gives such a zero when `‖qA‖ R² + ‖qC‖ < ‖qB‖ R`, and
`(x + y)² ≤ 2x² + 2y²` turns this into the polynomial inequality
`‖qA‖² T⁴ + 256 ‖qC‖² < 8 ‖qB‖² T²` (`T = 1 + ‖y‖`, `box_of_quarter`).

At the regular 4-gon (`s = t = 1/2`, `y = i`) this inequality is an equality (`qA = -6`,
`qB = 6`, `qC = -3/2`, `T = 2`: `576 + 576 = 1152`), and the slice returns the double zero
`k = 1/2`, the triple critical point. The 4-gon is not in the domain of `K4cBoxR` (GH at `b`, `d`
and PROD are strict there and equalities at the 4-gon).

The polynomial form with the factor `2` is not enough on the whole domain of `K4cBoxR`: near the
double zero `b = d = 1/(2√2)`, `y → 0`, Rouché holds but `‖qC‖/(‖qA‖R²)` is far from `1`; the
split by `‖y‖` and a second pole are in `Slice.lean`. `boxRho_sq_le` bounds the DISK radius.
-/

namespace BorceaDegreeFour

/-- Leading coefficient of the quarter slice (twice the polar form on `(1/4, k, k)`). -/
def quarterA (b d : ℂ) : ℂ := -6 * (b + d)

/-- Middle coefficient of the quarter slice. -/
def quarterB (b d : ℂ) : ℂ := 5 * (b + d) + 8 * (b * d) - 3

/-- Constant coefficient of the quarter slice. -/
def quarterC (b d : ℂ) : ℂ := (b + d) - 5 * (b * d)

/-- The polar form of `F'` on the triple `(1/4, k, k)` is the quarter quadratic. -/
lemma apolarForm_quarter (b d k : ℂ) :
    2 * apolarForm 1 b d (1 / 4) k k = quarterA b d * k ^ 2 + quarterB b d * k + quarterC b d := by
  unfold apolarForm quarterA quarterB quarterC; ring

/-- Rouché (Lemma 6(a) of the note) on the quarter slice: `‖qA‖² T⁴ + 256 ‖qC‖² < 8 ‖qB‖² T²`
with `1 ≤ T` gives a critical point `w_j` with `4 ‖w_j‖ ≤ T`. -/
theorem box_of_quarter (b d w₁ w₂ w₃ : ℂ) (T : ℝ) (hT : 1 ≤ T) (hV : CritVieta b d w₁ w₂ w₃)
    (h : ‖quarterA b d‖ ^ 2 * T ^ 4 + 256 * ‖quarterC b d‖ ^ 2 <
      8 * ‖quarterB b d‖ ^ 2 * T ^ 2) :
    4 * ‖w₁‖ ≤ T ∨ 4 * ‖w₂‖ ≤ T ∨ 4 * ‖w₃‖ ≤ T := by
  set R := T / 4 with hR
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  set α := ‖quarterA b d‖
  set β := ‖quarterB b d‖
  set γ := ‖quarterC b d‖
  have hα : 0 ≤ α := norm_nonneg _
  have hβ : 0 ≤ β := norm_nonneg _
  have hγ : 0 ≤ γ := norm_nonneg _
  have hT4 : T = 4 * R := by rw [hR]; ring
  have key : α * R ^ 2 + γ < β * R := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ β * R := mul_nonneg hβ hR0
    have hsq : (β * R) ^ 2 ≤ (α * R ^ 2 + γ) ^ 2 := pow_le_pow_left₀ h0 hc 2
    rw [hT4] at h
    nlinarith [sq_nonneg (α * R ^ 2 - γ)]
  obtain ⟨k, hk, hkR⟩ :=
    exists_root_of_rouche_two (quarterA b d) (quarterB b d) (quarterC b d) R key
  have hΦ : apolarForm 1 b d (1 / 4) k k = 0 := by
    have e := apolarForm_quarter b d k
    rw [hk] at e
    linear_combination e / 2
  have hq : ‖(1 / 4 : ℂ)‖ ≤ R := by
    rw [norm_div, norm_one, Complex.norm_ofNat, hR]; linarith
  rcases box_of_apolar b d w₁ w₂ w₃ (1 / 4) k k R hV hΦ hq hkR.le hkR.le with h' | h' | h'
  · exact Or.inl (by rw [hT4]; linarith)
  · exact Or.inr (Or.inl (by rw [hT4]; linarith))
  · exact Or.inr (Or.inr (by rw [hT4]; linarith))

/-- The radius of the test DISK is at most `√(‖y‖² + (1 - s)²)`. -/
lemma boxRho_sq_le (s t : ℝ) (y : ℂ) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    boxRho s t y ^ 2 ≤ ‖y‖ ^ 2 + (1 - s) ^ 2 := by
  have hN := norm_nonneg y
  have h0 : 0 ≤ boxRho s t y := le_trans (by linarith) (le_max_right _ _)
  rcases le_total ‖y‖ (1 - s) with h | h
  · have hle : boxRho s t y ≤ 1 - s :=
      max_le (max_le (by nlinarith) (by nlinarith)) le_rfl
    nlinarith
  · have hle : boxRho s t y ≤ ‖y‖ :=
      max_le (max_le (by nlinarith) (by nlinarith)) h
    nlinarith

end BorceaDegreeFour
