import HarmonicRegion.Quality
import HarmonicRegion.Identities

set_option autoImplicit false

namespace HarmonicRegion

open GenContFract

theorem limitErr_bounds : 1 / 6 < limitErr ∧ limitErr < 1 / 5 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  unfold limitErr
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- The estimate of the second order, over the reals. -/
theorem delta_core {m f e s a D : ℝ} (hm : 100 ≤ m) (hs : 1 / 6 < s) (hs' : s < 1 / 5)
    (hf1 : 1 / (m + 5) + 1 / (m - 3) ≤ f) (hf2 : f ≤ 1 / (m + 4) + 1 / (m - 4))
    (ha : 100000 * m ^ 3 ≤ a) (he : |e - s| ≤ 4000 / a) (hD : m * D = e * (m + f) - s * m) :
    2 * s - 4 * s / m ≤ m ^ 2 * D ∧ m ^ 2 * D ≤ 2 * s + 2 * s / m := by
  have hm0 : 0 < m := by linarith
  have hm4 : 0 < m - 4 := by linarith
  have hm3 : 0 < m - 3 := by linarith
  have l1 : 2 - 2 / m ≤ m * f := by
    have h1 : 2 - 2 / m ≤ m * (1 / (m + 5) + 1 / (m - 3)) := by
      have e1 : m * (1 / (m + 5) + 1 / (m - 3)) - (2 - 2 / m)
          = (34 * m - 30) / (m * (m + 5) * (m - 3)) := by
        field_simp
        ring
      have : 0 ≤ (34 * m - 30) / (m * (m + 5) * (m - 3)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hf1 hm0.le)
  have l2 : m * f ≤ 2 + 1 / m := by
    have h1 : m * (1 / (m + 4) + 1 / (m - 4)) ≤ 2 + 1 / m := by
      have e1 : 2 + 1 / m - m * (1 / (m + 4) + 1 / (m - 4))
          = (m ^ 2 - 32 * m - 16) / (m * (m + 4) * (m - 4)) := by
        field_simp
        ring
      have : 0 ≤ (m ^ 2 - 32 * m - 16) / (m * (m + 4) * (m - 4)) :=
        div_nonneg (by nlinarith) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left hf2 hm0.le).trans h1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = m * f := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / m := ⟨_, rfl⟩
  have hmt : m * t = 1 := by rw [ht]; field_simp
  have e2 : 2 / m = 2 * t := by rw [ht]; ring
  have e3 : 4 * s / m = 4 * s * t := by rw [ht]; ring
  have e4 : 2 * s / m = 2 * s * t := by rw [ht]; ring
  rw [← hg, e2] at l1
  rw [← hg, ← ht] at l2
  rw [e3, e4]
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 100 := by
    rw [ht]
    exact one_div_le_one_div_of_le (by norm_num) hm
  have herr : |e - s| * (m ^ 2 + g) ≤ 1 / 20 * t := by
    have h1 : 4000 / a ≤ 1 / 25 * t ^ 3 := by
      have e5 : 1 / 25 * t ^ 3 = 1 / (25 * m ^ 3) := by rw [ht]; field_simp
      rw [e5, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) ha) (by positivity)]
      linarith
    have h2 : 0 ≤ m ^ 2 + g := by nlinarith
    have h3 : m ^ 2 + g ≤ 5 / 4 * m ^ 2 := by nlinarith
    have h4 : |e - s| * (m ^ 2 + g) ≤ 1 / 25 * t ^ 3 * (5 / 4 * m ^ 2) :=
      mul_le_mul (he.trans h1) h3 h2 (by positivity)
    have h5 : 1 / 25 * t ^ 3 * (5 / 4 * m ^ 2) = 1 / 20 * t * (m * t) ^ 2 := by ring
    rw [h5, hmt] at h4
    linarith
  have hmD : m ^ 2 * D = s * g + (e - s) * (m ^ 2 + g) := by
    rw [hg]
    linear_combination m * hD
  have habs : |(e - s) * (m ^ 2 + g)| ≤ 1 / 20 * t := by
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ m ^ 2 + g)]
    exact herr
  have hb := abs_le.1 habs
  have hs0 : 0 < s := by linarith
  have g1 : s * (2 - 2 * t) ≤ s * g := mul_le_mul_of_nonneg_left l1 hs0.le
  have g2 : s * g ≤ s * (2 + t) := mul_le_mul_of_nonneg_left l2 hs0.le
  have hst : 1 / 6 * t ≤ s * t := mul_le_mul_of_nonneg_right hs.le ht0.le
  rw [hmD]
  constructor <;> linarith

end HarmonicRegion
