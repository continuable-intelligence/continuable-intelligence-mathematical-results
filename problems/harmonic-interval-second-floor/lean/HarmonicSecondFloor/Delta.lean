import HarmonicSecondFloor.Quality
import HarmonicSecondFloor.Identities

set_option autoImplicit false

namespace HarmonicSecondFloor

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

/-- Two equal differences have equal indices. -/
theorem delta_ne {m m' s D : ℝ} (hm : 100 ≤ m) (hs : 0 < s) (hm' : m + 4 ≤ m')
    (h1 : 2 * s - 4 * s / m ≤ m ^ 2 * D) (h2 : m' ^ 2 * D ≤ 2 * s + 2 * s / m') : False := by
  have hm0 : 0 < m := by linarith
  have hm'0 : 0 < m' := by linarith
  have a1 : 2 * s * (m - 2) ≤ m ^ 3 * D := by
    have := mul_le_mul_of_nonneg_left h1 hm0.le
    have e : m * (2 * s - 4 * s / m) = 2 * s * (m - 2) := by field_simp; ring
    rw [e] at this
    linarith [show m * (m ^ 2 * D) = m ^ 3 * D by ring]
  have a2 : m' ^ 3 * D ≤ 2 * s * (m' + 1) := by
    have := mul_le_mul_of_nonneg_left h2 hm'0.le
    have e : m' * (2 * s + 2 * s / m') = 2 * s * (m' + 1) := by field_simp
    rw [e] at this
    linarith [show m' * (m' ^ 2 * D) = m' ^ 3 * D by ring]
  have a3 : 2 * s * (m - 2) * m' ^ 3 ≤ 2 * s * (m' + 1) * m ^ 3 := by
    have b1 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ m' ^ 3)
    have b2 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ m ^ 3)
    linarith [show m ^ 3 * D * m' ^ 3 = m' ^ 3 * D * m ^ 3 by ring]
  have a4 : (m - 2) * m' ^ 3 ≤ (m' + 1) * m ^ 3 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * s)
    linarith
  have a5 : (m + 4) ^ 2 * m' ≤ m' ^ 3 := by
    have : (m + 4) ^ 2 ≤ m' ^ 2 := by gcongr
    have := mul_le_mul_of_nonneg_right this hm'0.le
    linarith [show m' ^ 2 * m' = m' ^ 3 by ring]
  have a6 := mul_le_mul_of_nonneg_left a5 (by linarith : 0 ≤ m - 2)
  have a7 : m ^ 3 + 5 * m ^ 2 ≤ (m - 2) * (m + 4) ^ 2 := by nlinarith
  have a8 := mul_le_mul_of_nonneg_right a7 hm'0.le
  have a9 : m ^ 2 * m < 5 * m ^ 2 * m' := by
    have : 0 < m ^ 2 := by positivity
    nlinarith
  linarith [show m ^ 2 * m = m ^ 3 by ring]

/-- A convergent of `v` at a positive distance from `v` has a bounded index. -/
theorem fib_le_of_close {v δ : ℝ} {j : ℕ} (hδ : 0 < δ)
    (h : δ ≤ |v - (GenContFract.of v).convs j|) : (Nat.fib (j + 1) : ℝ) ^ 2 * δ ≤ 1 := by
  have hnt : ¬ (GenContFract.of v).TerminatedAt j := fun ht => by
    rw [← of_correctness_of_terminatedAt ht, sub_self, abs_zero] at h
    linarith
  have h1 := abs_sub_convs_le hnt
  have h2 : (Nat.fib (j + 1) : ℝ) ≤ (GenContFract.of v).dens j :=
    succ_nth_fib_le_of_nth_den (Or.inr fun ht => hnt (terminated_stable (Nat.sub_le j 1) ht))
  have h3 : (GenContFract.of v).dens j ≤ (GenContFract.of v).dens (j + 1) := of_den_mono
  have hf : (1 : ℝ) ≤ Nat.fib (j + 1) := by exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos j)
  have hB : 0 < (GenContFract.of v).dens j := by linarith
  have hBB : 0 < (GenContFract.of v).dens j * (GenContFract.of v).dens (j + 1) :=
    mul_pos hB (hB.trans_le h3)
  have h4 : δ * ((GenContFract.of v).dens j * (GenContFract.of v).dens (j + 1)) ≤ 1 := by
    have := h.trans h1
    rwa [le_div_iff₀ hBB] at this
  have h5 : (Nat.fib (j + 1) : ℝ) ^ 2
      ≤ (GenContFract.of v).dens j * (GenContFract.of v).dens (j + 1) := by
    rw [sq]
    exact mul_le_mul h2 (h2.trans h3) (by linarith) hB.le
  have h6 := mul_le_mul_of_nonneg_left h5 hδ.le
  linarith

theorem two_pow_le_fib (i : ℕ) : 2 ^ i ≤ Nat.fib (2 * i + 2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : Nat.fib (2 * (i + 1) + 2) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3) :=
      Nat.fib_add_two
    have h2 : Nat.fib (2 * i + 2) ≤ Nat.fib (2 * i + 3) := Nat.fib_le_fib_succ
    rw [pow_succ]
    omega

end HarmonicSecondFloor
