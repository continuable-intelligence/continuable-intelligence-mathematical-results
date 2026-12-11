import DualMeanValueTwo.RowTwo

set_option autoImplicit false

/-!
# The general Fejér step: `Re S_{k,m} ≥ 0` on the disk with diameter `[0, 1]`, all `k ≥ 1`, all `m`

`G_k(m)(ζ) = ∑_{j=1}^m C(m+k-j, k) ζ^j`. Pascal's rule gives `G_{k+1}(m+1) = G_{k+1}(m) + G_k(m+1)`,
so `G_{k+1}(m) = ∑_{i ≤ m} G_k(i)`: for `k ≥ 1` every `G_k(m)` is a nonnegative combination of the
Fejér kernels `G_1(i) = K_i`, whose real part is nonnegative on the disk (`re_fejer_nonneg_disk`).
Since `S_{k,m} = G_k(m)/C(m+k,k)`, the critical value at the point `1` satisfies `Re p ≥ 1` whenever
`Re v ≥ 1` (`one_le_norm_of_one_le_re`).
-/

namespace DualMeanValueTwo

open Finset Complex

/-- `G_k(m)(ζ) = ∑_{j=1}^m C(m+k-j, k) ζ^j`. -/
noncomputable def fejerK (k m : ℕ) (ζ : ℂ) : ℂ :=
  ∑ j ∈ Icc 1 m, ((m + k - j).choose k : ℂ) * ζ ^ j

lemma fejerK_succ (k m : ℕ) (ζ : ℂ) :
    fejerK (k + 1) (m + 1) ζ = fejerK (k + 1) m ζ + fejerK k (m + 1) ζ := by
  unfold fejerK
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
      (fun j => ((m + 1 + k - j).choose k : ℂ) * ζ ^ j)]
  have htop1 : m + 1 + (k + 1) - (m + 1) = k + 1 := by omega
  have htop2 : m + 1 + k - (m + 1) = k := by omega
  rw [htop1, htop2, Nat.choose_self, Nat.choose_self]
  have hmid : ∀ j ∈ Icc 1 m, ((m + 1 + (k + 1) - j).choose (k + 1) : ℂ) * ζ ^ j
      = ((m + (k + 1) - j).choose (k + 1) : ℂ) * ζ ^ j
        + ((m + 1 + k - j).choose k : ℂ) * ζ ^ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have e1 : m + 1 + (k + 1) - j = (m + k - j + 1) + 1 := by omega
    have e2 : m + (k + 1) - j = m + k - j + 1 := by omega
    have e3 : m + 1 + k - j = m + k - j + 1 := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ' (m + k - j + 1) k]
    push_cast; ring
  rw [Finset.sum_congr rfl hmid, Finset.sum_add_distrib]
  push_cast; ring

lemma fejerK_zero_right (k : ℕ) (ζ : ℂ) : fejerK k 0 ζ = 0 := by simp [fejerK]

lemma fejerK_one (m : ℕ) (ζ : ℂ) : fejerK 1 m ζ = fejer m ζ := by
  have hI : Icc 1 m = Ico 1 (m + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [fejerK, fejer, hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have e : m + 1 - (1 + i) = m - i := by omega
  rw [e, Nat.choose_one_right, Nat.cast_sub hi.le, add_comm 1 i]

/-- Every `G_k(m)`, `k ≥ 1`, has nonnegative real part on the closed disk with diameter `[0, 1]`. -/
theorem re_fejerK_nonneg_disk (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (ζ : ℂ)
    (h : Complex.normSq ζ ≤ ζ.re) : 0 ≤ (fejerK k m ζ).re := by
  induction k, hk using Nat.le_induction generalizing m with
  | base => rw [fejerK_one]; exact re_fejer_nonneg_disk m ζ h
  | succ k hk ih =>
    induction m with
    | zero => simp [fejerK_zero_right]
    | succ n ihn =>
      rw [fejerK_succ, Complex.add_re]
      exact add_nonneg ihn (ih (n + 1))

lemma coeff_K (k m j : ℕ) (hj : j ≤ m) :
    ((m.choose j : ℂ) / ((k + m).choose j : ℂ))
      = ((m + k - j).choose k : ℂ) / ((m + k).choose k : ℂ) := by
  have h := Nat.choose_mul (n := m + k) (k := m) (s := j) hj
  have e1 : (m + k).choose m = (m + k).choose k := Nat.choose_symm_of_eq_add rfl
  have e2 : (m + k - j).choose (m - j) = (m + k - j).choose k :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [e1, e2] at h
  have hp1 : 0 < (k + m).choose j := Nat.choose_pos (by omega)
  have hp2 : 0 < (m + k).choose k := Nat.choose_pos (by omega)
  have hne1 : ((k + m).choose j : ℂ) ≠ 0 := by exact_mod_cast hp1.ne'
  have hne2 : ((m + k).choose k : ℂ) ≠ 0 := by exact_mod_cast hp2.ne'
  rw [div_eq_div_iff hne1 hne2, add_comm k m]
  have hc : ((m + k).choose k : ℂ) * (m.choose j : ℂ)
      = ((m + k).choose j : ℂ) * ((m + k - j).choose k : ℂ) := by exact_mod_cast h
  linear_combination hc

/-- `S_{k,m} = G_k(m)/C(m+k,k)`. -/
lemma shiftedS_eq_fejerK (k m : ℕ) (ζ : ℂ) :
    shiftedS k m ζ = fejerK k m ζ / ((m + k).choose k : ℂ) := by
  rw [shiftedS, fejerK, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [coeff_K k m j hj.2]
  ring

/-- The general Fejér step: `Re S_{k,m} ≥ 0` on the closed disk with diameter `[0, 1]`, for every
`k ≥ 1` and every `m`. -/
theorem re_shiftedS_nonneg_disk (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (ζ : ℂ)
    (h : Complex.normSq ζ ≤ ζ.re) : 0 ≤ (shiftedS k m ζ).re := by
  rw [shiftedS_eq_fejerK]
  have e : ((m + k).choose k : ℂ) = (((m + k).choose k : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.div_ofReal_re]
  exact div_nonneg (re_fejerK_nonneg_disk k hk m ζ h) (by positivity)

/-- `Re v ≥ 1` puts `1 - 1/v` into the closed disk with diameter `[0, 1]`. -/
lemma normSq_le_re_of_one_le_re (v : ℂ) (hre : 1 ≤ v.re) :
    Complex.normSq (1 - v⁻¹) ≤ (1 - v⁻¹).re := by
  have hn : 0 < Complex.normSq v := by
    rw [Complex.normSq_pos]; intro h; rw [h] at hre; simp at hre; linarith
  have hn' : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im,
    Complex.one_re, Complex.one_im]
  set n := Complex.normSq v
  have e : (1 - v.re / n) * (1 - v.re / n) + (0 - -v.im / n) * (0 - -v.im / n)
      = 1 - 2 * (v.re / n) + (v.re * v.re + v.im * v.im) / (n * n) := by ring
  have e2 : (v.re * v.re + v.im * v.im) / (n * n) = 1 / n := by
    rw [← hn']; field_simp
  have e3 : 1 / n ≤ v.re / n := div_le_div_of_nonneg_right hre hn.le
  rw [e, e2]
  linarith

/-- For every `k ≥ 1`, `m` and `v` with `Re v ≥ 1`: `Re(1 + S_{k,m}(1 - 1/v)) ≥ 1`. -/
theorem one_le_re_of_one_le_re (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (v : ℂ) (hre : 1 ≤ v.re) :
    1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re := by
  rw [Complex.add_re, Complex.one_re]
  have := re_shiftedS_nonneg_disk k hk m _ (normSq_le_re_of_one_le_re v hre)
  linarith

theorem one_le_norm_of_one_le_re (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (v : ℂ) (hre : 1 ≤ v.re) :
    1 ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖ :=
  (one_le_re_of_one_le_re k hk m v hre).trans (Complex.re_le_norm _)

end DualMeanValueTwo
