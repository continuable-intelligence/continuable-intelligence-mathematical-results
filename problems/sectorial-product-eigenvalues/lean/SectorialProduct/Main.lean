import SectorialProduct.Comparison
import SectorialProduct.Singular

set_option autoImplicit false

/-!
# The main theorem
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {α β : ℝ}

/-! ## Scalar matrices -/

lemma norm_one_add_tan (h0 : 0 ≤ α) (h1 : α < π / 2) :
    ‖1 + (tan α : ℂ) * Complex.I‖ = (cos α)⁻¹ := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have h2 : (cos α)⁻¹ ^ 2 = 1 + tan α ^ 2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq α]
  rw [← Real.sqrt_sq (inv_pos.mpr hc).le, Complex.norm_def, h2, Complex.normSq_apply]
  congr 1
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  ring

/-- The scalar matrix `(1 + i t) I`. -/
noncomputable def scalarMatrix (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun _ => 1 + (t : ℂ) * Complex.I

lemma sector_scalarMatrix {t : ℝ} (h : |t| ≤ tan α) : Sector α (scalarMatrix n t) := by
  intro x hx
  have hform : star x ⬝ᵥ scalarMatrix n t *ᵥ x =
      ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I) := by
    rw [scalarMatrix, dotProduct, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    ring
  have hpos : 0 < ∑ i, Complex.normSq (x i) := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj)
      (Finset.single_le_sum (f := fun i => Complex.normSq (x i))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j))
  rw [hform, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  refine ⟨hpos, ?_⟩
  rw [abs_mul, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right h hpos.le

lemma hermitianPart_scalarMatrix (t : ℝ) : hermitianPart (scalarMatrix n t) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [hermitianPart, scalarMatrix, Matrix.smul_apply, Matrix.add_apply,
      conjTranspose_apply, diagonal_apply_eq, one_apply_eq]
    simp
    ring
  · simp [hermitianPart, scalarMatrix, h, diagonal_apply_ne]

lemma moduli_diagonal_const (z : ℂ) :
    moduli (diagonal fun _ : Fin n => z) = List.replicate n ‖z‖ := by
  refine moduli_eq (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_
  rw [roots_diagonal, Multiset.map_map]
  simp [Multiset.coe_replicate]

lemma largest_diagonal_const {k : ℕ} (hk : k ≤ n) (z : ℂ) :
    largest k (diagonal fun _ : Fin n => z) = ‖z‖ ^ k := by
  rw [largest, moduli_diagonal_const, List.take_replicate, min_eq_left hk, List.prod_replicate]

lemma smallest_diagonal_const {k : ℕ} (hk : k ≤ n) (z : ℂ) :
    smallest k (diagonal fun _ : Fin n => z) = ‖z‖ ^ k := by
  rw [smallest, moduli_diagonal_const, List.drop_replicate, List.prod_replicate,
    Nat.sub_sub_self hk]

lemma scalarMatrix_mul (t u : ℝ) : scalarMatrix n t * scalarMatrix n u =
    diagonal fun _ => (1 + (t : ℂ) * Complex.I) * (1 + (u : ℂ) * Complex.I) := by
  rw [scalarMatrix, scalarMatrix, diagonal_mul_diagonal]

lemma one_eq_diagonal : (1 : Matrix (Fin n) (Fin n) ℂ) = diagonal fun _ => 1 := diagonal_one.symm

/-! ## The four sharp constants -/

theorem isLeast_largest (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2) {k : ℕ}
    (hk : k ≤ n) :
    IsLeast (UpperConstants (n := n) α β (largest k)) ((cos α * cos β)⁻¹ ^ k) := by
  refine ⟨fun A B hA hB => largest_le hα0 hα1 hβ0 hβ1 hk hA hB, fun c hc => ?_⟩
  have h := hc (scalarMatrix n (tan α)) (scalarMatrix n (tan β))
    (sector_scalarMatrix (abs_of_nonneg (tan_nonneg' hα0 hα1)).le)
    (sector_scalarMatrix (abs_of_nonneg (tan_nonneg' hβ0 hβ1)).le)
  rw [hermitianPart_scalarMatrix, hermitianPart_scalarMatrix, Matrix.mul_one, scalarMatrix_mul,
    one_eq_diagonal, largest_diagonal_const hk, largest_diagonal_const hk, norm_mul,
    norm_one_add_tan hα0 hα1, norm_one_add_tan hβ0 hβ1, norm_one, one_pow, mul_one,
    ← mul_inv] at h
  exact h

theorem isGreatest_smallest (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    {k : ℕ} (hk : k ≤ n) :
    IsGreatest (LowerConstants (n := n) α β (smallest k)) 1 := by
  refine ⟨fun A B hA hB => by
    rw [one_mul]
    exact smallest_le hα0 hα1 hβ0 hβ1 hA hB, fun c hc => ?_⟩
  have h := hc (scalarMatrix n 0) (scalarMatrix n 0)
    (sector_scalarMatrix (by rw [abs_zero]; exact tan_nonneg' hα0 hα1))
    (sector_scalarMatrix (by rw [abs_zero]; exact tan_nonneg' hβ0 hβ1))
  rw [hermitianPart_scalarMatrix, Matrix.mul_one, scalarMatrix_mul, one_eq_diagonal,
    smallest_diagonal_const hk, smallest_diagonal_const hk] at h
  simpa using h

lemma singular_eq_largest (M : Matrix (Fin n) (Fin n) ℂ) : singular n M = largest n M := by
  rw [singular_self, largest_self]

lemma singular_eq_smallest (M : Matrix (Fin n) (Fin n) ℂ) : singular n M = smallest n M := by
  have h := largest_mul_smallest n M
  rw [Nat.sub_self] at h
  rw [singular_self, ← h]
  simp [largest]

theorem isLeast_singular (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2) :
    IsLeast (UpperConstants (n := n) α β (singular n)) ((cos α * cos β)⁻¹ ^ n) := by
  have h : (singular n : Matrix (Fin n) (Fin n) ℂ → ℝ) = largest n := funext singular_eq_largest
  rw [h]
  exact isLeast_largest hα0 hα1 hβ0 hβ1 le_rfl

theorem isGreatest_singular (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2) :
    IsGreatest (LowerConstants (n := n) α β (singular n)) 1 := by
  have h : (singular n : Matrix (Fin n) (Fin n) ℂ → ℝ) = smallest n :=
    funext singular_eq_smallest
  rw [h]
  exact isGreatest_smallest hα0 hα1 hβ0 hβ1 le_rfl

/-! ## `1 ≤ k < n` -/

theorem lowerConstants_largest (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {c : ℝ}
    (hc : c ∈ LowerConstants (n := n) α β (largest k)) :
    c ≤ ((1 + sin α) * (1 + sin β))⁻¹ := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 + (p + q) := ⟨n - 2 - p, by omega⟩
  obtain ⟨A, B, r, δ, hA, hB, -, hr, -, h1, h2⟩ := exists_extremal hα0 hα1 hβ0 hβ1 p q
  have h := hc A B hA hB
  rw [largest_of_moduli h1, largest_of_moduli h2, mul_one, hr] at h
  exact h

theorem upperConstants_smallest (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {c : ℝ}
    (hc : c ∈ UpperConstants (n := n) α β (smallest k)) :
    ((1 - sin α) * (1 - sin β))⁻¹ ≤ c := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = 2 + (p + q) := ⟨n - 2 - q, by omega⟩
  obtain ⟨A, B, r, δ, hA, hB, hδ, -, hr, h1, h2⟩ := exists_extremal hα0 hα1 hβ0 hβ1 p q
  have h := hc A B hA hB
  rw [smallest_of_moduli h1, smallest_of_moduli h2, hr, mul_assoc] at h
  exact le_of_mul_le_mul_right h (mul_pos hδ (pow_pos hδ q))

/-! ## The reverse inequalities -/

theorem mem_lowerConstants_largest (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β)
    (hβ1 : β < π / 2) {k : ℕ} (hk : k ≤ n) :
    (sineFactor n α β)⁻¹ ^ k ∈ LowerConstants (n := n) α β (largest k) := by
  intro A B hA hB
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    simp [largest]
  have h := largest_hermitianPart_le hα0 hα1 hβ0 hβ1 hA hB hk
  rwa [inv_pow, inv_mul_le_iff₀ (pow_pos (sineFactor_pos hα0 hα1 hβ0 hβ1 hn) k)]

theorem mem_upperConstants_smallest (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β)
    (hβ1 : β < π / 2) (k : ℕ) :
    (cos α * cos β)⁻¹ ^ n * sineFactor n α β ^ (n - k) ∈
      UpperConstants (n := n) α β (smallest k) := by
  intro A B hA hB
  have h1 := largest_hermitianPart_le hα0 hα1 hβ0 hβ1 hA hB (Nat.sub_le n k)
  have h2 := largest_le hα0 hα1 hβ0 hβ1 le_rfl hA hB
  rw [largest_self, largest_self, ← largest_mul_smallest k (A * B),
    ← largest_mul_smallest k (hermitianPart A * hermitianPart B)] at h2
  have hdet : 0 < ‖(A * B).det‖ := by
    rw [norm_pos_iff, det_mul]
    exact mul_ne_zero hA.det_ne_zero hB.det_ne_zero
  have hp : 0 < largest (n - k) (A * B) := by
    refine lt_of_le_of_ne (largest_nonneg _ _) fun h => ?_
    rw [← largest_mul_smallest k (A * B), ← h, zero_mul] at hdet
    exact lt_irrefl _ hdet
  have hc : 0 ≤ (cos α * cos β)⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr (mul_nonneg
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hα1.le⟩)
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hβ1.le⟩))) n
  have hq := smallest_nonneg k (hermitianPart A * hermitianPart B)
  refine le_of_mul_le_mul_left ?_ hp
  refine h2.trans ?_
  calc (cos α * cos β)⁻¹ ^ n * (largest (n - k) (hermitianPart A * hermitianPart B) *
        smallest k (hermitianPart A * hermitianPart B)) ≤
      (cos α * cos β)⁻¹ ^ n * (sineFactor n α β ^ (n - k) * largest (n - k) (A * B) *
        smallest k (hermitianPart A * hermitianPart B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hq) hc
    _ = _ := by ring

/-- For `n = 2` the bounds of both sides meet. -/
theorem sharp_two (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2) :
    IsGreatest (LowerConstants (n := 2) α β (largest 1)) ((1 + sin α) * (1 + sin β))⁻¹ ∧
      IsLeast (UpperConstants (n := 2) α β (smallest 1)) ((1 - sin α) * (1 - sin β))⁻¹ := by
  have hca : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩
  have hcb : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ1⟩
  have hsa := sin_sq_add_cos_sq α
  have hsb := sin_sq_add_cos_sq β
  have ha : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  have hb : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [pi_pos])
  have ha1 : sin α < 1 := by nlinarith
  have hb1 : sin β < 1 := by nlinarith
  have hS : sineFactor 2 α β = (1 + sin α) * (1 + sin β) := by
    rw [sineFactor]
    norm_num
  have h1 := mem_lowerConstants_largest hα0 hα1 hβ0 hβ1 (n := 2) (k := 1) one_le_two
  have h2 := mem_upperConstants_smallest hα0 hα1 hβ0 hβ1 (n := 2) 1
  have e : (cos α * cos β)⁻¹ ^ 2 * ((1 + sin α) * (1 + sin β)) =
      ((1 - sin α) * (1 - sin β))⁻¹ := by
    have ha2 : cos α ^ 2 = (1 - sin α) * (1 + sin α) := by linarith
    have hb2 : cos β ^ 2 = (1 - sin β) * (1 + sin β) := by linarith
    have n1 : 1 - sin α ≠ 0 := by linarith
    have n2 : 1 - sin β ≠ 0 := by linarith
    have n3 : 1 + sin α ≠ 0 := by linarith
    have n4 : 1 + sin β ≠ 0 := by linarith
    rw [inv_pow, mul_pow, ha2, hb2]
    field_simp
  rw [hS, pow_one] at h1
  rw [hS, Nat.add_one_sub_one, pow_one, e] at h2
  exact ⟨⟨h1, fun c hc => lowerConstants_largest hα0 hα1 hβ0 hβ1 le_rfl one_lt_two hc⟩,
    ⟨h2, fun c hc => upperConstants_smallest hα0 hα1 hβ0 hβ1 le_rfl one_lt_two hc⟩⟩

/-! ## The statement -/

/-- The comparison of the eigenvalues and of the singular values of `A * B` and `Re A * Re B`. -/
theorem main : Statement := by
  intro n k α β hα0 hα1 hβ0 hβ1 hk
  refine ⟨isLeast_largest hα0 hα1 hβ0 hβ1 hk, isGreatest_smallest hα0 hα1 hβ0 hβ1 hk,
    ⟨isLeast_singular hα0 hα1 hβ0 hβ1, isGreatest_singular hα0 hα1 hβ0 hβ1⟩,
    ⟨mem_lowerConstants_largest hα0 hα1 hβ0 hβ1 hk,
      mem_upperConstants_smallest hα0 hα1 hβ0 hβ1 k⟩, fun h1 hkn =>
    ⟨fun c hc => lowerConstants_largest hα0 hα1 hβ0 hβ1 h1 hkn hc,
      fun c hc => upperConstants_smallest hα0 hα1 hβ0 hβ1 h1 hkn hc, fun hpos => ?_⟩, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 + (p + q) := ⟨n - 2 - p, by omega⟩
    rcases hpos with h | h
    · exact ⟨upperConstants_singular h hα1 hβ0 hβ1 p q,
        fun c hc => lowerConstants_singular h hα1 hβ0 hβ1 p q hc⟩
    · refine ⟨?_, fun c hc =>
        lowerConstants_singular h hβ1 hα0 hα1 p q (lowerConstants_swap hc)⟩
      rw [Set.eq_empty_iff_forall_notMem]
      intro c hc
      have h' := upperConstants_swap hc
      rw [upperConstants_singular h hβ1 hα0 hα1 p q] at h'
      exact h'
  · rintro rfl rfl
    exact sharp_two hα0 hα1 hβ0 hβ1

end SectorialProduct
