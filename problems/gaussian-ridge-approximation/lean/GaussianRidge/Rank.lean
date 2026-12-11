import Mathlib

set_option autoImplicit false

/-!
# Trace against rank
-/

namespace GaussianRidge

open Matrix MatrixOrder

/-- For a positive semidefinite matrix `B` of size `r` with unit diagonal,
`(∑ a_i)² ≤ r ∑ a_i a_j B_ij²`. -/
theorem sq_sum_le_of_posSemidef {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef)
    (h1 : ∀ i, B i i = 1) (a : Fin r → ℝ) :
    (∑ i, a i) ^ 2 ≤ r * ∑ i, ∑ j, a i * a j * B i j ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hB.nonneg
  have hBC : ∀ i j, B i j = ∑ k, C k i * C k j := fun i j => by
    rw [hC, star_eq_conjTranspose]; simp [Matrix.mul_apply]
  set M : Matrix (Fin r) (Fin r) ℝ := fun k l => ∑ i, a i * (C k i * C l i) with hM
  have htr : ∑ k, M k k = ∑ i, a i := by
    simp only [hM]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← hBC, h1, mul_one]
  have hF : ∑ k, ∑ l, M k l ^ 2 = ∑ i, ∑ j, a i * a j * B i j ^ 2 := by
    have e : ∀ k l, M k l ^ 2 =
        ∑ i, ∑ j, a i * a j * ((C k i * C k j) * (C l i * C l j)) := fun k l => by
      rw [sq, hM, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [e]
    calc ∑ k, ∑ l, ∑ i, ∑ j, a i * a j * ((C k i * C k j) * (C l i * C l j))
        = ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * ((C k i * C k j) * (C l i * C l j)) := by
          rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hBC, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
  rw [← htr, ← hF]
  calc (∑ k, M k k) ^ 2 ≤ r * ∑ k, M k k ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => M k k)
    _ ≤ r * ∑ k, ∑ l, M k l ^ 2 := by
        gcongr with k
        exact Finset.single_le_sum (f := fun l => M k l ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)

open Submodule in
/-- The part of `G` orthogonal to vectors `Φ_j` whose normalised Gram matrix is an entrywise square
of a positive semidefinite matrix with unit diagonal. -/
theorem exists_orthogonal_part {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℕ}
    (G : H) (Φ : Fin r → H) {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (hG : inner ℝ G G = K * h) (hGΦ : ∀ j, inner ℝ (Φ j) G = K * h)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef) (h1 : ∀ i, B i i = 1)
    (hΦ : ∀ i j, inner ℝ (Φ i) (Φ j) = h * B i j ^ 2) :
    ∃ a : Fin r → ℝ, (∀ j, inner ℝ (Φ j) (G - ∑ i, a i • Φ i) = 0) ∧
      inner ℝ (G - ∑ i, a i • Φ i) (G - ∑ i, a i • Φ i) = K * h * (1 - ∑ i, a i) ∧
      1 - r * K ≤ 1 - ∑ i, a i ∧ 0 ≤ 1 - ∑ i, a i := by
  classical
  set W : Submodule ℝ H := span ℝ (Set.range Φ) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).1
    (W.starProjection_apply_mem G : W.starProjection G ∈ span ℝ (Set.range Φ))
  have hT : ∀ w ∈ W, inner ℝ w (G - ∑ i, a i • Φ i) = 0 := fun w hw => by
    rw [ha]
    exact (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal G) w hw
  have hsum : inner ℝ (∑ i, a i • Φ i) G = K * h * ∑ i, a i := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, hGΦ]; ring
  have hmem : ∑ i, a i • Φ i ∈ W := ha ▸ W.starProjection_apply_mem G
  have h2 := hT _ hmem
  rw [inner_sub_right, hsum, sub_eq_zero] at h2
  have hgram : inner ℝ (∑ i, a i • Φ i) (∑ i, a i • Φ i) =
      h * ∑ i, ∑ j, a i * a j * B i j ^ 2 := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hΦ]; ring
  have h3 := sq_sum_le_of_posSemidef hB h1 a
  set σ := ∑ i, a i with hσ
  set q := ∑ i, ∑ j, a i * a j * B i j ^ 2 with hq
  have h4 : K * σ = q := by
    have : h * (K * σ) = h * q := by rw [← hgram, ← h2]; ring
    exact mul_left_cancel₀ hh.ne' this
  have h5 : 0 ≤ q := by
    have : 0 ≤ h * q := hgram ▸ real_inner_self_nonneg
    exact nonneg_of_mul_nonneg_right this hh
  have h6 : inner ℝ (G - ∑ i, a i • Φ i) (G - ∑ i, a i • Φ i) = K * h * (1 - σ) := by
    rw [inner_sub_left, hT _ hmem, sub_zero, inner_sub_right, hG, real_inner_comm, hsum]; ring
  have h7 : 0 ≤ 1 - σ := by
    have : 0 ≤ K * h * (1 - σ) := h6 ▸ real_inner_self_nonneg
    exact nonneg_of_mul_nonneg_right this (by positivity)
  refine ⟨a, fun j => hT _ (subset_span ⟨j, rfl⟩), h6, ?_, h7⟩
  change 1 - r * K ≤ 1 - σ
  have h8 : 0 ≤ σ := by
    rw [← h4] at h5; exact nonneg_of_mul_nonneg_right h5 hK
  rcases h8.eq_or_lt with h0 | h0
  · rw [← h0]; have : (0 : ℝ) ≤ r * K := by positivity
    linarith
  · have : σ * σ ≤ (r * K) * σ := by rw [← h4] at h3; linarith
    linarith [le_of_mul_le_mul_right this h0]

end GaussianRidge
