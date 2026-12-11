import FoguelHankel.Average

set_option autoImplicit false

/-!
# The matrix inequality of von Neumann

For a contraction `T` and matrices `a_k` with `‖∑ z^k a_k‖ ≤ M` on the circle,
`‖∑ a_k ⊗ T^k‖ ≤ M`. The powers of `T` are read off an isometric dilation, and a Toeplitz form of
high order with the same entries is bounded by its symbol.
-/

namespace FoguelHankel

open Finset ComplexConjugate Matrix

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {D : Type} [Fintype D] [DecidableEq D]

theorem toCLM_apply (a : Matrix D D ℂ) (x : EuclideanSpace ℂ D) (r : D) :
    toEuclideanCLM (𝕜 := ℂ) a x r = ∑ s, a r s * x s := by
  rfl

/-- `‖a ⊗ 1‖ ≤ ‖a‖`. -/
theorem sum_norm_matrix_le (a : Matrix D D ℂ) {M : ℝ} (hM : ‖toEuclideanCLM (𝕜 := ℂ) a‖ ≤ M)
    (x : D → G) : ∑ r, ‖∑ s, a r s • x s‖ ^ 2 ≤ M ^ 2 * ∑ s, ‖x s‖ ^ 2 := by
  set F := Submodule.span ℂ (Set.range x) with hF
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  set e := stdOrthonormalBasis ℂ F with he
  set x' : D → F := fun s => ⟨x s, Submodule.subset_span ⟨s, rfl⟩⟩ with hx'
  set ξ : Fin (Module.finrank ℂ F) → EuclideanSpace ℂ D := fun p =>
    WithLp.toLp 2 fun s => inner ℂ (e p) (x' s) with hξ
  have h1 : ∀ r, ‖∑ s, a r s • x s‖ ^ 2 =
      ∑ p, ‖(toEuclideanCLM (𝕜 := ℂ) a (ξ p)) r‖ ^ 2 := fun r => by
    have h2 : ∑ s, a r s • x s = ((∑ s, a r s • x' s : F) : G) := by simp [hx']
    have h2' : ‖∑ s, a r s • x s‖ = ‖∑ s, a r s • x' s‖ := congrArg norm h2
    rw [h2', ← e.sum_sq_norm_inner_right]
    refine sum_congr rfl fun p _ => ?_
    rw [toCLM_apply, inner_sum]
    simp only [inner_smul_right, hξ]
  have h3 : ∑ r, ‖∑ s, a r s • x s‖ ^ 2 = ∑ p, ‖toEuclideanCLM (𝕜 := ℂ) a (ξ p)‖ ^ 2 := by
    simp_rw [h1]
    rw [sum_comm]
    simp_rw [EuclideanSpace.norm_sq_eq]
  have h4 : ∑ s, ‖x s‖ ^ 2 = ∑ p, ‖ξ p‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have : ‖x s‖ = ‖x' s‖ := rfl
    rw [this, ← e.sum_sq_norm_inner_right]
  rw [h3, h4, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ hM _) 2

theorem matrix_form_le (a : Matrix D D ℂ) {M : ℝ} (hM : ‖toEuclideanCLM (𝕜 := ℂ) a‖ ≤ M)
    (x y : D → G) : ‖∑ r, ∑ s, a r s * inner ℂ (y r) (x s)‖ ≤
      M * (√(∑ s, ‖x s‖ ^ 2) * √(∑ r, ‖y r‖ ^ 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 : ∑ r, ∑ s, a r s * inner ℂ (y r) (x s) = ∑ r, inner ℂ (y r) (∑ s, a r s • x s) :=
    sum_congr rfl fun r _ => by simp_rw [inner_sum, inner_smul_right]
  rw [h1]
  calc _ ≤ ∑ r, ‖∑ s, a r s • x s‖ * ‖y r‖ := (norm_sum_le _ _).trans
        (sum_le_sum fun r _ => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
    _ ≤ √(∑ r, ‖∑ s, a r s • x s‖ ^ 2) * √(∑ r, ‖y r‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ (M * √(∑ s, ‖x s‖ ^ 2)) * √(∑ r, ‖y r‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hM0, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (sum_norm_matrix_le a hM x)
    _ = _ := by ring

/-- **Toeplitz forms with matrix coefficients.** -/
theorem toeplitz_form_le (n N : ℕ) (a : ℕ → Matrix D D ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ range n, z ^ k • a k)‖ ≤ M)
    (u v : D → ℕ → G) :
    ‖∑ m ∈ range N, ∑ k ∈ range n, ∑ r, ∑ s, a k r s * inner ℂ (u r m) (v s (m + k))‖ ≤
      M * (√(∑ s, ∑ m ∈ range (N + n), ‖v s m‖ ^ 2) * √(∑ r, ∑ m ∈ range N, ‖u r m‖ ^ 2)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  have hL : 0 < N + n := by omega
  have hL' : (0 : ℝ) < (N + n : ℕ) := by exact_mod_cast hL
  set L := N + n with hLdef
  set w : ℕ → ℂ := fun q => root L ^ q with hw
  have hwn : ∀ q, ‖w q‖ = 1 := fun q => norm_root_pow hL q
  set P : ℂ → Matrix D D ℂ := fun z => ∑ k ∈ range n, z ^ k • a k with hP
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (w 0) (hwn 0))
  have key : ∑ q ∈ range L, ∑ r, ∑ s, P (w q) r s *
      inner ℂ (hat N (u r) (conj (w q))) (hat L (v s) (conj (w q))) =
      L * ∑ m ∈ range N, ∑ k ∈ range n, ∑ r, ∑ s, a k r s * inner ℂ (u r m) (v s (m + k)) := by
    have h1 : ∀ q, ∑ r, ∑ s, P (w q) r s *
        inner ℂ (hat N (u r) (conj (w q))) (hat L (v s) (conj (w q))) =
        ∑ m ∈ range N, ∑ k ∈ range n, ∑ r, ∑ s, ∑ j ∈ range L,
          (w q ^ (m + k) * conj (w q ^ j)) * (a k r s * inner ℂ (u r m) (v s j)) := fun q => by
      have h2 : ∀ r s, P (w q) r s * inner ℂ (hat N (u r) (conj (w q))) (hat L (v s) (conj (w q)))
          = ∑ m ∈ range N, ∑ k ∈ range n, ∑ j ∈ range L,
          (w q ^ (m + k) * conj (w q ^ j)) * (a k r s * inner ℂ (u r m) (v s j)) := fun r s => by
        rw [inner_hat, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        have h3 : P (w q) r s = ∑ k ∈ range n, w q ^ k * a k r s := by
          simp only [hP, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [h3, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← map_pow, ← map_pow, Complex.conj_conj, pow_add]
        ring
      simp_rw [h2]
      rw [sum_congr rfl fun r _ => sum_comm (s := univ) (t := range N), sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_congr rfl fun r _ => sum_comm (s := univ) (t := range n), sum_comm]
    simp_rw [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    rw [mem_range] at hm hk
    have h4 : ∀ j ∈ range L, ∑ q ∈ range L, (w q ^ (m + k) * conj (w q ^ j)) *
        (a k r s * inner ℂ (u r m) (v s j)) =
        if j = m + k then L * (a k r s * inner ℂ (u r m) (v s (m + k))) else 0 := fun j hj => by
      rw [mem_range] at hj
      rw [← sum_mul, sum_root hL (by omega) (by omega)]
      by_cases h : j = m + k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [sum_congr rfl h4, sum_ite_eq' (range L) (m + k), if_pos (mem_range.2 (by omega))]
  set X := ∑ s, ∑ m ∈ range L, ‖v s m‖ ^ 2 with hX
  set Y := ∑ r, ∑ m ∈ range N, ‖u r m‖ ^ 2 with hY
  have hX2 : ∑ q ∈ range L, ∑ s, ‖hat L (v s) (conj (w q))‖ ^ 2 = L * X := by
    rw [sum_comm, hX, mul_sum]
    exact sum_congr rfl fun s _ => sum_norm_hat_conj hL le_rfl (v s)
  have hY2 : ∑ q ∈ range L, ∑ r, ‖hat N (u r) (conj (w q))‖ ^ 2 = L * Y := by
    rw [sum_comm, hY, mul_sum]
    exact sum_congr rfl fun r _ => sum_norm_hat_conj hL (by omega) (u r)
  have bound : ‖∑ q ∈ range L, ∑ r, ∑ s, P (w q) r s *
      inner ℂ (hat N (u r) (conj (w q))) (hat L (v s) (conj (w q)))‖ ≤ L * (M * (√X * √Y)) := by
    calc _ ≤ ∑ q ∈ range L, M * (√(∑ s, ‖hat L (v s) (conj (w q))‖ ^ 2) *
          √(∑ r, ‖hat N (u r) (conj (w q))‖ ^ 2)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun q _ => matrix_form_le _ (hM _ (hwn q)) _ _)
      _ ≤ M * (√(L * X) * √(L * Y)) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hM0
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
          simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg (‖_‖ : ℝ)), hX2, hY2]
      _ = L * (M * (√X * √Y)) := by
          rw [Real.sqrt_mul hL'.le, Real.sqrt_mul hL'.le]
          linear_combination (M * √X * √Y) * Real.mul_self_sqrt hL'.le
  rw [key, norm_mul, Complex.norm_natCast] at bound
  exact le_of_mul_le_mul_left bound hL'

end FoguelHankel
