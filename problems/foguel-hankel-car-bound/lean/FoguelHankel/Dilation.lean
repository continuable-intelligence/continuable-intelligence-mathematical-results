import FoguelHankel.VonNeumann

set_option autoImplicit false

/-!
# The matrix inequality of von Neumann: the dilation
-/

namespace FoguelHankel

open Finset ComplexConjugate Matrix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {D : Type} [Fintype D] [DecidableEq D]

/-- The defect operator of a contraction. -/
theorem exists_defect {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) : ∃ Δ : E →L[ℂ] E,
    ∀ x y, inner ℂ (Δ x) (Δ y) = inner ℂ x y - inner ℂ (T x) (T y) := by
  set A : E →L[ℂ] E := 1 - ContinuousLinearMap.adjoint T ∘L T with hA
  have hA0 : 0 ≤ A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨?_, fun x => ?_⟩
    · refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 ?_
      refine (IsSelfAdjoint.one _).sub ?_
      exact IsSelfAdjoint.star_mul_self T
    · have h1 : inner ℂ (A x) x = inner ℂ x x - inner ℂ (T x) (T x) := by
        rw [hA, _root_.sub_apply, inner_sub_left, one_apply_eq_self,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, h1, map_sub, inner_self_eq_norm_sq,
        inner_self_eq_norm_sq]
      have h2 := T.le_of_opNorm_le hT x
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [one_mul] at h3
      linarith
  set Δ := CFC.sqrt A with hΔ
  have h1 : Δ * Δ = A := CFC.sqrt_mul_sqrt_self A hA0
  have h2 : IsSelfAdjoint Δ := (CFC.sqrt_nonneg A).isSelfAdjoint
  refine ⟨Δ, fun x y => ?_⟩
  have h3 : ContinuousLinearMap.adjoint Δ = Δ := h2
  rw [← ContinuousLinearMap.adjoint_inner_left, h3]
  have h4 : Δ (Δ x) = A x := by rw [← h1]; rfl
  rw [h4, hA, _root_.sub_apply, inner_sub_left, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- The powers of the isometric dilation: `(T^m x, Δ T^{m-1} x, …, Δ x, 0, …)`. -/
noncomputable def dil (T Δ : E →L[ℂ] E) (K m : ℕ) (x : E) : PiLp 2 fun _ : Fin (K + 1) => E :=
  WithLp.toLp 2 (Fin.cons ((T ^ m) x) fun c : Fin K =>
    if (c : ℕ) < m then Δ ((T ^ (m - 1 - c)) x) else 0)

omit [CompleteSpace E] in
theorem telescope {T Δ : E →L[ℂ] E}
    (h : ∀ x y, inner ℂ (Δ x) (Δ y) = inner ℂ x y - inner ℂ (T x) (T y)) (m k : ℕ) (x y : E) :
    (inner ℂ ((T ^ m) y) ((T ^ (m + k)) x) +
      ∑ j ∈ range m, inner ℂ (Δ ((T ^ j) y)) (Δ ((T ^ (j + k)) x)) : ℂ) =
      inner ℂ y ((T ^ k) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, h]
    have h1 : ∀ (l : ℕ) (v : E), T ((T ^ l) v) = (T ^ (l + 1)) v := fun l v => by
      rw [pow_succ']; rfl
    rw [h1, h1, show m + 1 + k = m + k + 1 by ring]
    ring

omit [CompleteSpace E] in
theorem inner_dil {T Δ : E →L[ℂ] E}
    (h : ∀ x y, inner ℂ (Δ x) (Δ y) = inner ℂ x y - inner ℂ (T x) (T y)) {K m k : ℕ}
    (hK : m + k ≤ K) (x y : E) :
    inner ℂ (dil T Δ K m y) (dil T Δ K (m + k) x) = inner ℂ y ((T ^ k) x) := by
  rw [← telescope h m k x y, PiLp.inner_apply, Fin.sum_univ_succ]
  congr 1
  have h1 : ∀ c : Fin K, inner ℂ ((dil T Δ K m y).ofLp c.succ)
      ((dil T Δ K (m + k) x).ofLp c.succ) =
      if (c : ℕ) < m then inner ℂ (Δ ((T ^ (m - 1 - c)) y)) (Δ ((T ^ (m + k - 1 - c)) x))
        else (0 : ℂ) := fun c => by
    simp only [dil, Fin.cons_succ]
    split_ifs with h2 h3
    · rfl
    · exact absurd (by omega : (c : ℕ) < m + k) h3
    · rw [inner_zero_left]
    · rw [inner_zero_left]
  rw [sum_congr rfl fun c _ => h1 c, Fin.sum_univ_eq_sum_range (fun c =>
    if c < m then inner ℂ (Δ ((T ^ (m - 1 - c)) y)) (Δ ((T ^ (m + k - 1 - c)) x)) else (0 : ℂ)) K,
    ← sum_filter]
  have h2 : (range K).filter (fun c => c < m) = range m := by
    ext c
    simp only [mem_filter, mem_range]
    omega
  rw [h2, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show m - 1 - (m - 1 - j) = j by omega, show m + k - 1 - (m - 1 - j) = j + k by omega]

omit [CompleteSpace E] in
theorem norm_dil {T Δ : E →L[ℂ] E}
    (h : ∀ x y, inner ℂ (Δ x) (Δ y) = inner ℂ x y - inner ℂ (T x) (T y)) {K m : ℕ} (hK : m ≤ K)
    (x : E) : ‖dil T Δ K m x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 := inner_dil h (k := 0) hK x x
  rw [add_zero, inner_self_eq_norm_sq_to_K, pow_zero, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

/-- **The matrix inequality of von Neumann.** -/
theorem von_neumann {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) (n : ℕ) (a : ℕ → Matrix D D ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ range n, z ^ k • a k)‖ ≤ M)
    (x y : D → E) : ‖∑ k ∈ range n, ∑ r, ∑ s, a k r s * inner ℂ (y r) ((T ^ k) (x s))‖ ≤
      M * (√(∑ s, ‖x s‖ ^ 2) * √(∑ r, ‖y r‖ ^ 2)) := by
  obtain ⟨Δ, hΔ⟩ := exists_defect hT
  set Q := ∑ k ∈ range n, ∑ r, ∑ s, a k r s * inner ℂ (y r) ((T ^ k) (x s)) with hQ
  set X := ∑ s, ‖x s‖ ^ 2 with hX
  set Y := ∑ r, ‖y r‖ ^ 2 with hY
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  have key : ∀ N : ℕ, N * ‖Q‖ ^ 2 ≤ (N + n) * (M ^ 2 * (X * Y)) := fun N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, zero_mul, zero_add]; positivity
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := toeplitz_form_le n N a hM (fun r m => dil T Δ (N + n) m (y r))
      fun s m => dil T Δ (N + n) m (x s)
    have h2 : ∑ m ∈ range N, ∑ k ∈ range n, ∑ r, ∑ s, a k r s *
        inner ℂ (dil T Δ (N + n) m (y r)) (dil T Δ (N + n) (m + k) (x s)) = N * Q := by
      have h3 : ∀ m ∈ range N, ∑ k ∈ range n, ∑ r, ∑ s, a k r s *
          inner ℂ (dil T Δ (N + n) m (y r)) (dil T Δ (N + n) (m + k) (x s)) = Q := fun m hm =>
        sum_congr rfl fun k hk => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
          rw [mem_range] at hm hk
          rw [inner_dil hΔ (by omega)]
      rw [sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul]
    have h4 : ∑ s, ∑ m ∈ range (N + n), ‖dil T Δ (N + n) m (x s)‖ ^ 2 = (N + n) * X := by
      rw [hX, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_congr rfl fun m hm => norm_dil hΔ (mem_range.1 hm).le (x s), sum_const, card_range,
        nsmul_eq_mul]
      push_cast
      rfl
    have h5 : ∑ r, ∑ m ∈ range N, ‖dil T Δ (N + n) m (y r)‖ ^ 2 = N * Y := by
      rw [hY, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_congr rfl fun m hm => norm_dil hΔ (by rw [mem_range] at hm; omega) (y r), sum_const,
        card_range, nsmul_eq_mul]
    rw [h2, h4, h5, norm_mul, Complex.norm_natCast, ← Real.sqrt_mul (by positivity)] at h1
    have h6 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h6
    have h7 : (N : ℝ) * (N * ‖Q‖ ^ 2) ≤ N * ((N + n) * (M ^ 2 * (X * Y))) := by
      nlinarith
    exact le_of_mul_le_mul_left h7 hN'
  have hsq : ‖Q‖ ^ 2 ≤ M ^ 2 * (X * Y) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := exists_nat_gt (n * (M ^ 2 * (X * Y)) / (‖Q‖ ^ 2 - M ^ 2 * (X * Y)))
    rw [div_lt_iff₀ (by linarith)] at hN
    nlinarith [key N]
  rw [← Real.sqrt_mul hX0]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

/-- A similarity to a contraction bounds all matrix polynomials. -/
theorem matrix_polynomial_le {R : E →L[ℂ] E} {κ : ℝ} (hR : IsSimilar R κ) (n : ℕ)
    (a : ℕ → Matrix D D ℂ) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ range n, z ^ k • a k)‖ ≤ M)
    (x y : D → E) : ‖∑ k ∈ range n, ∑ r, ∑ s, a k r s * inner ℂ (y r) ((R ^ k) (x s))‖ ≤
      κ * (M * (√(∑ s, ‖x s‖ ^ 2) * √(∑ r, ‖y r‖ ^ 2))) := by
  obtain ⟨V, hV, hT⟩ := hR
  set v : E →L[ℂ] E := (V : E →L[ℂ] E) with hv
  set w : E →L[ℂ] E := (V.symm : E →L[ℂ] E) with hw
  set T := w ∘L R ∘L v with hTdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  have hpow : ∀ (k : ℕ) (u : E), (R ^ k) u = v ((T ^ k) (w u)) := fun k u => by
    induction k generalizing u with
    | zero => simp [hv, hw]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      change (R ^ k) (R u) = v ((T ^ k) (T (w u)))
      rw [ih]
      simp [hTdef, hv, hw]
  have h1 := von_neumann hT n a hM (fun s => w (x s)) fun r => ContinuousLinearMap.adjoint v (y r)
  have h2 : ∑ k ∈ range n, ∑ r, ∑ s, a k r s * inner ℂ (y r) ((R ^ k) (x s)) =
      ∑ k ∈ range n, ∑ r, ∑ s, a k r s *
        inner ℂ (ContinuousLinearMap.adjoint v (y r)) ((T ^ k) (w (x s))) :=
    sum_congr rfl fun k _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
      rw [hpow, ContinuousLinearMap.adjoint_inner_left]
  rw [h2]
  refine h1.trans ?_
  have h3 : √(∑ s, ‖w (x s)‖ ^ 2) ≤ ‖w‖ * √(∑ s, ‖x s‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (by positivity), mul_sum]
    refine Real.sqrt_le_sqrt (sum_le_sum fun s _ => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (w.le_opNorm _) 2
  have h4 : √(∑ r, ‖ContinuousLinearMap.adjoint v (y r)‖ ^ 2) ≤ ‖v‖ * √(∑ r, ‖y r‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity), mul_sum]
    refine Real.sqrt_le_sqrt (sum_le_sum fun s _ => ?_)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
  calc M * (√(∑ s, ‖w (x s)‖ ^ 2) * √(∑ r, ‖ContinuousLinearMap.adjoint v (y r)‖ ^ 2))
      ≤ M * ((‖w‖ * √(∑ s, ‖x s‖ ^ 2)) * (‖v‖ * √(∑ r, ‖y r‖ ^ 2))) := by gcongr
    _ = (‖v‖ * ‖w‖) * (M * (√(∑ s, ‖x s‖ ^ 2) * √(∑ r, ‖y r‖ ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hV (by positivity)

end FoguelHankel
