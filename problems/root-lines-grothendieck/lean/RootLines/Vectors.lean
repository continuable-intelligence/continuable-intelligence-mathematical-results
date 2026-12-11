import RootLines.Lines

/-! # The tight frame of the lines and vector strategies -/

set_option autoImplicit false

namespace RootLines

variable {k : ℕ}

/-- Symmetric sums over the lines. -/
theorem sum_lines_symm (g : Line k → ℝ) (f : Fin k → Fin k → ℝ) (hf : ∀ i j, f i j = f j i)
    (hg : ∀ (i j : Fin k) (h : i < j), g (⟨(i, j), h⟩, true) + g (⟨(i, j), h⟩, false) =
      2 * f i j) : ∑ l, g l = ∑ i, ∑ j, f i j - ∑ i, f i i := by
  have h1 : ∑ l, g l = ∑ i : Fin k, ∑ j : Fin k,
      ((if i < j then f i j else 0) + if i < j then f j i else 0) := by
    rw [sum_lines]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [dif_pos h, if_pos h, if_pos h, hg, ← hf i j]
      ring
    · simp [h]
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, eq_sub_iff_add_eq]
  have h2 : f i i = ∑ j, if i = j then f i j else 0 := by simp
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.2 h.le, h.ne]
  · subst h
    simp
  · simp [h, not_lt.2 h.le, h.ne']

/-- The number of lines. -/
theorem card_line : (Fintype.card (Line k) : ℝ) = k * (k - 1) := by
  have h1 := sum_lines_symm (k := k) (fun _ => 1) (fun _ _ => 1) (fun _ _ => rfl)
    (fun _ _ _ => by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  ring

/-- **The tight frame.** -/
theorem frame (s : EuclideanSpace ℝ (Fin k)) :
    ∑ l : Line k, inner ℝ (line l) s ^ 2 = (k - 1) * inner ℝ s s := by
  have hv : ∀ (q : {q : Fin k × Fin k // q.1 < q.2}),
      inner ℝ (line (q, true)) s = (Real.sqrt 2)⁻¹ * (s q.1.1 + s q.1.2) ∧
        inner ℝ (line (q, false)) s = (Real.sqrt 2)⁻¹ * (s q.1.1 - s q.1.2) := by
    intro q
    constructor
    · rw [inner_eq]
      simp only [line_true, mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [inner_eq]
      simp only [line_false, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum_lines_symm (fun l => inner ℝ (line l) s ^ 2) (fun i j => (s i ^ 2 + s j ^ 2) / 2)
    (fun i j => by ring) (fun i j h => by
      beta_reduce
      rw [(hv ⟨(i, j), h⟩).1, (hv ⟨(i, j), h⟩).2]
      linear_combination 2 * (s i ^ 2 + s j ^ 2) * sq_inv_sqrt_two)]
  have h2 : ∑ i : Fin k, ∑ j : Fin k, (s i ^ 2 + s j ^ 2) / 2 = k * ∑ i, s i ^ 2 := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  have h3 : inner ℝ s s = ∑ i, s i ^ 2 := by
    rw [inner_eq]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  rw [h2, h3]
  have h4 : ∑ i : Fin k, (s i ^ 2 + s i ^ 2) / 2 = ∑ i, s i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h4]
  ring

theorem inner_line_self (l : Line k) : inner ℝ (line l) (line l) = (1 : ℝ) := by
  obtain ⟨q, s⟩ := l
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  rw [inner_eq, ← Finset.sum_subset (Finset.subset_univ {q.1.1, q.1.2})]
  · rw [Finset.sum_pair hne]
    cases s
    · rw [line_false, line_false, if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl]
      linear_combination 2 * sq_inv_sqrt_two
    · rw [line_true, line_true, if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl]
      linear_combination 2 * sq_inv_sqrt_two
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [line_apply, if_neg hc.1, if_neg hc.2]
    ring

theorem norm_line (l : Line k) : ‖line l‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_line_self, Real.sqrt_one]

theorem inner_comb (a : Line k → ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (comb a) s = ∑ l, a l * inner ℝ (line l) s := by
  rw [comb, sum_inner]
  exact Finset.sum_congr rfl fun l _ => real_inner_smul_left _ _ _

/-- The Gram matrix has the norm `k - 1`. -/
theorem comb_sq_le (hk : 1 ≤ k) (a : Line k → ℝ) :
    inner ℝ (comb a) (comb a) ≤ ((k : ℝ) - 1) * ∑ l, a l ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s := comb a with hs
  set z : ℝ := inner ℝ s s with hz
  have hz0 : 0 ≤ z := real_inner_self_nonneg
  have h1 : z = ∑ l, a l * inner ℝ (line l) s := inner_comb a s
  have h2 : z ^ 2 ≤ (∑ l, a l ^ 2) * (((k : ℝ) - 1) * z) := by
    conv_lhs => rw [h1]
    rw [hz, ← frame s]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rcases eq_or_lt_of_le hz0 with h0 | h0
  · rw [← h0]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun l _ => sq_nonneg _)
  · have h3 : z * z ≤ (((k : ℝ) - 1) * ∑ l, a l ^ 2) * z := by
      linarith [h2, pow_two z]
    exact le_of_mul_le_mul_right h3 h0

/-- The spectral bound for a bilinear form of `P - t I`. -/
theorem bilin_le (hk : 1 ≤ k) {t : ℝ} (ht : 2 * t ≤ k - 1) (u w : Line k → ℝ) :
    ∑ l, ∑ m, F k t l m * u l * w m ≤ (k - 1 - t) * ((∑ l, u l ^ 2 + ∑ l, w l ^ 2) / 2) := by
  rw [bilin]
  have hc : ∀ (e : ℝ), comb (fun l => u l + e * w l) = comb u + e • comb w := by
    intro e
    rw [comb, comb, comb, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_smul, mul_smul]
  have h1 := comb_sq_le hk fun l => u l + 1 * w l
  have h2 : 0 ≤ inner ℝ (comb fun l => u l + (-1) * w l) (comb fun l => u l + (-1) * w l) :=
    real_inner_self_nonneg
  rw [hc] at h1 h2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (comb u) (comb w)] at h1 h2
  have h3 : ∑ l, (u l + 1 * w l) ^ 2 = ∑ l, u l ^ 2 + 2 * ∑ l, u l * w l + ∑ l, w l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h3] at h1
  have h4 : 0 ≤ ∑ l, (u l - w l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have h5 : ∑ l, (u l - w l) ^ 2 = ∑ l, u l ^ 2 - 2 * ∑ l, u l * w l + ∑ l, w l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5] at h4
  set A := ∑ l, u l ^ 2
  set B := ∑ l, w l ^ 2
  set C := ∑ l, u l * w l
  set D := inner ℝ (comb u) (comb w)
  have h6 : 0 ≤ ((k : ℝ) - 1 - 2 * t) * (A - 2 * C + B) := mul_nonneg (by linarith) h4
  linarith

/-- **The upper bound for vector strategies.** -/
theorem vector_le (hk : 1 ≤ k) {t : ℝ} (ht : 2 * t ≤ k - 1) {d : ℕ}
    (x y : Line k → EuclideanSpace ℝ (Fin d)) (hx : ∀ l, ‖x l‖ = 1) (hy : ∀ l, ‖y l‖ = 1) :
    ∑ l, ∑ m, F k t l m * inner ℝ (x l) (y m) ≤ (k * (k - 1)) * (k - 1 - t) := by
  have h1 : ∑ l, ∑ m, F k t l m * inner ℝ (x l) (y m) =
      ∑ c, ∑ l, ∑ m, F k t l m * x l c * y m c := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hsq : ∀ z : Line k → EuclideanSpace ℝ (Fin d), (∀ l, ‖z l‖ = 1) →
      ∑ c, ∑ l, z l c ^ 2 = k * (k - 1) := by
    intro z hz
    rw [Finset.sum_comm, ← card_line, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : inner ℝ (z l) (z l) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hz, one_pow]
    rw [inner_eq] at h2
    rw [Nat.cast_one, ← h2]
    exact Finset.sum_congr rfl fun c _ => pow_two _
  rw [h1]
  refine (Finset.sum_le_sum fun c _ => bilin_le hk ht (fun l => x l c) fun l => y l c).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hsq x hx, hsq y hy]
  apply le_of_eq
  ring

/-- The value of the lines. -/
theorem vector_lines (t : ℝ) : ∑ l : Line k, ∑ m, F k t l m * inner ℝ (line l) (line m) =
    (k * (k - 1)) * (k - 1 - t) := by
  have h1 : ∀ l : Line k, ∑ m, F k t l m * inner ℝ (line l) (line m) = (k : ℝ) - 1 - t := by
    intro l
    have h2 : ∀ m, F k t l m * inner ℝ (line l) (line m) =
        inner ℝ (line m) (line l) ^ 2 - if l = m then t else 0 := by
      intro m
      rw [F, Matrix.of_apply, real_inner_comm (line l) (line m)]
      by_cases h : l = m
      · subst h
        rw [if_pos rfl, inner_line_self]
        ring
      · rw [if_neg h]
        ring
    simp only [h2]
    rw [Finset.sum_sub_distrib, frame, inner_line_self]
    simp
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_line]

end RootLines
