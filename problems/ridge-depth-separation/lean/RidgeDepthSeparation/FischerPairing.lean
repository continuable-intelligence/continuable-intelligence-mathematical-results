import Mathlib
import RidgeDepthSeparation.Fischer

set_option autoImplicit false

/-!
# Rodrigues polynomials on the ball

For a homogeneous polynomial `A` of degree `n` the polynomial `tOp n A = A(∂)(1 - |x|²)ⁿ` is
orthogonal, in `L²` of the unit ball, to all those of lower degree, and up to a positive constant
`A ↦ tOp n A` preserves the inner product of `L²` of the ball.
-/

namespace RidgeDepthSeparation

open MvPolynomial

variable {d : ℕ}

/-- The Rodrigues polynomial `A(∂)(1 - |x|²)ⁿ`. -/
noncomputable def tOp (n : ℕ) (A : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  dop A ((1 - rsq d) ^ n)

theorem weight_pow_eq (n : ℕ) : (1 - rsq d) ^ n =
    ∑ m ∈ Finset.range (n + 1), ((-1) ^ m * n.choose m : ℝ) • rsq d ^ m := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_eq_C_mul, neg_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem dop_weight_of_lt {N l : ℕ} {M : MvPolynomial (Fin d) ℝ} (hM : M.IsHomogeneous N)
    (h : 2 * l < N) : dop M ((1 - rsq d) ^ l) = 0 := by
  rw [weight_pow_eq, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [map_smul, (dop_homogeneous hM (rsq_pow_isHomogeneous m)).2, smul_zero]
  have := Finset.mem_range.1 hm
  omega

theorem dop_weight_top {n : ℕ} {M : MvPolynomial (Fin d) ℝ} (hM : M.IsHomogeneous (2 * n)) :
    dop M ((1 - rsq d) ^ n) = ((-1) ^ n : ℝ) • dop M (rsq d ^ n) := by
  rw [weight_pow_eq, map_sum, Finset.sum_eq_single_of_mem n (by simp)]
  · rw [map_smul, Nat.choose_self, Nat.cast_one, mul_one]
  · intro m hm hne
    rw [map_smul, (dop_homogeneous hM (rsq_pow_isHomogeneous m)).2, smul_zero]
    have := Finset.mem_range.1 hm
    omega

theorem ballInt_tOp_mul_tOp {n l : ℕ} {A B : MvPolynomial (Fin d) ℝ}
    (hA : A.IsHomogeneous n) :
    ballInt (tOp n A * tOp l B) =
      (-1) ^ n * ballInt ((1 - rsq d) ^ n * dop (A * B) ((1 - rsq d) ^ l)) := by
  rw [tOp, ballInt_dop_weight hA n le_rfl, tOp, dop_mul]

theorem ballInt_tOp_mul_of_lt {n l : ℕ} (hl : l < n) {A B : MvPolynomial (Fin d) ℝ}
    (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous l) : ballInt (tOp n A * tOp l B) = 0 := by
  rw [ballInt_tOp_mul_tOp hA, dop_weight_of_lt (hA.mul hB) (by omega)]
  simp

theorem ballInt_tOp_mul_of_ne {n l : ℕ} (hl : l ≠ n) {A B : MvPolynomial (Fin d) ℝ}
    (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous l) : ballInt (tOp n A * tOp l B) = 0 := by
  rcases lt_or_gt_of_ne hl with h | h
  · exact ballInt_tOp_mul_of_lt h hA hB
  · rw [mul_comm]; exact ballInt_tOp_mul_of_lt h hB hA

theorem ballInt_weight_pow_pos (n : ℕ) : 0 < ballInt ((1 - rsq d) ^ n) := by
  have hne : (1 - rsq d) ^ n ≠ 0 := by
    refine pow_ne_zero n fun h => ?_
    have := congrArg constantCoeff h
    simp [rsq] at this
  refine lt_of_le_of_ne (ballInt_nonneg fun x hx => ?_) fun h0 => ?_
  · have hx' : ‖x‖ ≤ 1 := by simpa using hx
    rw [map_pow, map_sub, map_one, eval_rsq]
    exact pow_nonneg (by nlinarith [norm_nonneg x]) n
  · have h1 := ballInt_mul_self_pos hne
    have h2 : ballInt ((1 - rsq d) ^ n * (1 - rsq d) ^ n) ≤ ballInt ((1 - rsq d) ^ n) := by
      refine ballInt_le_ballInt fun x hx => ?_
      have hx' : ‖x‖ ≤ 1 := by simpa using hx
      rw [map_mul, map_pow, map_sub, map_one, eval_rsq]
      have h3 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h4 : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      exact mul_le_of_le_one_left (pow_nonneg h3 n) (pow_le_one₀ h3 h4)
    linarith

/-- `A ↦ A(∂)(1 - |x|²)ⁿ` preserves the inner product of `L²` of the ball, up to a constant. -/
theorem exists_ballInt_tOp (d n : ℕ) : ∃ β : ℝ, 0 < β ∧ ∀ A B : MvPolynomial (Fin d) ℝ,
    A.IsHomogeneous n → B.IsHomogeneous n →
      ballInt (tOp n A * tOp n B) = β * ballInt (A * B) := by
  obtain ⟨b, hb, h⟩ := exists_dop_rsq_pow d n
  refine ⟨b * ballInt ((1 - rsq d) ^ n), mul_pos hb (ballInt_weight_pow_pos n),
    fun A B hA hB => ?_⟩
  have hAB : (A * B).IsHomogeneous (2 * n) := by rw [two_mul]; exact hA.mul hB
  rw [ballInt_tOp_mul_tOp hA, dop_weight_top hAB, h _ hAB, mul_smul_comm, map_smul,
    mul_comm _ (C _), ← smul_eq_C_mul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, mul_one, one_pow, one_mul]
  ring

/-! ### Ridge polynomials -/

/-- The linear form `⟨w, x⟩`. -/
noncomputable def lin (w : Fin d → ℝ) : MvPolynomial (Fin d) ℝ := ∑ i, C (w i) * X i

theorem eval_lin (w x : Fin d → ℝ) : eval x (lin w) = ∑ i, w i * x i := by
  simp [lin]

theorem lin_isHomogeneous (w : Fin d → ℝ) : (lin w).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_C (Fin d) (w i)).mul (isHomogeneous_X ℝ i)

theorem pderiv_lin (w : Fin d → ℝ) (i : Fin d) : pderiv i (lin w) = C (w i) := by
  classical
  have h : ∀ j : Fin d, pderiv i (C (w j) * X j : MvPolynomial (Fin d) ℝ) =
      if j = i then C (w i) else 0 := by
    intro j
    rw [pderiv_C_mul, pderiv_X]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  rw [lin, map_sum, Finset.sum_congr rfl fun j _ => h j]
  simp

theorem dop_ridge {a : ℕ} {A : MvPolynomial (Fin d) ℝ} (hA : A.IsHomogeneous a) (w : Fin d → ℝ)
    (g : Polynomial ℝ) : dop A (Polynomial.aeval (lin w) g) =
      eval w A • Polynomial.aeval (lin w) (Polynomial.derivative^[a] g) := by
  refine homogeneous_induction (P := fun a A => dop A (Polynomial.aeval (lin w) g) =
      eval w A • Polynomial.aeval (lin w) (Polynomial.derivative^[a] g)) ?_ ?_ ?_ ?_ ?_ hA
  · intro n; simp
  · intro n A B hA hB
    rw [dop_add, hA, hB, map_add, add_smul]
  · intro n c A hA
    rw [dop_smul, hA, smul_eval, mul_smul]
  · simp
  · intro n i A _ hA
    rw [dop_mul, hA, dop_X, Derivation.map_smul, Derivation.map_aeval, pderiv_lin, map_mul, eval_X,
      Function.iterate_succ_apply', mul_comm (w i), mul_smul, smul_eq_mul, mul_comm _ (C (w i)),
      ← smul_eq_C_mul]

/-- `tOp n (Q B)` is orthogonal to every ridge polynomial in a direction where `Q` vanishes. -/
theorem ballInt_tOp_mul_ridge {n a : ℕ} {Q B : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous a)
    (hQB : (Q * B).IsHomogeneous n) {w : Fin d → ℝ} (hw : eval w Q = 0) (g : Polynomial ℝ) :
    ballInt (tOp n (Q * B) * Polynomial.aeval (lin w) g) = 0 := by
  rw [tOp, ballInt_dop_weight hQB n le_rfl, dop_mul', dop_ridge hQ, hw, zero_smul, map_zero]
  simp

/-! ### Radial polynomials -/

/-- The radial part of the Laplace operator in the variable `t = |x|²`. -/
noncomputable def radLap (d : ℕ) (g : Polynomial ℝ) : Polynomial ℝ :=
  4 * (Polynomial.X * Polynomial.derivative (Polynomial.derivative g)) +
    Polynomial.C (2 * d : ℝ) * Polynomial.derivative g

theorem dop_rsq_aeval (g : Polynomial ℝ) :
    dop (rsq d) (Polynomial.aeval (rsq d) g) = Polynomial.aeval (rsq d) (radLap d g) := by
  set a := Polynomial.aeval (rsq d) (Polynomial.derivative g)
  set b := Polynomial.aeval (rsq d) (Polynomial.derivative (Polynomial.derivative g))
  have h : ∀ i : Fin d, pderiv i (pderiv i (Polynomial.aeval (rsq d) g)) =
      4 * (X i * X i * b) + 2 * a := by
    intro i
    have h2 : pderiv i (2 * X i : MvPolynomial (Fin d) ℝ) = 2 := by
      have : (2 : MvPolynomial (Fin d) ℝ) = C 2 := (map_ofNat C 2).symm
      rw [this, pderiv_C_mul, pderiv_X_self, mul_one]
    rw [Derivation.map_aeval, pderiv_rsq, smul_eq_mul, Derivation.leibniz, Derivation.map_aeval,
      pderiv_rsq, h2]
    simp only [smul_eq_mul]
    ring
  rw [dop_rsq, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← rsq_eq_sum, radLap]
  simp only [map_add, map_mul, Polynomial.aeval_X, map_ofNat,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_natCast]
  ring

theorem coeff_radLap (g : Polynomial ℝ) (n : ℕ) :
    (radLap d g).coeff n = (n + 1) * (4 * n + 2 * d) * g.coeff (n + 1) := by
  have h4 : (4 : Polynomial ℝ) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
  rw [radLap, Polynomial.coeff_add, h4, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rcases n with _ | n
  · simp [Polynomial.coeff_derivative]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    push_cast; ring

theorem natDegree_radLap (hd : 1 ≤ d) {g : Polynomial ℝ} {n : ℕ} (hg : g.natDegree = n + 1) :
    (radLap d g).natDegree = n := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [coeff_radLap, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [coeff_radLap, ← hg, Polynomial.coeff_natDegree]
    have : g ≠ 0 := by rintro rfl; simp at hg
    have h2 := Polynomial.leadingCoeff_ne_zero.2 this
    have : (0 : ℝ) < (n + 1) * (4 * n + 2 * d) := by positivity
    positivity

/-- The radial Rodrigues polynomial of degree `2 k` in the variable `t = |x|²`. -/
noncomputable def radPoly (d k : ℕ) : Polynomial ℝ :=
  (radLap d)^[k] ((1 - Polynomial.X) ^ (2 * k))

theorem tOp_rsq_pow (k : ℕ) :
    tOp (2 * k) (rsq d ^ k) = Polynomial.aeval (rsq d) (radPoly d k) := by
  have h : ∀ (j : ℕ) (g : Polynomial ℝ), dop (rsq d ^ j) (Polynomial.aeval (rsq d) g) =
      Polynomial.aeval (rsq d) ((radLap d)^[j] g) := by
    intro j
    induction j with
    | zero => intro g; simp
    | succ j ih =>
      intro g
      rw [pow_succ, dop_mul, dop_rsq_aeval, ih, Function.iterate_succ_apply]
  rw [radPoly, ← h, tOp]
  simp

theorem natDegree_radPoly (hd : 1 ≤ d) (k : ℕ) : (radPoly d k).natDegree = k := by
  have h : ∀ (j n : ℕ) (g : Polynomial ℝ), g.natDegree = n + j →
      ((radLap d)^[j] g).natDegree = n := by
    intro j
    induction j with
    | zero => intro n g hg; simpa using hg
    | succ j ih =>
      intro n g hg
      rw [Function.iterate_succ_apply]
      exact ih n _ (natDegree_radLap hd (by omega))
  refine h k k _ ?_
  have h1 : (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) := by simp
  rw [Polynomial.natDegree_pow, h1, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  omega

/-- Every polynomial of degree `< M` is a combination of the first `M` radial polynomials. -/
theorem exists_radPoly_expansion (hd : 1 ≤ d) (M : ℕ) : ∀ p : Polynomial ℝ,
    p.degree < M → ∃ f : ℕ → ℝ, p = ∑ k ∈ Finset.range M, f k • radPoly d k := by
  induction M with
  | zero =>
    intro p hp
    refine ⟨0, ?_⟩
    simpa using hp
  | succ M ih =>
    intro p hp
    have h0 : (radPoly d M).coeff M ≠ 0 := by
      have h1 := natDegree_radPoly hd M
      rcases eq_or_ne (radPoly d M) 0 with h | h
      · exfalso
        have hM : M = 0 := by rw [← h1, h]; simp
        subst hM
        simp [radPoly] at h
      · have := Polynomial.leadingCoeff_ne_zero.2 h
        rwa [Polynomial.leadingCoeff, h1] at this
    set c := p.coeff M / (radPoly d M).coeff M
    obtain ⟨f, hf⟩ := ih (p - c • radPoly d M) (by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
      rcases eq_or_lt_of_le hn with rfl | hlt
      · rw [div_mul_cancel₀ _ h0, sub_self]
      · rw [(Polynomial.degree_lt_iff_coeff_zero p (M + 1)).1 (by exact_mod_cast hp) n hlt,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_radPoly hd]; exact hlt),
          mul_zero, sub_zero])
    refine ⟨fun k => if k = M then c else f k, ?_⟩
    simp only [Finset.sum_range_succ, if_true]
    rw [← sub_eq_iff_eq_add, hf]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_neg (Finset.mem_range.1 hk).ne]

end RidgeDepthSeparation
