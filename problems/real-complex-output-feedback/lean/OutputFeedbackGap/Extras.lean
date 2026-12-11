import OutputFeedbackGap.Main

set_option autoImplicit false

/-!
# The remaining assertions of the note

The closed-loop characteristic polynomial of a plant with one input and one output, the two coupled
real copies behind a complex gain, the explicit plants, and dynamic compensators.
-/

namespace OutputFeedbackGap

open Matrix Polynomial

/-! ### The closed-loop characteristic polynomial -/

section Charpoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The polynomial `b(s) = -C adj(s I - A) B` of a plant with one input and one output. -/
noncomputable def numerator {R : Type*} [CommRing R] (A : Matrix n n R)
    (B : Matrix n (Fin 1) R) (C : Matrix (Fin 1) n R) : R[X] :=
  -(C.map Polynomial.C * (charmatrix A).adjugate * B.map Polynomial.C) 0 0

/-- The matrix determinant lemma with the adjugate. -/
theorem det_add_mul_adjugate {R : Type*} [CommRing R] [IsDomain R] (M : Matrix n n R)
    (hM : M.det ≠ 0) (U : Matrix n (Fin 1) R) (V : Matrix (Fin 1) n R) :
    (M + U * V).det = M.det + (V * M.adjugate * U) 0 0 := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  apply hf
  have h0 : (M.map f).det = f M.det := (RingHom.map_det f M).symm
  have hne : f M.det ≠ 0 := fun h => hM (hf (by rw [h, map_zero]))
  have h1 : f (M + U * V).det = (M.map f + U.map f * V.map f).det := by
    rw [RingHom.map_det, ← Matrix.map_mul, RingHom.mapMatrix_apply,
      Matrix.map_add f (map_add f)]
  have h2 : f ((V * M.adjugate * U) 0 0) =
      (V.map f * (M.map f).adjugate * U.map f) 0 0 := by
    have : (M.map f).adjugate = M.adjugate.map f := (RingHom.map_adjugate f M).symm
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
  rw [h1, map_add, h2, det_add_mul _ _ (by rw [h0]; exact hne.isUnit), det_fin_one, h0,
    Matrix.add_apply, Matrix.one_apply_eq, mul_add, mul_one, Matrix.inv_def, h0,
    Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ hne]

/-- The closed-loop characteristic polynomial over a domain. -/
theorem charpoly_add_feedback {R : Type*} [CommRing R] [IsDomain R] (A : Matrix n n R)
    (B : Matrix n (Fin 1) R) (C : Matrix (Fin 1) n R) (K : Matrix (Fin 1) (Fin 1) R) :
    (A + B * K * C).charpoly = A.charpoly + Polynomial.C (K 0 0) * numerator A B C := by
  have h1 : charmatrix (A + B * K * C) =
      charmatrix A + (B.map Polynomial.C) * (-Polynomial.C (K 0 0) • C.map Polynomial.C) := by
    ext i j : 2
    simp [charmatrix, Matrix.mul_apply]
    ring
  rw [Matrix.charpoly, h1, det_add_mul_adjugate _ A.charpoly_monic.ne_zero, numerator,
    Matrix.charpoly, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The closed-loop characteristic polynomial of a real plant with one input and one output under a
complex gain is `a + k b`. -/
theorem closedLoop_charpoly (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (K : Matrix (Fin 1) (Fin 1) ℂ) :
    (toComplex A + toComplex B * K * toComplex C).charpoly =
      A.charpoly.map Complex.ofRealHom +
        Polynomial.C (K 0 0) * (numerator A B C).map Complex.ofRealHom := by
  rw [charpoly_add_feedback]
  have h1 : (toComplex A).charpoly = A.charpoly.map Complex.ofRealHom :=
    charpoly_map A Complex.ofRealHom
  have h2 : numerator (toComplex A) (toComplex B) (toComplex C) =
      (numerator A B C).map Complex.ofRealHom := by
    let f : ℝ[X] →+* ℂ[X] := mapRingHom Complex.ofRealHom
    have e1 : (charmatrix (toComplex A)).adjugate = (charmatrix A).adjugate.map f := by
      have : charmatrix (toComplex A) = (charmatrix A).map f := by
        ext i j : 2
        rcases eq_or_ne i j with rfl | h
        · simp [charmatrix, f]
        · simp [charmatrix, f, h]
      rw [this]
      exact (RingHom.map_adjugate f (charmatrix A)).symm
    have e2 : (toComplex B).map Polynomial.C = (B.map Polynomial.C).map f := by
      ext i j : 2; simp [f]
    have e3 : (toComplex C).map Polynomial.C = (C.map Polynomial.C).map f := by
      ext i j : 2; simp [f]
    rw [numerator, e1, e2, e3, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, numerator,
      Polynomial.map_neg]
    rfl
  rw [h1, h2]

/-- The degree of `b` is smaller than the number of states. -/
theorem numerator_degree_lt (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (C : Matrix (Fin 1) n ℝ) :
    (numerator A B C).degree < Fintype.card n := by
  have h := charpoly_add_feedback A B C 1
  rw [Matrix.one_apply_eq, Polynomial.C_1, one_mul] at h
  have hd : ∀ M : Matrix n n ℝ, M.charpoly.degree = Fintype.card n := fun M =>
    M.charpoly_degree_eq_dim
  rw [← hd (A + B * (1 : Matrix (Fin 1) (Fin 1) ℝ) * C), eq_sub_of_add_eq' h.symm]
  refine degree_sub_lt_left ?_ (charpoly_monic _).ne_zero ?_
  · rw [hd, hd]
  · rw [(charpoly_monic _).leadingCoeff, (charpoly_monic _).leadingCoeff]

/-- The characteristic polynomial of a companion matrix. -/
theorem companion_charpoly {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ} (q : Fin N → R) :
    (companion q).charpoly = X ^ N + ∑ j, Polynomial.C (q j) * X ^ (j : ℕ) := by
  -- the first row of `M ^ k` is the unit vector `k` for `k < N`
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.charpoly]
  set M := companion q
  let e : Fin N → R := Pi.single ⟨0, hN⟩ 1
  have hrow : ∀ i : Fin N, Pi.single i (1 : R) ᵥ* M = fun j : Fin N =>
      (if (i : ℕ) + 1 = j then 1 else 0) - if (i : ℕ) + 1 = N then q j else 0 := fun i => by
    ext j
    simp [M, companion]
  have hpow : ∀ k (hk : k < N), e ᵥ* M ^ k = Pi.single ⟨k, hk⟩ 1 := fun k => by
    induction k with
    | zero => intro hk; simp [e]
    | succ k ih =>
      intro hk
      rw [pow_succ, ← vecMul_vecMul, ih (by omega), hrow]
      ext j
      simp [Pi.single_apply, Fin.ext_iff, show ¬ k + 1 = N by omega, eq_comm]
  have hlast : e ᵥ* M ^ N = -q := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ, ← vecMul_vecMul, hpow m (by omega), hrow]
    ext j
    simp only [Pi.neg_apply]
    have : ¬ m + 1 = (j : ℕ) := by omega
    simp [this]
  have hdeg : M.charpoly.natDegree = N := by simp [M.charpoly_natDegree_eq_dim]
  have hcoeff : ∀ j : Fin N, M.charpoly.coeff j = q j := by
    have h1 := congrArg (fun P => e ᵥ* P) (Matrix.aeval_self_charpoly M)
    simp only [vecMul_zero] at h1
    have hlead : M.charpoly.coeff N = 1 := by
      rw [← (charpoly_monic M).coeff_natDegree, hdeg]
    rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_smul, vecMul_add, hlast,
      Matrix.vecMul_sum,
      ← Fin.sum_univ_eq_sum_range (fun k => e ᵥ* (M.charpoly.coeff k • M ^ k)) N] at h1
    intro j
    have h2 := congrFun h1 j
    simp only [vecMul_smul, hpow _ (Fin.is_lt _), Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.neg_apply, Fin.eta, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] at h2
    linear_combination h2
  rw [(charpoly_monic M).as_sum, hdeg,
    ← Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (M.charpoly.coeff k) * X ^ k) N]
  simp only [hcoeff]

end Charpoly

/-! ### The plants of the note -/

section Plants

variable {n : ℕ}

/-- Under a real gain the plant has the characteristic polynomial `a + k b`. -/
theorem plant_charpoly_real (w : ℂ) (K : Matrix (Fin 1) (Fin 1) ℝ) :
    (plantA n w + lastInput ℝ n * K * plantC n w).charpoly =
      X ^ n + ∑ j, Polynomial.C ((coeffs n w j).re + K 0 0 * (coeffs n w j).im) *
        X ^ (j : ℕ) := by
  rw [plantA, plantC, companion_add_feedback, companion_charpoly]

/-- Under a complex gain the plant has the characteristic polynomial `a + k b`. -/
theorem plant_charpoly (w : ℂ) (K : Matrix (Fin 1) (Fin 1) ℂ) :
    (toComplex (plantA n w) + toComplex (lastInput ℝ n) * K * toComplex (plantC n w)).charpoly =
      X ^ n + ∑ j, Polynomial.C (((coeffs n w j).re : ℂ) + K 0 0 * (coeffs n w j).im) *
        X ^ (j : ℕ) := by
  have hC : toComplex (plantC n w) =
      replicateRow (Fin 1) (-fun j => ((coeffs n w j).im : ℂ)) := by
    ext i j; simp [plantC]
  rw [hC, plantA, toComplex_companion, toComplex_lastInput, companion_add_feedback,
    companion_charpoly]

/-- Under the gain `i` the characteristic polynomial is `(s + w) ^ n`. -/
theorem plant_charpoly_gainI (w : ℂ) :
    (toComplex (plantA n w) +
      toComplex (lastInput ℝ n) * gainI * toComplex (plantC n w)).charpoly =
        (X + Polynomial.C w) ^ n := by
  rw [plant_charpoly]
  simp only [gainI, of_apply, coeffs_re_im]
  refine Polynomial.funext fun z => ?_
  simpa [eval_finsetSum] using add_pow_eq n w z

/-- Under the gain `i` every closed-loop eigenvalue is `-w`. The spectrum is not closed under
conjugation when `w` is not real. -/
theorem plant_spectrum_gainI (hn : 0 < n) (w : ℂ) :
    spectrum ℂ (toComplex (plantA n w) +
      toComplex (lastInput ℝ n) * gainI * toComplex (plantC n w)) = {-w} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, plant_charpoly_gainI]
  simp [IsRoot, hn.ne', add_eq_zero_iff_eq_neg]

/-- For every real gain the closed-loop characteristic polynomial has the value `-1` at zero. -/
theorem plant_det (hn : 0 < n) {w : ℂ} (hw : w ^ n = -1) (K : Matrix (Fin 1) (Fin 1) ℝ) :
    (-(plantA n w + lastInput ℝ n * K * plantC n w)).det = -1 := by
  have h := eval_charpoly (plantA n w + lastInput ℝ n * K * plantC n w) 0
  rw [map_zero, zero_sub, plant_charpoly_real] at h
  rw [← h]
  have h0 : coeffs n w ⟨0, hn⟩ = -1 := by simp [coeffs, hw]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, zero_pow hn.ne',
    zero_add]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [h0]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]
  · simp

/-- The coefficients of `a` and `b` for `w = exp (i π / n)`. -/
theorem coeffs_exp (n : ℕ) (j : Fin n) :
    (coeffs n (Complex.exp ((Real.pi / n : ℝ) * Complex.I)) j).re =
        n.choose j * Real.cos ((n - j : ℕ) * Real.pi / n) ∧
      (coeffs n (Complex.exp ((Real.pi / n : ℝ) * Complex.I)) j).im =
        n.choose j * Real.sin ((n - j : ℕ) * Real.pi / n) := by
  have h : coeffs n (Complex.exp ((Real.pi / n : ℝ) * Complex.I)) j =
      Complex.exp (((n - j : ℕ) * Real.pi / n : ℝ) * Complex.I) * ((n.choose j : ℝ) : ℂ) := by
    rw [coeffs, ← Complex.exp_nat_mul]
    congr 2
    · push_cast; ring
  rw [h, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

/-- For `n ≥ 1` the real part of `exp (i π / n)` is positive exactly when `n ≥ 3`. -/
theorem cos_pi_div_pos_iff (hn : 1 ≤ n) : 0 < Real.cos (Real.pi / n) ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra hcon
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · norm_num at h
    · norm_num at h
  · intro h3
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)⟩

/-- The number `w` of the construction for `n ≥ 3`. -/
theorem exp_pi_div_properties (hn : 3 ≤ n) :
    Complex.exp ((Real.pi / n : ℝ) * Complex.I) ^ n = -1 ∧
      (Complex.exp ((Real.pi / n : ℝ) * Complex.I)).re = Real.cos (Real.pi / n) ∧
      0 < Real.cos (Real.pi / n) ∧ (Complex.exp ((Real.pi / n : ℝ) * Complex.I)).im ≠ 0 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, Complex.exp_ofReal_mul_I_re _, (cos_pi_div_pos_iff (by omega)).2 hn, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have : (n : ℂ) * ((Real.pi / n : ℝ) * Complex.I) = Real.pi * Complex.I := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      push_cast
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  · rw [Complex.exp_ofReal_mul_I_im]
    refine (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_).ne'
    exact div_lt_self Real.pi_pos (by linarith)

/-- For `n = 3` the number `w` is `(1 + i √3) / 2`. -/
theorem exp_pi_div_three :
    Complex.exp ((Real.pi / (3 : ℕ) : ℝ) * Complex.I) = ⟨1 / 2, √3 / 2⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    simp [Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im]
    simp [Real.sin_pi_div_three]

theorem w_three_sq : (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 2 = ⟨-(1 / 2), √3 / 2⟩ := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re]; linarith
  · simp only [Complex.mul_im]; ring

theorem w_three_cube : (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 3 = -1 := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ, w_three_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.neg_re, Complex.one_re]; linarith
  · simp only [Complex.mul_im, Complex.neg_im, Complex.one_im]; ring

/-- The polynomials `a` and `b` for `n = 3`. -/
theorem cube_three (s : ℂ) : (s + ⟨1 / 2, √3 / 2⟩) ^ 3 =
    (s ^ 3 + 3 / 2 * s ^ 2 - 3 / 2 * s - 1) + Complex.I * (3 * √3 / 2 * (s ^ 2 + s)) := by
  set w : ℂ := ⟨1 / 2, √3 / 2⟩ with hw
  have h2 : w ^ 2 = ⟨-(1 / 2), √3 / 2⟩ := w_three_sq
  have h3 : w ^ 3 = -1 := w_three_cube
  have e1 : w = 1 / 2 + Complex.I * (√3 / 2) := by
    apply Complex.ext <;> simp [w]
  have e2 : w ^ 2 = -(1 / 2) + Complex.I * (√3 / 2) := by
    rw [h2]
    apply Complex.ext <;> simp
  have : (s + w) ^ 3 = s ^ 3 + 3 * s ^ 2 * w + 3 * s * w ^ 2 + w ^ 3 := by ring
  rw [this, h3, e2, e1]
  ring

/-- The plant of the construction for `n = 3`, written out. -/
theorem plant_three_construction :
    plantA 3 ⟨1 / 2, √3 / 2⟩ = !![0, 1, 0; 0, 0, 1; 1, 3 / 2, -(3 / 2)] ∧
      lastInput ℝ 3 = !![0; 0; 1] ∧
      plantC 3 ⟨1 / 2, √3 / 2⟩ = !![0, -(3 * √3 / 2), -(3 * √3 / 2)] := by
  set w : ℂ := ⟨1 / 2, √3 / 2⟩ with hwdef
  have hw2 : w ^ 2 = ⟨-(1 / 2), √3 / 2⟩ := w_three_sq
  have hw3 : w ^ 3 = -1 := w_three_cube
  have h0 : coeffs 3 w 0 = -1 := by simp [coeffs, hw3]
  have h1 : coeffs 3 w 1 = ⟨-(3 / 2), 3 * √3 / 2⟩ := by
    have : coeffs 3 w 1 = w ^ 2 * 3 := by simp [coeffs]
    rw [this, hw2]
    apply Complex.ext <;> simp <;> ring
  have h2 : coeffs 3 w 2 = ⟨3 / 2, 3 * √3 / 2⟩ := by
    have : coeffs 3 w 2 = w * 3 := by simp [coeffs, Nat.choose]
    rw [this]
    apply Complex.ext <;> simp [w] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [plantA, companion, h0, h1, h2]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lastInput]
  · ext i j
    fin_cases i
    fin_cases j <;> simp [plantC, h0, h1, h2]

/-- The plant with three states, written out: `a = s³ + (3/2) s² - (3/2) s - 1` and
`b = (3 √3 / 2) (s² + s)`. It is controllable and observable, the gain `i` stabilizes it and no real
gain does. -/
theorem plant_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 3 / 2, -(3 / 2)]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let C : Matrix (Fin 1) (Fin 3) ℝ := !![0, -(3 * √3 / 2), -(3 * √3 / 2)]
    Controllable A B ∧ Observable A C ∧
      IsHurwitz (toComplex A + toComplex B * gainI * toComplex C) ∧ ¬ RealStabilizable A B C := by
  obtain ⟨hA, hB, hC⟩ := plant_three_construction
  have h := plant_gap (n := 3) (by norm_num) w_three_cube (by norm_num) (by norm_num)
  rwa [hA, hB, hC] at h

/-- For `n = 2` the construction gives a plant whose only closed-loop eigenvalue under the gain `i`
is `-i`. -/
theorem plant_two :
    plantA 2 Complex.I = !![0, 1; 1, 0] ∧ lastInput ℝ 2 = !![0; 1] ∧
      plantC 2 Complex.I = !![0, -2] ∧
      spectrum ℂ (toComplex (plantA 2 Complex.I) +
        toComplex (lastInput ℝ 2) * gainI * toComplex (plantC 2 Complex.I)) = {-Complex.I} := by
  have h0 : coeffs 2 Complex.I 0 = -1 := by simp [coeffs]
  have h1 : coeffs 2 Complex.I 1 = Complex.I * 2 := by simp [coeffs]
  refine ⟨?_, ?_, ?_, plant_spectrum_gainI two_pos _⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [plantA, companion, h0, h1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lastInput]
  · ext i j
    fin_cases i
    fin_cases j <;> simp [plantC, h0, h1]

end Plants

/-! ### A complex gain as a real coupling of two copies -/

section Coupled

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- The spectrum of the real block matrix with blocks `P`, `-Q`, `Q`, `P` is the union of the
spectra of `P + i Q` and `P - i Q`. -/
theorem spectrum_fromBlocks (P Q : Matrix n n ℝ) :
    spectrum ℂ (toComplex (fromBlocks P (-Q) Q P)) =
      spectrum ℂ (toComplex P + Complex.I • toComplex Q) ∪
        spectrum ℂ (toComplex P + (-Complex.I) • toComplex Q) := by
  have key : ∀ {l : Type _} [Fintype l] [DecidableEq l] (M : Matrix l l ℂ) (z : ℂ),
      z ∈ spectrum ℂ M ↔ ∃ v : l → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := fun M z => by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  have hb : toComplex (fromBlocks P (-Q) Q P) =
      fromBlocks (toComplex P) (-toComplex Q) (toComplex Q) (toComplex P) := by
    rw [toComplex, fromBlocks_map]
    congr 1
    ext i j; simp
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext z
  rw [Set.mem_union, key, key, key, hb]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [fromBlocks_mulVec] at h
    have h1 : toComplex P *ᵥ (v ∘ Sum.inl) - toComplex Q *ᵥ (v ∘ Sum.inr) =
        z • (v ∘ Sum.inl) := by
      ext i
      have := congrFun h (Sum.inl i)
      simpa [neg_mulVec, sub_eq_add_neg] using this
    have h2 : toComplex Q *ᵥ (v ∘ Sum.inl) + toComplex P *ᵥ (v ∘ Sum.inr) =
        z • (v ∘ Sum.inr) := by
      ext i
      simpa using congrFun h (Sum.inr i)
    set x : n → ℂ := v ∘ Sum.inl
    set y : n → ℂ := v ∘ Sum.inr
    have h3 : ∀ c : ℂ, c * c = -1 →
        (toComplex P + c • toComplex Q) *ᵥ (x + c • y) = z • (x + c • y) := fun c hc => by
      rw [add_mulVec, mulVec_add, mulVec_add, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul,
        smul_smul, hc, smul_add, ← h1, smul_comm z c y, ← h2]
      module
    by_cases hx : x + Complex.I • y = 0
    · refine Or.inr ⟨x + (-Complex.I) • y, fun hx' => hv ?_, h3 _ (by rw [neg_mul_neg, hI])⟩
      have e1 : x = 0 := by
        have : (2 : ℂ) • x = (x + Complex.I • y) + (x + (-Complex.I) • y) := by module
        rw [hx, hx', add_zero] at this
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      have e2 : y = 0 := by
        rw [e1, zero_add] at hx
        exact (smul_eq_zero.1 hx).resolve_left Complex.I_ne_zero
      ext i
      rcases i with i | i
      · exact congrFun e1 i
      · exact congrFun e2 i
    · exact Or.inl ⟨_, hx, h3 _ hI⟩
  · have back : ∀ (c : ℂ) (v : n → ℂ), c * c = -1 → v ≠ 0 →
        (toComplex P + c • toComplex Q) *ᵥ v = z • v →
        ∃ v : n ⊕ n → ℂ, v ≠ 0 ∧
          fromBlocks (toComplex P) (-toComplex Q) (toComplex Q) (toComplex P) *ᵥ v = z • v :=
      fun c v hc hv h => by
      refine ⟨Sum.elim v (-c • v), fun h0 => hv ?_, ?_⟩
      · ext i
        exact congrFun h0 (Sum.inl i)
      · rw [add_mulVec, smul_mulVec] at h
        rw [fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        have e1 : toComplex P *ᵥ v + -toComplex Q *ᵥ (-c • v) = z • v := by
          rw [← h, neg_mulVec, mulVec_smul]
          module
        have e2 : toComplex Q *ᵥ v + toComplex P *ᵥ (-c • v) = z • -c • v := by
          rw [smul_comm, ← h, mulVec_smul, smul_add, smul_smul, neg_mul, hc]
          module
        rw [e1, e2]
        ext i
        rcases i with i | i <;> rfl
    rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
    · exact back _ v hI hv h
    · exact back _ v (by rw [neg_mul_neg, hI]) hv h

/-- A complex matrix and its entrywise conjugate are Hurwitz together. -/
theorem isHurwitz_conj (P Q : Matrix n n ℝ) :
    IsHurwitz (toComplex P + (-Complex.I) • toComplex Q) ↔
      IsHurwitz (toComplex P + Complex.I • toComplex Q) := by
  have step : ∀ c : ℂ, IsHurwitz (toComplex P + c • toComplex Q) →
      IsHurwitz (toComplex P + (starRingEnd ℂ c) • toComplex Q) := fun c h => by
    rw [isHurwitz_iff_mulVec] at h ⊢
    intro z v hv hz
    have h1 := h (starRingEnd ℂ z) (fun i => starRingEnd ℂ (v i)) (fun h0 => hv (by
      ext i
      simpa using congrFun h0 i)) (by
      ext i
      have := congrArg (starRingEnd ℂ) (congrFun hz i)
      simpa [mulVec, dotProduct] using this)
    simpa using h1
  constructor
  · intro h
    simpa using step _ h
  · intro h
    simpa using step _ h

omit [Fintype n] [DecidableEq n] in
/-- Two copies of a real plant under the coupled real feedback `u₁ = K₁ y₁ - K₂ y₂`,
`u₂ = K₂ y₁ + K₁ y₂`. -/
theorem coupled_closedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K₁ K₂ : Matrix m p ℝ) :
    fromBlocks A 0 0 A + fromBlocks B 0 0 B * fromBlocks K₁ (-K₂) K₂ K₁ * fromBlocks C 0 0 C =
      fromBlocks (A + B * K₁ * C) (-(B * K₂ * C)) (B * K₂ * C) (A + B * K₁ * C) := by
  simp [fromBlocks_multiply, fromBlocks_add]

omit [Fintype n] [DecidableEq n] in
/-- The complex closed loop in terms of the real and imaginary part of the gain. -/
theorem closedLoop_re_im (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K₁ K₂ : Matrix m p ℝ) :
    toComplex A + toComplex B * (toComplex K₁ + Complex.I • toComplex K₂) * toComplex C =
      toComplex (A + B * K₁ * C) + Complex.I • toComplex (B * K₂ * C) := by
  rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc, ← toComplex_closedLoop, Matrix.mul_smul,
    Matrix.smul_mul, ← toComplex_mul, ← toComplex_mul]

/-- The closed loop of the two copies has the eigenvalues of `A + B K C` and of `A + B K̄ C`,
`K = K₁ + i K₂`. -/
theorem coupled_spectrum (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K₁ K₂ : Matrix m p ℝ) :
    spectrum ℂ (toComplex (fromBlocks (A + B * K₁ * C) (-(B * K₂ * C)) (B * K₂ * C)
        (A + B * K₁ * C))) =
      spectrum ℂ (toComplex A +
          toComplex B * (toComplex K₁ + Complex.I • toComplex K₂) * toComplex C) ∪
        spectrum ℂ (toComplex A +
          toComplex B * (toComplex K₁ + (-Complex.I) • toComplex K₂) * toComplex C) := by
  have h := closedLoop_re_im A B C K₁ (-K₂)
  have e1 : Complex.I • toComplex (-K₂) = (-Complex.I) • toComplex K₂ := by ext i j; simp
  have e2 : Complex.I • toComplex (B * -K₂ * C) = (-Complex.I) • toComplex (B * K₂ * C) := by
    ext i j; simp
  rw [e1, e2] at h
  rw [spectrum_fromBlocks, closedLoop_re_im, h]

/-- The complex gain `K₁ + i K₂` stabilizes the real plant if and only if the coupled real feedback
stabilizes two copies of it. -/
theorem coupled_isHurwitz_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K₁ K₂ : Matrix m p ℝ) :
    IsHurwitz (toComplex (fromBlocks A 0 0 A +
        fromBlocks B 0 0 B * fromBlocks K₁ (-K₂) K₂ K₁ * fromBlocks C 0 0 C)) ↔
      IsHurwitz (toComplex A +
        toComplex B * (toComplex K₁ + Complex.I • toComplex K₂) * toComplex C) := by
  rw [coupled_closedLoop, closedLoop_re_im, IsHurwitz, spectrum_fromBlocks]
  constructor
  · exact fun h z hz => h z (Or.inl hz)
  · rintro h z (hz | hz)
    · exact h z hz
    · exact (isHurwitz_conj _ _).2 h z hz

end Coupled

/-! ### Dynamic compensators -/

section Dynamic

variable {n m p r : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r]
  [DecidableEq r]

/-- A real matrix `M` with `det (-M) ≤ 0` has a real eigenvalue `x ≥ 0`. -/
theorem exists_nonneg_eigenvalue {M : Matrix n n ℝ} (h : (-M).det ≤ 0) :
    ∃ x : ℝ, 0 ≤ x ∧ (x : ℂ) ∈ spectrum ℂ (toComplex M) := by
  have h0 : M.charpoly.eval 0 ≤ 0 := by rwa [eval_charpoly, map_zero, zero_sub]
  have hdeg : 0 < M.charpoly.degree := by
    by_contra hcon
    have h1 := (charpoly_monic M).degree_le_zero_iff_eq_one.1 (not_lt.1 hcon)
    rw [h1, eval_one] at h0
    linarith
  have ht := M.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hdeg
    (by rw [(charpoly_monic M).leadingCoeff]; exact zero_le_one)
  obtain ⟨R, hR0, hR⟩ := ((Filter.eventually_ge_atTop 0).and
    (ht.eventually (Filter.eventually_ge_atTop 0))).exists
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hR0 M.charpoly.continuous.continuousOn ⟨h0, hR⟩
  refine ⟨x, hx.1, ?_⟩
  have hc : (toComplex M).charpoly = M.charpoly.map Complex.ofRealHom :=
    charpoly_map M Complex.ofRealHom
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, IsRoot, eval_map]
  have : eval₂ Complex.ofRealHom (Complex.ofRealHom x) M.charpoly =
      Complex.ofRealHom (M.charpoly.eval x) := eval₂_at_apply _ _
  simpa [hfx] using this

/-- `det (-F) > 0` for a real Hurwitz matrix `F`. -/
theorem IsHurwitz.det_neg_pos {F : Matrix r r ℝ} (h : IsHurwitz (toComplex F)) : 0 < (-F).det := by
  by_contra hcon
  obtain ⟨x, hx, hs⟩ := exists_nonneg_eigenvalue (not_lt.1 hcon)
  have := h _ hs
  rw [Complex.ofReal_re] at this
  linarith

/-- If `det (-(A + B K C)) < 0` for all real `K`, then no compensator `z' = F z + G y`,
`u = H z + J y` with real matrices and Hurwitz `F`, of any order, stabilizes the plant. -/
theorem not_isHurwitz_compensator {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hdet : ∀ K : Matrix m p ℝ, (-(A + B * K * C)).det < 0) (F : Matrix r r ℝ)
    (G : Matrix r p ℝ) (H : Matrix m r ℝ) (J : Matrix m p ℝ) (hF : IsHurwitz (toComplex F)) :
    ¬ IsHurwitz (toComplex (fromBlocks (A + B * J * C) (B * H) (G * C) F)) := by
  intro h
  have hFpos := hF.det_neg_pos
  have hpos := h.det_neg_pos
  have hu : IsUnit (-F).det := hFpos.ne'.isUnit
  have hinv : Invertible (-F) := invertibleOfIsUnitDet _ hu
  rw [fromBlocks_neg, det_fromBlocks₂₂] at hpos
  have e : -(A + B * J * C) - -(B * H) * ⅟(-F) * -(G * C) =
      -(A + B * (J + H * ⅟(-F) * G) * C) := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    abel
  rw [e] at hpos
  exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hFpos.le (hdet _).le))

/-- The plants of the note are not stabilized by any real compensator of any order with a Hurwitz
state matrix. -/
theorem plant_not_compensated {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : w ^ N = -1) (F : Matrix r r ℝ)
    (G : Matrix r (Fin 1) ℝ) (H : Matrix (Fin 1) r ℝ) (J : Matrix (Fin 1) (Fin 1) ℝ)
    (hF : IsHurwitz (toComplex F)) :
    ¬ IsHurwitz (toComplex (fromBlocks (plantA N w + lastInput ℝ N * J * plantC N w)
      (lastInput ℝ N * H) (G * plantC N w) F)) :=
  not_isHurwitz_compensator (fun K => by rw [plant_det hN hw]; norm_num) F G H J hF

end Dynamic

end OutputFeedbackGap
