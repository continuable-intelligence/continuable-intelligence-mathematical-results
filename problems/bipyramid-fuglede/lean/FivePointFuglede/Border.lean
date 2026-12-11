import FivePointFuglede.Statement

set_option autoImplicit false

/-!
# Bordering

Adding one eigenvalue `p` to a set `S` with constant `c` costs at most the largest eigenvalue
`(c + √(c² + 4)) / 2` of `[[0, 1], [1, c]]`: the corner at `p` vanishes, the two off-diagonal
blocks keep their norms (a unitary function of `A` turns `p - A` into `conj p - A*`), and the
block away from `p` is bounded by `c` through a normal matrix with eigenvalues in `S`.
-/

namespace FivePointFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

theorem bordering_pos (c : ℝ) : 0 < bordering c := by
  have h : |c| < √(c ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  unfold bordering
  have := neg_abs_le c
  linarith

theorem bordering_sq (c : ℝ) : bordering c ^ 2 = c * bordering c + 1 := by
  have h : √(c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  unfold bordering
  linear_combination h / 4

/-- The quadratic inequality behind the bordering bound. -/
theorem quad_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    y ^ 2 + (x + c * y) ^ 2 ≤ bordering c ^ 2 * (x ^ 2 + y ^ 2) := by
  have hg := bordering_pos c
  have h2 := bordering_sq c
  set g := bordering c
  have key : g * (g ^ 2 * (x ^ 2 + y ^ 2) - y ^ 2 - (x + c * y) ^ 2) = c * (g * x - y) ^ 2 := by
    have h3 : g ^ 3 = c * g ^ 2 + g := by linear_combination g * h2
    linear_combination (x ^ 2 + y ^ 2) * h3 + c * y ^ 2 * h2
  have : 0 ≤ g * (g ^ 2 * (x ^ 2 + y ^ 2) - y ^ 2 - (x + c * y) ^ 2) := by
    rw [key]; positivity
  have := (mul_nonneg_iff_of_pos_left hg).1 this
  linarith

section Block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_sq_split (P : H →L[ℂ] H) (hP : P * P = P) (hPs : star P = P) (v : H) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 := by
  have hv : P v + (1 - P) v = v := by simp
  have h0 : inner ℂ (P v) ((1 - P) v) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hPs,
      ← mul_apply_eq_comp, mul_sub, mul_one, hP, sub_self,
      zero_apply, inner_zero_right]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) ((1 - P) v) h0
  rw [hv] at this
  nlinarith [this]

/-- The norm of an operator with a zero corner is at most the norm of the matrix of the norms of
its blocks. -/
theorem block_le (P K : H →L[ℂ] H) (hP : P * P = P) (hPs : star P = P) {c d : ℝ} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h₀ : P * K * P = 0) (h₁ : ‖P * K * (1 - P)‖ ≤ d)
    (h₂ : ‖(1 - P) * K * P‖ ≤ d) (h₃ : ‖(1 - P) * K * (1 - P)‖ ≤ c * d) :
    ‖K‖ ≤ bordering c * d := by
  have hg := bordering_pos c
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hP]; simp
  have hQs : star (1 - P) = 1 - P := by simp [hPs]
  have e₁ : P * K = P * K * (1 - P) * (1 - P) := by
    rw [mul_assoc (P * K) (1 - P) (1 - P), hQ, mul_sub, mul_one, h₀, sub_zero]
  have e₂ : (1 - P) * K = (1 - P) * K * P * P + (1 - P) * K * (1 - P) * (1 - P) := by
    rw [mul_assoc ((1 - P) * K) P P, hP, mul_assoc ((1 - P) * K) (1 - P) (1 - P), hQ, ← mul_add,
      add_sub_cancel, mul_one]
  have f₁ : P (K v) = (P * K * (1 - P)) ((1 - P) v) := by
    rw [← mul_apply_eq_comp (P * K * (1 - P)), ← e₁]; rfl
  have f₂ : (1 - P) (K v) = ((1 - P) * K * P) (P v) + ((1 - P) * K * (1 - P)) ((1 - P) v) := by
    rw [← mul_apply_eq_comp ((1 - P) * K * P), ← mul_apply_eq_comp ((1 - P) * K * (1 - P)),
      ← add_apply, ← e₂]; rfl
  have n₁ : ‖P (K v)‖ ≤ d * ‖(1 - P) v‖ := by
    rw [f₁]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have n₂ : ‖(1 - P) (K v)‖ ≤ d * ‖P v‖ + c * d * ‖(1 - P) v‖ := by
    rw [f₂]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
  have s₁ := norm_sq_split P hP hPs v
  have s₂ := norm_sq_split P hP hPs (K v)
  have q := quad_le hc ‖P v‖ ‖(1 - P) v‖
  have hx := norm_nonneg (P v)
  have hy := norm_nonneg ((1 - P) v)
  have h₄ : ‖K v‖ ^ 2 ≤ (bordering c * d * ‖v‖) ^ 2 := by
    have a₁ : ‖P (K v)‖ ^ 2 ≤ (d * ‖(1 - P) v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) n₁ 2
    have a₂ : ‖(1 - P) (K v)‖ ^ 2 ≤ (d * ‖P v‖ + c * d * ‖(1 - P) v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) n₂ 2
    have a₃ : d ^ 2 * (‖(1 - P) v‖ ^ 2 + (‖P v‖ + c * ‖(1 - P) v‖) ^ 2) ≤
        d ^ 2 * (bordering c ^ 2 * (‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left q (sq_nonneg d)
    rw [s₂, mul_pow, mul_pow, s₁]
    nlinarith [a₁, a₂, a₃]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h₄

end Block

section CStar

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The spectral projection of an eigenvalue `p`, a unitary intertwining `p - A` with
`conj p - A*`, and the element with the eigenvalue `p` replaced by `s`. -/
theorem exists_parts (A : 𝔄) [IsStarNormal A] (hfin : (spectrum ℂ A).Finite) (p s : ℂ) :
    ∃ P W A₁ : 𝔄, P * P = P ∧ star P = P ∧ A * P = p • P ∧ P * A = p • P ∧
      (p • 1 - A) * W = conj p • 1 - star A ∧ W * (p • 1 - A) = conj p • 1 - star A ∧
      W * P = P * W ∧ ‖P‖ ≤ 1 ∧ ‖1 - P‖ ≤ 1 ∧ ‖W‖ ≤ 1 ∧ IsStarNormal A₁ ∧
      spectrum ℂ A₁ = (fun z => if z = p then s else z) '' spectrum ℂ A ∧
      A₁ * (1 - P) = A * (1 - P) ∧ (1 - P) * A₁ = (1 - P) * A := by
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ A) := fun f => hfin.continuousOn f
  have mul : ∀ f g : ℂ → ℂ, cfc f A * cfc g A = cfc (fun z => f z * g z) A :=
    fun f g => (cfc_mul f g A (hc f) (hc g)).symm
  have hA : cfc (fun z : ℂ => z) A = A := cfc_id' ℂ (a := A)
  have hsA : cfc (fun z : ℂ => star z) A = star A := cfc_star_id (R := ℂ) (a := A)
  have h1 : cfc (fun _ : ℂ => (1 : ℂ)) A = 1 := cfc_const_one ℂ A
  have hsm : ∀ (r : ℂ) (f : ℂ → ℂ), cfc (fun z => r * f z) A = r • cfc f A :=
    fun r f => cfc_const_mul r f A (hc f)
  have hsub : ∀ f g : ℂ → ℂ, cfc (fun z => f z - g z) A = cfc f A - cfc g A :=
    fun f g => cfc_sub f g A (hc f) (hc g)
  let e : ℂ → ℂ := fun z => if z = p then 1 else 0
  let w : ℂ → ℂ := fun z => if z = p then 1 else star (p - z) / (p - z)
  let f₁ : ℂ → ℂ := fun z => if z = p then s else z
  have hQ : cfc (fun z => 1 - e z) A = 1 - cfc e A := by rw [hsub, h1]
  have hpA : cfc (fun z => p * 1 - z) A = p • 1 - A := by rw [hsub, hsm, h1, hA]
  have hpsA : cfc (fun z => star p * 1 - star z) A = conj p • 1 - star A := by
    rw [hsub, hsm, h1, hsA]; rfl
  refine ⟨cfc e A, cfc w A, cfc f₁ A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inferInstance,
    cfc_map_spectrum f₁ A (hf := hc f₁), ?_, ?_⟩
  · rw [mul]; congr 1; funext z; by_cases hz : z = p <;> simp [e, hz]
  · rw [← cfc_star]; congr 1; funext z; by_cases hz : z = p <;> simp [e, hz]
  · conv_lhs => arg 1; rw [← hA]
    rw [mul, ← hsm]; congr 1; funext z; by_cases hz : z = p <;> simp [e, hz]
  · conv_lhs => arg 2; rw [← hA]
    rw [mul, ← hsm]; congr 1; funext z; by_cases hz : z = p <;> simp [e, hz]
  · rw [← hpA, ← hpsA, mul]; congr 1; funext z
    by_cases hz : z = p
    · simp [w, hz]
    · have : p - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
      simp only [w, hz, if_false, star_sub]; field_simp
  · rw [← hpA, ← hpsA, mul]; congr 1; funext z
    by_cases hz : z = p
    · simp [w, hz]
    · have : p - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
      simp only [w, hz, if_false, star_sub]; field_simp
  · rw [mul, mul]; congr 1; funext z; ring
  · refine norm_cfc_le zero_le_one fun z _ => ?_
    by_cases hz : z = p <;> simp [e, hz]
  · rw [← hQ]
    refine norm_cfc_le zero_le_one fun z _ => ?_
    by_cases hz : z = p <;> simp [e, hz]
  · refine norm_cfc_le zero_le_one fun z _ => ?_
    by_cases hz : z = p
    · simp [w, hz]
    · have : p - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
      simp only [w, hz, if_false]
      rw [norm_div, Complex.star_def, Complex.norm_conj, div_self (norm_ne_zero_iff.2 this)]
  · rw [← hQ]
    conv_rhs => arg 1; rw [← hA]
    rw [mul, mul]; congr 1; funext z; by_cases hz : z = p <;> simp [e, f₁, hz]
  · rw [← hQ]
    conv_rhs => arg 2; rw [← hA]
    rw [mul, mul]; congr 1; funext z; by_cases hz : z = p <;> simp [e, f₁, hz]

end CStar


theorem spectrum_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (spectrum ℂ A).Finite :=
  Module.End.finite_spectrum (Matrix.toLin' A) |>.subset (by rw [Matrix.spectrum_toLin'])

theorem norm_sandwich {R : Type*} [NormedRing R] {a b c : R} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * b * c‖ ≤ ‖b‖ :=
  (norm_mul_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _) hc).trans <|
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

/-- Bordering: a constant `c ≥ 0` for the eigenvalues in `S` gives the constant
`(c + √(c² + 4)) / 2` for the eigenvalues in `S ∪ {p}` (for `p ∈ S` this is weaker than `c`). -/
theorem bordering_mem {S : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ} (hc0 : 0 ≤ c)
    (hc : c ∈ spectrumConstants S n) : bordering c ∈ spectrumConstants (insert p S) n := by
  intro A X hA hAS
  have hfin := spectrum_finite A
  rcases S.eq_empty_or_nonempty with hS | ⟨s, hs⟩
  · have hA' : A = algebraMap ℂ _ p := by
      have h : cfc (fun z : ℂ => z) A = cfc (fun _ => p) A := cfc_congr fun z hz => by
        have := hAS hz
        simpa [hS] using this
      rwa [cfc_id' ℂ (a := A), cfc_const p A] at h
    have h : star A * X - X * star A = 0 := by
      rw [hA', ← algebraMap_star_comm, Algebra.commutes, sub_self]
    rw [h, norm_zero]
    exact mul_nonneg (bordering_pos c).le (norm_nonneg _)
  obtain ⟨P, W, A₁, hPP, hPs, hAP, hPA, hW₁, hW₂, hWP, nP, nQ, nW, hA₁, hspec, hA₁Q, hQA₁⟩ :=
    exists_parts A hfin p s
  set D := A * X - X * A with hD
  set E := star A * X - X * star A with hE
  set T := p • (1 : Matrix (Fin n) (Fin n) ℂ) - A with hT
  set T' := conj p • (1 : Matrix (Fin n) (Fin n) ℂ) - star A with hT'
  have hPT : P * T = 0 := by rw [hT, mul_sub, mul_smul_comm, mul_one, hPA, sub_self]
  have hTP : T * P = 0 := by rw [hT, sub_mul, smul_mul_assoc, one_mul, hAP, sub_self]
  have hPT' : P * T' = 0 := by
    rw [hT', mul_sub, mul_smul_comm, mul_one, ← hPs, ← star_mul, hAP, star_smul, hPs]
    exact sub_self _
  have hT'P : T' * P = 0 := by
    rw [hT', sub_mul, smul_mul_assoc, one_mul, ← hPs, ← star_mul, hPA, star_smul, hPs]
    exact sub_self _
  have hTQ : T * (1 - P) = T := by rw [mul_sub, mul_one, hTP, sub_zero]
  have hQT : (1 - P) * T = T := by rw [sub_mul, one_mul, hPT, sub_zero]
  have hDT : D = X * T - T * X := by
    simp only [hD, hT, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have hET : E = X * T' - T' * X := by
    simp only [hE, hT', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have hWQ : W * (1 - P) = (1 - P) * W := by rw [mul_sub, sub_mul, mul_one, one_mul, hWP]
  set Q := 1 - P with hQdef
  have hQs : star Q = Q := by rw [hQdef, star_sub, star_one, hPs]
  have hT'Q : T' * Q = T' := by rw [hQdef, mul_sub, mul_one, hT'P, sub_zero]
  have hQT' : Q * T' = T' := by rw [hQdef, sub_mul, one_mul, hPT', sub_zero]
  have hAQ : A * Q = Q * A := by rw [hQdef, mul_sub, sub_mul, mul_one, one_mul, hAP, hPA]
  have hsAQ : star A * Q = Q * star A := by
    have h := congrArg star hAQ
    rw [star_mul, star_mul, hQs] at h
    exact h.symm
  have hsA₁Q : star A₁ * Q = Q * star A := by
    have h := congrArg star hQA₁
    rw [star_mul, star_mul, hQs] at h
    rw [h, hsAQ]
  have hQsA₁ : Q * star A₁ = Q * star A := by
    have h := congrArg star hA₁Q
    rw [star_mul, star_mul, hQs] at h
    exact h
  have r : ∀ {a b c : Matrix (Fin n) (Fin n) ℂ}, a * b = c → ∀ Z, a * (b * Z) = c * Z :=
    fun h Z => by rw [← mul_assoc, h]
  have r₀ : ∀ {a b : Matrix (Fin n) (Fin n) ℂ}, a * b = 0 → ∀ Z, a * (b * Z) = 0 :=
    fun h Z => by rw [← mul_assoc, h, zero_mul]
  -- the corner at `p`
  have h₀ : P * E * P = 0 := by
    rw [hET]
    simp only [mul_sub, mul_assoc, hT'P, r₀ hPT', mul_zero, sub_zero]
  -- the off-diagonal blocks
  have e₁ : P * E * Q = P * D * Q * W := by
    rw [hET, hDT]
    simp only [mul_sub, mul_assoc, hT'Q, r₀ hPT', r₀ hPT, hTQ, hW₁, sub_zero]
  have e₂ : Q * E * P = W * (Q * D * P) := by
    rw [hET, hDT]
    simp only [mul_sub, sub_mul, mul_assoc, hT'P, hTP, r hQT', r hQT, r hW₂, mul_zero, zero_sub,
      mul_neg]
  -- the block away from `p`
  have hsub : spectrum ℂ A₁ ⊆ S := by
    rw [hspec]
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : z = p
    · simpa [h] using hs
    · have := hAS hz
      simp only [h, if_false]
      rcases this with h' | h'
      · exact absurd h' h
      · exact h'
  have e₃ : A₁ * (Q * X * Q) - Q * X * Q * A₁ = Q * D * Q := by
    rw [hD]
    simp only [mul_sub, sub_mul, mul_assoc, r hA₁Q, hQA₁, hAQ]
  have e₄ : star A₁ * (Q * X * Q) - Q * X * Q * star A₁ = Q * E * Q := by
    rw [hE]
    simp only [mul_sub, sub_mul, mul_assoc, r hsA₁Q, hQsA₁, hsAQ]
  have k₃ := hc A₁ (Q * X * Q) hA₁ hsub
  rw [e₃, e₄] at k₃
  have h₁ : ‖P * E * Q‖ ≤ ‖D‖ := by
    rw [e₁]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) nW).trans
      (norm_sandwich nP nQ))
  have h₂ : ‖Q * E * P‖ ≤ ‖D‖ := by
    rw [e₂]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) nW).trans
      (norm_sandwich nQ nP))
  have h₃ : ‖Q * E * Q‖ ≤ c * ‖D‖ :=
    k₃.trans (mul_le_mul_of_nonneg_left (norm_sandwich nQ nQ) hc0)
  -- the operators on the Euclidean space
  let U := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have key := block_le (U P) (U E) (by rw [← map_mul, hPP]) (by rw [← map_star, hPs]) hc0
    (norm_nonneg D) (by rw [← map_mul, ← map_mul, h₀, map_zero])
    (by rw [← map_one U, ← map_sub, ← map_mul, ← map_mul]; exact h₁)
    (by rw [← map_one U, ← map_sub, ← map_mul, ← map_mul]; exact h₂)
    (by rw [← map_one U, ← map_sub, ← map_mul, ← map_mul]; exact h₃)
  exact key

end FivePointFuglede
