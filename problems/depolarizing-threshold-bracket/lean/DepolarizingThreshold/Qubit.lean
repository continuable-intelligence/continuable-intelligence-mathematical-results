import DepolarizingThreshold.Schwarz

/-! The one-qubit step of the reduction (here without a twirl): a
trace-preserving qubit channel that obeys the symmetrized Schwarz test has entanglement fidelity at
most `(2 + 3√2)/8 = (1 + 3/√2)/4`. Six coherences `⟨x|Φ(L)|y⟩`, over the three bases
`{|0⟩, |1⟩}`, `{|+⟩, |-⟩}`, `{|+i⟩, |-i⟩}`, are each bounded by the test, and their weighted sum
is `8 F_e - 2` for every trace-preserving family. Then the statement follows from the test on all
tensor powers of `D_p` at one `p < 1/4`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Qubit

variable {κ : Type*} [Fintype κ]

/-- From the test at an `L` with `L Lᴴ + Lᴴ L = 1`: `2 Re ⟨x|Φ(L)|y⟩ ≤ √2 n` for vectors of squared
norm `n` (Cauchy-Schwarz with the square `‖√2 Φ(L)ᴴ x - y‖² ≥ 0`). -/
theorem re_coherence_le {K : κ → Matrix (Fin 2) (Fin 2) ℂ} (hK : IsTracePreserving K)
    (hT : SchwarzTest K) (L : Matrix (Fin 2) (Fin 2) ℂ) (hL : L * Lᴴ + Lᴴ * L = 1)
    (x y : Fin 2 → ℂ) (n : ℝ) (hx : star x ⬝ᵥ x = n) (hy : star y ⬝ᵥ y = n) :
    2 * (star x ⬝ᵥ (adjointMap K L *ᵥ y)).re ≤ Real.sqrt 2 * n := by
  have h := (hT L).dotProduct_mulVec_nonneg x
  rw [hL, adjointMap_one hK] at h
  set A := adjointMap K L
  set u := Aᴴ *ᵥ x with hu
  have e1 : star x ⬝ᵥ (A *ᵥ y) = star u ⬝ᵥ y := by
    rw [hu, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have e2 : star x ⬝ᵥ ((1 - (2 : ℂ) • (A * Aᴴ)) *ᵥ x) = star x ⬝ᵥ x - 2 * (star u ⬝ᵥ u) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
      ← hu, hu, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, ← hu, smul_eq_mul]
  rw [e2, hx] at h
  rw [e1]
  have hre := (Complex.nonneg_iff.mp h).1
  have hyr := congrArg Complex.re hy
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im] at hre hyr ⊢
  set r := Real.sqrt 2 with hr
  have s2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have e : ∀ a b : ℝ, (r * a - b) ^ 2 = 2 * a ^ 2 - 2 * r * a * b + b ^ 2 := fun a b => by
    linear_combination a ^ 2 * s2
  have q1 := e (u 0).re (y 0).re
  have q2 := e (u 0).im (y 0).im
  have q3 := e (u 1).re (y 1).re
  have q4 := e (u 1).im (y 1).im
  have key : r * (2 * ((u 0).re * (y 0).re - -(u 0).im * (y 0).im +
      ((u 1).re * (y 1).re - -(u 1).im * (y 1).im))) ≤ r * (r * n) := by
    nlinarith [sq_nonneg (r * (u 0).re - (y 0).re), sq_nonneg (r * (u 0).im - (y 0).im),
      sq_nonneg (r * (u 1).re - (y 1).re), sq_nonneg (r * (u 1).im - (y 1).im)]
  exact le_of_mul_le_mul_left key sp

/-- The coherence in Kraus form: `⟨x|Φ(c |x⟩⟨y|)|y⟩ = ∑_k c conj⟨x|K_k|x⟩ ⟨y|K_k|y⟩`. -/
theorem coherence_kraus (K : κ → Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) (c : ℂ) :
    star x ⬝ᵥ (adjointMap K (c • vecMulVec x (star y)) *ᵥ y) =
      ∑ k, c * (star (star x ⬝ᵥ (K k *ᵥ x)) * (star y ⬝ᵥ (K k *ᵥ y))) := by
  simp only [adjointMap, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dotProduct, mulVec, Fin.sum_univ_two, mul_apply, vecMulVec_apply, Matrix.smul_apply,
    conjTranspose_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', star_star]
  ring

/-- The bound of `re_coherence_le` in Kraus form, for `L = c |x⟩⟨y|`. -/
theorem re_kraus_le {K : κ → Matrix (Fin 2) (Fin 2) ℂ} (hK : IsTracePreserving K)
    (hT : SchwarzTest K) (x y : Fin 2 → ℂ) (c : ℂ) (n : ℝ)
    (hL : (c • vecMulVec x (star y)) * (c • vecMulVec x (star y))ᴴ +
      (c • vecMulVec x (star y))ᴴ * (c • vecMulVec x (star y)) = 1)
    (hx : star x ⬝ᵥ x = n) (hy : star y ⬝ᵥ y = n) :
    2 * ∑ k, (c * (star (star x ⬝ᵥ (K k *ᵥ x)) * (star y ⬝ᵥ (K k *ᵥ y)))).re ≤
      Real.sqrt 2 * n := by
  have h := re_coherence_le hK hT _ hL x y n hx hy
  rwa [coherence_kraus, Complex.re_sum] at h

/-- The identity behind the six coherences, for one Kraus operator. -/
theorem six_coherences (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 * (star (star ![1, 0] ⬝ᵥ (K *ᵥ ![1, 0])) * (star ![0, 1] ⬝ᵥ (K *ᵥ ![0, 1])))).re +
      (1 * (star (star ![0, 1] ⬝ᵥ (K *ᵥ ![0, 1])) * (star ![1, 0] ⬝ᵥ (K *ᵥ ![1, 0])))).re +
      (1 / 2) * ((1 / 2 * (star (star ![1, 1] ⬝ᵥ (K *ᵥ ![1, 1])) *
          (star ![1, -1] ⬝ᵥ (K *ᵥ ![1, -1])))).re +
        (1 / 2 * (star (star ![1, -1] ⬝ᵥ (K *ᵥ ![1, -1])) *
          (star ![1, 1] ⬝ᵥ (K *ᵥ ![1, 1])))).re +
        (1 / 2 * (star (star ![1, Complex.I] ⬝ᵥ (K *ᵥ ![1, Complex.I])) *
          (star ![1, -Complex.I] ⬝ᵥ (K *ᵥ ![1, -Complex.I])))).re +
        (1 / 2 * (star (star ![1, -Complex.I] ⬝ᵥ (K *ᵥ ![1, -Complex.I])) *
          (star ![1, Complex.I] ⬝ᵥ (K *ᵥ ![1, Complex.I])))).re) =
      2 * Complex.normSq K.trace - (Complex.normSq (K 0 0) + Complex.normSq (K 0 1) +
        Complex.normSq (K 1 0) + Complex.normSq (K 1 1)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, trace, diag]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Trace preservation in entries: `∑_k ∑_{ij} |(K_k)_{ij}|² = tr 1 = 2`. -/
theorem sum_normSq_of_tp {K : κ → Matrix (Fin 2) (Fin 2) ℂ} (hK : IsTracePreserving K) :
    ∑ k, (Complex.normSq (K k 0 0) + Complex.normSq (K k 0 1) + Complex.normSq (K k 1 0) +
      Complex.normSq (K k 1 1)) = 2 := by
  have h : ∑ k, (K k)ᴴ * K k = 1 := hK
  have h2 := congrArg (fun M => (Matrix.trace M).re) h
  simp only [trace, diag, Matrix.sum_apply, mul_apply, conjTranspose_apply, Fin.sum_univ_two,
    Complex.re_sum, Complex.add_re, one_apply_eq] at h2
  have h3 : ∑ k, (Complex.normSq (K k 0 0) + Complex.normSq (K k 0 1) + Complex.normSq (K k 1 0) +
      Complex.normSq (K k 1 1)) = ∑ k, (((star (K k 0 0) * K k 0 0).re +
        (star (K k 1 0) * K k 1 0).re) + ((star (K k 0 1) * K k 0 1).re +
        (star (K k 1 1) * K k 1 1).re)) := Finset.sum_congr rfl fun k _ => by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [h3, Finset.sum_add_distrib, h2]
  norm_num

/-- The one-qubit step: a trace-preserving qubit channel that obeys the symmetrized Schwarz test has
entanglement fidelity at most `(2 + 3√2)/8 = (1 + 3/√2)/4`. -/
theorem fidelity_le_of_schwarzTest_qubit {K : κ → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : IsTracePreserving K) (hT : SchwarzTest K) :
    entanglementFidelity K ≤ (2 + 3 * Real.sqrt 2) / 8 := by
  have h1 := re_kraus_le hK hT ![1, 0] ![0, 1] 1 1 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp)
    (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
  have h2 := re_kraus_le hK hT ![0, 1] ![1, 0] 1 1 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp)
    (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
  have h3 := re_kraus_le hK hT ![1, 1] ![1, -1] (1 / 2) 2 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
  have h4 := re_kraus_le hK hT ![1, -1] ![1, 1] (1 / 2) 2 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
  have h5 := re_kraus_le hK hT ![1, Complex.I] ![1, -Complex.I] (1 / 2) 2 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
  have h6 := re_kraus_le hK hT ![1, -Complex.I] ![1, Complex.I] (1 / 2) 2 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
  have hid := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => six_coherences (K k)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hid
  have htp := sum_normSq_of_tp hK
  simp only [Finset.sum_add_distrib] at htp
  rw [entanglementFidelity_eq]
  simp only [Complex.sq_norm]
  have s2 : Real.sqrt 2 * 1 = Real.sqrt 2 := mul_one _
  linarith

/-- The constant of the reduction is below `1`. -/
theorem const_lt_one : (2 + 3 * Real.sqrt 2) / 8 < 1 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end Qubit

/-- The one-qubit step for codes: if a channel `N` on `γ` obeys the symmetrized Schwarz test, every
one-qubit code over it (any encoder `E`, any decoder `D`) has entanglement fidelity at most
`(2 + 3√2)/8`. -/
theorem fidelity_code_le {κ μ ν γ : Type*} [Fintype κ] [Fintype μ] [Fintype ν] [Fintype γ]
    [DecidableEq γ] {N : μ → Matrix γ γ ℂ} (hNtp : IsTracePreserving N) (hN : SchwarzTest N)
    {E : κ → Matrix γ (Fin 2) ℂ} {D : ν → Matrix (Fin 2) γ ℂ} (hE : IsTracePreserving E)
    (hD : IsTracePreserving D) :
    entanglementFidelity (comp D (comp N E)) ≤ (2 + 3 * Real.sqrt 2) / 8 :=
  fidelity_le_of_schwarzTest_qubit (isTracePreserving_comp hD (isTracePreserving_comp hNtp hE))
    (schwarzTest_comp hD hN hE)

end DepolarizingThreshold
