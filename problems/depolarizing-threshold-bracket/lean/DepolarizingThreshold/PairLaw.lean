import DepolarizingThreshold.CodeSchwarzTest

/-! The pair law is the whole Schwarz test on Pauli channels.

For a qubit map whose Heisenberg map is diagonal on the Pauli basis, `Φ(σ_a) = λ_a σ_a` with
`λ_0 = 1`, the symmetrized Schwarz test holds exactly when `λ_a² + λ_b² ≤ 1` for the three pairs
of non-identity labels. Necessity is `schwarzTest_pauli_pair_le`; sufficiency
(`schwarzTest_of_pauli_pair`) reads `L` in Pauli coordinates `l_a = u_a + i w_a`:
`Δ(L) = Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ = 2α 1 - 4 β·σ` with `α = ∑ (1 - λ_a²)(u_a² + w_a²)` and
`β = Λu × Λw` (the coordinate `l_0` drops out). A `2 × 2` Hermitian matrix is positive
semidefinite when its trace and determinant are nonnegative (`posSemidef_fin_two`), and
`α² - 4|β|² = (A - B)² + 4 (∑ d u w)² + 4 ∑_{a<b} (1 - λ_a² - λ_b²)(u_a w_b - u_b w_a)²`
(`A = ∑ d u²`, `B = ∑ d w²`, `d = 1 - λ²`; Lagrange's identity) is a sum of squares under the
pair law.

Decide sites (each on one fixed fact in `Fin 4`): in `schwarzTest_iff_pauli_pair` only, nine uses,
the facts `a ≠ 0`, `b ≠ 0`, `a ≠ b` at the three fixed pairs `(1, 2)`, `(1, 3)`, `(2, 3)`. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- A `2 × 2` Hermitian matrix with nonnegative trace and determinant is positive semidefinite. -/
theorem posSemidef_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htr : 0 ≤ (A 0 0).re + (A 1 1).re)
    (hdet : Complex.normSq (A 0 1) ≤ (A 0 0).re * (A 1 1).re) : A.PosSemidef := by
  have h00 : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (hA.apply 0 0)
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have h11 : (A 1 1).im = 0 := by
    have h := congrArg Complex.im (hA.apply 1 1)
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : A 1 0 = star (A 0 1) := (hA.apply 1 0).symm
  rw [Complex.normSq_apply] at hdet
  have hn : 0 ≤ (A 0 1).re * (A 0 1).re + (A 0 1).im * (A 0 1).im := by nlinarith
  have hp : 0 ≤ (A 0 0).re := by nlinarith
  have hr : 0 ≤ (A 1 1).re := by nlinarith
  refine .of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [Complex.nonneg_iff]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, h10, Complex.add_re,
    Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, h00, h11]
  constructor
  · set p := (A 0 0).re
    set r := (A 1 1).re
    set a := (A 0 1).re
    set b := (A 0 1).im
    set s0 := (x 0).re
    set t0 := (x 0).im
    set s1 := (x 1).re
    set t1 := (x 1).im
    have hQ : 0 ≤ (p + r) * (p * (s0 * s0 + t0 * t0) + r * (s1 * s1 + t1 * t1) +
        2 * a * (s0 * s1 + t0 * t1) - 2 * b * (s0 * t1 - t0 * s1)) := by
      nlinarith [sq_nonneg (p * s0 + a * s1 - b * t1), sq_nonneg (p * t0 + a * t1 + b * s1),
        sq_nonneg (r * s1 + a * s0 + b * t0), sq_nonneg (r * t1 + a * t0 - b * s0),
        mul_nonneg (sub_nonneg.mpr hdet) (add_nonneg (mul_self_nonneg s1) (mul_self_nonneg t1)),
        mul_nonneg (sub_nonneg.mpr hdet) (add_nonneg (mul_self_nonneg s0) (mul_self_nonneg t0))]
    rcases htr.lt_or_eq with hpos | hzero
    · by_contra hneg
      push Not at hneg
      nlinarith [mul_pos hpos (neg_pos.mpr (sub_neg.mpr hneg)), hQ]
    · have hp0 : p = 0 := by linarith
      have hr0 : r = 0 := by linarith
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      rw [hp0, hr0, ha0, hb0]
      ring_nf
      exact le_refl _
  · ring

/-! ### The pair law suffices -/

/-- The Heisenberg map of a Pauli-diagonal qubit map with `λ_0 = 1`, in entries. -/
noncomputable def pairPhi (lam : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + (lam 3 : ℂ)) * X 0 0 + (1 - (lam 3 : ℂ)) * X 1 1) / 2,
      (((lam 1 : ℂ) + lam 2) * X 0 1 + ((lam 1 : ℂ) - lam 2) * X 1 0) / 2;
     (((lam 1 : ℂ) - lam 2) * X 0 1 + ((lam 1 : ℂ) + lam 2) * X 1 0) / 2,
      ((1 - (lam 3 : ℂ)) * X 0 0 + (1 + (lam 3 : ℂ)) * X 1 1) / 2]

section PairLaw

variable {κ : Type*} [Fintype κ] {K : κ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A Heisenberg map diagonal on the Pauli basis with `λ_0 = 1` is `pairPhi λ`. -/
theorem adjointMap_eq_pairPhi (lam : Fin 4 → ℝ)
    (hK : ∀ a, adjointMap K (pauli a) = (lam a : ℂ) • pauli a) (h0 : lam 0 = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : adjointMap K X = pairPhi lam X := by
  have hX : X = ((X 0 0 + X 1 1) / 2) • pauli 0 + ((X 0 1 + X 1 0) / 2) • pauli 1 +
      (Complex.I * (X 0 1 - X 1 0) / 2) • pauli 2 + ((X 0 0 - X 1 1) / 2) • pauli 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  conv_lhs => rw [hX]
  simp only [adjointMap_add, adjointMap_smul, hK, h0, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairPhi, pauli] <;> ring_nf <;> simp [Complex.I_sq] <;>
    ring

/-- The sum of squares behind the pair law: `4 |Λu × Λw|² ≤ (∑ (1 - λ_a²)(u_a² + w_a²))²`. -/
theorem pair_core (l1 l2 l3 u1 u2 u3 w1 w2 w3 : ℝ) (h12 : l1 ^ 2 + l2 ^ 2 ≤ 1)
    (h13 : l1 ^ 2 + l3 ^ 2 ≤ 1) (h23 : l2 ^ 2 + l3 ^ 2 ≤ 1) :
    4 * ((l2 * l3 * (u2 * w3 - u3 * w2)) ^ 2 + (l1 * l3 * (u3 * w1 - u1 * w3)) ^ 2 +
        (l1 * l2 * (u1 * w2 - u2 * w1)) ^ 2) ≤
      ((1 - l1 ^ 2) * (u1 ^ 2 + w1 ^ 2) + (1 - l2 ^ 2) * (u2 ^ 2 + w2 ^ 2) +
        (1 - l3 ^ 2) * (u3 ^ 2 + w3 ^ 2)) ^ 2 := by
  nlinarith [sq_nonneg ((1 - l1 ^ 2) * u1 ^ 2 + (1 - l2 ^ 2) * u2 ^ 2 + (1 - l3 ^ 2) * u3 ^ 2 -
      ((1 - l1 ^ 2) * w1 ^ 2 + (1 - l2 ^ 2) * w2 ^ 2 + (1 - l3 ^ 2) * w3 ^ 2)),
    sq_nonneg ((1 - l1 ^ 2) * u1 * w1 + (1 - l2 ^ 2) * u2 * w2 + (1 - l3 ^ 2) * u3 * w3),
    mul_nonneg (sub_nonneg.mpr h12) (sq_nonneg (u1 * w2 - u2 * w1)),
    mul_nonneg (sub_nonneg.mpr h13) (sq_nonneg (u3 * w1 - u1 * w3)),
    mul_nonneg (sub_nonneg.mpr h23) (sq_nonneg (u2 * w3 - u3 * w2))]

/-- Sufficiency: a qubit map with `Φ(σ_a) = λ_a σ_a`, `λ_0 = 1`, and `λ_a² + λ_b² ≤ 1` for the
three pairs of non-identity labels passes the symmetrized Schwarz test. -/
theorem schwarzTest_of_pauli_pair (lam : Fin 4 → ℝ)
    (hK : ∀ a, adjointMap K (pauli a) = (lam a : ℂ) • pauli a) (h0 : lam 0 = 1)
    (h12 : lam 1 ^ 2 + lam 2 ^ 2 ≤ 1) (h13 : lam 1 ^ 2 + lam 3 ^ 2 ≤ 1)
    (h23 : lam 2 ^ 2 + lam 3 ^ 2 ≤ 1) : SchwarzTest K := by
  intro L
  have hH : (adjointMap K (L * Lᴴ + Lᴴ * L) -
      (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)).IsHermitian := by
    have e1 : (adjointMap K (L * Lᴴ + Lᴴ * L))ᴴ = adjointMap K (L * Lᴴ + Lᴴ * L) := by
      rw [← adjointMap_conjTranspose, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, add_comm]
    have e2 : (adjointMap K L * (adjointMap K L)ᴴ)ᴴ = adjointMap K L * (adjointMap K L)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, e1, e2]
    simp
  have hΦ := adjointMap_eq_pairPhi lam hK h0
  have hd1 : 0 ≤ 1 - lam 1 ^ 2 := by nlinarith
  have hd2 : 0 ≤ 1 - lam 2 ^ 2 := by nlinarith
  have hd3 : 0 ≤ 1 - lam 3 ^ 2 := by nlinarith
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℂ, L = !![a, b; c, d] :=
    ⟨L 0 0, L 0 1, L 1 0, L 1 1, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  apply posSemidef_fin_two hH
  · simp only [hΦ, pairPhi, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination 4 * (mul_nonneg hd1 (add_nonneg (sq_nonneg ((b.re + c.re) / 2))
      (sq_nonneg ((b.im + c.im) / 2))) + mul_nonneg hd2 (add_nonneg (sq_nonneg ((b.im - c.im) / 2))
      (sq_nonneg ((b.re - c.re) / 2))) + mul_nonneg hd3 (add_nonneg (sq_nonneg ((a.re - d.re) / 2))
      (sq_nonneg ((a.im - d.im) / 2))))
  · rw [Complex.normSq_apply]
    simp only [hΦ, pairPhi, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination 4 * pair_core (lam 1) (lam 2) (lam 3) ((b.re + c.re) / 2)
      (-(b.im - c.im) / 2) ((a.re - d.re) / 2) ((b.im + c.im) / 2) ((b.re - c.re) / 2)
      ((a.im - d.im) / 2) h12 h13 h23

/-- Necessity for one pair (from `schwarzTest_pauli_pair_le` and
`not_schwarzTest_of_pauli_pair`): a map with `Φ(σ_a) = λ_a σ_a`, `λ_0 = 1`, that passes the test
has `λ_a² + λ_b² ≤ 1` for every pair of distinct non-identity labels. -/
theorem pair_le_of_schwarzTest (lam : Fin 4 → ℝ)
    (hK : ∀ a, adjointMap K (pauli a) = (lam a : ℂ) • pauli a) (h0 : lam 0 = 1)
    {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hS : SchwarzTest K) :
    lam a ^ 2 + lam b ^ 2 ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hA := schwarzTest_pauli_pair_le lam hK ha hb hab hS 0
  have hB := schwarzTest_pauli_pair_le lam hK hb ha (Ne.symm hab) hS 0
  rw [h0] at hA hB
  rcases (show lam b ^ 2 ≤ 1 by nlinarith).lt_or_eq with hb1 | hb1
  · exact not_schwarzTest_of_pauli_pair lam hK ha hb hab hb1 hlt hS
  · rcases (show lam a ^ 2 ≤ 1 by nlinarith).lt_or_eq with ha1 | ha1
    · exact not_schwarzTest_of_pauli_pair lam hK hb ha (Ne.symm hab) ha1 (by linarith) hS
    · have hC := schwarzTest_pauli_pair_le lam hK ha hb hab hS (lam a * lam b)
      rw [h0] at hC
      nlinarith [hC, ha1, hb1]

/-- On maps with `Φ(σ_a) = λ_a σ_a` and `λ_0 = 1` the Schwarz test is exactly the pair law. -/
theorem schwarzTest_iff_pauli_pair (lam : Fin 4 → ℝ)
    (hK : ∀ a, adjointMap K (pauli a) = (lam a : ℂ) • pauli a) (h0 : lam 0 = 1) :
    SchwarzTest K ↔
      lam 1 ^ 2 + lam 2 ^ 2 ≤ 1 ∧ lam 1 ^ 2 + lam 3 ^ 2 ≤ 1 ∧ lam 2 ^ 2 + lam 3 ^ 2 ≤ 1 := by
  constructor
  · intro hS
    exact ⟨pair_le_of_schwarzTest lam hK h0 (by decide) (by decide) (by decide) hS,
      pair_le_of_schwarzTest lam hK h0 (by decide) (by decide) (by decide) hS,
      pair_le_of_schwarzTest lam hK h0 (by decide) (by decide) (by decide) hS⟩
  · rintro ⟨h12, h13, h23⟩
    exact schwarzTest_of_pauli_pair lam hK h0 h12 h13 h23

end PairLaw

/-- Satisfiability witness of the hypotheses of `schwarzTest_of_pauli_pair`: `D_{1/4}` has `λ = (1,
2/3, 2/3, 2/3)` and `(2/3)² + (2/3)² = 8/9 ≤ 1`. -/
theorem schwarzTest_of_pauli_pair_witness : SchwarzTest (depolarizing (1 / 4)) :=
  schwarzTest_of_pauli_pair (depolSiteC (1 - 4 * (1 / 4) / 3))
    (adjointMap_depolarizing_pauli (by norm_num) (by norm_num)) (by simp [depolSiteC])
    (by simp [depolSiteC]; norm_num) (by simp [depolSiteC]; norm_num)
    (by simp [depolSiteC]; norm_num)

end DepolarizingThreshold
