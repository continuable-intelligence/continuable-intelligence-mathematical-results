import TridiscTetrablockParrott.Tridisc.YesPower
import TridiscTetrablockParrott.Tridisc.YesSpectral

/-!
# The closed symmetrized tridisc is not a complete spectral set for the witness

With `e = e^{-2πi/3}`, `λ = (1, e², e)`, `μ_t = r λ_t` and the approximants `φ_t` of Costara's
maps (`phiPoly`), the `2 × 2` matrix polynomial
`Φ = Σ_t conj(p(λ_t)) φ_t = [[c_A g₀, c_B g₁], [-c_B g₁, c_A g₂]]`,
`g_m = Σ_t e^{mt} φ_t`, `p = innerPoly`, satisfies on `Γ₃`
`‖Φ v‖² ≤ ‖Φ‖_F² ‖v‖² = 2 Σ_t |φ_t|² ‖v‖²` (Parseval for the cube roots of unity,
`parseval`), so `‖Φ‖ ≤ √6 r₁ (1 + r₁^L) / r` (`phiMat_form`). At the Parrott triple, `Φ(T)` has
blocks `[[0, κ (5/6) Σ_t conj(p(λ_t))_{ij} p(μ_t)], [0, 0]]`, `κ = 1 - r₁^{2L}`
(`gradA_phiMat`), and on the test vector `testVec` it gives
`κ (x₀ e₁, x₁ e₂)`, `x₀ = (5/6)(2 + r)`, `x₁ = (5/6)(r + 2r²)` (`blkOp_pair`).

The constants: the clause holds as soon as `r < r₁ < 1` and
`12 r₁² < (1 - d)² (x₀² + x₁²) r²` with `d = r₁^L`; the fixed instance `r = 99/100`,
`r₁ = 199/200`, `d < 1/200` satisfies it (`margin`), and the truncation orders `N`, `L` are taken
from `exists_pow_lt_of_lt_one` (`exists_orders`). `Φ` is a polynomial, so the same certificate
serves the dilation clauses (`Tridisc/YesMain.lean`).
-/

set_option autoImplicit false

open MvPolynomial
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TridiscTetrablockParrott.Tridisc

/-! ## Cube roots of unity -/

/-- `e = e^{-2πi/3} = -1/2 - (√3/2) i`. -/
noncomputable def ee : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem ee_sq_add : ee ^ 2 + ee + 1 = 0 := by
  have h := sqrt_three_sq
  apply Complex.ext <;> simp [ee, pow_two] <;> nlinarith

theorem ee_cube : ee ^ 3 = 1 := by
  linear_combination (ee - 1) * ee_sq_add

theorem conj_ee : conj ee = ee ^ 2 := by
  have h := sqrt_three_sq
  apply Complex.ext <;> simp [ee, pow_two] <;> nlinarith

theorem norm_ee : ‖ee‖ = 1 := by
  have h := sqrt_three_sq
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simp only [ee]
  nlinarith

/-- `λ = (1, e², e)`. -/
noncomputable def lam : Fin 3 → ℂ := ![1, ee ^ 2, ee]

theorem norm_lam (t : Fin 3) : ‖lam t‖ = 1 := by
  fin_cases t <;> simp [lam, norm_ee]

/-- `μ_t = r λ_t`. -/
noncomputable def muT (r : ℝ) (t : Fin 3) : ℂ := (r : ℂ) * lam t

theorem norm_muT {r : ℝ} (hr : 0 ≤ r) (t : Fin 3) : ‖muT r t‖ = r := by
  rw [muT, norm_mul, norm_lam, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]

/-! ## The matrix polynomial -/

/-- The approximant of Costara's map at `μ_t`. -/
noncomputable def phiT (r r₁ : ℝ) (N L : ℕ) (t : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  phiPoly (muT r t) ((1 - r₁ ^ 2 : ℝ) : ℂ) N L

/-- `Φ = [[c_A g₀, c_B g₁], [-c_B g₁, c_A g₂]]`, `g_m = Σ_t e^{mt} φ_t`. -/
noncomputable def phiMat (r r₁ : ℝ) (N L : ℕ) : Fin 2 → Fin 2 → MvPolynomial (Fin 3) ℂ :=
  ![![C (cA : ℂ) * (phiT r r₁ N L 0 + phiT r r₁ N L 1 + phiT r r₁ N L 2),
      C (cB : ℂ) * (phiT r r₁ N L 0 + C ee * phiT r r₁ N L 1 + C (ee ^ 2) * phiT r r₁ N L 2)],
    ![-(C (cB : ℂ) * (phiT r r₁ N L 0 + C ee * phiT r r₁ N L 1 + C (ee ^ 2) * phiT r r₁ N L 2)),
      C (cA : ℂ) * (phiT r r₁ N L 0 + C (ee ^ 2) * phiT r r₁ N L 1 + C ee * phiT r r₁ N L 2)]]

/-! ## The bound on `Γ₃` -/

/-- Parseval for the cube roots of unity. -/
theorem parseval (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 + ‖a + ee * b + ee ^ 2 * c‖ ^ 2 + ‖a + ee ^ 2 * b + ee * c‖ ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have key : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [RCLike.mul_conj]; push_cast; rfl
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, key, map_add, map_mul, map_pow, conj_ee]
  linear_combination
    ((a * conj b + a * conj c) * (ee ^ 2 - ee + 1) + (b * conj a + c * conj a) +
      (b * conj b + c * conj c) * (ee - 1) * (ee ^ 3 + 2) +
      (b * conj c + c * conj b) * (ee ^ 3 - ee + 1)) * ee_sq_add

/-- Cauchy-Schwarz for one row. -/
theorem row_le (a b v0 v1 : ℂ) :
    ‖a * v0 + b * v1‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖v0‖ ^ 2 + ‖v1‖ ^ 2) := by
  have h := norm_add_le (a * v0) (b * v1)
  rw [norm_mul, norm_mul] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ * ‖v1‖ - ‖b‖ * ‖v0‖), norm_nonneg a, norm_nonneg b,
    norm_nonneg v0, norm_nonneg v1]

/-- The quadratic form of `Φ` at a point of `Γ₃`. -/
theorem phiMat_form {r r₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hr1 : r₁ < 1) {N : ℕ} (L : ℕ)
    (hN : 4 * r₁ * r ^ N ≤ r₁ ^ 2 - r ^ 2) {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc)
    (v : Fin 2 → ℂ) :
    ‖eval s (phiMat r r₁ N L 0 0) * v 0 + eval s (phiMat r r₁ N L 0 1) * v 1‖ ^ 2 +
      ‖eval s (phiMat r r₁ N L 1 0) * v 0 + eval s (phiMat r r₁ N L 1 1) * v 1‖ ^ 2 ≤
        (Real.sqrt 6 * (r₁ * (1 + r₁ ^ L)) / r) ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  set w : Fin 3 → ℂ := fun t => eval s (phiT r r₁ N L t) with hw
  have hb : ∀ t, r * ‖w t‖ ≤ r₁ * (1 + r₁ ^ L) := fun t =>
    norm_phiPoly_le (norm_muT hr.le t) hr hrr hr1 L hN hs
  have hb2 : ∀ t, ‖w t‖ ^ 2 ≤ (r₁ * (1 + r₁ ^ L) / r) ^ 2 := fun t => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [le_div_iff₀ hr, mul_comm]
    exact hb t
  have hA := cA_sq
  have hB := cB_sq
  have hcA : ‖(cA : ℂ)‖ ^ 2 = 2 / 3 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hA]
  have hcB : ‖(cB : ℂ)‖ ^ 2 = 1 / 3 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hB]
  have e00 : eval s (phiMat r r₁ N L 0 0) = (cA : ℂ) * (w 0 + w 1 + w 2) := by
    simp [phiMat, hw]
  have e01 : eval s (phiMat r r₁ N L 0 1) = (cB : ℂ) * (w 0 + ee * w 1 + ee ^ 2 * w 2) := by
    simp [phiMat, hw]
  have e10 : eval s (phiMat r r₁ N L 1 0) = -((cB : ℂ) * (w 0 + ee * w 1 + ee ^ 2 * w 2)) := by
    simp [phiMat, hw]
  have e11 : eval s (phiMat r r₁ N L 1 1) = (cA : ℂ) * (w 0 + ee ^ 2 * w 1 + ee * w 2) := by
    simp [phiMat, hw]
  rw [e00, e01, e10, e11]
  have r0 := row_le ((cA : ℂ) * (w 0 + w 1 + w 2)) ((cB : ℂ) * (w 0 + ee * w 1 + ee ^ 2 * w 2))
    (v 0) (v 1)
  have r1 := row_le (-((cB : ℂ) * (w 0 + ee * w 1 + ee ^ 2 * w 2)))
    ((cA : ℂ) * (w 0 + ee ^ 2 * w 1 + ee * w 2)) (v 0) (v 1)
  have hp := parseval (w 0) (w 1) (w 2)
  simp only [norm_neg, norm_mul, mul_pow, hcA, hcB] at r0 r1
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hK : (Real.sqrt 6 * (r₁ * (1 + r₁ ^ L)) / r) ^ 2 = 6 * (r₁ * (1 + r₁ ^ L) / r) ^ 2 := by
    rw [mul_div_assoc, mul_pow, h6]
  have hsum : (2 / 3 * ‖w 0 + w 1 + w 2‖ ^ 2 + 1 / 3 * ‖w 0 + ee * w 1 + ee ^ 2 * w 2‖ ^ 2) +
      (1 / 3 * ‖w 0 + ee * w 1 + ee ^ 2 * w 2‖ ^ 2 + 2 / 3 * ‖w 0 + ee ^ 2 * w 1 + ee * w 2‖ ^ 2) ≤
      6 * (r₁ * (1 + r₁ ^ L) / r) ^ 2 := by
    nlinarith [hb2 0, hb2 1, hb2 2]
  rw [hK]
  have hv : 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hsum hv]

/-! ## The value at the Parrott triple -/

/-- `Σ_j ∂_j p(0) A_j` for the witness. -/
noncomputable def gradA (p : MvPolynomial (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, djet p j • witnessA j

theorem gradA_add (p q : MvPolynomial (Fin 3) ℂ) : gradA (p + q) = gradA p + gradA q := by
  simp [gradA, djet, add_smul, Finset.sum_add_distrib]

theorem gradA_C_mul (c : ℂ) (p : MvPolynomial (Fin 3) ℂ) : gradA (C c * p) = c • gradA p := by
  simp [gradA, djet, Finset.smul_sum, smul_smul]

theorem gradA_neg (p : MvPolynomial (Fin 3) ℂ) : gradA (-p) = -gradA p := by
  simp [gradA, djet, Finset.sum_neg_distrib]

/-- The gradient of one approximant pairs the witness into the inner polynomial. -/
theorem gradA_phiT {r : ℝ} (hr : 0 < r) (r₁ : ℝ) (N L : ℕ) (t : Fin 3) :
    gradA (phiT r r₁ (N + 4) L t) =
      ((1 - (1 - ((1 - r₁ ^ 2 : ℝ) : ℂ)) ^ L) * (5 / 6)) • innerPoly (muT r t) := by
  have hμ : muT r t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_muT hr.le]; exact hr.ne'
  rw [← costara_combo]
  simp only [gradA, phiT, djet_phiPoly hμ, Fin.sum_univ_three, witnessA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_add, smul_smul]
  congr 1 <;> [congr 1; skip] <;> congr 1 <;> ring

/-- `κ (5/6)`, `κ = 1 - r₁^{2L}`. -/
noncomputable def kap (r₁ : ℝ) (L : ℕ) : ℂ := (1 - (1 - ((1 - r₁ ^ 2 : ℝ) : ℂ)) ^ L) * (5 / 6)

/-- The blocks of `Φ(T)`. -/
theorem gradA_phiMat {r : ℝ} (hr : 0 < r) (r₁ : ℝ) (N L : ℕ) :
    gradA (phiMat r r₁ (N + 4) L 0 0) = (cA : ℂ) • (kap r₁ L • innerPoly (muT r 0) +
        kap r₁ L • innerPoly (muT r 1) + kap r₁ L • innerPoly (muT r 2)) ∧
    gradA (phiMat r r₁ (N + 4) L 0 1) = (cB : ℂ) • (kap r₁ L • innerPoly (muT r 0) +
        ee • kap r₁ L • innerPoly (muT r 1) + ee ^ 2 • kap r₁ L • innerPoly (muT r 2)) ∧
    gradA (phiMat r r₁ (N + 4) L 1 0) = -((cB : ℂ) • (kap r₁ L • innerPoly (muT r 0) +
        ee • kap r₁ L • innerPoly (muT r 1) + ee ^ 2 • kap r₁ L • innerPoly (muT r 2))) ∧
    gradA (phiMat r r₁ (N + 4) L 1 1) = (cA : ℂ) • (kap r₁ L • innerPoly (muT r 0) +
        ee ^ 2 • kap r₁ L • innerPoly (muT r 1) + ee • kap r₁ L • innerPoly (muT r 2)) := by
  have g := gradA_phiT hr r₁ N L
  simp only [phiMat, Matrix.cons_val_zero, Matrix.cons_val_one, gradA_C_mul, gradA_add, gradA_neg,
    g, kap, and_self]

/-- The pair of columns that the test vector sees. -/
theorem blkOp_pair_gen (M : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    blkOp 0 (M i 0) (EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
        blkOp 0 (M i 1) (EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) =
      WithLp.toLp 2 (Sum.elim (fun k => M i 0 k 0 + M i 1 k 1) (fun _ => 0)) := by
  ext s
  rcases s with a | a <;>
    simp [blkOp, blk, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, PiLp.single_apply]

theorem pair_entries {r : ℝ} (hr : 0 < r) (r₁ : ℝ) (N L : ℕ) (i k : Fin 2) :
    gradA (phiMat r r₁ (N + 4) L i 0) k 0 + gradA (phiMat r r₁ (N + 4) L i 1) k 1 =
      if i = k then kap r₁ L * ![2 + r, r + 2 * r ^ 2] i else 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := gradA_phiMat hr r₁ N L
  have hA : (cA : ℂ) ^ 2 = 2 / 3 := by rw [← Complex.ofReal_pow, cA_sq]; push_cast; ring
  have hB : (cB : ℂ) ^ 2 = 1 / 3 := by rw [← Complex.ofReal_pow, cB_sq]; push_cast; ring
  have h := ee_sq_add
  set κ := kap r₁ L
  set A : ℂ := (cA : ℂ)
  set B : ℂ := (cB : ℂ)
  fin_cases i <;> fin_cases k
  · simp [h00, h01, innerPoly, muT, lam]
    linear_combination 3 * κ * hA + 3 * κ * r * hB + 2 * κ * B ^ 2 * r * (ee - 1) * h
  · simp [h00, h01, innerPoly, muT, lam]
    linear_combination (-κ * A * B * r + κ * A * B * r ^ 2 * (ee ^ 3 - ee + 1)) * h
  · simp [h10, h11, innerPoly, muT, lam]
    linear_combination (-κ * A * B + κ * A * B * r * (ee ^ 2 - ee + 1)) * h
  · simp [h10, h11, innerPoly, muT, lam]
    linear_combination 3 * κ * r * hB + 3 * κ * r ^ 2 * hA +
      (2 * κ * B ^ 2 * r * (ee - 1) + κ * A ^ 2 * r ^ 2 * (ee ^ 3 + 2) * (ee - 1)) * h

/-- `κ (5/6)` is real: `(1 - r₁^{2L}) (5/6)`. -/
theorem kap_eq (r₁ : ℝ) (L : ℕ) : kap r₁ L = (((1 - (r₁ ^ L) ^ 2) * (5 / 6) : ℝ) : ℂ) := by
  simp only [kap]
  push_cast
  ring

/-- The two columns seen by the test vector: `κ (5/6) (2 + r) e₁` and `κ (5/6) (r + 2r²) e₂`. -/
theorem blkOp_pair {r : ℝ} (hr : 0 < r) (r₁ : ℝ) (N L : ℕ) (i : Fin 2) :
    blkOp 0 (gradA (phiMat r r₁ (N + 4) L i 0)) (EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
        blkOp 0 (gradA (phiMat r r₁ (N + 4) L i 1)) (EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) =
      (kap r₁ L * ![2 + r, r + 2 * r ^ 2] i) • EuclideanSpace.single (Sum.inl i) (1 : ℂ) := by
  have hg := blkOp_pair_gen (fun i j => gradA (phiMat r r₁ (N + 4) L i j)) i
  rw [hg]
  ext s
  rcases s with k | k
  · have h := pair_entries hr r₁ N L i k
    simp only [Sum.elim_inl, h, PiLp.smul_apply, PiLp.single_apply,
      Sum.inl.injEq, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  · simp

theorem eval_zero_phiMat {r : ℝ} (r₁ : ℝ) (N L : ℕ) (i j : Fin 2) :
    eval 0 (phiMat r r₁ (N + 4) L i j) = 0 := by
  have h : ∀ t, eval 0 (phiT r r₁ (N + 4) L t) = 0 := fun t => eval_zero_phiPoly _ _ (N + 3) L
  fin_cases i <;> fin_cases j <;>
    simp only [phiMat, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_add, map_neg, eval_C, h, mul_zero, add_zero, neg_zero]

/-- `Φ(T)` at the Parrott triple of the witness. -/
theorem polyEval_phiMat {r : ℝ} (r₁ : ℝ) (N L : ℕ) (i j : Fin 2) :
    polyEval (parrottTriple witnessA) (phiMat r r₁ (N + 4) L i j) =
      blkOp 0 (gradA (phiMat r r₁ (N + 4) L i j)) := by
  rw [polyEval_parrottTriple, eval_zero_phiMat]
  rfl

/-- The operator norm of `Φ(z)` on `Γ₃`. -/
theorem norm_phiMat_le {r r₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hr1 : r₁ < 1) {N : ℕ} (L : ℕ)
    (hN : 4 * r₁ * r ^ N ≤ r₁ ^ 2 - r ^ 2) {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of fun i j => eval s (phiMat r r₁ N L i j) / eval s (1 : MvPolynomial (Fin 3) ℂ))‖ ≤
        Real.sqrt 6 * (r₁ * (1 + r₁ ^ L)) / r := by
  suffices h : ‖(Matrix.of fun i j => eval s (phiMat r r₁ N L i j) /
      eval s (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ Real.sqrt 6 * (r₁ * (1 + r₁ ^ L)) / r by
    rw [Matrix.l2_opNorm_def] at h; exact h
  have hr₁ : 0 ≤ r₁ := by linarith
  refine norm_le_of_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hr₁ (by positivity))) hr.le) fun v => ?_
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using phiMat_form hr hrr hr1 L hN hs v

/-- The orders of truncation exist: `4 r₁ r^N ≤ r₁² - r²` and `r₁^L < 1/200` at `r = 99/100`,
`r₁ = 199/200`. -/
theorem exists_orders : ∃ N L : ℕ,
    4 * (199 / 200 : ℝ) * (99 / 100) ^ N ≤ (199 / 200) ^ 2 - (99 / 100) ^ 2 ∧
      (199 / 200 : ℝ) ^ L < 1 / 200 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ((199 / 200) ^ 2 - (99 / 100) ^ 2) / (4 * (199 / 200)) by norm_num)
    (show (99 / 100 : ℝ) < 1 by norm_num)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 200 by norm_num)
    (show (199 / 200 : ℝ) < 1 by norm_num)
  refine ⟨N, L, ?_, hL⟩
  rw [lt_div_iff₀ (by norm_num)] at hN
  linarith

/-- **The margin.** At `r = 99/100`, `r₁ = 199/200` and `0 ≤ d < 1/200`:
`2 · 6 r₁² (1 + d)² / r² < ((1 - d²)(5/6))² ((2 + r)² + (r + 2r²)²)`. -/
theorem margin {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1 / 200) :
    2 * (Real.sqrt 6 * ((199 / 200) * (1 + d)) / (99 / 100)) ^ 2 <
      ((1 - d ^ 2) * (5 / 6)) ^ 2 * ((2 + 99 / 100) ^ 2 + (99 / 100 + 2 * (99 / 100) ^ 2) ^ 2) := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hl : 2 * (Real.sqrt 6 * ((199 / 200) * (1 + d)) / (99 / 100)) ^ 2 =
      12 * ((199 / 200) ^ 2 * (1 + d) ^ 2) / (99 / 100) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, h6]; ring
  have h1 : (199 / 200 : ℝ) ^ 2 ≤ (1 - d) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hp : 0 < (1 + d) ^ 2 := by positivity
  set c : ℝ := (5 / 6) ^ 2 * ((2 + 99 / 100) ^ 2 + (99 / 100 + 2 * (99 / 100) ^ 2) ^ 2) *
    (99 / 100) ^ 2 with hc
  have hc12 : 12 < c := by rw [hc]; norm_num
  have e : ((1 - d ^ 2) * (5 / 6)) ^ 2 *
      ((2 + 99 / 100) ^ 2 + (99 / 100 + 2 * (99 / 100) ^ 2) ^ 2) * (99 / 100) ^ 2 =
      (1 - d) ^ 2 * ((1 + d) ^ 2 * c) := by rw [hc]; ring
  rw [hl, div_lt_iff₀ (by norm_num), e]
  have k1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ c))
  have k2 : 12 * ((199 / 200) ^ 2 * (1 + d) ^ 2) < (199 / 200) ^ 2 * ((1 + d) ^ 2 * c) := by
    have := mul_lt_mul_of_pos_left hc12 (by positivity : (0 : ℝ) < (199 / 200) ^ 2 * (1 + d) ^ 2)
    linarith
  linarith

/-- The test vector: `e₁` and `e₂` of the second summand in the two copies of `ℂ² ⊕ ℂ²`. -/
noncomputable def testVec : PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) :=
  WithLp.toLp 2 fun j => EuclideanSpace.single (Sum.inr j) (1 : ℂ)

/-- **The complete spectral clause fails** for the witness. -/
theorem not_isCompleteRationalSpectralSet_witness :
    ¬ IsCompleteRationalSpectralSet closedSymmetrizedTridisc (parrottTriple witnessA) := by
  intro h
  obtain ⟨N, L, hN, hL⟩ := exists_orders
  have hN' : 4 * (199 / 200 : ℝ) * (99 / 100) ^ (N + 4) ≤ (199 / 200) ^ 2 - (99 / 100) ^ 2 := by
    have hpw : (99 / 100 : ℝ) ^ (N + 4) ≤ (99 / 100) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  obtain ⟨-, hle⟩ := h 2 (phiMat (99 / 100) (199 / 200) (N + 4) L) (fun _ _ => 1)
    (fun _ _ _ _ => by simp)
  have key := hle _ fun z hz => norm_phiMat_le (by norm_num) (by norm_num) (by norm_num) L hN' hz
  simp only [polyEval_one, Ring.inverse_one, mul_one, polyEval_phiMat] at key
  have hout : ∀ i, (blockOp (fun i j => blkOp 0 (gradA (phiMat (99 / 100) (199 / 200) (N + 4) L
      i j))) testVec).ofLp i =
        blkOp 0 (gradA (phiMat (99 / 100) (199 / 200) (N + 4) L i 0))
            (EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
          blkOp 0 (gradA (phiMat (99 / 100) (199 / 200) (N + 4) L i 1))
            (EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) := fun i => by
    simp [blockOp, testVec, Fin.sum_univ_two]
  have hx : ‖testVec‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [testVec]
  set d : ℝ := (199 / 200 : ℝ) ^ L
  have hy : ‖blockOp (fun i j => blkOp 0 (gradA (phiMat (99 / 100) (199 / 200) (N + 4) L i j)))
      testVec‖ ^ 2 = ((1 - d ^ 2) * (5 / 6)) ^ 2 *
        ((2 + 99 / 100) ^ 2 + (99 / 100 + 2 * (99 / 100) ^ 2) ^ 2) := by
    have hd1 : d ^ 2 ≤ 1 := by
      have : d ≤ 1 := by linarith
      nlinarith [show (0 : ℝ) ≤ d by positivity]
    have hk : ‖kap (199 / 200) L‖ = (1 - d ^ 2) * (5 / 6) := by
      rw [kap_eq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hout 0, hout 1,
      blkOp_pair (by norm_num) (199 / 200) N L 0, blkOp_pair (by norm_num) (199 / 200) N L 1]
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul, hk, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 := (blockOp (fun i j => blkOp 0 (gradA (phiMat (99 / 100) (199 / 200) (N + 4) L
    i j)))).le_opNorm testVec
  have h2 := h1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, hx, hy] at h3
  have hm := margin (d := d) (by positivity) hL
  linarith

end TridiscTetrablockParrott.Tridisc
