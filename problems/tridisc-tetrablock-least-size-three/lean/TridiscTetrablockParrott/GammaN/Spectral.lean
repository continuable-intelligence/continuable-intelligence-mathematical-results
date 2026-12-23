import TridiscTetrablockParrott.GammaN.Slice
import TridiscTetrablockParrott.Tetra.YesSpectral
import TridiscTetrablockParrott.Tridisc.YesSpectral

/-!
# `Γ_n` is a spectral set for a row Parrott tuple of size three, every `n ≥ 2`

`T_j = [[0, a_j], [0, 0]]` on `ℂ¹ ⊕ ℂ²` (`rowParrottN`) with the rows `a₁ = (α, 0)`,
`a₂ = (0, β)`, `a_j = 0` for `j ≥ 3` (`rowAN`), where with `n = m + 2` and
`D = n² − 2n + 2 = m² + 2m + 2`:

  `α = n²(n − 2)/D`,  `β = n(n − 1)/D`   (`alphaN`, `betaN`; `α²/n² + 4β²/n² = 1`).

For `f = p/q` with `|f| < C` on `Γ_n` the gradient `t` of the normal form
`C(p − c₀q)/(C²q − c̄₀p)` is `C ∇f(0)/(C² − |c₀|²)` (`tN_nf`). The order-two Schur condition of
the weighted slices (`slice_schur2`) at `π_n(1, …, 1) = (n, (n² − n)/2, …)` and
`π_n(−1, 1, …, 1) = (n − 2, ((n − 2)² − n)/2, …)` gives `n²|t₁|² ≤ 1` and, eliminating the
coefficient `b` of `s₁²` by `(n − 2)² h₂ − n² h₂' = 2n(n − 1) t₂`,

  `2n(n − 1)|t₂| ≤ (n − 2)²(1 − n²|t₁|²) + n²(1 − (n − 2)²|t₁|²)`   (`outer2N`).

With `y = n²|t₁|²`: `β|t₂| ≤ 1 − (n − 2)²y/D` and
`D²(1 − α²|t₁|² − β²|t₂|²) ≥ (n − 2)⁴ y (1 − y) ≥ 0` (`real_specN`), so the row `∑ ∂_j f(0) a_j` has
norm at most `(C² − |c₀|²)/C` and the block lemma gives `‖f(T)‖ ≤ C` (`specN`). No parity of `n` is
used here.
-/

set_option autoImplicit false

open MvPolynomial Metric
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.GammaN

/-! ## The row Parrott tuple -/

/-- `T_j = [[0, a_j], [0, 0]]` on `ℂ¹ ⊕ ℂ²`, `a_j ∈ ℂ^{1×2}`. -/
noncomputable def rowParrottN {d : ℕ} (a : Fin d → Matrix (Fin 1) (Fin 2) ℂ) :
    Fin d → (EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :=
  fun j => Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 2) (𝕜 := ℂ) (Matrix.fromBlocks 0 (a j) 0 0)

theorem rowParrottN_mul {d : ℕ} (a : Fin d → Matrix (Fin 1) (Fin 2) ℂ) (i j : Fin d) :
    rowParrottN a i * rowParrottN a j = 0 := by
  simp only [rowParrottN, ← map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.fromBlocks_zero, map_zero]

theorem rowParrottN_commute {d : ℕ} (a : Fin d → Matrix (Fin 1) (Fin 2) ℂ) (i j : Fin d) :
    Commute (rowParrottN a i) (rowParrottN a j) := by
  rw [Commute, SemiconjBy, rowParrottN_mul, rowParrottN_mul]

theorem rowParrottN_eq {d : ℕ} (a : Fin d → Matrix (Fin 1) (Fin 2) ℂ) (j : Fin d) :
    rowParrottN a j = Tetra.blkOp 0 (a j) := by
  simp [rowParrottN, Tetra.blkOp, Tetra.blk]

/-- `p(T) = p(0) I + [[0, ∑ ∂_j p(0) a_j], [0, 0]]`. -/
theorem polyEval_rowParrottN {d : ℕ} (a : Fin d → Matrix (Fin 1) (Fin 2) ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    polyEval (rowParrottN a) p = Tetra.blkOp (eval 0 p) (∑ j, eval 0 (pderiv j p) • a j) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Tetra.polyEval_C, Tetra.blkOp_zero_right]
  | add p q hp hq =>
    rw [Tetra.polyEval_add _ (rowParrottN_commute a), hp, hq, Tetra.blkOp_add]
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [Tetra.polyEval_mul _ (rowParrottN_commute a), hp, Tetra.polyEval_X, rowParrottN_eq,
      Tetra.blkOp_mul]
    congr 1
    · simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, ite_smul,
        Finset.sum_ite_eq]

/-! ## The normal form -/

/-- `c₀ = p(0)/q(0)`. -/
noncomputable def czN {d : ℕ} (p q : MvPolynomial (Fin d) ℂ) : ℂ := eval 0 p / eval 0 q

/-- The numerator `C(p − c₀ q)` of the normal form. -/
noncomputable def nfPN {d : ℕ} (C : ℝ) (p q : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.C (C : ℂ) * (p - MvPolynomial.C (czN p q) * q)

/-- The denominator `C² q − c̄₀ p` of the normal form. -/
noncomputable def nfQN {d : ℕ} (C : ℝ) (p q : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.C ((C : ℂ) ^ 2) * q - MvPolynomial.C (conj (czN p q)) * p

/-- `∂_i (p/q)(0)`. -/
noncomputable def quotDerivN {d : ℕ} (i : Fin d) (p q : MvPolynomial (Fin d) ℂ) : ℂ :=
  (eval 0 (pderiv i p) * eval 0 q - eval 0 p * eval 0 (pderiv i q)) / eval 0 q ^ 2

theorem eval_zero_eq_coeff {d : ℕ} (F : MvPolynomial (Fin d) ℂ) : eval 0 F = coeff 0 F := by
  rw [MvPolynomial.eval_zero]
  rfl

theorem eval_zero_pderivN {d : ℕ} (F : MvPolynomial (Fin d) ℂ) (j : Fin d) :
    eval 0 (pderiv j F) = F.coeff (Finsupp.single j 1) := by
  rw [MvPolynomial.eval_zero]
  change MvPolynomial.coeff 0 _ = _
  rw [MvPolynomial.coeff_pderiv, zero_add]
  simp

/-- On `Γ_n` the normal form is defined and bounded by one. -/
theorem nf_boundN {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedPolydisc n, eval z q ≠ 0)
    (hC : ∀ z ∈ closedSymmetrizedPolydisc n, ‖eval z p / eval z q‖ < C)
    {z : Fin n → ℂ} (hz : z ∈ closedSymmetrizedPolydisc n) :
    eval z (nfQN C p q) ≠ 0 ∧ ‖eval z (nfPN C p q) / eval z (nfQN C p q)‖ ≤ 1 := by
  have hqz := hq z hz
  have hc : ‖czN p q‖ < C := hC 0 (zero_mem_closedSymmetrizedPolydisc n)
  obtain ⟨hne, hle⟩ := Tridisc.moebius_le_one hc (hC z hz)
  set f := eval z p / eval z q with hf
  have eQ : eval z (nfQN C p q) = eval z q * ((C : ℂ) ^ 2 - conj (czN p q) * f) := by
    simp only [nfQN, map_sub, map_mul, MvPolynomial.eval_C, hf]
    field_simp
  have eP : eval z (nfPN C p q) = eval z q * ((C : ℂ) * (f - czN p q)) := by
    simp only [nfPN, map_sub, map_mul, MvPolynomial.eval_C, hf]
    field_simp
  refine ⟨by rw [eQ]; exact mul_ne_zero hqz hne, ?_⟩
  rw [eP, eQ, mul_div_mul_left _ _ hqz]
  exact hle

/-- The gradient of the normal form: `t = C ∇(p/q)(0) / (C² − |c₀|²)`. -/
theorem tN_nf {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} {C : ℝ} (hq0 : eval 0 q ≠ 0)
    (hc : ‖czN p q‖ < C) (j : Fin n) :
    tN (nfPN C p q) (nfQN C p q) j =
      ((C / (C ^ 2 - ‖czN p q‖ ^ 2) : ℝ) : ℂ) * quotDerivN j p q := by
  have hδ : (C : ℂ) ^ 2 - ((‖czN p q‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : 0 < C ^ 2 - ‖czN p q‖ ^ 2 := by nlinarith [norm_nonneg (czN p q)]
    exact_mod_cast this.ne'
  have hQ0 : coeff 0 (nfQN C p q) =
      eval 0 q * ((C : ℂ) ^ 2 - ((‖czN p q‖ : ℝ) : ℂ) ^ 2) := by
    rw [← eval_zero_eq_coeff]
    simp only [nfQN, map_sub, map_mul, MvPolynomial.eval_C]
    rw [← Complex.mul_conj']
    simp only [czN]
    field_simp
  rw [tN, hQ0, quotDerivN, eval_zero_pderivN, eval_zero_pderivN]
  simp only [nfPN, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, czN]
  push_cast
  field_simp

/-! ## The Schwarz estimate at the origin -/

/-- The elimination of `b` between the slices at `π_n(1, …, 1)` and `π_n(−1, 1, …, 1)`. -/
theorem outer_elimN (m : ℕ) {t0 t1 b : ℂ}
    (hP : ‖t1 * ((((m : ℂ) + 2) ^ 2 - ((m : ℂ) + 2)) / 2) + b * ((m : ℂ) + 2) ^ 2‖ ≤
      1 - ‖t0 * ((m : ℂ) + 2)‖ ^ 2)
    (hQ : ‖t1 * (((m : ℂ) ^ 2 - ((m : ℂ) + 2)) / 2) + b * (m : ℂ) ^ 2‖ ≤
      1 - ‖t0 * (m : ℂ)‖ ^ 2) :
    ((m : ℝ) + 2) ^ 2 * ‖t0‖ ^ 2 ≤ 1 ∧
      2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ‖t1‖ ≤
        (m : ℝ) ^ 2 * (1 - ((m : ℝ) + 2) ^ 2 * ‖t0‖ ^ 2) +
          ((m : ℝ) + 2) ^ 2 * (1 - (m : ℝ) ^ 2 * ‖t0‖ ^ 2) := by
  have hn2 : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
    have e : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by norm_cast
    rw [e, Complex.norm_natCast]
    norm_cast
  have hm : ‖(m : ℂ)‖ = (m : ℝ) := Complex.norm_natCast m
  have hA : ‖t0 * ((m : ℂ) + 2)‖ ^ 2 = ((m : ℝ) + 2) ^ 2 * ‖t0‖ ^ 2 := by
    rw [norm_mul, hn2]
    ring
  have hB : ‖t0 * (m : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 * ‖t0‖ ^ 2 := by
    rw [norm_mul, hm]
    ring
  rw [hA] at hP
  rw [hB] at hQ
  refine ⟨by linarith [norm_nonneg (t1 * ((((m : ℂ) + 2) ^ 2 - ((m : ℂ) + 2)) / 2) +
    b * ((m : ℂ) + 2) ^ 2)], ?_⟩
  have h1 : ((2 * (m + 1) * (m + 2) : ℕ) : ℂ) * t1 =
      (m : ℂ) ^ 2 * (t1 * ((((m : ℂ) + 2) ^ 2 - ((m : ℂ) + 2)) / 2) + b * ((m : ℂ) + 2) ^ 2) -
        ((m : ℂ) + 2) ^ 2 * (t1 * (((m : ℂ) ^ 2 - ((m : ℂ) + 2)) / 2) + b * (m : ℂ) ^ 2) := by
    push_cast
    ring
  have h2 := norm_sub_le ((m : ℂ) ^ 2 *
      (t1 * ((((m : ℂ) + 2) ^ 2 - ((m : ℂ) + 2)) / 2) + b * ((m : ℂ) + 2) ^ 2))
    (((m : ℂ) + 2) ^ 2 * (t1 * (((m : ℂ) ^ 2 - ((m : ℂ) + 2)) / 2) + b * (m : ℂ) ^ 2))
  rw [← h1, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, hm,
    hn2] at h2
  push_cast at h2
  have h3 := mul_le_mul_of_nonneg_left hP (sq_nonneg ((m : ℝ)))
  have h4 := mul_le_mul_of_nonneg_left hQ (sq_nonneg ((m : ℝ) + 2))
  linarith

/-- **The Schwarz estimate at the origin** for the gradient of the normal form, with `n²|t₁|² ≤ 1`. -/
theorem outer2N {m : ℕ} {p q : MvPolynomial (Fin (m + 2)) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedPolydisc (m + 2), eval z q ≠ 0)
    (hC : ∀ z ∈ closedSymmetrizedPolydisc (m + 2), ‖eval z p / eval z q‖ < C) :
    ((m : ℝ) + 2) ^ 2 * ‖tN (nfPN C p q) (nfQN C p q) 0‖ ^ 2 ≤ 1 ∧
      2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ‖tN (nfPN C p q) (nfQN C p q) 1‖ ≤
        (m : ℝ) ^ 2 * (1 - ((m : ℝ) + 2) ^ 2 * ‖tN (nfPN C p q) (nfQN C p q) 0‖ ^ 2) +
          ((m : ℝ) + 2) ^ 2 * (1 - (m : ℝ) ^ 2 * ‖tN (nfPN C p q) (nfQN C p q) 0‖ ^ 2) := by
  have h0 := zero_mem_closedSymmetrizedPolydisc (m + 2)
  have hq0 := hq 0 h0
  have hP0 : coeff 0 (nfPN C p q) = 0 := by
    rw [← eval_zero_eq_coeff]
    simp only [nfPN, map_mul, map_sub, MvPolynomial.eval_C, czN]
    field_simp
    ring
  have hQ0 : coeff 0 (nfQN C p q) ≠ 0 := by
    rw [← eval_zero_eq_coeff]
    exact (nf_boundN hq hC h0).1
  have hS : ∀ s ∈ closedSymmetrizedPolydisc (m + 2),
      ‖tN (nfPN C p q) (nfQN C p q) 1 * s 1 + bN (nfPN C p q) (nfQN C p q) * s 0 ^ 2‖ ≤
        1 - ‖tN (nfPN C p q) (nfQN C p q) 0 * s 0‖ ^ 2 := by
    intro s hs
    have hw : ∀ ζ ∈ ball (0 : ℂ) 1, wactN ζ s ∈ closedSymmetrizedPolydisc (m + 2) :=
      fun ζ hζ => wactN_mem (mem_ball_zero_iff.1 hζ).le hs
    exact slice_schur2 hP0 hQ0 (fun ζ hζ => (nf_boundN hq hC (hw ζ hζ)).1)
      (fun ζ hζ => (nf_boundN hq hC (hw ζ hζ)).2)
  have hP := hS _ (ones_mem (m + 2))
  have hQ := hS _ (ptQ_mem m)
  have e1 : symmetrizeN (m + 2) (fun _ => 1) 1 = (((m : ℂ) + 2) ^ 2 - ((m : ℂ) + 2)) / 2 := by
    linear_combination ones_coord_one m / 2
  have e2 : symmetrizeN (m + 2) (ptQ m) 1 = ((m : ℂ) ^ 2 - ((m : ℂ) + 2)) / 2 := by
    linear_combination ptQ_coord_one m / 2
  rw [e1, ones_coord_zero] at hP
  rw [e2, ptQ_coord_zero] at hQ
  exact outer_elimN m hP hQ

/-! ## The certificate -/

/-- `D = m² + 2m + 2 = n² − 2n + 2`. -/
noncomputable def denN (m : ℕ) : ℝ := (m : ℝ) ^ 2 + 2 * m + 2

/-- `α = n²(n − 2)/D`. -/
noncomputable def alphaN (m : ℕ) : ℝ := ((m : ℝ) + 2) ^ 2 * m / denN m

/-- `β = n(n − 1)/D`. -/
noncomputable def betaN (m : ℕ) : ℝ := ((m : ℝ) + 2) * ((m : ℝ) + 1) / denN m

theorem denN_pos (m : ℕ) : 0 < denN m := by
  unfold denN
  positivity

/-- **The spectral certificate.** From `n²x² ≤ 1` and the Schwarz estimate: `α²x² + β²w² ≤ 1`. -/
theorem real_specN (m : ℕ) {x w : ℝ} (hw : 0 ≤ w) (h1 : ((m : ℝ) + 2) ^ 2 * x ^ 2 ≤ 1)
    (h2 : 2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * w ≤
      (m : ℝ) ^ 2 * (1 - ((m : ℝ) + 2) ^ 2 * x ^ 2) +
        ((m : ℝ) + 2) ^ 2 * (1 - (m : ℝ) ^ 2 * x ^ 2)) :
    alphaN m ^ 2 * x ^ 2 + betaN m ^ 2 * w ^ 2 ≤ 1 := by
  have hD := denN_pos m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e : (m : ℝ) ^ 2 * (1 - ((m : ℝ) + 2) ^ 2 * x ^ 2) +
      ((m : ℝ) + 2) ^ 2 * (1 - (m : ℝ) ^ 2 * x ^ 2) =
        2 * denN m - 2 * (m : ℝ) ^ 2 * (((m : ℝ) + 2) ^ 2 * x ^ 2) := by
    unfold denN
    ring
  have hbw : ((m : ℝ) + 2) * ((m : ℝ) + 1) * w ≤
      denN m - (m : ℝ) ^ 2 * (((m : ℝ) + 2) ^ 2 * x ^ 2) := by
    linarith
  have hbw0 : 0 ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) * w := by positivity
  have hsq : (((m : ℝ) + 2) * ((m : ℝ) + 1) * w) ^ 2 ≤
      (denN m - (m : ℝ) ^ 2 * (((m : ℝ) + 2) ^ 2 * x ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hbw0 hbw 2
  have ey : denN m ^ 2 - (((m : ℝ) + 2) ^ 2 * (m : ℝ) ^ 2 * (((m : ℝ) + 2) ^ 2 * x ^ 2) +
      (denN m - (m : ℝ) ^ 2 * (((m : ℝ) + 2) ^ 2 * x ^ 2)) ^ 2) =
        (m : ℝ) ^ 4 * (((m : ℝ) + 2) ^ 2 * x ^ 2) * (1 - ((m : ℝ) + 2) ^ 2 * x ^ 2) := by
    unfold denN
    ring
  have hp : 0 ≤ (m : ℝ) ^ 4 * (((m : ℝ) + 2) ^ 2 * x ^ 2) * (1 - ((m : ℝ) + 2) ^ 2 * x ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  rw [alphaN, betaN, div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_one (by positivity)]
  nlinarith [hsq, ey, hp]

/-! ## The spectral clause -/

/-- The rows `a₁ = (α, 0)`, `a₂ = (0, β)`, `a_j = 0` for `j ≥ 3`. -/
noncomputable def rowAN (m : ℕ) : Fin (m + 2) → Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.vecCons !![(alphaN m : ℂ), 0] (Matrix.vecCons !![0, (betaN m : ℂ)] 0)

/-- `∑ c_j a_j = (α c₁, β c₂)`. -/
theorem rowAN_combo (m : ℕ) (c : Fin (m + 2) → ℂ) :
    ∑ j, c j • rowAN m j = !![(alphaN m : ℂ) * c 0, (betaN m : ℂ) * c 1] := by
  ext i k
  fin_cases i
  fin_cases k <;> simp [rowAN, Fin.sum_univ_succ] <;> ring

theorem norm_rowMap_rowAN_le (m : ℕ) {c : Fin (m + 2) → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : alphaN m ^ 2 * ‖c 0‖ ^ 2 + betaN m ^ 2 * ‖c 1‖ ^ 2 ≤ D ^ 2)
    (w : EuclideanSpace ℂ (Fin 2)) :
    ‖Tetra.rowMap (∑ j, c j • rowAN m j) w‖ ≤ D * ‖w‖ := by
  refine Tetra.norm_rowMap_le_of_sq hD (fun w0 w1 => ?_) w
  rw [rowAN_combo]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have hcs := Tetra.norm_sq_add_le ((alphaN m : ℂ) * c 0) ((betaN m : ℂ) * c 1) w0 w1
  have e0 : ‖(alphaN m : ℂ) * c 0‖ ^ 2 = alphaN m ^ 2 * ‖c 0‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e1 : ‖(betaN m : ℂ) * c 1‖ ^ 2 = betaN m ^ 2 * ‖c 1‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e0, e1] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- **The spectral clause**: `Γ_n`, `n = m + 2`, is a spectral set for the row Parrott tuple of `rowAN`. -/
theorem specN (m : ℕ) :
    IsRationalSpectralSet (closedSymmetrizedPolydisc (m + 2)) (rowParrottN (rowAN m)) := by
  intro p q hq
  have h0mem := zero_mem_closedSymmetrizedPolydisc (m + 2)
  have hq0 := hq 0 h0mem
  have hu : IsUnit (polyEval (rowParrottN (rowAN m)) q) := by
    rw [polyEval_rowParrottN]
    exact Tetra.isUnit_blkOp hq0 _
  refine ⟨hu, fun C hC => ?_⟩
  have hval : polyEval (rowParrottN (rowAN m)) p *
      Ring.inverse (polyEval (rowParrottN (rowAN m)) q) =
      Tetra.blkOp (eval 0 p / eval 0 q) (∑ j, quotDerivN j p q • rowAN m j) := by
    have h : Tetra.blkOp (eval 0 p / eval 0 q) (∑ j, quotDerivN j p q • rowAN m j) *
        polyEval (rowParrottN (rowAN m)) q = polyEval (rowParrottN (rowAN m)) p := by
      rw [polyEval_rowParrottN, polyEval_rowParrottN, Tetra.blkOp_mul]
      congr 1
      · field_simp
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        simp only [quotDerivN]
        field_simp
        ring
    rw [← h, Ring.mul_inverse_cancel_right _ _ hu]
  rw [hval]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ z ∈ closedSymmetrizedPolydisc (m + 2), ‖eval z p / eval z q‖ < C + ε :=
    fun z hz => (hC z hz).trans_lt (lt_add_of_pos_right C hε)
  have hCε : 0 < C + ε := (norm_nonneg _).trans_lt (hlt 0 h0mem)
  have hc : ‖czN p q‖ < C + ε := hlt 0 h0mem
  obtain ⟨h9, hO⟩ := outer2N hq hlt
  simp only [tN_nf hq0 hc] at h9 hO
  have hδ : 0 < (C + ε) ^ 2 - ‖czN p q‖ ^ 2 := by
    nlinarith [norm_nonneg (czN p q)]
  set k := (C + ε) / ((C + ε) ^ 2 - ‖czN p q‖ ^ 2) with hkdef
  set D := ((C + ε) ^ 2 - ‖czN p q‖ ^ 2) / (C + ε) with hDdef
  have hk : 0 ≤ k := div_nonneg hCε.le hδ.le
  have hD0 : 0 ≤ D := div_nonneg hδ.le hCε.le
  have hkD : k * D = 1 := by
    rw [hkdef, hDdef]
    field_simp
  have hn : ∀ j, ‖((k : ℝ) : ℂ) * quotDerivN j p q‖ = k * ‖quotDerivN j p q‖ :=
    fun j => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk]
  rw [hn, hn] at hO
  rw [hn] at h9
  have hs := real_specN m (mul_nonneg hk (norm_nonneg _)) h9 hO
  have hrow : alphaN m ^ 2 * ‖quotDerivN 0 p q‖ ^ 2 + betaN m ^ 2 * ‖quotDerivN 1 p q‖ ^ 2 ≤
      D ^ 2 := by
    have e : D ^ 2 * (alphaN m ^ 2 * (k * ‖quotDerivN 0 p q‖) ^ 2 +
        betaN m ^ 2 * (k * ‖quotDerivN 1 p q‖) ^ 2) =
        (k * D) ^ 2 * (alphaN m ^ 2 * ‖quotDerivN 0 p q‖ ^ 2 +
          betaN m ^ 2 * ‖quotDerivN 1 p q‖ ^ 2) := by
      ring
    rw [hkD, one_pow, one_mul] at e
    rw [← e]
    calc D ^ 2 * (alphaN m ^ 2 * (k * ‖quotDerivN 0 p q‖) ^ 2 +
          betaN m ^ 2 * (k * ‖quotDerivN 1 p q‖) ^ 2) ≤ D ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg D)
      _ = D ^ 2 := mul_one _
  refine Tetra.norm_blkOp_le hCε hD0 (norm_rowMap_rowAN_le m hD0 hrow) (le_of_eq ?_)
  rw [hDdef]
  simp only [czN]
  field_simp

end TridiscTetrablockParrott.GammaN
