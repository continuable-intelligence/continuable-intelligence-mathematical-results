import TridiscTetrablockParrott.RowThree.Outer
import TridiscTetrablockParrott.Tetra.YesSpectral

/-!
# The closed symmetrized tridisc is a spectral set for a row Parrott triple of size three

The rows `a₁ = (9/5, 0)`, `a₂ = (0, 6/5)`, `a₃ = 0` (`rowA`) give the commuting
triple `T_j = [[0, a_j], [0, 0]]` on `ℂ¹ ⊕ ℂ²`. For `f = p / q` with `|f| < C'` on `Γ₃`,
the gradient `t` of the normal form satisfies `9 |t₀|² ≤ 1` (`t_conditions`) and
`|t₁| ≤ 5/6 − (3/2) |t₀|²` (`outer2`), so with `x = |t₀|²`:
`(81/25) |t₀|² + (36/25) |t₁|² ≤ 81x/25 + (1 − 9x/5)² = 1 − (9x/25)(1 − 9x) ≤ 1`
(`real_spec`). Since `t = C' ∇f(0) / (C'² − |f(0)|²)` (`slT_nf`), the row `∑_j ∂_j f(0) a_j`
has norm at most `D = (C'² − |f(0)|²) / C'`, and `norm_blkOp_le` gives `‖f(T)‖ ≤ C'` for
every `C' > C`.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.RowThree

/-- The rows of the witness: `a₁ = (9/5, 0)`, `a₂ = (0, 6/5)`, `a₃ = 0`. -/
noncomputable def rowA : Fin 3 → Matrix (Fin 1) (Fin 2) ℂ :=
  ![!![9 / 5, 0], !![0, 6 / 5], 0]

/-- `∑ c_j a_j = (9 c₀ / 5, 6 c₁ / 5)`. -/
theorem rowA_combo (c : Fin 3 → ℂ) : ∑ j, c j • rowA j = !![9 / 5 * c 0, 6 / 5 * c 1] := by
  ext i k
  fin_cases i
  fin_cases k <;> simp [rowA, Fin.sum_univ_three] <;> ring

/-- The real inequality of the spectral clause. -/
theorem real_spec {x y : ℝ} (hy : 0 ≤ y) (h9 : 9 * x ^ 2 ≤ 1)
    (hO : y ≤ 5 / 6 - 3 / 2 * x ^ 2) : 81 / 25 * x ^ 2 + 36 / 25 * y ^ 2 ≤ 1 := by
  have hy2 : y ^ 2 ≤ (5 / 6 - 3 / 2 * x ^ 2) ^ 2 := pow_le_pow_left₀ hy hO 2
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 9 * x ^ 2)]

/-- The norm of the row `(9 c₀ / 5, 6 c₁ / 5)` on `ℂ²`. -/
theorem norm_rowMap_rowA_le {c : Fin 3 → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : 81 / 25 * ‖c 0‖ ^ 2 + 36 / 25 * ‖c 1‖ ^ 2 ≤ D ^ 2) (w : EuclideanSpace ℂ (Fin 2)) :
    ‖Tetra.rowMap (∑ j, c j • rowA j) w‖ ≤ D * ‖w‖ := by
  refine Tetra.norm_rowMap_le_of_sq hD (fun w0 w1 => ?_) w
  rw [rowA_combo]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have hcs := Tetra.norm_sq_add_le (9 / 5 * c 0) (6 / 5 * c 1) w0 w1
  have e0 : ‖(9 / 5 : ℂ) * c 0‖ ^ 2 = 81 / 25 * ‖c 0‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  have e1 : ‖(6 / 5 : ℂ) * c 1‖ ^ 2 = 36 / 25 * ‖c 1‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  rw [e0, e1] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- **Spectral clause**: `Γ₃` is a spectral set for the row Parrott triple of `rowA`. -/
theorem spec3 :
    IsRationalSpectralSet closedSymmetrizedTridisc (Tetra.rowParrottTriple rowA) := by
  intro p q hq
  have h0mem : (0 : Fin 3 → ℂ) ∈ closedSymmetrizedTridisc := zero_mem_closedSymmetrizedTridisc
  have hq0 := hq 0 h0mem
  have hu : IsUnit (polyEval (Tetra.rowParrottTriple rowA) q) := by
    rw [Tetra.polyEval_rowParrottTriple]; exact Tetra.isUnit_blkOp hq0 _
  refine ⟨hu, fun C hC => ?_⟩
  have hval : polyEval (Tetra.rowParrottTriple rowA) p *
      Ring.inverse (polyEval (Tetra.rowParrottTriple rowA) q) =
      Tetra.blkOp (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q)
        (∑ j, Tetra.quotDeriv j p q • rowA j) := by
    have h : Tetra.blkOp (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q)
        (∑ j, Tetra.quotDeriv j p q • rowA j) * polyEval (Tetra.rowParrottTriple rowA) q =
        polyEval (Tetra.rowParrottTriple rowA) p := by
      rw [Tetra.polyEval_rowParrottTriple, Tetra.polyEval_rowParrottTriple, Tetra.blkOp_mul]
      congr 1
      · field_simp
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        simp only [Tetra.quotDeriv]
        field_simp
        ring
    rw [← h, Ring.mul_inverse_cancel_right _ _ hu]
  rw [hval]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ z ∈ closedSymmetrizedTridisc,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C + ε := fun z hz =>
    (hC z hz).trans_lt (lt_add_of_pos_right C hε)
  have hCε : 0 < C + ε := (norm_nonneg _).trans_lt (hlt 0 h0mem)
  have hc : ‖Tridisc.cz p q‖ < C + ε := hlt 0 h0mem
  obtain ⟨-, -, h9⟩ := Tridisc.t_conditions hq hlt
  have hO := outer2 hq hlt
  simp only [Tridisc.slT_nf hq0 hc] at h9 hO
  have hδ : 0 < (C + ε) ^ 2 - ‖Tridisc.cz p q‖ ^ 2 := by
    nlinarith [norm_nonneg (Tridisc.cz p q)]
  set k := (C + ε) / ((C + ε) ^ 2 - ‖Tridisc.cz p q‖ ^ 2) with hkdef
  set D := ((C + ε) ^ 2 - ‖Tridisc.cz p q‖ ^ 2) / (C + ε) with hDdef
  have hk : 0 ≤ k := div_nonneg hCε.le hδ.le
  have hD0 : 0 ≤ D := div_nonneg hδ.le hCε.le
  have hkD : k * D = 1 := by
    rw [hkdef, hDdef]
    field_simp
  have hn : ∀ j, ‖((k : ℝ) : ℂ) * Tridisc.quotDeriv j p q‖ = k * ‖Tridisc.quotDeriv j p q‖ :=
    fun j => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk]
  rw [hn, hn] at hO
  rw [hn] at h9
  have hs := real_spec (mul_nonneg hk (norm_nonneg _)) (by nlinarith [h9]) hO
  have hrow : 81 / 25 * ‖Tetra.quotDeriv 0 p q‖ ^ 2 + 36 / 25 * ‖Tetra.quotDeriv 1 p q‖ ^ 2 ≤
      D ^ 2 := by
    have e : D ^ 2 * (81 / 25 * (k * ‖Tridisc.quotDeriv 0 p q‖) ^ 2 +
        36 / 25 * (k * ‖Tridisc.quotDeriv 1 p q‖) ^ 2) =
        (k * D) ^ 2 * (81 / 25 * ‖Tetra.quotDeriv 0 p q‖ ^ 2 +
          36 / 25 * ‖Tetra.quotDeriv 1 p q‖ ^ 2) := by
      simp only [Tetra.quotDeriv, Tridisc.quotDeriv]
      ring
    rw [hkD, one_pow, one_mul] at e
    rw [← e]
    calc D ^ 2 * (81 / 25 * (k * ‖Tridisc.quotDeriv 0 p q‖) ^ 2 +
          36 / 25 * (k * ‖Tridisc.quotDeriv 1 p q‖) ^ 2) ≤ D ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg D)
      _ = D ^ 2 := mul_one _
  refine Tetra.norm_blkOp_le hCε hD0 (norm_rowMap_rowA_le hD0 hrow) (le_of_eq ?_)
  rw [hDdef]
  simp only [Tridisc.cz]
  field_simp

end TridiscTetrablockParrott.RowThree
