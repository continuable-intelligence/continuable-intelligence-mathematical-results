import FourPointFuglede.Upper

set_option autoImplicit false

/-!
# The lower bound

For four distinct points there is a matrix `X` with `‖AX - XA‖ ≤ 1` and
`‖A*X - XA*‖ ≥ ptolemyConstant a`, where `A` is the diagonal matrix of the points.
-/

namespace FourPointFuglede

open ComplexConjugate Complex
open scoped Matrix.Norms.L2Operator

/-- The character table of the Klein group, halved. -/
noncomputable def halfHadamard : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

theorem halfHadamard_star : star halfHadamard = halfHadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfHadamard, Matrix.star_apply]

theorem halfHadamard_mul_self : halfHadamard * halfHadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfHadamard, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem halfHadamard_norm : ‖halfHadamard‖ ≤ 1 := by
  have h : halfHadamard ∈ unitary (Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Unitary.mem_iff, halfHadamard_star, halfHadamard_mul_self]
    exact ⟨rfl, rfl⟩
  exact (CStarRing.norm_of_mem_unitary h).le

theorem diagonal_norm_le {v : Fin 4 → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) : ‖Matrix.diagonal v‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hv

/-- The norm of a group matrix of the Klein group with trace zero. -/
theorem kleinMatrix_eq (x y z : ℂ) :
    kleinMatrix 0 (-(y + z) / 2) (-(z + x) / 2) (-(x + y) / 2) =
      halfHadamard * Matrix.diagonal ![-(x + y + z), x, y, z] * halfHadamard := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [halfHadamard, kleinMatrix] <;> ring

theorem kleinMatrix_norm_le {x y z : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖x + y + z‖ ≤ 1) :
    ‖kleinMatrix 0 (-(y + z) / 2) (-(z + x) / 2) (-(x + y) / 2)‖ ≤ 1 := by
  rw [kleinMatrix_eq]
  have hd : ‖Matrix.diagonal ![-(x + y + z), x, y, z]‖ ≤ 1 := by
    refine diagonal_norm_le fun i => ?_
    fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero, norm_neg] using h
    · exact hx
    · exact hy
    · exact hz
  refine (norm_mul_le _ _).trans ?_
  have h₁ := (norm_mul_le halfHadamard (Matrix.diagonal ![-(x + y + z), x, y, z])).trans
    (mul_le_one₀ halfHadamard_norm (norm_nonneg _) hd)
  exact mul_le_one₀ h₁ (norm_nonneg _) halfHadamard_norm

theorem norm_le_of_row_sums {M : Matrix (Fin 4) (Fin 4) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, ∑ j, M i j = s) : s ≤ ‖M‖ := by
  have h₁ := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 fun _ => 1)
  have h₂ : M.mulVec (fun _ => 1) = fun _ => (s : ℂ) := by
    funext i
    simp [Matrix.mulVec, dotProduct, h]
  simp only [EuclideanSpace.norm_eq] at h₁
  have h₃ : √(4 * s ^ 2) = 2 * s := by
    rw [show 4 * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h₄ : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [h₂, h₃, h₄] at h₁
  linarith

/-- A matrix `X` for the lower bound. -/
theorem exists_extremal {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
      ‖Matrix.diagonal a * X - X * Matrix.diagonal a‖ ≤ 1 ∧
      ptolemyConstant a ≤ ‖star (Matrix.diagonal a) * X - X * star (Matrix.diagonal a)‖ := by
  obtain ⟨d, α, β, γ, hd, hα, hβ, hγ, h₁, h₂, h₃, hP, hg⟩ := exists_gauge ha
  let G : Matrix (Fin 4) (Fin 4) ℂ :=
    kleinMatrix 0 (-(conj (γ * α) + conj (α * β)) / 2) (-(conj (α * β) + conj (β * γ)) / 2)
      (-(conj (β * γ) + conj (γ * α)) / 2)
  have hG : ‖G‖ ≤ 1 := by
    refine kleinMatrix_norm_le ?_ ?_ ?_ ?_
    · rw [norm_conj, norm_mul, hβ, hγ, one_mul]
    · rw [norm_conj, norm_mul, hγ, hα, one_mul]
    · rw [norm_conj, norm_mul, hα, hβ, one_mul]
    · have e : conj (β * γ) + conj (γ * α) + conj (α * β) =
          conj (α * β * γ) * (α + β + γ) := by
        have e₁ := mul_conj_one hα
        have e₂ := mul_conj_one hβ
        have e₃ := mul_conj_one hγ
        simp only [map_mul]
        linear_combination (-(conj β * conj γ)) * e₁ - (conj γ * conj α) * e₂ -
          (conj α * conj β) * e₃
      rw [e, norm_mul, norm_conj, norm_mul, norm_mul, hα, hβ, hγ, one_mul, one_mul, one_mul]
      have := normSq_add_add hα hβ hγ
      have := one_le_halfSum hα hβ hγ h₁ h₂ h₃
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
  have hG₀ : ∀ i, G i i = 0 := by
    intro i
    fin_cases i <;> simp [G, kleinMatrix]
  let X : Matrix (Fin 4) (Fin 4) ℂ := fun i j => conj (d i) * G i j * conj (d j) / (a i - a j)
  have hX : ∀ i j, (a i - a j) * X i j = conj (d i) * G i j * conj (d j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [hG₀]
    · exact mul_div_cancel₀ _ (sub_ne_zero.2 (ha.ne hij))
  refine ⟨X, ?_, ?_⟩
  · have e : Matrix.diagonal a * X - X * Matrix.diagonal a =
        Matrix.diagonal (fun i => conj (d i)) * G * Matrix.diagonal fun i => conj (d i) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, ← hX]
      ring
    have hD : ‖Matrix.diagonal fun i => conj (d i)‖ ≤ 1 :=
      diagonal_norm_le fun i => by rw [norm_conj, hd]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
      (mul_le_one₀ hD (norm_nonneg _) hG)) (norm_nonneg _) hD)
  · have e : ∀ i j, (star (Matrix.diagonal a) * X - X * star (Matrix.diagonal a)) i j =
        kleinMatrix 0 (α ^ 2) (β ^ 2) (γ ^ 2) i j * G i j := by
      intro i j
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.sub_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      have h := hg i j
      rw [map_sub] at h
      have e₁ := mul_conj_one (hd i)
      have e₂ := mul_conj_one (hd j)
      simp only [Pi.star_apply, RCLike.star_def]
      generalize kleinMatrix 0 (α ^ 2) (β ^ 2) (γ ^ 2) i j = m at *
      linear_combination X i j * h + d i * d j * m * hX i j +
        m * G i j * (d j * conj (d j)) * e₁ + m * G i j * e₂
    have hs : α ^ 2 * (-(conj (γ * α) + conj (α * β)) / 2) +
        β ^ 2 * (-(conj (α * β) + conj (β * γ)) / 2) +
          γ ^ 2 * (-(conj (β * γ) + conj (γ * α)) / 2) = (halfSum α β γ : ℂ) := by
      have q : ∀ {z w : ℂ}, ‖z‖ = 1 → ‖w‖ = 1 →
          (z ^ 2 + w ^ 2) * conj (z * w) = ((2 * (z * conj w).re : ℝ) : ℂ) := by
        intro z w hz hw
        rw [sq_add_sq_eq hz hw, map_mul]
        linear_combination ((2 * (z * conj w).re : ℝ) : ℂ) * (w * conj w) * mul_conj_one hz +
          ((2 * (z * conj w).re : ℝ) : ℂ) * mul_conj_one hw
      have q₁ := q hα hβ
      have q₂ := q hβ hγ
      have q₃ := q hγ hα
      rw [halfSum]
      push_cast at q₁ q₂ q₃ ⊢
      linear_combination (-1 / 2 : ℂ) * q₁ + (-1 / 2 : ℂ) * q₂ + (-1 / 2 : ℂ) * q₃
    rw [hP]
    refine norm_le_of_row_sums (zero_le_one.trans (one_le_halfSum hα hβ hγ h₁ h₂ h₃)) fun i => ?_
    rw [← hs]
    simp only [e, Fin.sum_univ_four]
    fin_cases i <;> simp [G, kleinMatrix] <;> ring

theorem le_of_mem_matrixConstants {a : Fin 4 → ℂ} (ha : Function.Injective a) {c : ℝ}
    (hc : c ∈ matrixConstants (Matrix.diagonal a)) : ptolemyConstant a ≤ c := by
  obtain ⟨X, h₁, h₂⟩ := exists_extremal ha
  have h₃ := h₂.trans (hc X)
  have h₄ := one_le_ptolemyConstant ha
  rcases le_total c 0 with h | h
  · nlinarith [norm_nonneg (Matrix.diagonal a * X - X * Matrix.diagonal a)]
  · exact h₃.trans (mul_le_of_le_one_right h h₁)

/-! ## The extremal spectrum -/

/-- A primitive cube root of unity. -/
noncomputable def ω : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- The points `0, 1, ω, ω²`. -/
noncomputable def extremalPoints : Fin 4 → ℂ := ![0, 1, ω, ω ^ 2]

theorem omega_sq : ω ^ 2 = -1 - ω := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, pow_two]
    linarith
  · simp [ω, pow_two]
    ring

theorem omega_norm : ‖ω‖ = 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq, normSq_apply]
  simp only [ω]
  linarith

theorem omega_ne : ω ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num [ω] at this

theorem extremalPoints_injective : Function.Injective extremalPoints := by
  have h : 0 < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r₁ : ω.re = -1 / 2 := rfl
  have r₂ : ω.im = √3 / 2 := rfl
  have e : ∀ i j, extremalPoints i = extremalPoints j →
      (extremalPoints i).re = (extremalPoints j).re ∧
        (extremalPoints i).im = (extremalPoints j).im := fun i j h => by rw [h]; exact ⟨rfl, rfl⟩
  intro i j hij
  obtain ⟨h₁, h₂⟩ := e i j hij
  simp only [extremalPoints, omega_sq] at h₁ h₂
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; norm_num [r₁, r₂] at h₁; done)
    | (exfalso; norm_num [r₁, r₂] at h₂; done)
    | (exfalso; norm_num [r₁, r₂] at h₂; linarith)

/-- If the three sides have the same length, the half-angle sum is `3 / 2`. -/
theorem ptolemyConstant_of_equilateral {a : Fin 4 → ℂ} (ha : Function.Injective a)
    (h₁ : ‖side a 0‖ = ‖side a 1‖) (h₂ : ‖side a 1‖ = ‖side a 2‖) : ptolemyConstant a = 3 / 2 := by
  have hs := side_ne_zero ha
  have hr : ‖side a 2‖ ≠ 0 := norm_ne_zero_iff.2 (hs 2)
  rw [ptolemyConstant, sin_half_angle (hs 0) (hs 1), sin_half_angle (hs 1) (hs 2),
    sin_half_angle (hs 2) (hs 0), h₁, h₂]
  simp only [← add_div, ← map_add]
  have e := side_sum a
  have e₀ : side a 0 + side a 1 = -side a 2 := by linear_combination e
  have e₁ : side a 1 + side a 2 = -side a 0 := by linear_combination e
  have e₂ : side a 2 + side a 0 = -side a 1 := by linear_combination e
  rw [e₀, e₁, e₂]
  simp only [norm_div, norm_conj, norm_neg, norm_real, norm_norm, h₁, h₂]
  field_simp
  norm_num

theorem ptolemyConstant_extremalPoints : ptolemyConstant extremalPoints = 3 / 2 := by
  have h : ω ^ 2 = -1 - ω := omega_sq
  have h₃ : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  have n := omega_norm
  refine ptolemyConstant_of_equilateral extremalPoints_injective ?_ ?_
  · have : side extremalPoints 0 = ω * side extremalPoints 1 := by
      simp only [side, extremalPoints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination ω * h₃
    rw [this, norm_mul, n, one_mul]
  · have : side extremalPoints 1 = ω * side extremalPoints 2 := by
      simp only [side, extremalPoints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -ω * h₃
    rw [this, norm_mul, n, one_mul]

end FourPointFuglede
