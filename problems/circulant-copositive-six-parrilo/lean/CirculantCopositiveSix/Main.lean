import CirculantCopositiveSix.ArcSOS

/-!
# The copositive family decomposes, and `main : Statement`

Every copositive `circ(1, a, b, c, b, a)` lies in `K_6^(2)`.

The proof splits on the sign of `2 + 3a + b`.

* If `2 + 3a + b ≥ 0`, the matrix lies in the region of the doubly nonnegative lemma
  (`YesK0.circ6_mem_parrilo`).
  Four copositivity tests give `a ≥ -1`, `b ≥ -1/2`, `c ≥ -1` and `λ₀ ≥ 0`. The shift `n` is then
  given in closed form on three cases (`b ≥ 1`; `b < 1` with `a + b ≥ 0`; `a + b < 0`).
* If `2 + 3a + b < 0`, the matrix has a one-atom decomposition (`circ6_decomp`)
  `circ6 a b c = w T(s) + (1 - w) Alt + n₃ E₃`, where `T` is the T-arc, `Alt = circ6 (-1) 1 (-1)`
  and `E₃` is the distance-three matrix. Its parameters are rational functions of `(a, b, c)`:
  `s = -(2a + 1 + b) / (2 (1 + a))`, `w = 2 (1 + a)² / (3 + 4a + b)`, and `n₃` is half the value
  of the form at `(1, 2s + 1, 1 + 2s, 1, 0, 0)`. Two copositivity tests make them admissible:
  * the test at `(1, -2a, 1, 0, 0, 0)` gives `1 + b - 2a² ≥ 0`, which is `w ≤ 1`;
  * the test at `(1, 2s + 1, 1 + 2s, 1, 0, 0)` gives `n₃ ≥ 0`.

  The case hypothesis is exactly `s > 1/2`. Then `T(s) ∈ K_6^(2)` by the arc lemma
  (`ArcSOS.arcT_mem_parrilo`), and `K_6^(2)` is a convex cone (`parrilo_add`, `parrilo_smul`).

In moment coordinates `m = (-a, (1 + b)/2, -(3a + c)/4)` the T-arc is the moment curve
`(t, t², t³)`. Here `s = L(t(1 - t)) / L(1 - t)` is the minimiser of `σ ↦ L((1 - t)(t - σ)²)`,
where `L` is the moment functional of the matrix. The remainder after the atom `w δ_s`
annihilates `(1 - t)` and `t(1 - t)`. It therefore lies on the face `cone{δ₁, ν₃}` of the cone of
the doubly nonnegative lemma, which is the face spanned by `Alt` and `E₃`.

The module also records the convex-cone property (Cv) and the arc endpoints (E):
`arcT_mem_parrilo_Icc` gives `T(t) ∈ K_6^(2)` for every `t ∈ [1/2, 1]`.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

namespace Decomp

open YesK0 YesArc ArcSOS

/-! ### (Cv) `K_n^(r)` is a convex cone -/

theorem biquadratic_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    biquadratic (M + N) = biquadratic M + biquadratic N := by
  simp only [biquadratic, Matrix.add_apply, C_add, add_mul, Finset.sum_add_distrib]

theorem biquadratic_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    biquadratic (c • M) = C c * biquadratic M := by
  simp only [biquadratic, Matrix.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

theorem parrilo_add {n r : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ parrilo n r)
    (hN : N ∈ parrilo n r) : M + N ∈ parrilo n r :=
  ⟨hM.1.add hN.1, by rw [biquadratic_add, mul_add]; exact hM.2.add hN.2⟩

theorem parrilo_smul {n r : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ parrilo n r) : c • M ∈ parrilo n r :=
  ⟨hM.1.smul c, by rw [biquadratic_smul, mul_left_comm]; exact (isSumSq_C hc).mul hM.2⟩

/-! ### (E) the endpoints of the arc -/

/-- **(E)** `T(t) ∈ K_6^(2)` on the closed interval: the endpoints `t = 1/2` and `t = 1` are
positive semidefinite (the doubly nonnegative lemma with `n = 0`), and the open interval
is the arc lemma. -/
theorem arcT_mem_parrilo_Icc (t : ℝ) (h₁ : 1 / 2 ≤ t) (h₂ : t ≤ 1) : arcT t ∈ parrilo 6 2 := by
  rcases h₁.lt_or_eq with h₁ | h₁
  · rcases h₂.lt_or_eq with h₂ | h₂
    · exact arcT_mem_parrilo t h₁ h₂
    · subst h₂
      refine circ6_mem_parrilo 2 _ _ _ 0 0 0 le_rfl le_rfl le_rfl ?_ ?_ ?_ ?_ <;>
        simp only [lam0, lam1, lam2, lam3] <;> norm_num
  · subst h₁
    refine circ6_mem_parrilo 2 _ _ _ 0 0 0 le_rfl le_rfl le_rfl ?_ ?_ ?_ ?_ <;>
      simp only [lam0, lam1, lam2, lam3] <;> norm_num

/-! ### The distance-three matrix -/

/-- `E₃`: ones at cyclic distance three, zeros elsewhere. -/
def distThree : Matrix (Fin 6) (Fin 6) ℝ := Matrix.circulant ![0, 0, 0, 1, 0, 0]

theorem distThree_eq : distThree =
    !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1;
       1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem distThree_mem_parrilo : distThree ∈ parrilo 6 0 := by
  have hs : distThree.IsSymm := by
    refine IsSymm.ext fun i j => ?_
    simp only [distThree, circulant_apply]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hs, ?_⟩
  have h : sqNorm 6 ^ 0 * biquadratic distThree =
      C 2 * (X 0 * X 3) ^ 2 + C 2 * (X 1 * X 4) ^ 2 + C 2 * (X 2 * X 5) ^ 2 := by
    apply MvPolynomial.funext
    intro x
    simp only [pow_zero, one_mul, biquadratic, distThree_eq, Fin.sum_univ_six, map_add, map_mul,
      map_pow, eval_C, eval_X, of_apply, cons_val', cons_val, cons_val_fin_one, cons_val_zero,
      cons_val_one, empty_val']
    ring
  rw [h]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact ((isSumSq_C_mul_sq h2 _).add (isSumSq_C_mul_sq h2 _)).add (isSumSq_C_mul_sq h2 _)

/-- A combination with weights `w`, `1 - w` of two members of the family, plus `n • E₃`, is a
member of the family. -/
theorem combo (w a₁ b₁ c₁ a₂ b₂ c₂ n : ℝ) :
    w • circ6 a₁ b₁ c₁ + (1 - w) • circ6 a₂ b₂ c₂ + n • distThree =
      circ6 (w * a₁ + (1 - w) * a₂) (w * b₁ + (1 - w) * b₂) (w * c₁ + (1 - w) * c₂ + n) := by
  rw [circ6_eq, circ6_eq, circ6_eq, distThree_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Copositivity tests -/

/-- The quadratic form of the family, written out. -/
theorem quad_circ6 (a b c : ℝ) (x : Fin 6 → ℝ) :
    x ⬝ᵥ circ6 a b c *ᵥ x =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) +
      2 * a * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 0) +
      2 * b * (x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 5 + x 4 * x 0 + x 5 * x 1) +
      2 * c * (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) := by
  simp only [dotProduct, mulVec, circ6_eq, Fin.sum_univ_six, of_apply, cons_val', cons_val,
    cons_val_fin_one, cons_val_zero, cons_val_one, empty_val']
  ring

/-- The test at a vector given by its six entries. -/
theorem test (a b c : ℝ) (h : circ6 a b c ∈ copositive 6) (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ)
    (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) (h₅ : 0 ≤ x₅) :
    0 ≤ (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2) +
      2 * a * (x₀ * x₁ + x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₄ * x₅ + x₅ * x₀) +
      2 * b * (x₀ * x₂ + x₁ * x₃ + x₂ * x₄ + x₃ * x₅ + x₄ * x₀ + x₅ * x₁) +
      2 * c * (x₀ * x₃ + x₁ * x₄ + x₂ * x₅) := by
  have hx : ∀ i, 0 ≤ (![x₀, x₁, x₂, x₃, x₄, x₅] : Fin 6 → ℝ) i := by
    intro i
    fin_cases i <;> simpa
  have := h.2 _ hx
  rw [quad_circ6] at this
  simpa using this

/-! ### The case `2 + 3a + b ≥ 0`: the doubly nonnegative lemma -/

theorem mem_parrilo_of_K0 (a b c : ℝ) (ha : -1 ≤ a) (hb : -1 / 2 ≤ b) (hc : -1 ≤ c)
    (hl : 0 ≤ 1 + 2 * a + 2 * b + c) (hr : 0 ≤ 2 + 3 * a + b) : circ6 a b c ∈ parrilo 6 2 := by
  rcases le_or_gt 1 b with h1 | h1
  · refine circ6_mem_parrilo 2 a b c (a + 1) (b - 1) (c + 1) (by linarith) (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ <;> simp only [lam0, lam1, lam2, lam3] <;> linarith
  · rcases le_or_gt 0 (a + b) with h2 | h2
    · refine circ6_mem_parrilo 2 a b c (a + b) 0 (c + 1) h2 le_rfl (by linarith) ?_ ?_ ?_ ?_ <;>
        simp only [lam0, lam1, lam2, lam3] <;> linarith
    · refine circ6_mem_parrilo 2 a b c 0 0 (1 + 2 * a + 2 * b + c) le_rfl le_rfl hl ?_ ?_ ?_ ?_ <;>
        simp only [lam0, lam1, lam2, lam3] <;> linarith

/-! ### The case `2 + 3a + b < 0`: one arc atom -/

/-- The atom of the decomposition: `s = L(t(1 - t)) / L(1 - t)`. -/
noncomputable def sAt (a b : ℝ) : ℝ := -(2 * a + 1 + b) / (2 * (1 + a))

/-- The weight of the atom: `w = L(1 - t)² / L((1 - t)²)`. -/
noncomputable def wAt (a b : ℝ) : ℝ := 2 * (1 + a) ^ 2 / (3 + 4 * a + b)

/-- The coefficient of `E₃`: four times `L((1 - t)(t - s)²)`, i.e. half the value of the form at
`(1, 2s + 1, 1 + 2s, 1, 0, 0)`. -/
noncomputable def nAt (a b c : ℝ) : ℝ :=
  let s := sAt a b
  4 * (((1 + b) / 2 + (3 * a + c) / 4) - 2 * s * (-a - (1 + b) / 2) + s ^ 2 * (1 + a))

/-- **The one-atom decomposition** (identity of matrices; `1 + a ≠ 0`, `3 + 4a + b ≠ 0`). -/
theorem circ6_decomp (a b c : ℝ) (hA : 1 + a ≠ 0) (hD : 3 + 4 * a + b ≠ 0) :
    circ6 a b c = wAt a b • arcT (sAt a b) + (1 - wAt a b) • circ6 (-1) 1 (-1) +
      nAt a b c • distThree := by
  rw [arcT, combo]
  have hD' : 3 + a * 4 + b ≠ 0 := by rwa [mul_comm a 4]
  have e₁ : wAt a b * -sAt a b + (1 - wAt a b) * -1 = a := by
    simp only [wAt, sAt]; field_simp; ring
  have e₂ : wAt a b * (2 * sAt a b ^ 2 - 1) + (1 - wAt a b) * 1 = b := by
    simp only [wAt, sAt]; field_simp; ring
  have e₃ : wAt a b * (3 * sAt a b - 4 * sAt a b ^ 3) + (1 - wAt a b) * -1 + nAt a b c = c := by
    simp only [wAt, sAt, nAt]; field_simp; ring
  rw [e₁, e₂, e₃]

theorem mem_parrilo_of_neg (a b c : ℝ) (ha : -1 ≤ a) (hb : -1 / 2 ≤ b)
    (hr : 2 + 3 * a + b < 0) (hD0 : 0 ≤ 1 + b - 2 * a ^ 2)
    (hn : 0 ≤ nAt a b c) : circ6 a b c ∈ parrilo 6 2 := by
  have hA : 0 < 1 + a := by nlinarith
  have hD : 0 < 3 + 4 * a + b := by nlinarith
  have hs₁ : 1 / 2 < sAt a b := by
    rw [sAt, lt_div_iff₀ (by linarith)]; linarith
  have hs₂ : sAt a b < 1 := by
    rw [sAt, div_lt_iff₀ (by linarith)]; linarith
  have hw : 0 ≤ wAt a b := by unfold wAt; positivity
  have hw' : 0 ≤ 1 - wAt a b := by
    rw [wAt, sub_nonneg, div_le_one hD]; linarith
  rw [circ6_decomp a b c hA.ne' hD.ne']
  exact parrilo_add (parrilo_add (parrilo_smul hw (arcT_mem_parrilo _ hs₁ hs₂))
    (parrilo_smul hw' (parrilo_zero_subset 6 2 altMatrix_mem_parrilo)))
    (parrilo_smul hn (parrilo_zero_subset 6 2 distThree_mem_parrilo))

/-! ### Every copositive member of the family lies in `K_6^(2)` -/

/-- **(D) and the composition.** Every copositive `circ(1, a, b, c, b, a)` lies in `K_6^(2)`. -/
theorem circ6_mem_parrilo_two (a b c : ℝ) (h : circ6 a b c ∈ copositive 6) :
    circ6 a b c ∈ parrilo 6 2 := by
  have z : (0 : ℝ) ≤ 0 := le_rfl
  have o : (0 : ℝ) ≤ 1 := zero_le_one
  have ta := test a b c h 1 1 0 0 0 0 o o z z z z
  have tb := test a b c h 1 0 1 0 1 0 o z o z o z
  have tc := test a b c h 1 0 0 1 0 0 o z z o z z
  have tl := test a b c h 1 1 1 1 1 1 o o o o o o
  have ha : -1 ≤ a := by nlinarith
  have hb : -1 / 2 ≤ b := by nlinarith
  have hc : -1 ≤ c := by nlinarith
  have hl : 0 ≤ 1 + 2 * a + 2 * b + c := by nlinarith
  rcases le_or_gt 0 (2 + 3 * a + b) with hr | hr
  · exact mem_parrilo_of_K0 a b c ha hb hc hl hr
  · have ha' : a < -1 / 2 := by linarith
    have t5 := test a b c h 1 (-2 * a) 1 0 0 0 o (by linarith) o z z z
    have hD0 : 0 ≤ 1 + b - 2 * a ^ 2 := by nlinarith
    have hA : 0 < 1 + a := by nlinarith
    have hs₁ : 1 / 2 < sAt a b := by
      rw [sAt, lt_div_iff₀ (by linarith)]; linarith
    have hs : 0 ≤ 2 * sAt a b + 1 := by linarith
    have t6 := test a b c h 1 (2 * sAt a b + 1) (1 + 2 * sAt a b) 1 0 0 o hs (by linarith) o z z
    have hn : 0 ≤ nAt a b c := by
      simp only [nAt]
      nlinarith
    exact mem_parrilo_of_neg a b c ha hb hr hD0 hn

end Decomp

open Decomp

/-- The identity matrix satisfies all hypotheses of `main`.
This is the example used in `statement_witness`. -/
theorem main_witness : ∃ M : Matrix (Fin 6) (Fin 6) ℝ,
    ∃ (_ : ∃ v : Fin 6 → ℝ, M = Matrix.circulant v) (_ : M ∈ copositive 6) (_ : ∀ i, M i i = 1),
      True :=
  ⟨1, ⟨_, one_eq_circ6⟩, one_mem_copositive, fun i => one_apply_eq i, trivial⟩

/-- **Laurent-Vargas Question 5.1 for circulant matrices**: every circulant `M ∈ COP_6` with an
all-ones diagonal lies in `K_6^(2)`. -/
theorem main : Statement := by
  rintro M ⟨v, rfl⟩ hM hd
  have he := eq_family v hM.1 hd
  rw [he] at hM ⊢
  exact circ6_mem_parrilo_two _ _ _ hM

/-- The existential form of Laurent-Vargas Question 5.1 for circulant matrices. -/
theorem main_exists : ExistenceStatement := fun M hc hM hd => ⟨2, main M hc hM hd⟩

end CirculantCopositiveSix
