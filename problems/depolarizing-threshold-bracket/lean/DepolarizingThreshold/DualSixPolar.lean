import DepolarizingThreshold.SecondLevelLaw

/-! Polarization on the second-level vectors.

A matrix `A` on the strings of `m` sites whose form vanishes at every vector
`x ⊗ x ⊗ conj L` (`secondLevelVec x L`) has vanishing cross forms between the vectors
`x ⊗ x ⊗ conj L` and `y ⊗ y ⊗ conj L'` (`form_tensor_cross`). The proof polarizes the
conjugate-linear slot of `L` with the points `L + L'`, `L + i L'`, then the quadratic slot of `x`
with the real points `x + t y`, `t = 0, ±1, ±2`, and the scalings `y ↦ (1 ± i) y`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

variable {m : ℕ}

/-- The vector `x ⊗ y ⊗ conj L` on the strings of `m` sites. -/
noncomputable def tensorVec (x y : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (s : Fin m → Fin 2 × SitePoint) : ℂ :=
  x (fun i => (s i).1) * (y (fun i => (s i).2.1) *
    star (L (fun i => (s i).2.2.1) (fun i => (s i).2.2.2)))

theorem secondLevelVec_eq_tensorVec (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : secondLevelVec x L = tensorVec x x L :=
  rfl

theorem tensorVec_line (x y : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (t : ℂ) :
    tensorVec (x + t • y) (x + t • y) L =
      tensorVec x x L + t • (tensorVec x y L + tensorVec y x L) + t ^ 2 • tensorVec y y L := by
  funext s
  simp only [tensorVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tensorVec_add_smul (x y : (Fin m → Fin 2) → ℂ)
    (L L' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (c : ℂ) :
    tensorVec x y (L + c • L') = tensorVec x y L + star c • tensorVec x y L' := by
  funext s
  simp only [tensorVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul',
    Pi.add_apply, Pi.smul_apply]
  ring

theorem tensorVec_smul_left (x y : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (c : ℂ) :
    tensorVec (c • x) y L = c • tensorVec x y L := by
  funext s
  simp only [tensorVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem tensorVec_smul_right (x y : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (c : ℂ) :
    tensorVec x (c • y) L = c • tensorVec x y L := by
  funext s
  simp only [tensorVec, Pi.smul_apply, smul_eq_mul]
  ring

section Forms

variable {S : Type*} [Fintype S]

theorem form_add_smul (A : Matrix S S ℂ) (X Y X' Y' : S → ℂ) (c : ℂ) :
    star (X + c • Y) ⬝ᵥ (A *ᵥ (X' + c • Y')) =
      star X ⬝ᵥ (A *ᵥ X') + c * (star X ⬝ᵥ (A *ᵥ Y')) + star c * (star Y ⬝ᵥ (A *ᵥ X')) +
        star c * c * (star Y ⬝ᵥ (A *ᵥ Y')) := by
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

theorem form_line (A : Matrix S S ℂ) (X0 X1 X2 Y0 Y1 Y2 : S → ℂ) (t : ℂ) :
    star (X0 + t • X1 + t ^ 2 • X2) ⬝ᵥ (A *ᵥ (Y0 + t • Y1 + t ^ 2 • Y2)) =
      star X0 ⬝ᵥ (A *ᵥ Y0) + t * (star X0 ⬝ᵥ (A *ᵥ Y1)) + t ^ 2 * (star X0 ⬝ᵥ (A *ᵥ Y2)) +
        star t * (star X1 ⬝ᵥ (A *ᵥ Y0)) + star t * t * (star X1 ⬝ᵥ (A *ᵥ Y1)) +
        star t * t ^ 2 * (star X1 ⬝ᵥ (A *ᵥ Y2)) + star t ^ 2 * (star X2 ⬝ᵥ (A *ᵥ Y0)) +
        star t ^ 2 * t * (star X2 ⬝ᵥ (A *ᵥ Y1)) +
        star t ^ 2 * t ^ 2 * (star X2 ⬝ᵥ (A *ᵥ Y2)) := by
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, star_pow]
  ring

/-- The coefficient of degree two of a form along a line, from the real points `0, ±1, ±2`. -/
theorem form_line_degree_two (A : Matrix S S ℂ) (X0 X1 X2 Y0 Y1 Y2 : S → ℂ)
    (h : ∀ t : ℂ, star (X0 + t • X1 + t ^ 2 • X2) ⬝ᵥ (A *ᵥ (Y0 + t • Y1 + t ^ 2 • Y2)) = 0) :
    star X0 ⬝ᵥ (A *ᵥ Y2) + star X1 ⬝ᵥ (A *ᵥ Y1) + star X2 ⬝ᵥ (A *ᵥ Y0) = 0 := by
  have e0 := h 0
  have e1 := h 1
  have e2 := h (-1)
  have e3 := h 2
  have e4 := h (-2)
  rw [form_line] at e0 e1 e2 e3 e4
  simp only [star_zero, star_one, star_neg, star_ofNat] at e0 e1 e2 e3 e4
  linear_combination (2 / 3 : ℂ) * e1 + (2 / 3 : ℂ) * e2 - (1 / 24 : ℂ) * e3 -
    (1 / 24 : ℂ) * e4 - (5 / 4 : ℂ) * e0

end Forms

variable (A : Matrix (Fin m → Fin 2 × SitePoint) (Fin m → Fin 2 × SitePoint) ℂ)

theorem form_tensor_cross_matrix
    (h : ∀ (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
      star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec x x L) = 0)
    (x : (Fin m → Fin 2) → ℂ) (L L' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec x x L') = 0 := by
  have e1 := h x (L + (1 : ℂ) • L')
  have e2 := h x (L + Complex.I • L')
  rw [tensorVec_add_smul, form_add_smul, h x L, h x L'] at e1 e2
  set b := star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec x x L')
  set b' := star (tensorVec x x L') ⬝ᵥ (A *ᵥ tensorVec x x L)
  simp only [star_one, Complex.star_def, map_neg, Complex.conj_I] at e1 e2
  linear_combination (1 / 2 : ℂ) * e1 + (Complex.I / 2) * e2 + ((b - b') / 2) * Complex.I_sq

theorem form_tensor_cross
    (h : ∀ (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
      star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec x x L) = 0)
    (x y : (Fin m → Fin 2) → ℂ) (L L' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec y y L') = 0 := by
  have hc := form_tensor_cross_matrix A h
  have key : ∀ c : ℂ,
      star (tensorVec x x L) ⬝ᵥ (A *ᵥ (c • c • tensorVec y y L')) +
        star (c • (tensorVec x y L + tensorVec y x L)) ⬝ᵥ
          (A *ᵥ (c • (tensorVec x y L' + tensorVec y x L'))) +
        star (c • c • tensorVec y y L) ⬝ᵥ (A *ᵥ tensorVec x x L') = 0 := by
    intro c
    refine form_line_degree_two A _ _ _ _ _ _ fun t => ?_
    have e := hc (x + t • (c • y)) L L'
    simp only [tensorVec_line, tensorVec_smul_right, tensorVec_smul_left] at e
    rw [← smul_add, ← smul_add] at e
    exact e
  have k1 := key 1
  have k2 := key (1 + Complex.I)
  have k3 := key (1 - Complex.I)
  simp only [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, one_smul,
    Complex.star_def, map_add, map_sub, map_one, Complex.conj_I] at k1 k2 k3
  set p := star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec y y L')
  set q := star (tensorVec x y L + tensorVec y x L) ⬝ᵥ (A *ᵥ (tensorVec x y L' + tensorVec y x L'))
  set r := star (tensorVec y y L) ⬝ᵥ (A *ᵥ tensorVec x x L')
  have hq : q = 0 := by
    linear_combination (1 / 4 : ℂ) * k2 + (1 / 4 : ℂ) * k3 + ((q - p - r) / 2) * Complex.I_sq
  have hpr : p + r = 0 := by linear_combination k1 - hq
  have hd : Complex.I * (p - r) = 0 := by linear_combination (1 / 4 : ℂ) * (k2 - k3)
  rcases mul_eq_zero.mp hd with h0 | h0
  · exact absurd h0 Complex.I_ne_zero
  · linear_combination (1 / 2 : ℂ) * hpr + (1 / 2 : ℂ) * h0

theorem tensorVec_sym (x y : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    tensorVec x y L + tensorVec y x L =
      tensorVec (x + y) (x + y) L - tensorVec x x L - tensorVec y y L := by
  funext s
  simp only [tensorVec, Pi.add_apply, Pi.sub_apply]
  ring

theorem form_sym_tensor
    (h : ∀ (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
      star (tensorVec x x L) ⬝ᵥ (A *ᵥ tensorVec x x L) = 0)
    (x y x' y' : (Fin m → Fin 2) → ℂ) (L L' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (tensorVec x y L + tensorVec y x L) ⬝ᵥ
      (A *ᵥ (tensorVec x' y' L' + tensorVec y' x' L')) = 0 := by
  rw [tensorVec_sym, tensorVec_sym]
  simp only [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub, form_tensor_cross A h,
    sub_self]

/-- The indicator vector of a string of input indices. -/
noncomputable def indVec (a : Fin m → Fin 2) : (Fin m → Fin 2) → ℂ :=
  fun a' => if a' = a then 1 else 0

/-- The indicator matrix of a pair of strings. -/
noncomputable def indMat (c d : Fin m → Fin 2) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  Matrix.of fun c' d' => if c' = c ∧ d' = d then 1 else 0

theorem string_eq_iff (s s' : Fin m → Fin 2 × SitePoint) :
    s' = s ↔ (fun i => (s' i).1) = (fun i => (s i).1) ∧
      (fun i => (s' i).2.1) = (fun i => (s i).2.1) ∧
      (fun i => (s' i).2.2.1) = (fun i => (s i).2.2.1) ∧
      (fun i => (s' i).2.2.2) = (fun i => (s i).2.2.2) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    funext i
    exact Prod.ext (congrFun h1 i) (Prod.ext (congrFun h2 i)
      (Prod.ext (congrFun h3 i) (congrFun h4 i)))

theorem tensorVec_ind (a b c d : Fin m → Fin 2) (s' : Fin m → Fin 2 × SitePoint) :
    tensorVec (indVec a) (indVec b) (indMat c d) s' =
      if (fun i => (s' i).1) = a ∧ (fun i => (s' i).2.1) = b ∧
        (fun i => (s' i).2.2.1) = c ∧ (fun i => (s' i).2.2.2) = d then 1 else 0 := by
  simp only [tensorVec, indVec, indMat, Matrix.of_apply]
  split_ifs <;> simp_all

/-- A vector invariant under the swap of the two input copies is a combination of the
symmetric tensor vectors of the indicators. -/
theorem vec_eq_sum_sym (Z : (Fin m → Fin 2 × SitePoint) → ℂ)
    (hZ : ∀ s, Z (swapEquiv m s) = Z s) :
    Z = ∑ s, (Z s / 2) • (tensorVec (indVec fun i => (s i).1) (indVec fun i => (s i).2.1)
        (indMat (fun i => (s i).2.2.1) fun i => (s i).2.2.2) +
      tensorVec (indVec fun i => (s i).2.1) (indVec fun i => (s i).1)
        (indMat (fun i => (s i).2.2.1) fun i => (s i).2.2.2)) := by
  funext s'
  have e1 : ∀ s, tensorVec (indVec fun i => (s i).1) (indVec fun i => (s i).2.1)
      (indMat (fun i => (s i).2.2.1) fun i => (s i).2.2.2) s' = if s' = s then 1 else 0 := by
    intro s
    rw [tensorVec_ind]
    exact if_congr (string_eq_iff s s').symm rfl rfl
  have e2 : ∀ s, tensorVec (indVec fun i => (s i).2.1) (indVec fun i => (s i).1)
      (indMat (fun i => (s i).2.2.1) fun i => (s i).2.2.2) s' =
        if s' = swapEquiv m s then 1 else 0 := by
    intro s
    rw [tensorVec_ind]
    exact if_congr (string_eq_iff (swapEquiv m s) s').symm rfl rfl
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e1, e2, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  have e3 : ∑ s, (if s' = swapEquiv m s then Z s / 2 else 0) = Z s' / 2 := by
    rw [Finset.sum_eq_single (swapEquiv m s')]
    · have hs : swapEquiv m (swapEquiv m s') = s' := by
        funext i
        rfl
      rw [if_pos hs.symm, hZ]
    · intro b _ hb
      rw [if_neg]
      intro hc
      apply hb
      rw [hc]
      funext i
      rfl
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  rw [e3]
  ring

/-- Polarization on the second-level vectors: a matrix whose form vanishes at every
`x ⊗ x ⊗ conj L` has a vanishing sesquilinear form on the swap-invariant vectors. -/
theorem form_eq_zero_of_symmetric
    (h : ∀ (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
      star (secondLevelVec x L) ⬝ᵥ (A *ᵥ secondLevelVec x L) = 0)
    (Z W : (Fin m → Fin 2 × SitePoint) → ℂ) (hZ : ∀ s, Z (swapEquiv m s) = Z s)
    (hW : ∀ s, W (swapEquiv m s) = W s) : star Z ⬝ᵥ (A *ᵥ W) = 0 := by
  rw [vec_eq_sum_sym Z hZ, vec_eq_sum_sym W hW]
  simp only [star_sum, sum_dotProduct, mulVec_sum, dotProduct_sum, star_smul, smul_dotProduct,
    mulVec_smul, dotProduct_smul, form_sym_tensor A h, smul_zero, Finset.sum_const_zero]

end DepolarizingThreshold
