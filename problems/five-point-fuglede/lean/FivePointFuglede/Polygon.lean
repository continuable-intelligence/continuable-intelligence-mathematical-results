import FivePointFuglede.Bipyramid
import FivePointFuglede.Border

set_option autoImplicit false

/-!
# The centred regular polygon

Upper bound: normal matrices with eigenvalues on the unit circle are unitary, with constant `1`;
bordering by the centre gives `(1 + √5) / 2`. Lower bound, for `n ≥ 4`: the matrix
`A = 0 ⊕ (cyclic shift of n vertices)` of order `n + 1` and a matrix `X` with four nonzero
entries; `AX - XA` has at most one nonzero entry, of modulus one, in each row and column, and
`A*X - XA*` restricted to the centre and one vertex is `[[0, 1], [1, 1]]`.
-/

namespace FivePointFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-- The matrix unit `E_{ij}`. -/
abbrev unit {n : ℕ} (i j : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.single i j 1

theorem star_unit {n : ℕ} (i j : Fin (n + 1)) : star (unit i j) = unit j i := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]

section Shift

open Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- The centre and the cyclic shift of the vertices: `e₀ ↦ 0`, `e_{k+1} ↦ e_{k+2}`, the indices of
the vertices taken in `Fin n`. -/
noncomputable def shift : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ k : Fin n, unit (k + 1).succ k.succ

theorem star_shift : star (shift (n := n)) = ∑ k : Fin n, unit k.succ (k + 1).succ := by
  rw [shift, star_sum]
  simp only [star_unit]

theorem shift_mul_unit (k : Fin n) (q : Fin (n + 1)) :
    shift * unit k.succ q = unit (k + 1).succ q := by
  rw [shift, Finset.sum_mul, Finset.sum_eq_single k]
  · exact Matrix.single_mul_single_same _ _ _ _ _ |>.trans (by rw [one_mul])
  · intro l _ hl
    exact Matrix.single_mul_single_of_ne _ _ _ _ (Fin.succ_injective _ |>.ne hl) _
  · simp

theorem shift_mul_unit_zero (q : Fin (n + 1)) : shift * unit 0 q = 0 := by
  rw [shift, Finset.sum_mul]
  exact Finset.sum_eq_zero fun l _ =>
    Matrix.single_mul_single_of_ne _ _ _ _ (Fin.succ_ne_zero l) _

theorem unit_mul_shift (p : Fin (n + 1)) (k : Fin n) :
    unit p (k + 1).succ * shift = unit p k.succ := by
  rw [shift, Finset.mul_sum, Finset.sum_eq_single k]
  · exact Matrix.single_mul_single_same _ _ _ _ _ |>.trans (by rw [one_mul])
  · intro l _ hl
    refine Matrix.single_mul_single_of_ne _ _ _ _ ?_ _
    intro h
    exact hl (add_right_cancel (Fin.succ_injective _ h)).symm
  · simp

theorem unit_zero_mul_shift (p : Fin (n + 1)) : unit p 0 * shift = 0 := by
  rw [shift, Finset.mul_sum]
  exact Finset.sum_eq_zero fun l _ =>
    Matrix.single_mul_single_of_ne _ _ _ _ (Fin.succ_ne_zero _).symm _

theorem star_shift_mul_unit (k : Fin n) (q : Fin (n + 1)) :
    star shift * unit (k + 1).succ q = unit k.succ q := by
  rw [star_shift, Finset.sum_mul, Finset.sum_eq_single k]
  · exact Matrix.single_mul_single_same _ _ _ _ _ |>.trans (by rw [one_mul])
  · intro l _ hl
    refine Matrix.single_mul_single_of_ne _ _ _ _ ?_ _
    intro h
    exact hl (add_right_cancel (Fin.succ_injective _ h))
  · simp

theorem star_shift_mul_unit_zero (q : Fin (n + 1)) : star shift * unit 0 q = 0 := by
  rw [star_shift, Finset.sum_mul]
  exact Finset.sum_eq_zero fun l _ =>
    Matrix.single_mul_single_of_ne _ _ _ _ (Fin.succ_ne_zero _) _

theorem unit_mul_star_shift (p : Fin (n + 1)) (k : Fin n) :
    unit p k.succ * star shift = unit p (k + 1).succ := by
  rw [star_shift, Finset.mul_sum, Finset.sum_eq_single k]
  · exact Matrix.single_mul_single_same _ _ _ _ _ |>.trans (by rw [one_mul])
  · intro l _ hl
    exact Matrix.single_mul_single_of_ne _ _ _ _ (fun h => hl (Fin.succ_injective _ h).symm) _
  · simp

theorem unit_zero_mul_star_shift (p : Fin (n + 1)) : unit p 0 * star shift = 0 := by
  rw [star_shift, Finset.mul_sum]
  exact Finset.sum_eq_zero fun l _ =>
    Matrix.single_mul_single_of_ne _ _ _ _ (Fin.succ_ne_zero l).symm _

theorem isStarNormal_shift : IsStarNormal (shift (n := n)) := by
  constructor
  have h₁ : star shift * shift = ∑ k : Fin n, unit (n := n) k.succ k.succ := by
    conv_lhs => arg 2; rw [shift]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => star_shift_mul_unit k _
  have h₂ : shift * star shift = ∑ k : Fin n, unit (n := n) k.succ k.succ := by
    rw [star_shift, Finset.mul_sum]
    simp only [shift_mul_unit]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun k : Fin n => unit (n := n) k.succ k.succ
  rw [Commute, SemiconjBy, h₁, h₂]

theorem shift_pow_mul_unit (m : ℕ) (k : Fin n) (q : Fin (n + 1)) :
    shift ^ m * unit k.succ q = unit (k + (m : Fin n)).succ q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, shift_mul_unit, Nat.cast_succ, add_assoc]

theorem shift_pow : shift (n := n) ^ (n + 1) = shift := by
  rw [pow_succ]
  conv_lhs => arg 2; rw [shift]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [shift_pow_mul_unit, Fin.natCast_self, add_zero]

theorem spectrum_shift : spectrum ℂ (shift (n := n)) ⊆ centredPolygon n := by
  intro z hz
  have h := spectrum.subset_polynomial_aeval (shift (n := n))
    (Polynomial.X ^ (n + 1) - Polynomial.X) ⟨z, hz, rfl⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, shift_pow, sub_self, spectrum.zero_eq,
    Set.mem_singleton_iff, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at h
  have h' : z * (z ^ n - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

/-- The matrix `X` of the lower bound. -/
noncomputable def polyX (j : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  -unit 0 (j + 1).succ + unit (j + 1).succ 0 + unit (j + 1).succ (j + 1 + 1).succ +
    unit (j + 1 + 1).succ (j + 1 + 1 + 1).succ

theorem polyX_commutator (j : Fin n) :
    shift * polyX j - polyX j * shift =
      unit (j + 1 + 1).succ 0 + unit 0 j.succ - unit (j + 1).succ (j + 1).succ +
        unit (j + 1 + 1 + 1).succ (j + 1 + 1 + 1).succ := by
  simp only [polyX, mul_add, add_mul, mul_neg, neg_mul, shift_mul_unit, shift_mul_unit_zero,
    unit_mul_shift, unit_zero_mul_shift]
  abel

theorem polyX_star_commutator (j : Fin n) :
    star shift * polyX j - polyX j * star shift =
      unit j.succ 0 + unit j.succ (j + 1 + 1).succ + unit 0 (j + 1 + 1).succ -
        unit (j + 1 + 1).succ (j + 1 + 1 + 1 + 1).succ := by
  simp only [polyX, mul_add, add_mul, mul_neg, neg_mul, star_shift_mul_unit,
    star_shift_mul_unit_zero, unit_mul_star_shift, unit_zero_mul_star_shift]
  abel

theorem norm_polyY (j : Fin n) (d₁ : j + 1 ≠ j) (d₃ : j + 1 + 1 + 1 ≠ j)
    (d₁₂ : j + 1 + 1 ≠ j + 1) (d₁₃ : j + 1 + 1 + 1 ≠ j + 1) (d₂₃ : j + 1 + 1 + 1 ≠ j + 1 + 1) :
    ‖unit (j + 1 + 1).succ 0 + unit 0 j.succ - unit (j + 1).succ (j + 1).succ +
        unit (j + 1 + 1 + 1).succ (j + 1 + 1 + 1).succ‖ ≤ 1 := by
  set Y := unit (j + 1 + 1).succ 0 + unit 0 j.succ - unit (j + 1).succ (j + 1).succ +
    unit (j + 1 + 1 + 1).succ (j + 1 + 1 + 1).succ with hY
  have h : star Y * Y = unit 0 0 + unit j.succ j.succ + unit (j + 1).succ (j + 1).succ +
      unit (j + 1 + 1 + 1).succ (j + 1 + 1 + 1).succ := by
    simp [hY, star_unit, add_mul, sub_mul, mul_add, mul_sub, d₁₂, d₁₃, d₂₃, d₁₂.symm, d₁₃.symm,
      d₂₃.symm, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have h₁ : ‖star Y * Y‖ ≤ 1 := by
    rw [h]
    simp only [unit, ← Matrix.diagonal_single, Matrix.diagonal_add]
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rcases eq_or_ne i 0 with rfl | h0
    · simp [(Fin.succ_ne_zero _).symm]
    rcases eq_or_ne i j.succ with rfl | h1
    · simp [Fin.succ_ne_zero, d₁.symm, d₃.symm]
    rcases eq_or_ne i (j + 1).succ with rfl | h2
    · simp [Fin.succ_ne_zero, d₁, d₁₃.symm]
    rcases eq_or_ne i (j + 1 + 1 + 1).succ with rfl | h3
    · simp [Fin.succ_ne_zero, d₃, d₁₃]
    simp [h0, h1, h2, h3]
  rw [CStarRing.norm_star_mul_self] at h₁
  nlinarith [norm_nonneg Y]

theorem golden_sq : ((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

theorem norm_polyE (j : Fin n) (d₂ : j + 1 + 1 ≠ j) (d₂₄ : j + 1 + 1 + 1 + 1 ≠ j + 1 + 1) :
    (1 + √5) / 2 ≤ ‖unit j.succ 0 + unit j.succ (j + 1 + 1).succ + unit 0 (j + 1 + 1).succ -
        unit (j + 1 + 1).succ (j + 1 + 1 + 1 + 1).succ‖ := by
  set E := unit j.succ 0 + unit j.succ (j + 1 + 1).succ + unit 0 (j + 1 + 1).succ -
    unit (j + 1 + 1).succ (j + 1 + 1 + 1 + 1).succ with hE
  set φ : ℝ := (1 + √5) / 2 with hφ
  have hφ2 : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast golden_sq
  have hEE : star E * E = unit 0 0 + unit 0 (j + 1 + 1).succ + unit (j + 1 + 1).succ 0 +
      unit (j + 1 + 1).succ (j + 1 + 1).succ + unit (j + 1 + 1).succ (j + 1 + 1).succ +
      unit (j + 1 + 1 + 1 + 1).succ (j + 1 + 1 + 1 + 1).succ := by
    simp [hE, star_unit, add_mul, sub_mul, mul_add, mul_sub, d₂, d₂.symm,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    abel
  set v : Fin (n + 1) → ℂ := Pi.single 0 1 + (φ : ℂ) • Pi.single (j + 1 + 1).succ 1 with hv
  have h : (star E * E).mulVec v = ((φ ^ 2 : ℝ) : ℂ) • v := by
    rw [hEE]
    funext i
    simp only [Matrix.add_mulVec, Matrix.single_mulVec_eq, hv, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rcases eq_or_ne i 0 with rfl | h0
    · simp [(Fin.succ_ne_zero _).symm, d₂₄.symm]
      linear_combination -hφ2
    rcases eq_or_ne i (j + 1 + 1).succ with rfl | h1
    · simp [Fin.succ_ne_zero, d₂₄.symm, d₂₄]
      linear_combination -((φ : ℂ) + 1) * hφ2
    simp [Pi.single_apply, h0, h1, d₂]
  have hv0 : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [hv, (Fin.succ_ne_zero _).symm] at this
  have h₁ := norm_le_of_mulVec_eq hv0 h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    CStarRing.norm_star_mul_self] at h₁
  have hφ0 : 0 ≤ φ := by positivity
  nlinarith [norm_nonneg E]

end Shift

theorem le_of_ratio {R : Type*} [NormedAddCommGroup R] {Y E : R} {c s : ℝ} (hs : 0 < s)
    (hY : ‖Y‖ ≤ 1) (hE : s ≤ ‖E‖) (h : ‖E‖ ≤ c * ‖Y‖) : s ≤ c := by
  rcases le_total c 0 with hc0 | hc0
  · nlinarith [norm_nonneg Y]
  · nlinarith [norm_nonneg Y]

open Fin.NatCast in
/-- For `n ≥ 4`: a normal matrix of order `n + 1` with eigenvalues in the centred `n`-gon and a
matrix `X` with `0 < ‖AX - XA‖ ≤ 1 ≤ (1 + √5) / 2 ≤ ‖A*X - XA*‖`. -/
theorem polygon_extremal {n : ℕ} (hn : 4 ≤ n) :
    ∃ A X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsStarNormal A ∧
      spectrum ℂ A ⊆ centredPolygon n ∧ A * X - X * A ≠ 0 ∧ ‖A * X - X * A‖ ≤ 1 ∧
        (1 + √5) / 2 ≤ ‖star A * X - X * star A‖ := by
  have : NeZero n := ⟨by omega⟩
  have key : ∀ m : ℕ, 0 < m → m < n → ∀ x y : Fin n, x + (m : Fin n) = y → y ≠ x := by
    intro m h0 hm x y hxy h
    rw [h, add_eq_left, Fin.natCast_eq_zero] at hxy
    exact absurd (Nat.le_of_dvd h0 hxy) (by omega)
  have d₁ := key 1 one_pos (by omega) (0 : Fin n) (0 + 1) (by simp only [Nat.cast_one])
  have d₂ := key (1 + 1) (by norm_num) (by omega) (0 : Fin n) (0 + 1 + 1)
    (by simp only [Nat.cast_add, Nat.cast_one, add_assoc])
  have d₃ := key (1 + 1 + 1) (by norm_num) (by omega) (0 : Fin n) (0 + 1 + 1 + 1)
    (by simp only [Nat.cast_add, Nat.cast_one, add_assoc])
  have d₁₂ := key 1 one_pos (by omega) (0 + 1 : Fin n) (0 + 1 + 1) (by simp only [Nat.cast_one])
  have d₁₃ := key (1 + 1) (by norm_num) (by omega) (0 + 1 : Fin n) (0 + 1 + 1 + 1)
    (by simp only [Nat.cast_add, Nat.cast_one, add_assoc])
  have d₂₃ := key 1 one_pos (by omega) (0 + 1 + 1 : Fin n) (0 + 1 + 1 + 1)
    (by simp only [Nat.cast_one])
  have d₂₄ := key (1 + 1) (by norm_num) (by omega) (0 + 1 + 1 : Fin n) (0 + 1 + 1 + 1 + 1)
    (by simp only [Nat.cast_add, Nat.cast_one, add_assoc])
  refine ⟨shift, polyX 0, isStarNormal_shift, spectrum_shift, ?_, ?_, ?_⟩
  · rw [polyX_commutator]
    intro h
    have := congrFun (congrFun h (0 + 1 + 1 : Fin n).succ) 0
    simp at this
  · rw [polyX_commutator]; exact norm_polyY (0 : Fin n) d₁ d₃ d₁₂ d₁₃ d₂₃
  · rw [polyX_star_commutator]; exact norm_polyE (0 : Fin n) d₂ d₂₄

/-- The lower bound for the centred regular `n`-gon, `n ≥ 4`, in order `n + 1`. -/
theorem polygon_le {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c ∈ spectrumConstants (centredPolygon n) (n + 1)) : (1 + √5) / 2 ≤ c := by
  obtain ⟨A, X, hA, hAS, -, hY, hE⟩ := polygon_extremal hn
  exact le_of_ratio (by positivity) hY hE (hc A X hA hAS)

/-- The constant `1` for eigenvalues on the unit circle: `A` is unitary and
`A*X - XA* = -A*(AX - XA)A*`. -/
theorem one_mem_circle (n : ℕ) : (1 : ℝ) ∈ spectrumConstants {z : ℂ | ‖z‖ = 1} n := by
  intro A X hA hAS
  have hU : A ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rw [← cfc_id' ℂ (a := A)]
    refine (cfc_unitary_iff _ A).2 fun x hx => ?_
    have h1 : ‖x‖ = 1 := hAS hx
    rw [Complex.star_def, Complex.conj_mul', h1]
    simp
  have hsU := Unitary.star_mem hU
  have e : star A * X - X * star A = -(star A * (A * X - X * A) * star A) := by
    have h₁ : star A * A = 1 := Unitary.star_mul_self_of_mem hU
    have h₂ : A * star A = 1 := Unitary.mul_star_self_of_mem hU
    have r₁ : ∀ Z, star A * (A * Z) = Z := fun Z => by rw [← mul_assoc, h₁, one_mul]
    simp only [mul_sub, sub_mul, mul_assoc, r₁, h₂, mul_one, neg_sub]
  rw [e, norm_neg, CStarRing.norm_mul_mem_unitary _ hsU, CStarRing.norm_mem_unitary_mul _ hsU,
    one_mul]

theorem spectrumConstants_anti {S T : Set ℂ} (h : S ⊆ T) (n : ℕ) :
    spectrumConstants T n ⊆ spectrumConstants S n :=
  fun _ hc A X hA hAS => hc A X hA (hAS.trans h)

theorem bordering_one : bordering 1 = (1 + √5) / 2 := by
  rw [bordering]
  norm_num

/-- The upper bound `(1 + √5) / 2` for a centred regular polygon (indeed for the centre and any
points of the unit circle). -/
theorem golden_mem {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (1 + √5) / 2 ∈ spectrumConstants (centredPolygon n) m := by
  have h := bordering_mem (p := 0) zero_le_one (one_mem_circle m)
  rw [bordering_one] at h
  refine spectrumConstants_anti (fun z hz => ?_) m h
  rcases hz with rfl | hz
  · exact Or.inl rfl
  · exact Or.inr (Complex.norm_eq_one_of_pow_eq_one hz hn)

theorem polygon_least {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {c : ℝ | ∀ m, c ∈ spectrumConstants (centredPolygon n) m} ((1 + √5) / 2) ∧
      ∀ c ∈ spectrumConstants (centredPolygon n) (n + 1), (1 + √5) / 2 ≤ c :=
  ⟨⟨golden_mem (by omega), fun _ hc => polygon_le hn (hc (n + 1))⟩, fun _ hc => polygon_le hn hc⟩

end FivePointFuglede
