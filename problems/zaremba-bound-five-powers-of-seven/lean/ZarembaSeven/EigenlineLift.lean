import ZarembaSeven.BorelGradedPiece

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Matrix

/-! Lifting an eigenvector with a simple eigenvalue from ℤ / 7 to ℤ / 7 ^ (a + 1).

An element of ℤ / 7 ^ (a + 1) with nonzero residue modulo 7 is a unit
(isUnit_of_residueSeven_ne_zero). For a quadratic f(x) = A x ^ 2 + B x + C over ℤ / 7 ^ (a + 1) with
f(x₀) = 0 modulo 7 and f'(x₀) = 2 A x₀ + B nonzero modulo 7, the Newton step
x' = x - 7 ^ k f'(x)⁻¹ y from f(x) = 7 ^ k y gives f(x') = A (7 ^ k f'(x)⁻¹ y) ^ 2, divisible by
7 ^ (k + 1); after a + 1 steps f has a root with the residue of x₀
(exists_root_quadratic_of_residueSeven).

A 2 × 2 matrix M over ℤ / 7 ^ (a + 1) maps the line of (1, x) into itself iff
M₀₁ x ^ 2 + (M₀₀ - M₁₁) x - M₁₀ = 0. If the residue of M has an eigenvector v ≠ 0 with eigenvalue c₀
and trace different from 2 c₀ (the eigenvalue is simple), this quadratic has the simple root
v₁ / v₀ modulo 7 in the chart v₀ ≠ 0 (and the swapped quadratic in the chart v₁ ≠ 0), so M has an
eigenvector u over ℤ / 7 ^ (a + 1) with a unimodular coordinate and residue a nonzero multiple of v
(exists_eigenvector_lift).

For a window of graded pieces of size 49, an element t of H with t - 1 = 7 ^ p Y whose digit has
a nonzero eigenvalue c₀ on the Borel line ξ has an exact eigenvector u lifting ξ,
t u = (1 + 7 ^ p c) u with c = c₀ modulo 7 (exists_toral_eigenline_of_gradedPiece_window). -/

section EigenlineLift

/-- An element of ℤ / 7 ^ (a + 1) whose residue modulo 7 is nonzero is a unit. -/
theorem isUnit_of_residueSeven_ne_zero (a : ℕ) (z : ZMod (7 ^ (a + 1)))
    (h : residueSeven a z ≠ 0) : IsUnit z := by
  have hc : Nat.Coprime z.val (7 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro hd
    apply h
    rw [residueSeven_apply, ZMod.natCast_eq_zero_iff]
    exact hd
  have hu := (ZMod.isUnit_iff_coprime z.val (7 ^ (a + 1))).mpr hc
  rwa [ZMod.natCast_zmod_val] at hu

/-- An element of ℤ / 7 ^ (a + 1) whose residue modulo 7 is zero is 7 times an element. -/
theorem exists_eq_seven_mul_of_residueSeven_eq_zero (a : ℕ) (z : ZMod (7 ^ (a + 1)))
    (h : residueSeven a z = 0) : ∃ y, z = 7 * y := by
  rw [residueSeven_apply, ZMod.natCast_eq_zero_iff] at h
  have he := eq_pow_mul_of_dvd_val a 1 z (by rwa [pow_one])
  rw [pow_one] at he
  exact ⟨_, he⟩

/-- Newton iteration for a quadratic with a simple root modulo 7: for every k there is x with the
residue of x₀ and A x ^ 2 + B x + C divisible by 7 ^ (k + 1). -/
theorem exists_root_quadratic_pow (a : ℕ) (A B C x₀ : ZMod (7 ^ (a + 1)))
    (h₀ : residueSeven a (A * x₀ ^ 2 + B * x₀ + C) = 0)
    (h₁ : residueSeven a (2 * A * x₀ + B) ≠ 0) (k : ℕ) :
    ∃ x, residueSeven a x = residueSeven a x₀ ∧
      ∃ y, A * x ^ 2 + B * x + C = 7 ^ (k + 1) * y := by
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := exists_eq_seven_mul_of_residueSeven_eq_zero a _ h₀
    exact ⟨x₀, rfl, y, by rw [zero_add, pow_one]; exact hy⟩
  | succ k ih =>
    obtain ⟨x, hx, y, hy⟩ := ih
    have hd : residueSeven a (2 * A * x + B) = residueSeven a (2 * A * x₀ + B) := by
      simp only [map_add, map_mul, hx]
    obtain ⟨u, hu⟩ := isUnit_of_residueSeven_ne_zero a _ (hd ▸ h₁)
    refine ⟨x - 7 ^ (k + 1) * ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y), ?_,
      7 ^ k * (A * ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y) ^ 2), ?_⟩
    · rw [map_sub, map_mul, residueSeven_seven_pow a (k + 1) (by omega), zero_mul, sub_zero,
        hx]
    · have hw : (u : ZMod (7 ^ (a + 1))) * ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y) = y := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      have e : A * (x - 7 ^ (k + 1) * ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y)) ^ 2 +
          B * (x - 7 ^ (k + 1) * ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y)) + C =
          (A * x ^ 2 + B * x + C) - 7 ^ (k + 1) * ((2 * A * x + B) *
            ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y)) +
          A * (7 ^ (k + 1) * ((u⁻¹ : (ZMod (7 ^ (a + 1)))ˣ) * y)) ^ 2 := by
        ring
      rw [e, hy, ← hu, hw]
      ring

/-- Hensel's lemma for a quadratic over ℤ / 7 ^ (a + 1): a root modulo 7 at which the derivative is
nonzero modulo 7 lifts to a root with the same residue. -/
theorem exists_root_quadratic_of_residueSeven (a : ℕ) (A B C x₀ : ZMod (7 ^ (a + 1)))
    (h₀ : residueSeven a (A * x₀ ^ 2 + B * x₀ + C) = 0)
    (h₁ : residueSeven a (2 * A * x₀ + B) ≠ 0) :
    ∃ x, residueSeven a x = residueSeven a x₀ ∧ A * x ^ 2 + B * x + C = 0 := by
  obtain ⟨x, hx, y, hy⟩ := exists_root_quadratic_pow a A B C x₀ h₀ h₁ a
  refine ⟨x, hx, ?_⟩
  rw [hy, show (7 : ZMod (7 ^ (a + 1))) ^ (a + 1) = 0 by
    exact_mod_cast ZMod.natCast_self (7 ^ (a + 1)), zero_mul]

/-- One chart of the eigenvector lift: if r and c₀ satisfy the eigenvector equations of the
residues of m₀₀, m₀₁, m₁₀, m₁₁ for the vector (1, r), and the residue trace differs from 2 c₀,
then x lifting r and c lifting c₀ satisfy them exactly. -/
theorem exists_root_eigen_chart (a : ℕ) (m₀₀ m₀₁ m₁₀ m₁₁ : ZMod (7 ^ (a + 1))) (r c₀ : ZMod 7)
    (e₁ : residueSeven a m₀₀ + residueSeven a m₀₁ * r = c₀)
    (e₂ : residueSeven a m₁₀ + residueSeven a m₁₁ * r = c₀ * r)
    (hs : residueSeven a m₀₀ + residueSeven a m₁₁ ≠ 2 * c₀) :
    ∃ x c : ZMod (7 ^ (a + 1)), residueSeven a x = r ∧ residueSeven a c = c₀ ∧
      m₀₀ + m₀₁ * x = c ∧ m₁₀ + m₁₁ * x = c * x := by
  have hr : residueSeven a ((r.val : ℕ) : ZMod (7 ^ (a + 1))) = r := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨x, hx, hf⟩ := exists_root_quadratic_of_residueSeven a m₀₁ (m₀₀ - m₁₁) (-m₁₀)
    ((r.val : ℕ) : ZMod (7 ^ (a + 1)))
    (by
      simp only [map_add, map_mul, map_pow, map_sub, map_neg, hr]
      linear_combination r * e₁ - e₂)
    (by
      simp only [map_add, map_mul, map_sub, map_ofNat, hr]
      intro h
      apply hs
      linear_combination 2 * e₁ - h)
  refine ⟨x, m₀₀ + m₀₁ * x, hx.trans hr, ?_, rfl, ?_⟩
  · rw [map_add, map_mul, hx, hr, e₁]
  · linear_combination (-1 : ZMod (7 ^ (a + 1))) * hf

/-- Hensel lift of an eigenvector: if the residue of M modulo 7 has an eigenvector v ≠ 0 with
eigenvalue c₀ and trace different from 2 c₀, then M has an eigenvector u over ℤ / 7 ^ (a + 1) with
eigenvalue c lifting c₀, a unimodular coordinate, and residue a nonzero multiple of v. -/
theorem exists_eigenvector_lift (a : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))
    (v : Fin 2 → ZMod 7) (c₀ : ZMod 7) (hv : v ≠ 0)
    (hMv : (residueSeven a).mapMatrix M *ᵥ v = c₀ • v)
    (hs : ((residueSeven a).mapMatrix M).trace ≠ 2 * c₀) :
    ∃ u : Fin 2 → ZMod (7 ^ (a + 1)), ∃ c : ZMod (7 ^ (a + 1)),
      M *ᵥ u = c • u ∧ residueSeven a c = c₀ ∧ (∃ x y, x * u 0 + y * u 1 = 1) ∧
      ∃ s : ZMod 7, s ≠ 0 ∧ ∀ i, residueSeven a (u i) = s * v i := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 := congrFun hMv 0
  have h1 := congrFun hMv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply,
    Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.trace_fin_two] at hs
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hs
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact h
    have hr : v 0 / v 1 * v 1 = v 0 := div_mul_cancel₀ _ hv1
    obtain ⟨x, c, hx, hc, e₁, e₂⟩ := exists_root_eigen_chart a (M 1 1) (M 1 0) (M 0 1) (M 0 0)
      (v 0 / v 1) c₀
      (by
        apply mul_right_cancel₀ hv1
        linear_combination h1 + residueSeven a (M 1 0) * hr)
      (by
        apply mul_right_cancel₀ hv1
        linear_combination h0 + (residueSeven a (M 0 0) - c₀) * hr)
      (by rwa [add_comm])
    refine ⟨![x, 1], c, ?_, hc, ⟨0, 1, by simp⟩, (v 1)⁻¹, inv_ne_zero hv1, ?_⟩
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp
        linear_combination e₂
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp
        linear_combination e₁
    · intro i
      fin_cases i
      · simp [hx, div_eq_inv_mul]
      · simp [inv_mul_cancel₀ hv1]
  · have hr : v 1 / v 0 * v 0 = v 1 := div_mul_cancel₀ _ hv0
    obtain ⟨x, c, hx, hc, e₁, e₂⟩ := exists_root_eigen_chart a (M 0 0) (M 0 1) (M 1 0) (M 1 1)
      (v 1 / v 0) c₀
      (by
        apply mul_right_cancel₀ hv0
        linear_combination h0 + residueSeven a (M 0 1) * hr)
      (by
        apply mul_right_cancel₀ hv0
        linear_combination h1 + (residueSeven a (M 1 1) - c₀) * hr)
      hs
    refine ⟨![1, x], c, ?_, hc, ⟨1, 0, by simp⟩, (v 0)⁻¹, inv_ne_zero hv0, ?_⟩
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp
        linear_combination e₁
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        simp
        linear_combination e₂
    · intro i
      fin_cases i
      · simp [inv_mul_cancel₀ hv0]
      · simp [hx, div_eq_inv_mul]

/-- In a window of graded pieces of one size 49 with 2 p ≤ q, the Borel line ξ of the window lifts
to an exact eigenvector of an element of H of level p: there are t in H with t - 1 = 7 ^ p Y, a
vector u over ℤ / 7 ^ (a + 1) with a unimodular coordinate and residue a nonzero multiple of ξ, and
c with nonzero residue such that t u = (1 + 7 ^ p c) u. -/
theorem exists_toral_eigenline_of_gradedPiece_window (a p q : ℕ) (hp : 1 ≤ p) (hpq : 2 * p ≤ q)
    (hqa : q < a + 1) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (W : Set (Matrix (Fin 2) (Fin 2) (ZMod 7)))
    (hW : ∀ j, p ≤ j → j ≤ q → gradedPiece a j H = W) (hcard : Nat.card W = 49) :
    ∃ v : Fin 2 → ZMod 7, v ≠ 0 ∧
      (∀ X, X ∈ W ↔ X.trace = 0 ∧ ∃ c : ZMod 7, X *ᵥ v = c • v) ∧
      (∀ h ∈ H, ∃ μ : ZMod 7,
        (Matrix.SpecialLinearGroup.map (residueSeven a) h :
          Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ v = μ • v) ∧
      ∃ t ∈ H, (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))),
          (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 =
            (7 : ZMod (7 ^ (a + 1))) ^ p • Y) ∧
        ∃ u : Fin 2 → ZMod (7 ^ (a + 1)), (∃ x y, x * u 0 + y * u 1 = 1) ∧
          (∃ s : ZMod 7, s ≠ 0 ∧ ∀ i, residueSeven a (u i) = s * v i) ∧
          ∃ c : ZMod (7 ^ (a + 1)), residueSeven a c ≠ 0 ∧
            (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) *ᵥ u =
              (1 + (7 : ZMod (7 ^ (a + 1))) ^ p * c) • u := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨v, hv0, hiff, ⟨X, hXW, c₀, hc₀, hXv⟩, hfix⟩ :=
    exists_borel_line_of_gradedPiece_window a p q hp hpq hqa H W hW hcard
  have hpa : p < a + 1 := by omega
  have hXp : X ∈ gradedPiece a p H := by
    rw [hW p le_rfl (by omega)]
    exact hXW
  obtain ⟨t, htH, htK, hdig⟩ := (mem_gradedPiece_iff a p hpa.le H X).mp hXp
  obtain ⟨Y, hY⟩ := (mem_congruenceKernel_iff a p hpa.le t).mp htK
  have hYX : (residueSeven a).mapMatrix Y = X := by
    rw [← hdig]
    exact (levelDigit_eq_of_sub_one_eq a p hpa t Y hY).symm
  have htr : X.trace = 0 := ((hiff X).mp hXW).1
  have h2 : (2 : ZMod 7) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod 7) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    norm_num at h'
  obtain ⟨u, c, hu, hc, hxy, hs⟩ := exists_eigenvector_lift a Y v c₀ hv0
    (by rw [hYX]; exact hXv)
    (by
      rw [hYX, htr]
      intro h
      exact hc₀ ((mul_eq_zero.mp h.symm).resolve_left h2))
  refine ⟨v, hv0, hiff, hfix, t, htH, ⟨Y, hY⟩, u, hxy, hs, c, by rw [hc]; exact hc₀, ?_⟩
  rw [sub_eq_iff_eq_add'.mp hY, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    hu, smul_smul, add_smul, one_smul]

end EigenlineLift

end ZarembaSeven
