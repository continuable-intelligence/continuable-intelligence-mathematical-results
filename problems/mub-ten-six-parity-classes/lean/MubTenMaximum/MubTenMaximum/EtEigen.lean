import MubTenMaximum.EtTriple

set_option autoImplicit false

/-!
# Flat eigenvectors of a conference matrix

For an integer conference matrix `C` of order `n` (`C C = (n - 1) 1`) the Turyn
basis `turyn C = (C + i 1)/√n` acts on an eigenvector `C u = a u` (`a` real, `a² = n - 1`) by the
scalar `(a - i)/√n` of modulus one.

* `turynH_mulVec`: `(turyn C)ᴴ u = (C u - i u)/√n`.
* `flat_turyn_of_eigen`: for such `u`, `|((turyn C)ᴴ u)_j| = |u_j|` for every `j`; so every
  flat eigenvector of `C` is flat to `turyn C`, and a unitary whose columns are flat eigenvectors is
  unbiased to `1` and to `turyn C` (`unbiased_of_eigen_columns`).
* `eigen_orth`: eigenvectors of the real symmetric `C` with distinct eigenvalues are orthogonal.
* `not_unbiased_of_opposite_eigen`: two bases, a column of the first in `ker (C - a)` and a
  column of the second in `ker (C - b)`, `a ≠ b`, are not mutually unbiased. At `d = 10`
  (`paley9`, `a = 3`, `b = -3`): in an MU quadruple `(1, turynTen, H₂, H₃)` no column of `H₂`
  lies in `E₊` while a column of `H₃` lies in `E₋`.
* `no_eigen_column_of_two_sided`: if `H₂` has eigen columns in `E₊` and in `E₋`, a basis unbiased to
  `H₂` has no eigen column (`two_sided_hyps_witness`: the hypotheses hold together).
* `paley9_vPlus`, `paley9_vMinus`: the `±1` vectors `v± = etA 1 ± etB 1` satisfy `C v± = ±3 v±` (the
  columns `r = 0` of the basis of `et_exists`); `eigen_hyps_witness`, `opposite_eigen_hyps_witness`:
  the hypotheses of the laws are satisfiable (checks, not used in any proof).

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-- The conference matrix over `ℂ`. -/
noncomputable abbrev confC {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  C.map (Int.castRingHom ℂ)

theorem turynH_mulVec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    (u : Fin n → ℂ) :
    (turyn C)ᴴ *ᵥ u = ((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • (confC C *ᵥ u - I • u) := by
  funext j
  have hs : ∀ x, C x j = C j x := fun x => by
    have := congrFun (congrFun hC.symm j) x
    rwa [transpose_apply] at this
  simp only [mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [show I * u j = ∑ x, (if j = x then I else 0) * u x by simp [ite_mul],
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply, turyn, Matrix.smul_apply, smul_eq_mul, map_apply, turynG_apply, hs x]
  by_cases h : x = j
  · subst h
    simp [gaussI, star_mul', Complex.conj_ofReal, GaussianInt.toComplex_def']
    ring
  · simp [h, Ne.symm h, star_mul', Complex.conj_ofReal]
    ring

/-- On an eigenvector `C u = a u`, `a² = n - 1`, the Turyn basis keeps every modulus. -/
theorem flat_turyn_of_eigen {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) {u : Fin n → ℂ} (hu : confC C *ᵥ u = (a : ℂ) • u)
    (j : Fin n) : ‖((turyn C)ᴴ *ᵥ u) j‖ ^ 2 = ‖u j‖ ^ 2 := by
  have hn : (0 : ℝ) < n := by nlinarith [sq_nonneg a]
  rw [turynH_mulVec hC, hu]
  have e : ((((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • ((a : ℂ) • u - I • u)) j) =
      ((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * ((a : ℂ) - I) * u j := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.sq_norm (_ - I)]
  have h2 : normSq ((a : ℂ) - I) = (n : ℝ) := by
    rw [normSq_apply]
    simp
    nlinarith [ha]
  rw [h2, inv_mul_cancel₀ hn.ne', one_mul]

/-- A unitary whose columns are flat eigenvectors of `C` (eigenvalues with square `n - 1`) is
unbiased to the standard basis and to `turyn C`. -/
theorem unbiased_of_eigen_columns {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {K : Matrix (Fin n) (Fin n) ℂ} (a : Fin n → ℝ) (ha : ∀ k, a k ^ 2 = (n : ℝ) - 1)
    (hK : ∀ k, confC C *ᵥ (fun x => K x k) = (a k : ℂ) • (fun x => K x k))
    (hflat : ∀ x k, ‖K x k‖ ^ 2 = (n : ℝ)⁻¹) :
    Unbiased 1 K ∧ Unbiased (turyn C) K := by
  refine ⟨fun i k => by rw [conjTranspose_one, Matrix.one_mul]; exact hflat i k, fun j k => ?_⟩
  have h := flat_turyn_of_eigen hC (ha k) (hK k) j
  rw [← hflat j k, ← h, mul_apply]
  rfl

theorem confC_conjTranspose {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) :
    (confC C)ᴴ = confC C := by
  refine Matrix.ext fun x y => ?_
  have hs : C y x = C x y := by
    have := congrFun (congrFun hC.symm x) y
    rwa [transpose_apply] at this
  simp [conjTranspose_apply, hs]

/-- Eigenvectors of the real symmetric `C` with distinct real eigenvalues are orthogonal. -/
theorem eigen_orth {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C) {a b : ℝ}
    (hab : a ≠ b) {u v : Fin n → ℂ} (hu : confC C *ᵥ u = (a : ℂ) • u)
    (hv : confC C *ᵥ v = (b : ℂ) • v) : star u ⬝ᵥ v = 0 := by
  have h1 : star u ⬝ᵥ (confC C *ᵥ v) = (b : ℂ) * (star u ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have h2 : star u ⬝ᵥ (confC C *ᵥ v) = (a : ℂ) * (star u ⬝ᵥ v) := by
    rw [dotProduct_mulVec, ← confC_conjTranspose hC, ← star_mulVec, hu,
      star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  have h3 : ((a : ℂ) - b) * (star u ⬝ᵥ v) = 0 := by rw [sub_mul, ← h2, ← h1, sub_self]
  have hne : (a : ℂ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  exact (mul_eq_zero.1 h3).resolve_left hne

/-- A column of `H₂` in `ker (C - a)` and a column of `H₃` in `ker (C - b)`, `a ≠ b`:
the bases are not mutually unbiased. -/
theorem not_unbiased_of_opposite_eigen {n : ℕ} (hn : 0 < n) {C : Matrix (Fin n) (Fin n) ℤ}
    (hC : IsConference C) {a b : ℝ} (hab : a ≠ b) {H₂ H₃ : Matrix (Fin n) (Fin n) ℂ} (k l : Fin n)
    (h₂ : confC C *ᵥ (fun x => H₂ x k) = (a : ℂ) • (fun x => H₂ x k))
    (h₃ : confC C *ᵥ (fun x => H₃ x l) = (b : ℂ) • (fun x => H₃ x l)) :
    ¬ Unbiased H₂ H₃ := by
  intro h
  have h0 : (H₂ᴴ * H₃) k l = 0 := by
    rw [mul_apply]
    exact eigen_orth hC hab h₂ h₃
  have := h k l
  rw [h0, norm_zero, zero_pow two_ne_zero] at this
  exact (inv_pos.2 (Nat.cast_pos.2 hn)).ne' this.symm

/-- The `±1` vector `v₊ = etA 1 + etB 1`. -/
def vPlus : Fin 10 → ℤ := ![1, 1, 1, 1, -1, -1, -1, 1, 1, 1]

/-- The `±1` vector `v₋ = etA 1 - etB 1`. -/
def vMinus : Fin 10 → ℤ := ![1, 1, -1, -1, -1, 1, -1, -1, -1, 1]

theorem paley9_vPlus_int : paley9 *ᵥ vPlus = (3 : ℤ) • vPlus := by
  funext j
  fin_cases j <;> rfl

theorem paley9_vMinus_int : paley9 *ᵥ vMinus = (-3 : ℤ) • vMinus := by
  funext j
  fin_cases j <;> rfl

theorem confC_mulVec_cast {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    confC C *ᵥ (fun x => (v x : ℂ)) = fun x => ((C *ᵥ v) x : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

theorem paley9_vPlus : confC paley9 *ᵥ (fun x => (vPlus x : ℂ)) =
    ((3 : ℝ) : ℂ) • (fun x => (vPlus x : ℂ)) := by
  rw [confC_mulVec_cast, paley9_vPlus_int]
  funext j
  simp

theorem paley9_vMinus : confC paley9 *ᵥ (fun x => (vMinus x : ℂ)) =
    ((-3 : ℝ) : ℂ) • (fun x => (vMinus x : ℂ)) := by
  rw [confC_mulVec_cast, paley9_vMinus_int]
  funext j
  simp

theorem vPlus_eq : (fun x => (vPlus x : ℂ)) = etA 1 + etB 1 := by
  funext j
  fin_cases j <;> norm_num [vPlus, etA, etB]

theorem vMinus_eq : (fun x => (vMinus x : ℂ)) = etA 1 - etB 1 := by
  funext j
  fin_cases j <;> norm_num [vMinus, etA, etB]

/-- A check, not used in any proof: the hypotheses of
`flat_turyn_of_eigen` are satisfiable at `paley9`, `a = 3`, `u = v₊`, and at `a = -3`, `u = v₋`. -/
theorem eigen_hyps_witness : IsConference paley9 ∧ (3 : ℝ) ^ 2 = ((10 : ℕ) : ℝ) - 1 ∧
    (-3 : ℝ) ^ 2 = ((10 : ℕ) : ℝ) - 1 ∧
    confC paley9 *ᵥ (fun x => (vPlus x : ℂ)) = ((3 : ℝ) : ℂ) • (fun x => (vPlus x : ℂ)) ∧
    confC paley9 *ᵥ (fun x => (vMinus x : ℂ)) = ((-3 : ℝ) : ℂ) • (fun x => (vMinus x : ℂ)) :=
  ⟨paley9_isConference, by norm_num, by norm_num, paley9_vPlus, paley9_vMinus⟩

/-- A check, not used in any proof: the hypotheses of `not_unbiased_of_opposite_eigen` at `d = 10`
are satisfiable (`H₂ = H₃` with column `0` equal to `v₊` and the other columns `v₋`). -/
theorem opposite_eigen_hyps_witness : ∃ H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ,
    confC paley9 *ᵥ (fun x => H₂ x 0) = ((3 : ℝ) : ℂ) • (fun x => H₂ x 0) ∧
    confC paley9 *ᵥ (fun x => H₃ x 1) = ((-3 : ℝ) : ℂ) • (fun x => H₃ x 1) := by
  let H : Matrix (Fin 10) (Fin 10) ℂ :=
    Matrix.of fun x k => if k = 0 then (vPlus x : ℂ) else (vMinus x : ℂ)
  refine ⟨H, H, ?_, ?_⟩
  · simpa [H] using paley9_vPlus
  · simpa [H] using paley9_vMinus

/-- The eigen stratum (`d = 10`): in a quadruple `(1, turynTen, H₂, H₃)` a column of
`H₂` in `E₊ = ker (C - 3)` and a column of `H₃` in `E₋ = ker (C + 3)` exclude `Unbiased H₂ H₃`. -/
theorem noTuryn4_eigen {H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ} (k l : Fin 10)
    (h₂ : confC paley9 *ᵥ (fun x => H₂ x k) = ((3 : ℝ) : ℂ) • (fun x => H₂ x k))
    (h₃ : confC paley9 *ᵥ (fun x => H₃ x l) = ((-3 : ℝ) : ℂ) • (fun x => H₃ x l)) :
    ¬ Unbiased H₂ H₃ :=
  not_unbiased_of_opposite_eigen (by norm_num) paley9_isConference (by norm_num) k l h₂ h₃

/-- On the stratum where `H₂` has eigen columns on both sides (`E₊` and `E₋`), a basis `H₃` unbiased
to `H₂` has no column in `E₊` and none in `E₋` (`not_unbiased_of_opposite_eigen` twice). -/
theorem no_eigen_column_of_two_sided {H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ} (k k' : Fin 10)
    (hk : confC paley9 *ᵥ (fun x => H₂ x k) = ((3 : ℝ) : ℂ) • (fun x => H₂ x k))
    (hk' : confC paley9 *ᵥ (fun x => H₂ x k') = ((-3 : ℝ) : ℂ) • (fun x => H₂ x k'))
    (h : Unbiased H₂ H₃) (l : Fin 10) :
    confC paley9 *ᵥ (fun x => H₃ x l) ≠ ((3 : ℝ) : ℂ) • (fun x => H₃ x l) ∧
      confC paley9 *ᵥ (fun x => H₃ x l) ≠ ((-3 : ℝ) : ℂ) • (fun x => H₃ x l) :=
  ⟨fun hl => not_unbiased_of_opposite_eigen (by norm_num) paley9_isConference (by norm_num) k' l
      hk' hl h,
    fun hl => noTuryn4_eigen k l hk hl h⟩

/-- A check, not used in any proof: the hypotheses of `no_eigen_column_of_two_sided` hold together
(`H₂` with column `0` equal to `v₊` and the other columns `v₋`; `H₃` with every column
`e₀/√10`). -/
theorem two_sided_hyps_witness : ∃ H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ,
    confC paley9 *ᵥ (fun x => H₂ x 0) = ((3 : ℝ) : ℂ) • (fun x => H₂ x 0) ∧
    confC paley9 *ᵥ (fun x => H₂ x 1) = ((-3 : ℝ) : ℂ) • (fun x => H₂ x 1) ∧ Unbiased H₂ H₃ := by
  let H : Matrix (Fin 10) (Fin 10) ℂ :=
    Matrix.of fun x k => if k = 0 then (vPlus x : ℂ) else (vMinus x : ℂ)
  let E : Matrix (Fin 10) (Fin 10) ℂ := Matrix.of fun x _ => if x = 0 then etC else 0
  refine ⟨H, E, by simpa [H] using paley9_vPlus, by simpa [H] using paley9_vMinus, ?_⟩
  intro k l
  have hv : ∀ k : Fin 10, ‖H 0 k‖ = 1 := fun k => by
    by_cases hk : k = 0 <;> simp [H, hk, vPlus, vMinus]
  have he : (Hᴴ * E) k l = star (H 0 k) * etC := by
    rw [mul_apply, Finset.sum_eq_single 0]
    · simp [E, conjTranspose_apply]
    · intro b _ hb
      simp [E, hb]
    · simp
  rw [he, norm_mul, norm_star, hv, one_mul, Complex.sq_norm, etC_normSq]
  norm_num

end MubTenMaximum
