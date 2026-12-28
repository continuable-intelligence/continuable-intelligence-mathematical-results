import LiebThirringSum.LogDensityCurvature

/-!
# The current bound of the Pauli density on the line

For complex numbers `a_i, b_i` with real weights `ν_i` put `A = ∑ ν_i |a_i|²`,
`B = ∑ ν_i |b_i|²` and `S = ∑ ν_i ā_i b_i`.

* `lagrange_identity_weighted`: `A B - |S|² = (1/2) ∑_i ∑_j ν_i ν_j |a_i b_j - a_j b_i|²`;
* `sq_re_add_sq_abs_im_le`: for `ν_i ≥ 0`, `(∑ ν_i Re(ā_i b_i))² + (∑ ν_i |Im(ā_i b_i)|)² ≤ A B`.

For eigenfunctions `u_j'' = -(U + E_j) u_j` with real `U`, `E_j`, occupations `ν_j ≥ 0`,
`ρ = ∑ ν_j |u_j|²`, `τ = ∑ ν_j |u_j'|²` and the currents `Im(ū_j u_j')`:

* `current_hasDerivAt`, `current_const`: every current is constant on the line;
* `pauli_current_density`: `ρ'² + 4 J² ≤ 4 ρ τ` with `J = ∑ ν_j |Im(ū_j u_j')|`, so the
  Pauli density `τ - ρ'²/(4ρ)` is at least `J²/ρ`;
* `log_density_curvature_current`: for `U = a ρ^{2/3} - b`, `a = 5T/X` and one period,
  `(log ρ)'' ≥ 4 J²/ρ² - (4T/X) ρ^{2/3}`;
* `local_energy_density`: `∑ ν_j E_j |u_j|² = b ρ - (4T/X) ρ^{5/3} - ρ''/4`;
* `local_energy_window`: if every level lies in `[e₀, e₁]`, then
  `e₀ ρ ≤ b ρ - (4T/X) ρ^{5/3} - ρ''/4 ≤ e₁ ρ`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Lagrange's identity with real weights:
`A B - |S|² = (1/2) ∑_i ∑_j ν_i ν_j |a_i b_j - a_j b_i|²`. -/
theorem lagrange_identity_weighted {ι : Type*} (s : Finset ι) (ν : ι → ℝ) (a b : ι → ℂ) :
    (∑ i ∈ s, ν i * ‖a i‖ ^ 2) * (∑ i ∈ s, ν i * ‖b i‖ ^ 2)
      - ‖∑ i ∈ s, (ν i : ℂ) * (starRingEnd ℂ (a i) * b i)‖ ^ 2
      = (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * ‖a i * b j - a j * b i‖ ^ 2 := by
  set c : ι → ℂ := fun i ↦ starRingEnd ℂ (a i) * b i with hc
  have key : ∀ i j, ‖a i * b j - a j * b i‖ ^ 2
      = ‖a i‖ ^ 2 * ‖b j‖ ^ 2 + ‖a j‖ ^ 2 * ‖b i‖ ^ 2
        - 2 * (c i * starRingEnd ℂ (c j)).re := by
    intro i j
    simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, map_mul]
    ring
  have h1 : ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * (‖a i‖ ^ 2 * ‖b j‖ ^ 2)
      = (∑ i ∈ s, ν i * ‖a i‖ ^ 2) * (∑ i ∈ s, ν i * ‖b i‖ ^ 2) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * (‖a j‖ ^ 2 * ‖b i‖ ^ 2)
      = (∑ i ∈ s, ν i * ‖a i‖ ^ 2) * (∑ i ∈ s, ν i * ‖b i‖ ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * (c i * starRingEnd ℂ (c j)).re
      = ‖∑ i ∈ s, (ν i : ℂ) * c i‖ ^ 2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * ‖a i * b j - a j * b i‖ ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * (‖a i‖ ^ 2 * ‖b j‖ ^ 2)
        + ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * (‖a j‖ ^ 2 * ‖b i‖ ^ 2)
        - 2 * ∑ i ∈ s, ∑ j ∈ s, ν i * ν j * (c i * starRingEnd ℂ (c j)).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [key]
    ring
  rw [hsplit, h1, h2, h3]
  ring

/-- The current bound: for weights `ν_i ≥ 0`,
`(∑ ν_i Re(ā_i b_i))² + (∑ ν_i |Im(ā_i b_i)|)² ≤ (∑ ν_i |a_i|²) (∑ ν_i |b_i|²)`. -/
theorem sq_re_add_sq_abs_im_le {ι : Type*} (s : Finset ι) (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (a b : ι → ℂ) :
    (∑ i ∈ s, ν i * (starRingEnd ℂ (a i) * b i).re) ^ 2
      + (∑ i ∈ s, ν i * |(starRingEnd ℂ (a i) * b i).im|) ^ 2
      ≤ (∑ i ∈ s, ν i * ‖a i‖ ^ 2) * (∑ i ∈ s, ν i * ‖b i‖ ^ 2) := by
  set c : ι → ℂ := fun i ↦ starRingEnd ℂ (a i) * b i with hc
  set z : ι → ℂ := fun i ↦ ⟨ν i * (c i).re, ν i * |(c i).im|⟩ with hz
  have hnc : ∀ i, ‖c i‖ = ‖a i‖ * ‖b i‖ := fun i ↦ by
    rw [hc, norm_mul, Complex.norm_conj]
  have hzi : ∀ i, ‖z i‖ = ν i * (‖a i‖ * ‖b i‖) := by
    intro i
    have hsq : ‖z i‖ ^ 2 = (ν i * (‖a i‖ * ‖b i‖)) ^ 2 := by
      have e := Complex.sq_norm (c i)
      rw [Complex.normSq_apply, hnc] at e
      rw [Complex.sq_norm, Complex.normSq_apply, hz]
      simp only
      rw [mul_pow, e]
      have habs : |(c i).im| * |(c i).im| = (c i).im * (c i).im := abs_mul_abs_self _
      linear_combination (ν i) ^ 2 * habs
    exact (pow_left_inj₀ (norm_nonneg _)
      (mul_nonneg (hν i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) two_ne_zero).1 hsq
  have hsum : ‖∑ i ∈ s, z i‖ ^ 2
      = (∑ i ∈ s, ν i * (c i).re) ^ 2 + (∑ i ∈ s, ν i * |(c i).im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    ring
  have htri : ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ν i * (‖a i‖ * ‖b i‖)) ^ 2 := by
    have h := norm_sum_le s z
    rw [Finset.sum_congr rfl fun i _ ↦ hzi i] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hcs : (∑ i ∈ s, ν i * (‖a i‖ * ‖b i‖)) ^ 2
      ≤ (∑ i ∈ s, ν i * ‖a i‖ ^ 2) * ∑ i ∈ s, ν i * ‖b i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(ν i) * ‖a i‖)
      (fun i ↦ √(ν i) * ‖b i‖)
    have e1 : ∀ i, √(ν i) * ‖a i‖ * (√(ν i) * ‖b i‖) = ν i * (‖a i‖ * ‖b i‖) := by
      intro i
      rw [show √(ν i) * ‖a i‖ * (√(ν i) * ‖b i‖) = (√(ν i) * √(ν i)) * (‖a i‖ * ‖b i‖) by ring,
        Real.mul_self_sqrt (hν i)]
    have e2 : ∀ i (w : ℝ), (√(ν i) * w) ^ 2 = ν i * w ^ 2 := by
      intro i w
      rw [mul_pow, Real.sq_sqrt (hν i)]
    simp only [e1, e2] at h
    exact h
  rw [← hsum]
  exact htri.trans hcs

/-- Along a solution of `u'' = -q u` with real `q` the current `Im(ū u')` has derivative `0`. -/
theorem current_hasDerivAt (u u' : ℝ → ℂ) (q : ℝ) {x : ℝ}
    (hu : HasDerivAt u (u' x) x) (hu' : HasDerivAt u' ((-q) • u x) x) :
    HasDerivAt (fun y ↦ (starRingEnd ℂ (u y) * u' y).im) 0 x := by
  have hIu : HasDerivAt (fun y ↦ Complex.I * u y) (Complex.I * u' x) x := hu.const_mul _
  have h := HasDerivAt.inner ℝ hIu hu'
  have e : (fun y ↦ (starRingEnd ℂ (u y) * u' y).im)
      = fun y ↦ @inner ℝ ℂ _ (Complex.I * u y) (u' y) := by
    funext y
    rw [Complex.inner]
    simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [e]
  refine h.congr_deriv ?_
  rw [Complex.inner, Complex.inner]
  simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Along a solution of `u'' = -q u` on the whole line the current `Im(ū u')` is constant. -/
theorem current_const (u u' : ℝ → ℂ) (q : ℝ → ℝ) (hu : ∀ y, HasDerivAt u (u' y) y)
    (hu' : ∀ y, HasDerivAt u' ((-q y) • u y) y) (x y : ℝ) :
    (starRingEnd ℂ (u x) * u' x).im = (starRingEnd ℂ (u y) * u' y).im := by
  have hd : ∀ w, HasDerivAt (fun y ↦ (starRingEnd ℂ (u y) * u' y).im) 0 w :=
    fun w ↦ current_hasDerivAt u u' (q w) (hu w) (hu' w)
  exact is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt)
    (fun w ↦ (hd w).deriv) x y

/-- The Pauli density is bounded below by the currents: `ρ'² + 4 J² ≤ 4 ρ τ` with
`J = ∑ ν_j |Im(ū_j u_j')|`. -/
theorem pauli_current_density {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (ρ τ : ℝ → ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) {x : ℝ}
    (hu : ∀ j, HasDerivAt (u j) (u' j x) x) :
    deriv ρ x ^ 2 + 4 * (∑ j, ν j * |(starRingEnd ℂ (u j x) * u' j x).im|) ^ 2
      ≤ 4 * ρ x * τ x := by
  have hd : deriv ρ x = ∑ j, ν j * (2 * (starRingEnd ℂ (u j x) * u' j x).re) := by
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact (density_hasDerivAt u u' ν hu).deriv
  have e : ∑ j, ν j * (2 * (starRingEnd ℂ (u j x) * u' j x).re)
      = 2 * ∑ j, ν j * (starRingEnd ℂ (u j x) * u' j x).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h := sq_re_add_sq_abs_im_le Finset.univ ν hν (fun j ↦ u j x) (fun j ↦ u' j x)
  rw [hd, e, hρ, hτ]
  nlinarith [h]

/-- The curvature law with the current: for one period of a self-consistent density,
`(log ρ)'' ≥ 4 J²/ρ² - (4T/X) ρ^{2/3}` with `J = ∑ ν_j |Im(ū_j u_j')|`. -/
theorem log_density_curvature_current {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    4 * (∑ j, ν j * |(starRingEnd ℂ (u j x) * u' j x).im|) ^ 2 / ρ x ^ 2
      - 4 * T / X * ρ x ^ (2 / 3 : ℝ) ≤ deriv (deriv fun y ↦ Real.log (ρ y)) x := by
  have hlog : deriv (fun y ↦ Real.log (ρ y)) = fun y ↦ deriv ρ y / ρ y := by
    funext y
    have h := density_hasDerivAt u u' ν fun j ↦ hu j y
    have hd : HasDerivAt ρ (deriv ρ y) y := by
      rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
      exact h.differentiableAt.hasDerivAt
    exact (hd.log (hpos y).ne').deriv
  rw [hlog, (log_density_slope_hasDerivAt u u' ν E U ρ hρ hu hu' hpos x).deriv]
  have hp := local_pressure_power u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have h53 : ρ x ^ (5 / 3 : ℝ) = ρ x ^ (2 / 3 : ℝ) * ρ x := by
    rw [← Real.rpow_add_one (hpos x).ne']
    norm_num
  have hdd : deriv (deriv ρ) x = 4 * τ x - 4 * T / X * (ρ x ^ (2 / 3 : ℝ) * ρ x) := by
    rw [← h53]
    linear_combination (-2 : ℝ) * hp
  have hpc := pauli_current_density u u' ν hν ρ τ hρ hτ fun j ↦ hu j x
  have hρ2 : 0 < ρ x ^ 2 := pow_pos (hpos x) 2
  have e : ((4 * τ x - 4 * T / X * (ρ x ^ (2 / 3 : ℝ) * ρ x)) * ρ x - deriv ρ x * deriv ρ x)
      / ρ x ^ 2 = (4 * ρ x * τ x - deriv ρ x ^ 2) / ρ x ^ 2
        - 4 * T / X * ρ x ^ (2 / 3 : ℝ) := by
    have hρ0 : ρ x ≠ 0 := (hpos x).ne'
    field_simp
    ring
  rw [hdd, e]
  have hle : 4 * (∑ j, ν j * |(starRingEnd ℂ (u j x) * u' j x).im|) ^ 2 / ρ x ^ 2
      ≤ (4 * ρ x * τ x - deriv ρ x ^ 2) / ρ x ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) hρ2.le
  linarith

/-- The local energy of a self-consistent family:
`∑ ν_j E_j |u_j|² = b ρ - (4T/X) ρ^{5/3} - ρ''/4`. -/
theorem local_energy_density {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    ∑ j, ν j * (E j * ‖u j x‖ ^ 2)
      = b * ρ x - 4 * T / X * ρ x ^ (5 / 3 : ℝ) - deriv (deriv ρ) x / 4 := by
  have h2 := second_deriv_density u u' ν E U ρ τ hρ hτ hu hu' x
  have hp := local_pressure_power u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have h53 : ρ x ^ (5 / 3 : ℝ) = ρ x ^ (2 / 3 : ℝ) * ρ x := by
    rw [← Real.rpow_add_one (hpos x).ne']
    norm_num
  have hsplit : ∑ j, ν j * ((U x + E j) * ‖u j x‖ ^ 2)
      = (5 * T / X * ρ x ^ (2 / 3 : ℝ) - b) * ρ x + ∑ j, ν j * (E j * ‖u j x‖ ^ 2) := by
    rw [← ha, ← hU x, hρ x, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination (-1 : ℝ) * hsplit + (1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * hp
    + (5 * T / X) * h53

/-- The window law: if every level lies in `[e₀, e₁]` and the occupations are
nonnegative, then `e₀ ρ ≤ b ρ - (4T/X) ρ^{5/3} - ρ''/4 ≤ e₁ ρ`. -/
theorem local_energy_window {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X e₀ e₁ : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (hE : ∀ j, e₀ ≤ E j ∧ E j ≤ e₁) (x : ℝ) :
    e₀ * ρ x ≤ b * ρ x - 4 * T / X * ρ x ^ (5 / 3 : ℝ) - deriv (deriv ρ) x / 4
      ∧ b * ρ x - 4 * T / X * ρ x ^ (5 / 3 : ℝ) - deriv (deriv ρ) x / 4 ≤ e₁ * ρ x := by
  rw [← local_energy_density u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha hper x,
    hρ x, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun j _ ↦ by
      have h := mul_le_mul_of_nonneg_right (hE j).1 (mul_nonneg (hν j) (sq_nonneg ‖u j x‖))
      nlinarith [h]
  · exact Finset.sum_le_sum fun j _ ↦ by
      have h := mul_le_mul_of_nonneg_right (hE j).2 (mul_nonneg (hν j) (sq_nonneg ‖u j x‖))
      nlinarith [h]

end LiebThirringSum
