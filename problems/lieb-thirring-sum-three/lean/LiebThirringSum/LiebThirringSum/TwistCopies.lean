import LiebThirringSum.BlochJoint

/-!
# The Bloch form as the limit of many periods

The `2r + 1` twisted copies `(2r + 1)^{-1/2} e^{iθ_j x} u_a(x)`, `θ_j = 2π (j - r)/((2r + 1) n)`,
of a torus state of `n` periods form a torus state of `(2r + 1) n` periods with the same density
(`twistCopy_inner`, `twistCopy_density`): distinct twists are orthogonal because a shift by one
period multiplies `e^{2πi d x/(Mn)} f(x)` by `e^{2πi d/M} ≠ 1` (`integral_twist_eq_zero`). Their
kinetic energy per period is `(T_n + (π²/(3n²)) (1 - 1/(2r + 1)²) ∑ ν)/n` (`twistCopy_kinetic`):
the cross terms cancel since the offsets `j - r` sum to zero, and their squares sum to
`(2r + 1) r (r + 1)/3`. So the lattice term of `JointLattice` is the limit of torus states of
many periods, and `JointLattice φ ↔ JointLimit φ` for every `1`-periodic profile.

* `sum_centred`, `sum_centred_sq`, `integral_twist_eq_zero`, `integral_periods_complex`,
  `integral_periods_real`;
* `twistFreq`, `twistCopy`, `twistCopyDeriv` and their periodicity, norms and derivative;
* `twistCopy_inner`, `twistCopy_density`, `twistCopy_kinetic`;
* `jointLattice_of_jointLimit`, `jointLattice_iff_jointLimit`,
  `not_jointLimit_of_not_jointLattice`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- `∑_{i < M} i = M (M - 1)/2` in `ℝ`. -/
theorem sum_range_cast_id (M : ℕ) : ∑ i ∈ Finset.range M, (i : ℝ) = M * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{i < M} i² = (M - 1) M (2M - 1)/6` in `ℝ`. -/
theorem sum_range_cast_sq (M : ℕ) :
    ∑ i ∈ Finset.range M, (i : ℝ) ^ 2 = (M - 1) * M * (2 * M - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The centred offsets `j - r`, `j < 2r + 1`, sum to zero. -/
theorem sum_centred (r : ℕ) : ∑ j : Fin (2 * r + 1), ((j : ℝ) - r) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) - r), Finset.sum_sub_distrib,
    sum_range_cast_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- `∑_{j < 2r + 1} (j - r)² = (2r + 1) r (r + 1)/3`. -/
theorem sum_centred_sq (r : ℕ) :
    ∑ j : Fin (2 * r + 1), ((j : ℝ) - r) ^ 2 = (2 * r + 1) * r * (r + 1) / 3 := by
  have e : ∀ j : ℕ, ((j : ℝ) - r) ^ 2 = ((j : ℝ) ^ 2 - 2 * r * j) + r ^ 2 := fun j ↦ by ring
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) - r) ^ 2), Finset.sum_congr rfl fun j _ ↦ e j,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_cast_sq,
    sum_range_cast_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Distinct twists are orthogonal over `M` periods: for a continuous `n`-periodic `f` and an
integer `d` that `M` does not divide, `∫₀^{Mn} e^{2πi d x/(Mn)} f(x) dx = 0`. The shift by one
period multiplies the integrand by `ω = e^{2πi d/M} ≠ 1` and leaves the integral over a full
period `Mn` unchanged. -/
theorem integral_twist_eq_zero {n : ℝ} (hn : 0 < n) {M : ℕ} (hM : 0 < M) {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f n) {d : ℤ} (hd : ¬ (M : ℤ) ∣ d) :
    ∫ x in (0 : ℝ)..M * n,
      Complex.exp (((2 * π * d / (M * n) : ℝ) : ℂ) * x * Complex.I) * f x = 0 := by
  set κ : ℝ := 2 * π * d / (M * n) with hκ
  set g : ℝ → ℂ := fun x ↦ Complex.exp ((κ : ℂ) * x * Complex.I) * f x with hg
  set ω : ℂ := Complex.exp (((2 * π * d / M : ℝ) : ℂ) * Complex.I) with hω
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM0' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hshift : ∀ x, g (x + n) = ω * g x := by
    intro x
    simp only [hg, hω, hp x]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hκ]
    push_cast
    field_simp
    ring
  have hper : Function.Periodic g (M * n) := by
    intro x
    have hfx : f (x + M * n) = f x := (hp.nat_mul M) x
    simp only [hg, hfx]
    congr 1
    have e : (κ : ℂ) * ((x + M * n : ℝ) : ℂ) * Complex.I
        = (κ : ℂ) * x * Complex.I + (d : ℂ) * (2 * π * Complex.I) := by
      rw [hκ]
      push_cast
      field_simp
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have h1 : ∫ x in (0 : ℝ)..M * n, g (x + n) = ∫ x in (0 : ℝ)..M * n, g x := by
    rw [intervalIntegral.integral_comp_add_right g n, zero_add, add_comm (M * n) n,
      hper.intervalIntegral_add_eq n 0, zero_add]
  have h2 : ∫ x in (0 : ℝ)..M * n, g (x + n) = ω * ∫ x in (0 : ℝ)..M * n, g x := by
    simp only [hshift]
    exact intervalIntegral.integral_const_mul ω _
  have hω1 : ω ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
    have hk2 : ((2 * π * d / M : ℝ) : ℂ) = ((k * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]
      push_cast
      ring
    have hk3 := Complex.ofReal_injective hk2
    rw [div_eq_iff hM0] at hk3
    have hk' : (d : ℝ) = M * k := by
      have h2π : (2 * π : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2π
      linear_combination hk3
    exact hd ⟨k, by exact_mod_cast hk'⟩
  have h3 : (ω - 1) * ∫ x in (0 : ℝ)..M * n, g x = 0 := by
    rw [sub_mul, one_mul, ← h2, h1, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hω1)

/-- The integral of a continuous `n`-periodic function over `M` periods. -/
theorem integral_periods_complex {n : ℝ} (M : ℕ) {f : ℝ → ℂ} (hp : Function.Periodic f n)
    (hf : Continuous f) : ∫ x in (0 : ℝ)..M * n, f x = M * ∫ x in (0 : ℝ)..n, f x := by
  have h := hp.intervalIntegral_add_zsmul_eq (M : ℤ) 0 fun a b ↦ hf.intervalIntegrable a b
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h
  exact h

/-- The integral of an `n`-periodic function, integrable on every interval, over `M` periods. -/
theorem integral_periods_real {n : ℝ} (M : ℕ) {f : ℝ → ℝ} (hp : Function.Periodic f n)
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    ∫ x in (0 : ℝ)..M * n, f x = M * ∫ x in (0 : ℝ)..n, f x := by
  have h := hp.intervalIntegral_add_zsmul_eq (M : ℤ) 0 hi
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h
  exact h

/-- The square norm of a twisted derivative is integrable on every interval. -/
theorem intervalIntegrable_twist_sq {a b : ℝ} {u u' : ℝ → ℂ} (hu : Continuous u)
    (hi : IntervalIntegrable u' volume a b)
    (hi2 : IntervalIntegrable (fun x ↦ ‖u' x‖ ^ 2) volume a b) (θ : ℝ) :
    IntervalIntegrable (fun x ↦ ‖u' x + (θ : ℂ) * Complex.I * u x‖ ^ 2) volume a b := by
  have hc : IntervalIntegrable (fun x ↦ (u' x * starRingEnd ℂ (Complex.I * u x)).re)
      volume a b := by
    have h := hi.mul_continuousOn (g := fun x ↦ starRingEnd ℂ (Complex.I * u x))
      (by fun_prop : Continuous fun x ↦ starRingEnd ℂ (Complex.I * u x)).continuousOn
    exact ⟨h.1.re, h.2.re⟩
  have e : (fun x ↦ ‖u' x + (θ : ℂ) * Complex.I * u x‖ ^ 2)
      = fun x ↦ ‖u' x‖ ^ 2 + 2 * θ * (u' x * starRingEnd ℂ (Complex.I * u x)).re
        + θ ^ 2 * ‖u x‖ ^ 2 := funext fun x ↦ twist_norm_sq _ _ _
  rw [e]
  exact (hi2.add (hc.const_mul (2 * θ))).add (((hu.norm.pow 2).intervalIntegrable a b).const_mul _)

/-- `conj(c e^{iαx} z) · c e^{iβx} w = c² e^{i(β - α)x} conj(z) w` for real `c, α, β, x`. -/
theorem conj_twist_mul (c α β x : ℝ) (z w : ℂ) :
    starRingEnd ℂ ((c : ℂ) * (Complex.exp ((α : ℂ) * x * Complex.I) * z))
        * ((c : ℂ) * (Complex.exp ((β : ℂ) * x * Complex.I) * w))
      = ((c ^ 2 : ℝ) : ℂ) * (Complex.exp (((β - α : ℝ) : ℂ) * x * Complex.I)
        * (starRingEnd ℂ z * w)) := by
  have h1 : starRingEnd ℂ (Complex.exp ((α : ℂ) * x * Complex.I))
      = Complex.exp (-((α : ℂ) * x * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  have h2 : Complex.exp (-((α : ℂ) * x * Complex.I)) * Complex.exp ((β : ℂ) * x * Complex.I)
      = Complex.exp (((β - α : ℝ) : ℂ) * x * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [map_mul, map_mul, Complex.conj_ofReal, h1, ← h2]
  push_cast
  ring

/-- The twist frequency of the copy `j` among `2r + 1` copies of a torus state of `n` periods:
`θ_j = 2π (j - r)/((2r + 1) n)`. -/
noncomputable def twistFreq (r : ℕ) (n : ℝ) (j : Fin (2 * r + 1)) : ℝ :=
  2 * π * ((j : ℝ) - r) / ((2 * r + 1) * n)

/-- The normalised twisted copy `(2r + 1)^{-1/2} e^{iθ_j x} u_a(x)` of a torus state. -/
noncomputable def twistCopy (r : ℕ) (n : ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (p : Fin m × Fin (2 * r + 1)) (x : ℝ) : ℂ :=
  (((Real.sqrt (2 * r + 1))⁻¹ : ℝ) : ℂ)
    * (Complex.exp ((twistFreq r n p.2 : ℂ) * x * Complex.I) * u p.1 x)

/-- The derivative `(2r + 1)^{-1/2} e^{iθ_j x} (u_a' + iθ_j u_a)` of a twisted copy. -/
noncomputable def twistCopyDeriv (r : ℕ) (n : ℝ) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (p : Fin m × Fin (2 * r + 1)) (x : ℝ) : ℂ :=
  (((Real.sqrt (2 * r + 1))⁻¹ : ℝ) : ℂ)
    * (Complex.exp ((twistFreq r n p.2 : ℂ) * x * Complex.I)
      * (u' p.1 x + (twistFreq r n p.2 : ℂ) * Complex.I * u p.1 x))

/-- `((√(2r + 1))⁻¹)² = (2r + 1)⁻¹`. -/
theorem sqrt_inv_sq (r : ℕ) : ((Real.sqrt (2 * r + 1))⁻¹) ^ 2 = (2 * (r : ℝ) + 1)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

/-- The twist of a copy is periodic over `2r + 1` periods. -/
theorem twist_exp_periodic (r : ℕ) {n : ℝ} (hn : 0 < n) (j : Fin (2 * r + 1)) (x : ℝ) :
    Complex.exp ((twistFreq r n j : ℂ) * ((x + (2 * r + 1) * n : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((twistFreq r n j : ℂ) * x * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM0 : (2 * (r : ℂ) + 1) ≠ 0 := by
    have : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have e : (twistFreq r n j : ℂ) * ((x + (2 * r + 1) * n : ℝ) : ℂ) * Complex.I
      = (twistFreq r n j : ℂ) * x * Complex.I
        + (((j : ℤ) - r : ℤ) : ℂ) * (2 * π * Complex.I) := by
    unfold twistFreq
    push_cast
    field_simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A twisted copy is periodic over `2r + 1` periods. -/
theorem twistCopy_periodic (r : ℕ) {n : ℝ} (hn : 0 < n) {m : ℕ} {u : Fin m → ℝ → ℂ}
    (hup : ∀ a, Function.Periodic (u a) n) (p : Fin m × Fin (2 * r + 1)) :
    Function.Periodic (twistCopy r n u p) ((2 * r + 1) * n) := by
  intro x
  have hu : u p.1 (x + (2 * r + 1) * n) = u p.1 x := by
    have h := (hup p.1).nat_mul (2 * r + 1) x
    push_cast at h
    exact h
  simp only [twistCopy, hu, twist_exp_periodic r hn p.2 x]

/-- The derivative of a twisted copy is periodic over `2r + 1` periods. -/
theorem twistCopyDeriv_periodic (r : ℕ) {n : ℝ} (hn : 0 < n) {m : ℕ} {u u' : Fin m → ℝ → ℂ}
    (hup : ∀ a, Function.Periodic (u a) n) (hu'p : ∀ a, Function.Periodic (u' a) n)
    (p : Fin m × Fin (2 * r + 1)) :
    Function.Periodic (twistCopyDeriv r n u u' p) ((2 * r + 1) * n) := by
  intro x
  have hu : u p.1 (x + (2 * r + 1) * n) = u p.1 x := by
    have h := (hup p.1).nat_mul (2 * r + 1) x
    push_cast at h
    exact h
  have hu' : u' p.1 (x + (2 * r + 1) * n) = u' p.1 x := by
    have h := (hu'p p.1).nat_mul (2 * r + 1) x
    push_cast at h
    exact h
  simp only [twistCopyDeriv, hu, hu', twist_exp_periodic r hn p.2 x]

/-- `‖v_{a,j}‖² = ‖u_a‖²/(2r + 1)`. -/
theorem norm_twistCopy_sq (r : ℕ) (n : ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (p : Fin m × Fin (2 * r + 1)) (x : ℝ) :
    ‖twistCopy r n u p x‖ ^ 2 = (2 * (r : ℝ) + 1)⁻¹ * ‖u p.1 x‖ ^ 2 := by
  rw [twistCopy, norm_mul, twist_norm, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sqrt_inv_sq]

/-- `‖v_{a,j}'‖² = ‖u_a' + iθ_j u_a‖²/(2r + 1)`. -/
theorem norm_twistCopyDeriv_sq (r : ℕ) (n : ℝ) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (p : Fin m × Fin (2 * r + 1)) (x : ℝ) :
    ‖twistCopyDeriv r n u u' p x‖ ^ 2
      = (2 * (r : ℝ) + 1)⁻¹ * ‖u' p.1 x + (twistFreq r n p.2 : ℂ) * Complex.I * u p.1 x‖ ^ 2 := by
  rw [twistCopyDeriv, norm_mul, twist_norm, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sqrt_inv_sq]

/-- A twisted copy has the derivative `twistCopyDeriv` off the exceptional set. -/
theorem twistCopy_hasDerivAt (r : ℕ) (n : ℝ) {m : ℕ} {u u' : Fin m → ℝ → ℂ} {S : Set ℝ}
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) (p : Fin m × Fin (2 * r + 1)) :
    ∀ x ∉ S, HasDerivAt (twistCopy r n u p) (twistCopyDeriv r n u u' p x) x := fun x hx ↦
  (twist_hasDerivAt (twistFreq r n p.2) (hd p.1 x hx)).const_mul _

/-- Distinct twisted copies are orthogonal and each copy has norm one over `2r + 1` periods. -/
theorem twistCopy_inner (r : ℕ) {n : ℝ} (hn : 0 < n) {m : ℕ} {u : Fin m → ℝ → ℂ}
    (hu : ∀ j, Continuous (u j)) (hup : ∀ a, Function.Periodic (u a) n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (p q : Fin m × Fin (2 * r + 1)) :
    ∫ x in (0 : ℝ)..(2 * r + 1) * n, starRingEnd ℂ (twistCopy r n u p x) * twistCopy r n u q x
      = if p = q then 1 else 0 := by
  have hpt : ∀ x, starRingEnd ℂ (twistCopy r n u p x) * twistCopy r n u q x
      = (((2 * (r : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (Complex.exp
        (((twistFreq r n q.2 - twistFreq r n p.2 : ℝ) : ℂ) * x * Complex.I)
          * (starRingEnd ℂ (u p.1 x) * u q.1 x)) := by
    intro x
    rw [twistCopy, twistCopy, conj_twist_mul, sqrt_inv_sq]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hf : Continuous fun x ↦ starRingEnd ℂ (u p.1 x) * u q.1 x := by
    have := hu p.1
    have := hu q.1
    fun_prop
  have hfp : Function.Periodic (fun x ↦ starRingEnd ℂ (u p.1 x) * u q.1 x) n := fun x ↦ by
    simp only [hup p.1 x, hup q.1 x]
  have hMc : (2 * (r : ℂ) + 1) ≠ 0 := by
    have : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    exact_mod_cast this
  by_cases hj : p.2 = q.2
  · have e0 : twistFreq r n q.2 - twistFreq r n p.2 = 0 := by rw [hj, sub_self]
    simp only [e0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    have h := integral_periods_complex (2 * r + 1) hfp hf
    push_cast at h
    rw [h, horth]
    have hpq : p = q ↔ p.1 = q.1 := by
      constructor
      · intro h
        rw [h]
      · intro h
        exact Prod.ext h hj
    by_cases ha : p.1 = q.1
    · rw [if_pos ha, if_pos (hpq.2 ha), mul_one]
      push_cast
      exact inv_mul_cancel₀ hMc
    · simp only [ha, if_false, show ¬ p = q from fun h ↦ ha (hpq.1 h)]
      simp
  · set d : ℤ := (q.2 : ℤ) - (p.2 : ℤ) with hd
    have hdiff : twistFreq r n q.2 - twistFreq r n p.2
        = 2 * π * d / (((2 * r + 1 : ℕ) : ℝ) * n) := by
      unfold twistFreq
      rw [hd]
      push_cast
      field_simp
      ring
    have hnd : ¬ ((2 * r + 1 : ℕ) : ℤ) ∣ d := by
      intro hdv
      have hlt : |d| < ((2 * r + 1 : ℕ) : ℤ) := by
        rw [hd, abs_lt]
        constructor <;> push_cast <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hdv hlt
      apply hj
      ext
      omega
    have h := integral_twist_eq_zero hn (M := 2 * r + 1) (by omega) hf hfp hnd
    rw [hdiff]
    have hcast : (((2 * r + 1 : ℕ) : ℝ) * n) = (2 * r + 1) * n := by push_cast; ring
    rw [← hcast, h, mul_zero, if_neg fun h ↦ hj (by rw [h])]

/-- The density of the twisted copies is the density of the state. -/
theorem twistCopy_density (r : ℕ) (n : ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ) (ν : Fin m → ℝ) (x : ℝ) :
    ∑ p : Fin m × Fin (2 * r + 1), ν p.1 * ‖twistCopy r n u p x‖ ^ 2 = ∑ a, ν a * ‖u a x‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [norm_twistCopy_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hM : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The kinetic energy of the twisted copies over `M = 2r + 1` periods:
`∑ ν ∫₀^{Mn} ‖v'‖² = M (T_n + (π²/(3n²)) (1 - 1/M²) ∑ ν)`. -/
theorem twistCopy_kinetic (r : ℕ) {n : ℝ} (hn : 0 < n) {m : ℕ} {u u' : Fin m → ℝ → ℂ}
    (hu : ∀ j, Continuous (u j)) (hup : ∀ a, Function.Periodic (u a) n)
    (hu'p : ∀ a, Function.Periodic (u' a) n)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) :
    ∑ p : Fin m × Fin (2 * r + 1),
        ν p.1 * ∫ x in (0 : ℝ)..(2 * r + 1) * n, ‖twistCopyDeriv r n u u' p x‖ ^ 2
      = (2 * r + 1) * ((∑ a, ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + π ^ 2 / (3 * n ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a) := by
  have hM : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hn0 : n ≠ 0 := hn.ne'
  have hcopy : ∀ p : Fin m × Fin (2 * r + 1),
      ∫ x in (0 : ℝ)..(2 * r + 1) * n, ‖twistCopyDeriv r n u u' p x‖ ^ 2
        = (∫ x in (0 : ℝ)..n, ‖u' p.1 x‖ ^ 2)
          + 2 * twistFreq r n p.2
            * (∫ x in (0 : ℝ)..n, (u' p.1 x * starRingEnd ℂ (Complex.I * u p.1 x)).re)
          + twistFreq r n p.2 ^ 2 := by
    intro p
    simp_rw [norm_twistCopyDeriv_sq]
    rw [intervalIntegral.integral_const_mul]
    have hper : Function.Periodic
        (fun x ↦ ‖u' p.1 x + (twistFreq r n p.2 : ℂ) * Complex.I * u p.1 x‖ ^ 2) n := fun x ↦ by
      simp only [hup p.1 x, hu'p p.1 x]
    have h := integral_periods_real (2 * r + 1) hper fun a b ↦
      intervalIntegrable_twist_sq (hu p.1) (hi p.1 a b) (hi2 p.1 a b) _
    push_cast at h
    rw [h, twist_kinetic (hu p.1) (hi p.1 0 n) (hi2 p.1 0 n), integral_norm_sq_eq_one u horth]
    field_simp
  have hθ : ∀ j : Fin (2 * r + 1), twistFreq r n j = 2 * π / ((2 * r + 1) * n) * ((j : ℝ) - r) :=
    fun j ↦ by unfold twistFreq; ring
  have hs1 : ∑ j : Fin (2 * r + 1), twistFreq r n j = 0 := by
    simp_rw [hθ]
    rw [← Finset.mul_sum, sum_centred, mul_zero]
  have hs2 : ∑ j : Fin (2 * r + 1), twistFreq r n j ^ 2
      = (2 * π / ((2 * r + 1) * n)) ^ 2 * ((2 * r + 1) * r * (r + 1) / 3) := by
    simp_rw [hθ, mul_pow]
    rw [← Finset.mul_sum, sum_centred_sq]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : Fin m, ∑ j : Fin (2 * r + 1),
      ν (a, j).1 * ∫ x in (0 : ℝ)..(2 * r + 1) * n, ‖twistCopyDeriv r n u u' (a, j) x‖ ^ 2
        = ν a * ((2 * r + 1) * (∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
          + (2 * π / ((2 * r + 1) * n)) ^ 2 * ((2 * r + 1) * r * (r + 1) / 3)) := by
    intro a
    simp only [hcopy]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hs1, hs2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a]
  rw [Finset.sum_congr rfl fun a _ ↦ (show ν a * ((2 * r + 1) * (∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
      + (2 * π / ((2 * r + 1) * n)) ^ 2 * ((2 * r + 1) * r * (r + 1) / 3))
      = (2 * r + 1) * (ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + ν a * ((2 * π / ((2 * r + 1) * n)) ^ 2 * ((2 * r + 1) * r * (r + 1) / 3)) by ring)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp
  ring

/-- The Bloch form is the limit of many periods. If the defect of `JointAt φ` on the torus of
`n` periods vanishes as `n → ∞`, then `JointLattice φ`: the `2r + 1` twisted copies of a torus
state of `n` periods form a torus state of `(2r + 1) n` periods with the same density, whose
kinetic energy per period is that of the Bloch form with the lattice term multiplied by
`1 - 1/(2r + 1)²` (`twistCopy_kinetic`). -/
theorem jointLattice_of_jointLimit {φ : ℝ → ℝ} (h : JointLimit φ) : JointLattice φ := by
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := h ε hε
  set e : Fin m × Fin (2 * r + 1) ≃ Fin (m * (2 * r + 1)) := finProdFinEquiv with he
  set v : Fin (m * (2 * r + 1)) → ℝ → ℂ := fun i ↦ twistCopy r n u (e.symm i) with hv
  set v' : Fin (m * (2 * r + 1)) → ℝ → ℂ := fun i ↦ twistCopyDeriv r n u u' (e.symm i)
    with hv'
  set μ : Fin (m * (2 * r + 1)) → ℝ := fun i ↦ ν (e.symm i).1 with hμ
  have hN : r ≤ (2 * r + 1) * n :=
    le_trans (by omega : r ≤ 2 * r + 1) (Nat.le_mul_of_pos_right _ hn)
  have hpos : 0 < (2 * r + 1) * n := Nat.mul_pos (by omega) hn
  have hcast : (((2 * r + 1) * n : ℕ) : ℝ) = (2 * r + 1) * (n : ℝ) := by push_cast; ring
  have hcont : ∀ i, Continuous (v i) := fun i ↦ by
    have := hu (e.symm i).1
    change Continuous fun x ↦ twistCopy r n u (e.symm i) x
    simp only [twistCopy]
    fun_prop
  have hper : ∀ i, Function.Periodic (v i) (((2 * r + 1) * n : ℕ) : ℝ) := fun i ↦ by
    rw [hcast]
    exact twistCopy_periodic r hnR hup _
  have hper' : ∀ i, Function.Periodic (v' i) (((2 * r + 1) * n : ℕ) : ℝ) := fun i ↦ by
    rw [hcast]
    exact twistCopyDeriv_periodic r hnR hup hu'p _
  have hder : ∀ i, ∀ x ∉ S, HasDerivAt (v i) (v' i x) x := fun i ↦
    twistCopy_hasDerivAt r n hd (e.symm i)
  have hint : ∀ i a b, IntervalIntegrable (v' i) volume a b := by
    intro i a b
    have hc : Continuous fun x ↦
        (twistFreq r n (e.symm i).2 : ℂ) * Complex.I * u (e.symm i).1 x := by
      have := hu (e.symm i).1
      fun_prop
    have h1 := (hi (e.symm i).1 a b).add (hc.intervalIntegrable a b)
    have hexp : Continuous fun x : ℝ ↦
        Complex.exp ((twistFreq r n (e.symm i).2 : ℂ) * x * Complex.I) := by fun_prop
    exact (h1.continuousOn_mul hexp.continuousOn).const_mul _
  have hint2 : ∀ i a b, IntervalIntegrable (fun x ↦ ‖v' i x‖ ^ 2) volume a b := by
    intro i a b
    simp only [hv', norm_twistCopyDeriv_sq]
    exact (intervalIntegrable_twist_sq (hu _) (hi _ a b) (hi2 _ a b) _).const_mul _
  have horth' : ∀ i j, ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ),
      starRingEnd ℂ (v i x) * v j x = if i = j then 1 else 0 := by
    intro i j
    rw [hcast]
    simp only [hv]
    rw [twistCopy_inner r hnR hu hup horth]
    simp only [e.symm.injective.eq_iff]
  have hdens : ∀ x, ∑ i, μ i * ‖v i x‖ ^ 2 = φ x ^ 2 := by
    intro x
    rw [← hρ x, ← twistCopy_density r n u ν x]
    exact e.symm.sum_comp (fun p ↦ ν p.1 * ‖twistCopy r n u p x‖ ^ 2)
  have hkin : ∑ i, μ i * ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ), ‖v' i x‖ ^ 2
      = (2 * r + 1) * ((∑ a, ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a) := by
    rw [hcast, ← twistCopy_kinetic r hnR hu hup hu'p hi hi2 horth ν]
    exact e.symm.sum_comp (fun p ↦ ν p.1 * ∫ x in (0 : ℝ)..(2 * r + 1) * n,
      ‖twistCopyDeriv r n u u' p x‖ ^ 2)
  have key := hr ((2 * r + 1) * n) hN hpos (m * (2 * r + 1)) v v' S μ hS hcont hper hper' hder
    hint hint2 horth' (fun i ↦ hν0 _) (fun i ↦ hν1 _) hdens
  rw [hkin, hcast] at key
  have hM : (0 : ℝ) < 2 * r + 1 := by positivity
  have hsν : 0 ≤ ∑ a, ν a := Finset.sum_nonneg fun a _ ↦ hν0 a
  have hlat : π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a
      ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ a, ν a := by
    rw [show π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a
      = (1 - 1 / (2 * r + 1) ^ 2) * (π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ a, ν a) by ring]
    refine mul_le_of_le_one_left (by positivity) ?_
    have : (0 : ℝ) ≤ 1 / (2 * r + 1) ^ 2 := by positivity
    linarith
  have hle : (2 * r + 1) * ((∑ a, ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a)
        / ((2 * r + 1) * n)
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n := by
    rw [mul_div_mul_left _ _ hM.ne']
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have h3 : (0 : ℝ) ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle h3]

/-- For a `1`-periodic profile, the joint inequality in Bloch form is the joint inequality in the
limit of many periods. -/
theorem jointLattice_iff_jointLimit {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) :
    JointLattice φ ↔ JointLimit φ :=
  ⟨jointLimit_of_jointLattice hper, jointLattice_of_jointLimit⟩

/-- A defect of the Bloch form is carried by torus states of arbitrarily many periods with a
fixed margin: `¬ JointLattice φ → ¬ JointLimit φ`. -/
theorem not_jointLimit_of_not_jointLattice {φ : ℝ → ℝ} (h : ¬ JointLattice φ) :
    ¬ JointLimit φ :=
  fun h' ↦ h (jointLattice_of_jointLimit h')

end LiebThirringSum
