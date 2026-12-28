import LiebThirringSum.AngularPartition

/-!
# The variance of a square on the circle

For a continuously differentiable `2π`-periodic `h : ℝ → ℝ`, with the integrals over one period
`[0, 2π]`:

* `coefficient_derivative_two_pi`: the Fourier coefficients on `[0, 2π]` satisfy
  `c_n(h') = i n c_n(h)` for `n ≠ 0`;
* `wirtinger_circle`: `⟨h²⟩ - ⟨h⟩² ≤ ⟨h'²⟩` (Parseval);
* `sq_sub_average_le`: `(h x - ⟨h⟩)² ≤ (π/6) ∫₀^{2π} h'²` (the sawtooth kernel `u - π` and the
  Cauchy-Schwarz inequality);
* `var_sq_circle`: `⟨h⁴⟩ - ⟨h²⟩² ≤ (4 + π²/3) ⟨h²⟩ ⟨h'²⟩`;
* `ang_partition_le`: for every `C¹` partition of unity `∑ χ_k² = 1` on the circle with
  `∑ χ_k'² ≤ M`, the angular bound `∑ ⟨χ_k⁴⟩ / (2 ⟨χ_k²⟩) - (8π/J) M` is at most `1/2`
  for every `0 < J ≤ 2π`;
* `ang_rotation_lt`: the larger of this bound and `3/4` is below `π √3 / J`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The derivative of a differentiable periodic function is periodic. -/
theorem deriv_periodic {h : ℝ → ℝ} {c : ℝ} (hd : Differentiable ℝ h)
    (hp : Function.Periodic h c) : Function.Periodic (deriv h) c := by
  intro x
  have h1 : HasDerivAt (fun y ↦ h (y + c)) (deriv h (x + c)) x :=
    HasDerivAt.comp_add_const x c (hd (x + c)).hasDerivAt
  have h2 : (fun y ↦ h (y + c)) = h := funext hp
  rw [h2] at h1
  exact h1.deriv.symm

/-- A continuous function is in `L²` on a bounded interval. -/
theorem memLp_two_Ioc {φ : ℝ → ℂ} (hφ : Continuous φ) (a b : ℝ) :
    MemLp φ 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun x hx ↦ hC x (Ioc_subset_Icc_self hx))

/-- Differentiation multiplies the Fourier coefficients on `[0, 2π]` of a periodic function by
`i n`. -/
theorem coefficient_derivative_two_pi {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume 0 (2 * π)) (hp : f (2 * π) = f 0) {n : ℤ}
    (hn : n ≠ 0) :
    fourierCoeffOn two_pi_pos f' n = (Complex.I * n) * fourierCoeffOn two_pi_pos f n := by
  have he := fourierCoeffOn_of_hasDerivAt two_pi_pos hn (fun x _ ↦ hf x) hi
  rw [hp, sub_self, mul_zero, zero_sub] at he
  rw [he]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  push_cast
  field_simp
  ring

/-- The Wirtinger inequality on the circle: `⟨h²⟩ - ⟨h⟩² ≤ ⟨h'²⟩`. -/
theorem wirtinger_circle {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hp : Function.Periodic h (2 * π)) :
    (∫ x in (0 : ℝ)..2 * π, h x ^ 2) / (2 * π)
        - ((∫ x in (0 : ℝ)..2 * π, h x) / (2 * π)) ^ 2
      ≤ (∫ x in (0 : ℝ)..2 * π, deriv h x ^ 2) / (2 * π) := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hh
  set F : ℝ → ℂ := fun x ↦ (h x : ℂ) with hF
  set G : ℝ → ℂ := fun x ↦ ((deriv h x : ℝ) : ℂ) with hG
  have hFd : ∀ x, HasDerivAt F (G x) x := fun x ↦ (hd x).hasDerivAt.ofReal_comp
  have hFc : Continuous F := Complex.continuous_ofReal.comp hd.continuous
  have hGc : Continuous G := Complex.continuous_ofReal.comp hc
  have hSF := hasSum_sq_fourierCoeffOn two_pi_pos (memLp_two_Ioc hFc 0 (2 * π))
  have hSG := hasSum_sq_fourierCoeffOn two_pi_pos (memLp_two_Ioc hGc 0 (2 * π))
  have eF : (2 * π - 0)⁻¹ • ∫ x in (0 : ℝ)..2 * π, ‖F x‖ ^ 2
      = (∫ x in (0 : ℝ)..2 * π, h x ^ 2) / (2 * π) := by
    simp [hF, Complex.norm_real, div_eq_inv_mul]
  have eG : (2 * π - 0)⁻¹ • ∫ x in (0 : ℝ)..2 * π, ‖G x‖ ^ 2
      = (∫ x in (0 : ℝ)..2 * π, deriv h x ^ 2) / (2 * π) := by
    simp [hG, Complex.norm_real, div_eq_inv_mul]
  rw [eF] at hSF
  rw [eG] at hSG
  have h0 : ‖fourierCoeffOn two_pi_pos F 0‖ ^ 2
      = ((∫ x in (0 : ℝ)..2 * π, h x) / (2 * π)) ^ 2 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, hF, intervalIntegral.integral_ofReal]
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hFp : F (2 * π) = F 0 := by
    have := hp 0
    rw [zero_add] at this
    simp only [hF, this]
  have hle : ∀ n : ℤ, Function.update (fun i ↦ ‖fourierCoeffOn two_pi_pos F i‖ ^ 2) 0 0 n
      ≤ ‖fourierCoeffOn two_pi_pos G n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [Function.update_of_ne hn,
        coefficient_derivative_two_pi hFd (hGc.intervalIntegrable _ _) hFp hn,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have := Int.one_le_abs hn
        rw [← Int.cast_abs]
        exact_mod_cast this
      have h2 : 0 ≤ ‖fourierCoeffOn two_pi_pos F n‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have key := hasSum_le hle (hSF.update 0 0) hSG
  rw [h0] at key
  linarith

/-- The Cauchy-Schwarz inequality on an interval, squared, for continuous functions, in the
discriminant form. -/
theorem sq_intervalIntegral_mul_le {a g : ℝ → ℝ} (ha : Continuous a) (hg : Continuous g)
    {s t : ℝ} (hst : s ≤ t) (hA : 0 < ∫ u in s..t, a u ^ 2) :
    (∫ u in s..t, a u * g u) ^ 2 ≤ (∫ u in s..t, a u ^ 2) * ∫ u in s..t, g u ^ 2 := by
  set A := ∫ u in s..t, a u ^ 2 with hAdef
  set B := ∫ u in s..t, a u * g u with hBdef
  set C := ∫ u in s..t, g u ^ 2 with hCdef
  have key : ∀ r : ℝ, ∫ u in s..t, (r * a u - g u) ^ 2 = r ^ 2 * A - 2 * r * B + C := by
    intro r
    have e : ∀ u, (r * a u - g u) ^ 2 = r ^ 2 * a u ^ 2 - 2 * r * (a u * g u) + g u ^ 2 :=
      fun u ↦ by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact ((ha.pow 2).const_smul (r ^ 2)).intervalIntegrable _ _
    · exact ((ha.mul hg).const_smul (2 * r)).intervalIntegrable _ _
    · exact (((ha.pow 2).const_smul (r ^ 2)).sub
        ((ha.mul hg).const_smul (2 * r))).intervalIntegrable _ _
    · exact (hg.pow 2).intervalIntegrable _ _
  have hnn : 0 ≤ ∫ u in s..t, (B / A * a u - g u) ^ 2 :=
    intervalIntegral.integral_nonneg hst fun u _ ↦ sq_nonneg _
  rw [key] at hnn
  have e2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
    field_simp
    ring
  rw [e2, sub_nonneg, div_le_iff₀ hA] at hnn
  linarith

/-- The sawtooth law: for a continuously differentiable `2π`-periodic `h`,
`(h x - ⟨h⟩)² ≤ (π/6) ∫₀^{2π} h'²` at every point. -/
theorem sq_sub_average_le {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hp : Function.Periodic h (2 * π)) (x : ℝ) :
    (h x - (∫ y in (0 : ℝ)..2 * π, h y) / (2 * π)) ^ 2
      ≤ π / 6 * ∫ y in (0 : ℝ)..2 * π, deriv h y ^ 2 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hh
  have hpd := deriv_periodic hd hp
  set g : ℝ → ℝ := fun u ↦ deriv h (x + u) with hg
  have hgc : Continuous g := hc.comp (continuous_const.add continuous_id)
  have hibp : ∫ u in (0 : ℝ)..2 * π, (u - π) * g u
      = 2 * π * h x - ∫ y in (0 : ℝ)..2 * π, h y := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
      (u := fun u ↦ u - π) (u' := fun _ ↦ 1) (v := fun u ↦ h (x + u)) (v' := g)
      (fun u _ ↦ (hasDerivAt_id' u).sub_const π)
      (fun u _ ↦ HasDerivAt.comp_const_add x u (hd (x + u)).hasDerivAt)
      intervalIntegrable_const (hgc.intervalIntegrable _ _)
    rw [hparts]
    have hs : ∫ u in (0 : ℝ)..2 * π, 1 * h (x + u) = ∫ y in (0 : ℝ)..2 * π, h y := by
      simp only [one_mul]
      have e1 := intervalIntegral.integral_comp_add_left (a := 0) (b := 2 * π)
        (fun y ↦ h y) x
      simp only [add_zero] at e1
      rw [e1]
      have e2 := hp.intervalIntegral_add_eq x 0
      rw [zero_add] at e2
      exact e2
    rw [hs]
    have h2 : h (x + 2 * π) = h x := hp x
    simp only [add_zero, h2]
    ring
  have hsaw : ∫ u in (0 : ℝ)..2 * π, (u - π) ^ 2 = 2 * π ^ 3 / 3 := by
    have e := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2 * π)
      (fun y : ℝ ↦ y ^ 2) π
    rw [e, integral_pow]
    ring
  have hshift : ∫ u in (0 : ℝ)..2 * π, g u ^ 2 = ∫ y in (0 : ℝ)..2 * π, deriv h y ^ 2 := by
    have hq : Function.Periodic (fun y ↦ deriv h y ^ 2) (2 * π) := fun y ↦ by
      simp only [hpd y]
    have e1 := intervalIntegral.integral_comp_add_left (a := 0) (b := 2 * π)
      (fun y ↦ deriv h y ^ 2) x
    simp only [add_zero] at e1
    rw [hg, e1]
    have e2 := hq.intervalIntegral_add_eq x 0
    rw [zero_add] at e2
    exact e2
  have hcs := sq_intervalIntegral_mul_le (a := fun u ↦ u - π) (g := g)
    (continuous_id.sub continuous_const) hgc two_pi_pos.le
    (by rw [hsaw]; positivity)
  rw [hibp, hsaw, hshift] at hcs
  have hL : (0 : ℝ) < 2 * π := two_pi_pos
  have e3 : h x - (∫ y in (0 : ℝ)..2 * π, h y) / (2 * π)
      = (2 * π * h x - ∫ y in (0 : ℝ)..2 * π, h y) / (2 * π) := by
    field_simp
  rw [e3, div_pow, div_le_iff₀ (by positivity)]
  calc (2 * π * h x - ∫ y in (0 : ℝ)..2 * π, h y) ^ 2
      ≤ 2 * π ^ 3 / 3 * ∫ y in (0 : ℝ)..2 * π, deriv h y ^ 2 := hcs
    _ = π / 6 * (∫ y in (0 : ℝ)..2 * π, deriv h y ^ 2) * (2 * π) ^ 2 := by ring

/-- The circle variance inequality: for a continuously differentiable `2π`-periodic `h`,
`⟨h⁴⟩ - ⟨h²⟩² ≤ (4 + π²/3) ⟨h²⟩ ⟨h'²⟩`. -/
theorem var_sq_circle {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hp : Function.Periodic h (2 * π)) :
    (∫ x in (0 : ℝ)..2 * π, h x ^ 4) / (2 * π)
        - ((∫ x in (0 : ℝ)..2 * π, h x ^ 2) / (2 * π)) ^ 2
      ≤ (4 + π ^ 2 / 3) * ((∫ x in (0 : ℝ)..2 * π, h x ^ 2) / (2 * π))
        * ((∫ x in (0 : ℝ)..2 * π, deriv h x ^ 2) / (2 * π)) := by
  have hcont : Continuous h := hh.continuous
  have hW := wirtinger_circle hh hp
  have hS := sq_sub_average_le hh hp
  have hL : (0 : ℝ) < 2 * π := two_pi_pos
  set L := 2 * π with hLdef
  set I1 := ∫ x in (0 : ℝ)..L, h x with hI1
  set I2 := ∫ x in (0 : ℝ)..L, h x ^ 2 with hI2
  set I4 := ∫ x in (0 : ℝ)..L, h x ^ 4 with hI4
  set D := ∫ x in (0 : ℝ)..L, deriv h x ^ 2 with hD
  set s := π ^ 2 / 3 with hs
  have hs0 : 0 < s := by positivity
  set m := I1 / L with hm
  set Db := D / L with hDb
  set Y := I2 / L with hY
  have hS' : ∀ x, (h x - m) ^ 2 ≤ s * Db := fun x ↦ by
    have e : π / 6 * D = s * Db := by
      rw [hs, hDb, hLdef]
      field_simp
      ring
    linarith [hS x]
  set c := (6 + s) * m ^ 2 + (4 + s) * Db with hc
  have hpt : ∀ x, h x ^ 4
      ≤ (-3 * m ^ 4 + c * m ^ 2) + (4 * m ^ 3 - 2 * c * m) * h x + c * h x ^ 2 := by
    intro x
    have hx2 := hS' x
    set f := h x - m with hf
    have hx : h x = m + f := by rw [hf]; ring
    have h1 : s * (4 * m * f) ≤ s * (s * m ^ 2 + 4 * Db) := by
      nlinarith [sq_nonneg (s * m - 2 * f)]
    have h2 : 4 * m * f ≤ s * m ^ 2 + 4 * Db := le_of_mul_le_mul_left h1 hs0
    have h3 : 4 * m * f * f ^ 2 ≤ (s * m ^ 2 + 4 * Db) * f ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg f)
    have h4 : f ^ 2 * f ^ 2 ≤ s * Db * f ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg f)
    rw [hx, hc]
    nlinarith [h3, h4]
  have hint : I4 ≤ (-3 * m ^ 4 + c * m ^ 2) * L + (4 * m ^ 3 - 2 * c * m) * I1 + c * I2 := by
    have hmono : ∫ x in (0 : ℝ)..L, h x ^ 4
        ≤ ∫ x in (0 : ℝ)..L, ((-3 * m ^ 4 + c * m ^ 2) + (4 * m ^ 3 - 2 * c * m) * h x
          + c * h x ^ 2) :=
      intervalIntegral.integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ ↦ hpt x)
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    · simp only [smul_eq_mul, sub_zero] at hmono
      linarith
    · exact intervalIntegrable_const
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hI1m : I1 = m * L := by rw [hm]; field_simp
  have hI2Y : I2 = Y * L := by rw [hY]; field_simp
  have hI4' : I4 / L ≤ m ^ 4 + c * (Y - m ^ 2) := by
    rw [div_le_iff₀ hL]
    rw [hI1m, hI2Y] at hint
    nlinarith [hint]
  have hW' : Y - m ^ 2 ≤ Db := hW
  have h4s : 0 ≤ (4 + s) * m ^ 2 := by positivity
  rw [hc] at hI4'
  nlinarith [mul_nonneg h4s (sub_nonneg.2 hW'), sq_nonneg (Y - m ^ 2)]

/-- The angular bound with a partition piece of zero mass contributing zero. -/
theorem piece_bound {p q a C : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hvar : 0 < p → q - p ^ 2 ≤ C * p * a) :
    q / (2 * p) ≤ p / 2 + C / 2 * a := by
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by positivity)]
    have e : (p / 2 + C / 2 * a) * (2 * p) = p ^ 2 + C * p * a := by ring
    rw [e]
    linarith [hvar hpos]

/-- The angular bound at the Gaussian vortex, unconditional: for every `C¹` partition of unity
`∑ χ_k² = 1` on the circle of period `2π` with `∑ χ_k'² ≤ M` and every `0 < J ≤ 2π`, the
angular bound `∑ ⟨χ_k⁴⟩ / (2 ⟨χ_k²⟩) - (8π/J) M` is at most `1/2`. -/
theorem ang_partition_le {n : ℕ} (χ : Fin n → ℝ → ℝ) (hχ : ∀ k, ContDiff ℝ 1 (χ k))
    (hper : ∀ k, Function.Periodic (χ k) (2 * π)) (hpart : ∀ s, ∑ k, χ k s ^ 2 = 1)
    {M J : ℝ} (hM : ∀ s, ∑ k, deriv (χ k) s ^ 2 ≤ M) (hJ0 : 0 < J) (hJ : J ≤ 2 * π) :
    ∑ k, ((∫ s in (0 : ℝ)..2 * π, χ k s ^ 4) / (2 * π))
        / (2 * ((∫ s in (0 : ℝ)..2 * π, χ k s ^ 2) / (2 * π)))
      - 8 * π / J * M ≤ 1 / 2 := by
  have hL : (0 : ℝ) < 2 * π := two_pi_pos
  have hC : (0 : ℝ) ≤ 4 + π ^ 2 / 3 := by positivity
  set p : Fin n → ℝ := fun k ↦ (∫ s in (0 : ℝ)..2 * π, χ k s ^ 2) / (2 * π) with hpdef
  set q : Fin n → ℝ := fun k ↦ (∫ s in (0 : ℝ)..2 * π, χ k s ^ 4) / (2 * π) with hqdef
  set a : Fin n → ℝ := fun k ↦ (∫ s in (0 : ℝ)..2 * π, deriv (χ k) s ^ 2) / (2 * π)
    with hadef
  change ∑ k, q k / (2 * p k) - 8 * π / J * M ≤ 1 / 2
  have hdc : ∀ k, Continuous (deriv (χ k)) := fun k ↦ (contDiff_one_iff_deriv.mp (hχ k)).2
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦
    div_nonneg (intervalIntegral.integral_nonneg hL.le fun s _ ↦ sq_nonneg _) hL.le
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (intervalIntegral.integral_nonneg hL.le fun s _ ↦ sq_nonneg _) hL.le
  have hsum : ∑ k, p k = 1 := by
    have e := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 2 * π)
      (s := Finset.univ) (f := fun k s ↦ χ k s ^ 2)
      (fun k _ ↦ (((hχ k).continuous).pow 2).intervalIntegrable _ _)
    simp only [hpart, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at e
    rw [hpdef]
    simp only
    rw [← Finset.sum_div, ← e]
    field_simp
  have hasum : ∑ k, a k ≤ M := by
    have e := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 2 * π)
      (s := Finset.univ) (f := fun k s ↦ deriv (χ k) s ^ 2)
      (fun k _ ↦ ((hdc k).pow 2).intervalIntegrable _ _)
    have hmono : ∫ s in (0 : ℝ)..2 * π, ∑ k, deriv (χ k) s ^ 2 ≤ ∫ s in (0 : ℝ)..2 * π, M :=
      intervalIntegral.integral_mono_on hL.le
        ((continuous_finsetSum Finset.univ fun k _ ↦ (hdc k).pow 2).intervalIntegrable _ _)
        intervalIntegrable_const (fun s _ ↦ hM s)
    rw [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    rw [hadef]
    simp only
    rw [← Finset.sum_div, div_le_iff₀ hL]
    linarith
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (hM 0)
  have hk : ∀ k, q k / (2 * p k) ≤ p k / 2 + (4 + π ^ 2 / 3) / 2 * a k := fun k ↦
    piece_bound (hp0 k) (ha0 k) hC fun _ ↦ by
      have hv := var_sq_circle (hχ k) (hper k)
      rw [hpdef, hqdef, hadef]
      simp only
      linarith
  have hb := (vortex_constants hJ0 hJ).1
  calc ∑ k, q k / (2 * p k) - 8 * π / J * M
      ≤ ∑ k, (p k / 2 + (4 + π ^ 2 / 3) / 2 * a k) - 8 * π / J * M := by
        gcongr with k
        exact hk k
    _ = (∑ k, p k) / 2 + (4 + π ^ 2 / 3) / 2 * ∑ k, a k - 8 * π / J * M := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ ≤ 1 / 2 + (4 + π ^ 2 / 3) / 2 * M - 8 * π / J * M := by
        rw [hsum]
        have := mul_le_mul_of_nonneg_left hasum (by positivity : (0 : ℝ) ≤ (4 + π ^ 2 / 3) / 2)
        linarith
    _ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hb.le hM0
        linarith

/-- The angular bound with the rotation law at the Gaussian vortex, unconditional: the larger of the
angular bound and the rotation value `3/4` stays below `π √3 / J` for every `C¹` partition of unity
on the circle and every `0 < J ≤ 2π`. -/
theorem ang_rotation_lt {n : ℕ} (χ : Fin n → ℝ → ℝ) (hχ : ∀ k, ContDiff ℝ 1 (χ k))
    (hper : ∀ k, Function.Periodic (χ k) (2 * π)) (hpart : ∀ s, ∑ k, χ k s ^ 2 = 1)
    {M J : ℝ} (hM : ∀ s, ∑ k, deriv (χ k) s ^ 2 ≤ M) (hJ0 : 0 < J) (hJ : J ≤ 2 * π) :
    max (∑ k, ((∫ s in (0 : ℝ)..2 * π, χ k s ^ 4) / (2 * π))
        / (2 * ((∫ s in (0 : ℝ)..2 * π, χ k s ^ 2) / (2 * π)))
      - 8 * π / J * M) (3 / 4) < π * √3 / J := by
  have h1 := ang_partition_le χ hχ hper hpart hM hJ0 hJ
  have h2 := (vortex_constants hJ0 hJ).2
  rw [max_lt_iff]
  exact ⟨by linarith, h2⟩

end LiebThirringSum
