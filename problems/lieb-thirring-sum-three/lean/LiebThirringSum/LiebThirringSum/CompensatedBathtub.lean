import LiebThirringSum.WeightedBathtub
import LiebThirringSum.PauliSplit

/-!
# The weighted bathtub with the von Weizsäcker remainder

For a torus state `u_1, …, u_N` (continuous, `L`-periodic, differentiable off a countable set `S`,
orthonormal in `L²(0, L)`, occupations `0 ≤ ν_j ≤ 1`, density `ρ = ∑_j ν_j |u_j|²`) and a
continuous weight `g` with `|g| ≤ 1`, the kinetic energy splits as
`∑_j ν_j ∫ g² |u_j'|² + ∑_j ν_j ∫ (1 - g²) |u_j'|²`. The lattice bathtub on the functions `g u_j`
bounds the first part from below, as in `torus_weighted_bathtub`; the second part is at least the
von Weizsäcker energy `∫ (1 - g²) ((√ρ)')²`, since `((√ρ)')² ≤ ∑_j ν_j |u_j'|²` off `S`. Hence

`T ≥ (π²/3) (m³/A² - m/L²) - ∫₀^L (g'² ρ + g g' ρ') + ∫₀^L (1 - g²) ((√ρ)')²`,

`m = ∫₀^L g² ρ`, `A = ∫₀^L g²`. For `g = G(√ρ)` the edge density
`g'² ρ + g g' ρ' - (1 - g²) ((√ρ)')²` equals `((√ρ)')² (H'(√ρ)² - 1)` with `H(v) = v G(v)`.

* `weizsaecker_pointwise`: `(deriv √ρ)² ≤ ∑_j ν_j |u_j'|²` where every `u_j` has a derivative;
* `intervalIntegrable_weight_weizsaecker`: the remainder `(1 - g²) (deriv √ρ)²` is integrable;
* `torus_compensated_bathtub`: the inequality above on the torus;
* `compensated_bathtub_line`: the same bound for the kinetic energy per period of the twisted
  average of a state of the class of `JointLattice` with density `φ²`;
* `jointLattice_of_compensated`: `K₃^cl X³ ≤ 3 N²` times that bound gives `JointLattice φ`.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace LiebThirringSum

/-- The von Weizsäcker inequality at one point: where every `u_j` has the derivative `d_j`,
`(deriv √ρ)² ≤ ∑_j ν_j ‖d_j‖²` with `ρ = ∑_j ν_j ‖u_j‖²`. -/
theorem weizsaecker_pointwise {N : ℕ} (ν : Fin N → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (u : Fin N → ℝ → ℂ) (d : Fin N → ℂ) {x : ℝ} (hd : ∀ j, HasDerivAt (u j) (d j) x) :
    deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2 ≤ ∑ j, ν j * ‖d j‖ ^ 2 := by
  have h0 : ∀ y, 0 ≤ ∑ j, ν j * ‖u j y‖ ^ 2 := fun y ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (sq_nonneg _)
  have hT : 0 ≤ ∑ j, ν j * ‖d j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (sq_nonneg _)
  rcases (h0 x).lt_or_eq with hpos | hzero
  · have h := sqrt_density_hasDerivAt ν u d hd hpos
    rw [h.deriv]
    have hs := Real.sqrt_pos.2 hpos
    have key := pauli_pointwise ν (fun j ↦ u j x) d hs.ne'
      (Real.sq_sqrt (h0 x)).symm (mul_div_cancel₀ _ hs.ne').symm
    have hP : 0 ≤ ∑ j, ν j * ‖d j
        - ((∑ j, ν j * ⟪u j x, d j⟫_ℝ) / √(∑ j, ν j * ‖u j x‖ ^ 2)
          / √(∑ j, ν j * ‖u j x‖ ^ 2)) • u j x‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (sq_nonneg _)
    linarith
  · have hmin : IsLocalMin (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x :=
      Filter.Eventually.of_forall fun y ↦ by
        simp only [← hzero, Real.sqrt_zero]
        exact Real.sqrt_nonneg _
    rw [hmin.deriv_eq_zero]
    simpa using hT

/-- The von Weizsäcker remainder of a continuous weight `|g| ≤ 1` is integrable on `[a, b]`: it is
measurable and lies below `∑_j ν_j ‖u_j'‖²` off the countable set `S`. -/
theorem intervalIntegrable_weight_weizsaecker {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) {S : Set ℝ} (hS : S.Countable)
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) {g : ℝ → ℝ} (hg : Continuous g)
    (hg1 : ∀ x, |g x| ≤ 1) {a b : ℝ}
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) :
    IntervalIntegrable (fun x ↦ (1 - g x ^ 2)
      * deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2) volume a b := by
  have hg2 : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
    have h := abs_le.mp (hg1 x)
    nlinarith [h.1, h.2]
  have hTi : IntervalIntegrable (fun x ↦ ∑ j, ν j * ‖u' j x‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun j _ ↦ intervalIntegrable_iff.1 ((hi2 j).const_mul (ν j))
  refine hTi.mono_fun' ?_ ?_
  · exact (((hg.measurable.pow_const 2).const_sub 1).mul
      ((measurable_deriv fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)).pow_const 2)).aestronglyMeasurable
  · have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    refine (ae_restrict_of_ae hae).mono fun x hx ↦ ?_
    dsimp only
    have hW := weizsaecker_pointwise ν hν u (fun j ↦ u' j x) fun j ↦ hd j x hx
    have h1 : 0 ≤ 1 - g x ^ 2 := by linarith [hg2 x]
    have h2 : 0 ≤ deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
    nlinarith [mul_nonneg (sq_nonneg (g x)) h2, hW]

/-- The weighted bathtub with the von Weizsäcker remainder on the torus `ℝ/Lℤ`: for a torus state
differentiable off a countable set `S` and a continuous weight `g` with `g L = g 0`, `|g| ≤ 1`,
differentiable off `S` with `|g'| ≤ C`,
`(π²/3) (m³/A² - m/L²) - ∫₀^L (g'² ρ + g g' ρ') + ∫₀^L (1 - g²) ((√ρ)')² ≤ T` with
`ρ = ∑_j ν_j |u_j|²`, `m = ∫₀^L g² ρ`, `A = ∫₀^L g²` and `T = ∑_j ν_j ∫₀^L |u_j'|²`. -/
theorem torus_compensated_bathtub {L : ℝ} (hL : 0 < L) {N : ℕ} (u u' : Fin N → ℝ → ℂ) {S : Set ℝ}
    (hS : S.Countable) (hu : ∀ j, Continuous (u j)) (hup : ∀ j, u j L = u j 0)
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 L)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 L)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1)
    {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (hgp : g L = g 0)
    (hgd : ∀ x ∉ S, DifferentiableAt ℝ g x) (hg1 : ∀ x, |g x| ≤ 1)
    (hgC : ∀ x, |deriv g x| ≤ C) :
    π ^ 2 / 3 * ((∫ x in (0 : ℝ)..L, g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2) ^ 3
          / (∫ x in (0 : ℝ)..L, g x ^ 2) ^ 2
        - (∫ x in (0 : ℝ)..L, g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2) / L ^ 2)
      - (∫ x in (0 : ℝ)..L, (deriv g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
          + g x * deriv g x * deriv (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) x))
      + ∫ x in (0 : ℝ)..L, (1 - g x ^ 2) * deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2 := by
  have hDm : Measurable (deriv g) := measurable_deriv g
  have hg2 : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
    have h := abs_le.mp (hg1 x)
    nlinarith [h.1, h.2]
  have hG : Continuous fun x ↦ (g x : ℂ) := Complex.continuous_ofReal.comp hg
  set f : Fin N → ℝ → ℂ := fun j x ↦ (g x : ℂ) * u j x with hfdef
  set f' : Fin N → ℝ → ℂ := fun j x ↦ ((deriv g x : ℝ) : ℂ) * u j x + (g x : ℂ) * u' j x
    with hf'def
  set e : Fin N → ℝ → ℝ := fun j x ↦ deriv g x ^ 2 * ‖u j x‖ ^ 2
      + 2 * g x * deriv g x * (starRingEnd ℂ (u j x) * u' j x).re with hedef
  have hfd : ∀ j, ∀ x ∉ S, HasDerivAt (f j) (f' j x) x := fun j x hx ↦
    (hgd x hx).hasDerivAt.ofReal_comp.mul (hd j x hx)
  have hfc : ∀ j, Continuous (f j) := fun j ↦ hG.mul (hu j)
  have hfp : ∀ j, f j L = f j 0 := fun j ↦ by simp only [hfdef, hgp, hup j]
  have hpt : ∀ j x, ‖f' j x‖ ^ 2 = g x ^ 2 * ‖u' j x‖ ^ 2 + e j x := fun j x ↦
    weight_sq_pointwise (g x) (deriv g x) (u j x) (u' j x)
  have hei : ∀ j, IntervalIntegrable (e j) volume 0 L := fun j ↦
    edge_intervalIntegrable (hu j) (hi j) hg hg1 hgC
  have hgui : ∀ j, IntervalIntegrable (fun x ↦ g x ^ 2 * ‖u' j x‖ ^ 2) volume 0 L := fun j ↦
    (hi2 j).continuousOn_mul (hg.pow 2).continuousOn
  have hf'i : ∀ j, IntervalIntegrable (f' j) volume 0 L := fun j ↦
    (intervalIntegrable_ofReal_mul ((hu j).intervalIntegrable 0 L) hDm hgC).add
      ((hi j).continuousOn_mul hG.continuousOn)
  have hf'2 : ∀ j, IntervalIntegrable (fun x ↦ ‖f' j x‖ ^ 2) volume 0 L := fun j ↦ by
    have e1 : (fun x ↦ ‖f' j x‖ ^ 2) = fun x ↦ g x ^ 2 * ‖u' j x‖ ^ 2 + e j x :=
      funext (hpt j)
    rw [e1]
    exact (hgui j).add (hei j)
  have hmem : ∀ j, MemLp (f' j) 2 (volume.restrict (Ioc 0 L)) := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hf'i j).1.aestronglyMeasurable).2 (hf'2 j).1
  have hPf : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (f j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (memLp_two_Ioc (hfc j) 0 L)
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hPf' : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (f' j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (hmem j)
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hcoef : ∀ j (k : ℤ), (2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (f j) k‖ ^ 2
      ≤ ‖fourierCoeffOn hL (f' j) k‖ ^ 2 := by
    intro j k
    rw [coefficient_derivative_countable hL hS (hfc j) (hfd j) (hf'i j) (hfp j) k, norm_mul]
    exact le_of_eq (by rw [← norm_sq_momentum L k, ← mul_pow])
  set A := ∫ x in (0 : ℝ)..L, g x ^ 2 with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hL.le fun x _ ↦ sq_nonneg _
  set n : ℤ → ℝ := fun k ↦ L * ∑ j, ν j * ‖fourierCoeffOn hL (f j) k‖ ^ 2 with hn
  set D : ℤ → ℝ := fun k ↦ L * ∑ j, ν j * ‖fourierCoeffOn hL (f' j) k‖ ^ 2 with hD
  have hnsum : HasSum n (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2) := by
    have h : HasSum n (L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2)) :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hPf j).mul_left (ν j)).mul_left L
    have hv : L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2)
        = ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm L, mul_inv_cancel_left₀ hL.ne']
    rw [hv] at h
    exact h
  have hDsum : HasSum D (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2) := by
    have h : HasSum D (L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2)) :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hPf' j).mul_left (ν j)).mul_left L
    have hv : L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2)
        = ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm L, mul_inv_cancel_left₀ hL.ne']
    rw [hv] at h
    exact h
  have hn0 : ∀ k, 0 ≤ n k := fun k ↦
    mul_nonneg hL.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν0 j) (sq_nonneg _))
  have hDk : ∀ k : ℤ, (2 * π / L * k) ^ 2 * n k ≤ D k := by
    intro k
    calc (2 * π / L * k) ^ 2 * n k
        = L * ∑ j, ν j * ((2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (f j) k‖ ^ 2) := by
          simp only [hn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ D k := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoef j k) (hν0 j)) hL.le
  have hF : ∀ (k : ℤ) (y : AddCircle (L - 0)), ‖fourier k y‖ = 1 := fun k y ↦ Circle.norm_coe _
  set gk : ℤ → ℝ → ℂ := fun k x ↦ (g x : ℂ) * fourier k (x : AddCircle (L - 0)) with hgkdef
  have hgkc : ∀ k, Continuous (gk k) := fun k ↦
    hG.mul ((fourier k).continuous.comp (AddCircle.continuous_mk' (L - 0)))
  have hcoefg : ∀ j (k : ℤ), fourierCoeffOn hL (f j) k
      = ((1 / (L - 0) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, starRingEnd ℂ (gk k x) * u j x := by
    intro j k
    rw [fourierCoeffOn_eq_integral, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hfdef, hgkdef, smul_eq_mul]
    rw [fourier_neg, map_mul, Complex.conj_ofReal]
    ring
  have hcap : ∀ k, n k ≤ A / L := by
    intro k
    have hb := bessel_interval hL u hu horth (hgkc k)
    have hgn : ∫ x in (0 : ℝ)..L, ‖gk k x‖ ^ 2 = A := by
      rw [hA]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [hgkdef]
      rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ j, ‖fourierCoeffOn hL (f j) k‖ ^ 2
        = (1 / L) ^ 2 * ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (gk k x) * u j x‖ ^ 2 := by
      intro j
      rw [hcoefg j k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
    calc n k = L * ∑ j, ν j * ‖fourierCoeffOn hL (f j) k‖ ^ 2 := rfl
      _ ≤ L * ∑ j, ‖fourierCoeffOn hL (f j) k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hν1 j)) hL.le
      _ = 1 / L * ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (gk k x) * u j x‖ ^ 2 := by
          simp only [hterm]
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          field_simp
      _ ≤ 1 / L * A := mul_le_mul_of_nonneg_left (hb.trans_eq hgn) (one_div_nonneg.mpr hL.le)
      _ = A / L := by ring
  have hm : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2
      = ∫ x in (0 : ℝ)..L, g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2 := by
    rw [← integral_weighted_sum ν (fun j x ↦ ‖f j x‖ ^ 2) fun j ↦ (hfc j).norm.pow 2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hfdef]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hj : ∀ j, ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2
      = (∫ x in (0 : ℝ)..L, g x ^ 2 * ‖u' j x‖ ^ 2) + ∫ x in (0 : ℝ)..L, e j x := by
    intro j
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt j x,
      intervalIntegral.integral_add (hgui j) (hei j)]
  have hcg : Continuous fun x ↦ 1 - g x ^ 2 := continuous_const.sub (hg.pow 2)
  have hrest : ∀ j, IntervalIntegrable (fun x ↦ (1 - g x ^ 2) * ‖u' j x‖ ^ 2) volume 0 L :=
    fun j ↦ (hi2 j).continuousOn_mul hcg.continuousOn
  have hsplit : ∀ j, ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2
      = (∫ x in (0 : ℝ)..L, g x ^ 2 * ‖u' j x‖ ^ 2)
        + ∫ x in (0 : ℝ)..L, (1 - g x ^ 2) * ‖u' j x‖ ^ 2 := by
    intro j
    rw [← intervalIntegral.integral_add (hgui j) (hrest j)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hT1 : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2
      = (∑ j, ν j * ∫ x in (0 : ℝ)..L, g x ^ 2 * ‖u' j x‖ ^ 2)
        + ∑ j, ν j * ∫ x in (0 : ℝ)..L, e j x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j, mul_add]
  have hT2 : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2
      = (∑ j, ν j * ∫ x in (0 : ℝ)..L, g x ^ 2 * ‖u' j x‖ ^ 2)
        + ∑ j, ν j * ∫ x in (0 : ℝ)..L, (1 - g x ^ 2) * ‖u' j x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsplit j, mul_add]
  have hWi := intervalIntegrable_weight_weizsaecker u u' ν hν0 hS hd hg hg1 hi2
  have hRi : IntervalIntegrable (fun x ↦ ∑ j, ν j * ((1 - g x ^ 2) * ‖u' j x‖ ^ 2))
      volume 0 L := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun j _ ↦ intervalIntegrable_iff.1 ((hrest j).const_mul (ν j))
  have hcomp : ∫ x in (0 : ℝ)..L, (1 - g x ^ 2)
        * deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..L, (1 - g x ^ 2) * ‖u' j x‖ ^ 2 := by
    have hsw : ∑ j, ν j * ∫ x in (0 : ℝ)..L, (1 - g x ^ 2) * ‖u' j x‖ ^ 2
        = ∫ x in (0 : ℝ)..L, ∑ j, ν j * ((1 - g x ^ 2) * ‖u' j x‖ ^ 2) := by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hrest j).const_mul (ν j)]
      exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [hsw]
    refine intervalIntegral.integral_mono_ae_restrict hL.le hWi hRi ?_
    have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    refine (ae_restrict_of_ae hae).mono fun x hx ↦ ?_
    dsimp only
    have hW := weizsaecker_pointwise ν hν0 u (fun j ↦ u' j x) fun j ↦ hd j x hx
    have h1 : 0 ≤ 1 - g x ^ 2 := by linarith [hg2 x]
    have e2 : ∑ j, ν j * ((1 - g x ^ 2) * ‖u' j x‖ ^ 2)
        = (1 - g x ^ 2) * ∑ j, ν j * ‖u' j x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hW h1
  have hsum_e : ∑ j, ν j * ∫ x in (0 : ℝ)..L, e j x
      = ∫ x in (0 : ℝ)..L, (deriv g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
          + g x * deriv g x * deriv (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) x) := by
    have h1 : ∑ j, ν j * ∫ x in (0 : ℝ)..L, e j x
        = ∫ x in (0 : ℝ)..L, ∑ j, ν j * e j x := by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hei j).const_mul (ν j)]
      exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [h1]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    filter_upwards [hae] with x hx _
    exact edge_sum_eq u u' ν g fun j ↦ hd j x hx
  have hbath := lattice_bathtub (h := 2 * π / L) (div_nonneg hA0 hL.le) hn0 hcap hnsum hDsum hDk
  rw [hm] at hbath
  have halg : ∀ m : ℝ, (2 * π / L) ^ 2 / 12 * (m ^ 3 / (A / L) ^ 2 - m)
      = π ^ 2 / 3 * (m ^ 3 / A ^ 2 - m / L ^ 2) := by
    intro m
    have hL0 : L ≠ 0 := hL.ne'
    rw [div_pow A L, div_div_eq_mul_div]
    field_simp
    ring
  rw [halg] at hbath
  linarith [hsum_e, hT1, hT2, hbath, hcomp]

/-- The weighted bathtub with the von Weizsäcker remainder on the line: for a torus state of `n`
periods in the class of `JointLattice` with the `1`-periodic density `φ²` and a continuous
`1`-periodic weight `g` with `|g| ≤ 1`, differentiable off a countable set with `|g'| ≤ C`, the
kinetic energy per period of the twisted average is at least
`(π²/3) m³/A² - ∫₀¹ (g'² φ² + g g' (φ²)') + ∫₀¹ (1 - g²) ((√(φ²))')²`, `m = ∫₀¹ g² φ²`,
`A = ∫₀¹ g²`. -/
theorem compensated_bathtub_line {φ g : ℝ → ℝ} {C : ℝ} {Sg : Set ℝ} (hper : Function.Periodic φ 1)
    (hSg : Sg.Countable) (hg : Continuous g) (hgp : Function.Periodic g 1)
    (hgd : ∀ x ∉ Sg, DifferentiableAt ℝ g x) (hg1 : ∀ x, |g x| ≤ 1)
    (hgC : ∀ x, |deriv g x| ≤ C) {n : ℕ} (hn : 0 < n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    {S : Set ℝ} (ν : Fin m → ℝ) (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hup : ∀ j, Function.Periodic (u j) n) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 3 / (∫ x in (0 : ℝ)..1, g x ^ 2) ^ 2)
      - (∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
          + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x))
      + ∫ x in (0 : ℝ)..1, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hg2 : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
    have h := abs_le.mp (hg1 x)
    nlinarith [h.1, h.2]
  have hgn : g n = g 0 := by simpa using (hgp.nat_mul n) 0
  have hW : ∀ a b, IntervalIntegrable (fun x ↦ (1 - g x ^ 2)
      * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2) volume a b := by
    intro a b
    have h := intervalIntegrable_weight_weizsaecker u u' ν hν0 hS hd hg hg1 fun j ↦ hi2 j a b
    have hfun : (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) = fun y ↦ √(φ y ^ 2) :=
      funext fun y ↦ by rw [hρ y]
    rwa [hfun] at h
  have hT := torus_compensated_bathtub hnR u u' (hS.union hSg) hu (fun j ↦ by simpa using hup j 0)
    (fun j x hx ↦ hd j x fun h ↦ hx (Or.inl h)) (fun j ↦ hi j 0 n) (fun j ↦ hi2 j 0 n) horth ν
    hν0 hν1 hg hgn (fun x hx ↦ hgd x fun h ↦ hx (Or.inr h)) hg1 hgC
  simp only [hρ] at hT
  have hρc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  have hφ2p : Function.Periodic (fun x ↦ φ x ^ 2) 1 := fun x ↦ by simp only [hper x]
  have hφs : Function.Periodic (fun y ↦ √(φ y ^ 2)) 1 := fun x ↦ by simp only [hper x]
  have I1 := integral_nat_periods (F := fun x ↦ g x ^ 2 * φ x ^ 2)
    (fun x ↦ by simp only [hgp x, hper x])
    (fun a b ↦ ((hg.pow 2).mul hρc).intervalIntegrable a b) n
  have I2 := integral_nat_periods (F := fun x ↦ g x ^ 2) (fun x ↦ by simp only [hgp x])
    (fun a b ↦ (hg.pow 2).intervalIntegrable a b) n
  have hGi : ∀ a b, IntervalIntegrable (fun x ↦ deriv g x ^ 2 * φ x ^ 2
      + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x) volume a b := by
    intro a b
    have hsum : IntervalIntegrable (fun x ↦ ∑ j, ν j * (deriv g x ^ 2 * ‖u j x‖ ^ 2
        + 2 * g x * deriv g x * (starRingEnd ℂ (u j x) * u' j x).re)) volume a b := by
      rw [intervalIntegrable_iff]
      exact integrable_finsetSum _ fun j _ ↦ intervalIntegrable_iff.1
        ((edge_intervalIntegrable (hu j) (hi j a b) hg hg1 hgC).const_mul (ν j))
    refine hsum.congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    refine (ae_restrict_of_ae hae).mono fun x hx ↦ ?_
    dsimp only
    rw [edge_sum_eq u u' ν g fun j ↦ hd j x hx]
    simp only [hρ]
  have I3 := integral_nat_periods (F := fun x ↦ deriv g x ^ 2 * φ x ^ 2
      + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x)
    (fun x ↦ by
      simp only [hgp x, hper x, deriv_periodic_of_periodic hgp x,
        deriv_periodic_of_periodic hφ2p x])
    hGi n
  have I4 := integral_nat_periods
    (F := fun x ↦ (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2)
    (fun x ↦ by simp only [hgp x, deriv_periodic_of_periodic hφs x]) hW n
  rw [I1, I2, I3, I4] at hT
  rw [occupation_sum u hu horth ν hper hρ]
  set M := ∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2 with hMdef
  set A := ∫ x in (0 : ℝ)..1, g x ^ 2 with hAdef
  set N1 := ∫ x in (0 : ℝ)..1, φ x ^ 2 with hN1def
  have hMN : M ≤ N1 := intervalIntegral.integral_mono_on zero_le_one
    (((hg.pow 2).mul hρc).intervalIntegrable 0 1) (hρc.intervalIntegrable 0 1)
    fun x _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hg2 x)
  have hcube : ((n : ℝ) * M) ^ 3 / ((n : ℝ) * A) ^ 2 = n * (M ^ 3 / A ^ 2) := by
    rcases eq_or_ne A 0 with h | h
    · simp [h]
    · field_simp
  have hlin : (n : ℝ) * M / (n : ℝ) ^ 2 = M / n := by
    field_simp
  rw [hcube, hlin] at hT
  have hgap : π ^ 2 / 3 * (M / n) ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * (n * N1) := by
    have e : π ^ 2 / (3 * (n : ℝ) ^ 2) * (n * N1) = π ^ 2 / 3 * (N1 / n) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMN hnR.le) (by positivity)
  rw [le_div_iff₀ hnR]
  nlinarith [hT, hgap]

/-- The cover of the weighted bathtub with the von Weizsäcker remainder: a `1`-periodic `φ` and a
weight `g` as in `compensated_bathtub_line` with
`K₃^cl X³ ≤ 3 N² ((π²/3) m³/A² - ∫₀¹ (g'² φ² + g g' (φ²)') + ∫₀¹ (1 - g²) ((√(φ²))')²)`
satisfy `JointLattice φ`. -/
theorem jointLattice_of_compensated {φ g : ℝ → ℝ} {C : ℝ} {Sg : Set ℝ}
    (hper : Function.Periodic φ 1) (hSg : Sg.Countable) (hg : Continuous g)
    (hgp : Function.Periodic g 1) (hgd : ∀ x ∉ Sg, DifferentiableAt ℝ g x)
    (hg1 : ∀ x, |g x| ≤ 1) (hgC : ∀ x, |deriv g x| ≤ C)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 3
            / (∫ x in (0 : ℝ)..1, g x ^ 2) ^ 2)
          - (∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
              + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x))
          + ∫ x in (0 : ℝ)..1, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2)) :
    JointLattice φ := by
  intro n hn m u u' S ν hS hu hup _ hd hi hi2 horth hν0 hν1 hρ
  have hb := compensated_bathtub_line hper hSg hg hgp hgd hg1 hgC hn u u' ν hS hu hup hd hi hi2
    horth hν0 hν1 hρ
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end LiebThirringSum
