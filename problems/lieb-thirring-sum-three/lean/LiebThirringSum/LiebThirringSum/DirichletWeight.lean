import LiebThirringSum.TrapezoidPlane

/-!
# The Dirichlet cell bound with a weight vanishing at the integers

For a torus state of `n` periods with a `1`-periodic density `φ²` and a continuous
`1`-periodic weight `g` with `|g| ≤ 1` and `g 0 = 0`, the functions `g u_j` vanish at every
integer. On each cell `[k, k + 1]` the dual law of the constant level (`box_dual` with the
certificate `sineBox_certificate`) applies to them: Bessel's inequality for the vectors `g e_i`
holds since `|g| ≤ 1`. With the weighted split of the kinetic energy, the kinetic energy per
period of the twisted average is at least
`π² (M³/3 + M²/2 + M/6) - ∫₀¹ (g'² φ² + g g' (φ²)') + ∫₀¹ (1 - g²) ((√φ²)')²`,
`M = ∫₀¹ g² φ²`: the stationary level of a Dirichlet cell, paid by the drop of the weight at the
integers. It applies to densities that do not vanish at the integers.

* `dirichlet_weight_bound`: the bound for every state of the class of `JointLattice`;
* `jointLattice_of_dirichletWeight`: the cover;
* `jointLattice_floored_trapezoid`: the floored trapezoid `√5 (ε + (1 - ε) φ_{1,1/10})`,
  `0 ≤ ε ≤ 2/5`, positive everywhere for `ε > 0`, is covered with the weight
  `1 - (1 - φ_{1,1/10})³`; the margin is a polynomial of degree `12` in `ε` with positive
  Bernstein coefficients on `[0, 2/5]`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The Dirichlet cell bound with a weight: for a torus state of `n` periods in the class of
`JointLattice` with the `1`-periodic density `φ²` and a continuous `1`-periodic weight `g` with
`g 0 = 0`, `|g| ≤ 1`, differentiable off a countable set with `|g'| ≤ C`, the kinetic energy per
period of the twisted average is at least
`π² (M³/3 + M²/2 + M/6) - ∫₀¹ (g'² φ² + g g' (φ²)') + ∫₀¹ (1 - g²) ((√(φ²))')²`,
`M = ∫₀¹ g² φ²`. -/
theorem dirichlet_weight_bound {φ g : ℝ → ℝ} {C : ℝ} {Sg : Set ℝ} (hper : Function.Periodic φ 1)
    (hSg : Sg.Countable) (hg : Continuous g) (hgp : Function.Periodic g 1) (hg0 : g 0 = 0)
    (hgd : ∀ x ∉ Sg, DifferentiableAt ℝ g x) (hg1 : ∀ x, |g x| ≤ 1)
    (hgC : ∀ x, |deriv g x| ≤ C) {n : ℕ} (hn : 0 < n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    {S : Set ℝ} (ν : Fin m → ℝ) (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    π ^ 2 * ((∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 3 / 3
        + (∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 2 / 2
        + (∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) / 6)
      - (∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
          + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x))
      + ∫ x in (0 : ℝ)..1, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hg2 : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
    have h := abs_le.mp (hg1 x)
    nlinarith [h.1, h.2]
  have hDm : Measurable (deriv g) := measurable_deriv g
  have hG : Continuous fun x ↦ (g x : ℂ) := Complex.continuous_ofReal.comp hg
  set f' : Fin m → ℝ → ℂ := fun j x ↦ ((deriv g x : ℝ) : ℂ) * u j x + (g x : ℂ) * u' j x
    with hf'def
  set e : Fin m → ℝ → ℝ := fun j x ↦ deriv g x ^ 2 * ‖u j x‖ ^ 2
      + 2 * g x * deriv g x * (starRingEnd ℂ (u j x) * u' j x).re with hedef
  have hS' : (S ∪ Sg).Countable := hS.union hSg
  have hfd : ∀ j, ∀ x ∉ S ∪ Sg, HasDerivAt (fun y ↦ (g y : ℂ) * u j y) (f' j x) x :=
    fun j x hx ↦ (hgd x fun h ↦ hx (Or.inr h)).hasDerivAt.ofReal_comp.mul
      (hd j x fun h ↦ hx (Or.inl h))
  have hpt : ∀ j x, ‖f' j x‖ ^ 2 = g x ^ 2 * ‖u' j x‖ ^ 2 + e j x := fun j x ↦
    weight_sq_pointwise (g x) (deriv g x) (u j x) (u' j x)
  have hei : ∀ j a b, IntervalIntegrable (e j) volume a b := fun j a b ↦
    edge_intervalIntegrable (hu j) (hi j a b) hg hg1 hgC
  have hgui : ∀ j a b, IntervalIntegrable (fun x ↦ g x ^ 2 * ‖u' j x‖ ^ 2) volume a b :=
    fun j a b ↦ (hi2 j a b).continuousOn_mul (hg.pow 2).continuousOn
  have hf'i : ∀ j a b, IntervalIntegrable (f' j) volume a b := fun j a b ↦
    (intervalIntegrable_ofReal_mul ((hu j).intervalIntegrable a b) hDm hgC).add
      ((hi j a b).continuousOn_mul hG.continuousOn)
  have hf'2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖f' j x‖ ^ 2) volume a b := fun j a b ↦ by
    have e1 : (fun x ↦ ‖f' j x‖ ^ 2) = fun x ↦ g x ^ 2 * ‖u' j x‖ ^ 2 + e j x :=
      funext (hpt j)
    rw [e1]
    exact (hgui j a b).add (hei j a b)
  have hφk : ∀ (k : ℕ) (x : ℝ), φ (x + k) = φ x := fun k x ↦ by
    simpa using (hper.nat_mul k) x
  have hgk : ∀ (k : ℕ) (x : ℝ), g (x + k) = g x := fun k x ↦ by
    simpa using (hgp.nat_mul k) x
  have hg_nat : ∀ k : ℕ, g k = 0 := fun k ↦ by simpa [hg0] using hgk k 0
  have hρc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  set M := ∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2 with hMdef
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌊M⌋₊ := ⟨_, rfl⟩
  obtain ⟨-, he, he0, he1, hlam, hform⟩ := sineBox_certificate P
  have hcell : ∀ k : ℕ, k < n →
      sineLevel P * M + ∑ i, sineLam P i
        ≤ ∑ j, ν j * ∫ x in (k : ℝ)..k + 1, ‖f' j x‖ ^ 2 := by
    intro k hk
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hE : ∀ i, Continuous fun x ↦ (g x : ℂ) * sineMode P i (x - k) := fun i ↦
      hG.mul ((he i).comp (continuous_sub_right _))
    have hE0 : ∀ i x, x ∉ Ioo (k : ℝ) (k + 1) → (g x : ℂ) * sineMode P i (x - k) = 0 :=
      fun i x hx ↦ by
        rw [he0 i (x - k) fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩, mul_zero]
    have hE1 : ∀ i, ∫ x in (k : ℝ)..k + 1, ‖(g x : ℂ) * sineMode P i (x - k)‖ ^ 2 ≤ 1 := by
      intro i
      have hle : ∫ x in (k : ℝ)..k + 1, ‖(g x : ℂ) * sineMode P i (x - k)‖ ^ 2
          ≤ ∫ x in (k : ℝ)..k + 1, ‖sineMode P i (x - k)‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (((hE i).norm.pow 2).intervalIntegrable _ _)
          ((((he i).comp (continuous_sub_right _)).norm.pow 2).intervalIntegrable _ _)
          fun x _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (hg2 x)
      have s := shift_integral (fun y ↦ ‖sineMode P i (y - k)‖ ^ 2) (k : ℝ)
      simp only [add_sub_cancel_right] at s
      rw [← s] at hle
      exact hle.trans (he1 i)
    have hW : IntervalIntegrable (fun x ↦ sineLevel P * g x ^ 2) volume k (k + 1) :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
    have hform' : ∀ j, ν j ≠ 0 →
        ∑ i, sineLam P i
            * ‖∫ x in (k : ℝ)..k + 1, starRingEnd ℂ ((g x : ℂ) * sineMode P i (x - k)) * u j x‖ ^ 2
          ≤ (∫ x in (k : ℝ)..k + 1, ‖f' j x‖ ^ 2)
            - ∫ x in (k : ℝ)..k + 1, sineLevel P * g x ^ 2 * ‖u j x‖ ^ 2 := by
      intro j _
      have h := hform ((fun x ↦ x + (k : ℝ)) ⁻¹' (S ∪ Sg)) (fun x ↦ (g (x + k) : ℂ) * u j (x + k))
        (fun x ↦ f' j (x + k)) (hS'.preimage (add_left_injective (k : ℝ)))
        ((hG.comp (continuous_add_const _)).mul ((hu j).comp (continuous_add_const _)))
        (fun x hx ↦ HasDerivAt.comp_add_const x (k : ℝ) (hfd j (x + k) hx))
        (by simpa using (hf'i j (0 + k) (1 + k)).comp_add_right (k : ℝ))
        (by simpa using (hf'2 j (0 + k) (1 + k)).comp_add_right (k : ℝ))
        (by simp [hg_nat k])
        (by
          have h1 : g (1 + (k : ℝ)) = 0 := by
            have := hg_nat (k + 1)
            push_cast at this
            rwa [add_comm] at this
          simp [h1])
      have s1 := shift_integral (fun y ↦ ‖f' j y‖ ^ 2) (k : ℝ)
      have s2 := shift_integral (fun y ↦ sineLevel P * g y ^ 2 * ‖u j y‖ ^ 2) (k : ℝ)
      have s3 : ∀ i, ∫ x in (0 : ℝ)..1, starRingEnd ℂ (sineMode P i x)
            * ((g (x + k) : ℂ) * u j (x + k))
          = ∫ x in (k : ℝ)..k + 1, starRingEnd ℂ ((g x : ℂ) * sineMode P i (x - k)) * u j x :=
        fun i ↦ by
          have s := shift_integral
            (fun y ↦ starRingEnd ℂ ((g y : ℂ) * sineMode P i (y - k)) * u j y) (k : ℝ)
          simp only [add_sub_cancel_right] at s
          rw [← s]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [map_mul, Complex.conj_ofReal]
          ring
      have s4 : ∫ x in (0 : ℝ)..1, sineLevel P * ‖(g (x + k) : ℂ) * u j (x + k)‖ ^ 2
          = ∫ x in (0 : ℝ)..1, sineLevel P * g (x + k) ^ 2 * ‖u j (x + k)‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      beta_reduce at h
      simp only [s3] at h
      rw [s4, s1, s2] at h
      exact h
    have hb := box_dual hnR hk0 hkn u f' hu horth ν hν0 hν1 hW
      (fun i x ↦ (g x : ℂ) * sineMode P i (x - k)) hE hE0 hE1 (sineLam P) hlam hform'
    have hint : ∫ x in (k : ℝ)..k + 1, sineLevel P * g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
        = sineLevel P * M := by
      have s5 := shift_integral (fun y ↦ sineLevel P * g y ^ 2 * φ y ^ 2) (k : ℝ)
      simp only [hgk, hφk] at s5
      simp only [hρ]
      rw [← s5]
      simp only [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
    beta_reduce at hb
    rw [hint] at hb
    exact hb
  have hT : ∀ j, ∫ x in (0 : ℝ)..n, ‖f' j x‖ ^ 2
      = ∑ k ∈ Finset.range n, ∫ x in (k : ℝ)..k + 1, ‖f' j x‖ ^ 2 := by
    intro j
    have h2 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ)) (n := n) (f := fun x ↦ ‖f' j x‖ ^ 2)
      (μ := volume) fun k _ ↦ hf'2 j _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h2
    exact h2.symm
  have hTot : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖f' j x‖ ^ 2
      = ∑ k ∈ Finset.range n, ∑ j, ν j * ∫ x in (k : ℝ)..k + 1, ‖f' j x‖ ^ 2 := by
    simp only [hT, Finset.mul_sum]
    exact Finset.sum_comm
  have hlow : (n : ℝ) * (sineLevel P * M + ∑ i, sineLam P i)
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖f' j x‖ ^ 2 := by
    rw [hTot]
    have h := Finset.sum_le_sum fun k hk ↦ hcell k (Finset.mem_range.1 hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  rw [sineLam_sum] at hlow
  have hcub : π ^ 2 * (M ^ 3 / 3 + M ^ 2 / 2 + M / 6) ≤ sineValue P M := by
    rw [hP]
    exact cubic_le_sineValue hM0
  -- the weighted split of the kinetic energy on the torus of n periods
  have hj : ∀ j, ∫ x in (0 : ℝ)..n, ‖f' j x‖ ^ 2
      = (∫ x in (0 : ℝ)..n, g x ^ 2 * ‖u' j x‖ ^ 2) + ∫ x in (0 : ℝ)..n, e j x := by
    intro j
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt j x,
      intervalIntegral.integral_add (hgui j 0 n) (hei j 0 n)]
  have hcg : Continuous fun x ↦ 1 - g x ^ 2 := continuous_const.sub (hg.pow 2)
  have hrest : ∀ j, IntervalIntegrable (fun x ↦ (1 - g x ^ 2) * ‖u' j x‖ ^ 2) volume 0 n :=
    fun j ↦ (hi2 j 0 n).continuousOn_mul hcg.continuousOn
  have hsplit : ∀ j, ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2
      = (∫ x in (0 : ℝ)..n, g x ^ 2 * ‖u' j x‖ ^ 2)
        + ∫ x in (0 : ℝ)..n, (1 - g x ^ 2) * ‖u' j x‖ ^ 2 := by
    intro j
    rw [← intervalIntegral.integral_add (hgui j 0 n) (hrest j)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hT1 : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖f' j x‖ ^ 2
      = (∑ j, ν j * ∫ x in (0 : ℝ)..n, g x ^ 2 * ‖u' j x‖ ^ 2)
        + ∑ j, ν j * ∫ x in (0 : ℝ)..n, e j x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j, mul_add]
  have hT2 : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2
      = (∑ j, ν j * ∫ x in (0 : ℝ)..n, g x ^ 2 * ‖u' j x‖ ^ 2)
        + ∑ j, ν j * ∫ x in (0 : ℝ)..n, (1 - g x ^ 2) * ‖u' j x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsplit j, mul_add]
  have hWi := intervalIntegrable_weight_weizsaecker u u' ν hν0 hS hd hg hg1
    (fun j ↦ hi2 j 0 n)
  have hRi : IntervalIntegrable (fun x ↦ ∑ j, ν j * ((1 - g x ^ 2) * ‖u' j x‖ ^ 2))
      volume 0 n := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun j _ ↦ intervalIntegrable_iff.1 ((hrest j).const_mul (ν j))
  have hcomp : ∫ x in (0 : ℝ)..n, (1 - g x ^ 2)
        * deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, (1 - g x ^ 2) * ‖u' j x‖ ^ 2 := by
    have hsw : ∑ j, ν j * ∫ x in (0 : ℝ)..n, (1 - g x ^ 2) * ‖u' j x‖ ^ 2
        = ∫ x in (0 : ℝ)..n, ∑ j, ν j * ((1 - g x ^ 2) * ‖u' j x‖ ^ 2) := by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hrest j).const_mul (ν j)]
      exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [hsw]
    refine intervalIntegral.integral_mono_ae_restrict hnR.le hWi hRi ?_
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
  have hsum_e : ∑ j, ν j * ∫ x in (0 : ℝ)..n, e j x
      = ∫ x in (0 : ℝ)..n, (deriv g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
          + g x * deriv g x * deriv (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) x) := by
    have h1 : ∑ j, ν j * ∫ x in (0 : ℝ)..n, e j x
        = ∫ x in (0 : ℝ)..n, ∑ j, ν j * e j x := by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hei j 0 n).const_mul (ν j)]
      exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [h1]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    filter_upwards [hae] with x hx _
    exact edge_sum_eq u u' ν g fun j ↦ hd j x hx
  simp only [hρ] at hcomp hsum_e
  -- per period
  have hφ2p : Function.Periodic (fun x ↦ φ x ^ 2) 1 := fun x ↦ by simp only [hper x]
  have hφs : Function.Periodic (fun y ↦ √(φ y ^ 2)) 1 := fun x ↦ by simp only [hper x]
  have hW : ∀ a b, IntervalIntegrable (fun x ↦ (1 - g x ^ 2)
      * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2) volume a b := by
    intro a b
    have h := intervalIntegrable_weight_weizsaecker u u' ν hν0 hS hd hg hg1 fun j ↦ hi2 j a b
    have hfun : (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) = fun y ↦ √(φ y ^ 2) :=
      funext fun y ↦ by rw [hρ y]
    rwa [hfun] at h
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
  rw [I3] at hsum_e
  rw [I4] at hcomp
  have hs : 0 ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hν0 j)
  have hc' : (n : ℝ) * (π ^ 2 * (M ^ 3 / 3 + M ^ 2 / 2 + M / 6)) ≤ n * sineValue P M :=
    mul_le_mul_of_nonneg_left hcub hnR.le
  rw [le_div_iff₀ hnR]
  linarith [hlow, hc', hT1, hT2, hcomp, hsum_e, hs]

/-- The cover of the Dirichlet cell bound with a weight: a `1`-periodic `φ` and a weight `g` as in
`dirichlet_weight_bound` with
`K₃^cl X³ ≤ 3 N² (π² (M³/3 + M²/2 + M/6) - ∫₀¹ (g'² φ² + g g' (φ²)') + ∫₀¹ (1 - g²) ((√(φ²))')²)`
satisfy `JointLattice φ`. -/
theorem jointLattice_of_dirichletWeight {φ g : ℝ → ℝ} {C : ℝ} {Sg : Set ℝ}
    (hper : Function.Periodic φ 1) (hSg : Sg.Countable) (hg : Continuous g)
    (hgp : Function.Periodic g 1) (hg0 : g 0 = 0) (hgd : ∀ x ∉ Sg, DifferentiableAt ℝ g x)
    (hg1 : ∀ x, |g x| ≤ 1) (hgC : ∀ x, |deriv g x| ≤ C)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (π ^ 2 * ((∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 3 / 3
            + (∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 2 / 2
            + (∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) / 6)
          - (∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
              + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x))
          + ∫ x in (0 : ℝ)..1, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2)) :
    JointLattice φ := by
  intro n hn m u u' S ν hS hu _ _ hd hi hi2 horth hν0 hν1 hρ
  have hb := dirichlet_weight_bound hper hSg hg hgp hg0 hgd hg1 hgC hn u u' ν hS hu hd hi hi2
    horth hν0 hν1 hρ
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))


/-- The integral of a polynomial of degree at most eight over `[0, 1]`. -/
theorem integral_poly_eight (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) :
    ∫ u in (0 : ℝ)..1, (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5
        + c₆ * u ^ 6 + c₇ * u ^ 7 + c₈ * u ^ 8)
      = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 + c₆ / 7 + c₇ / 8 + c₈ / 9 := by
  have hG : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ ↦ c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 + c₄ / 5 * u ^ 5
        + c₅ / 6 * u ^ 6 + c₆ / 7 * u ^ 7 + c₇ / 8 * u ^ 8 + c₈ / 9 * u ^ 9)
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5 + c₆ * x ^ 6 + c₇ * x ^ 7
        + c₈ * x ^ 8) x := by
    intro x _
    have h := (((((((((hasDerivAt_id' x).const_mul c₀).add
        ((hasDerivAt_pow 2 x).const_mul (c₁ / 2))).add
        ((hasDerivAt_pow 3 x).const_mul (c₂ / 3))).add
        ((hasDerivAt_pow 4 x).const_mul (c₃ / 4))).add
        ((hasDerivAt_pow 5 x).const_mul (c₄ / 5))).add
        ((hasDerivAt_pow 6 x).const_mul (c₅ / 6))).add
        ((hasDerivAt_pow 7 x).const_mul (c₆ / 7))).add
        ((hasDerivAt_pow 8 x).const_mul (c₇ / 8))).add
        ((hasDerivAt_pow 9 x).const_mul (c₈ / 9))
    refine h.congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((by fun_prop : Continuous fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4
        + c₅ * x ^ 5 + c₆ * x ^ 6 + c₇ * x ^ 7 + c₈ * x ^ 8).intervalIntegrable _ _)]
  ring

/-- The density of the floored member on the ramp: `∫₀¹ 5 (ε + (1 - ε) u)² du`. -/
theorem integral_floor_sq (ε : ℝ) :
    ∫ u in (0 : ℝ)..1, (5 * (ε + (1 - ε) * u) ^ 2)
      = 5 / 3 * (1 + ε + ε ^ 2) := by
  have e : (fun u : ℝ ↦ 5 * (ε + (1 - ε) * u) ^ 2)
      = fun u ↦ (5 * ε ^ 2) + (10 * ε - 10 * ε ^ 2) * u + (5 - 10 * ε + 5 * ε ^ 2) * u ^ 2
        + 0 * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 + 0 * u ^ 7 + 0 * u ^ 8 :=
    funext fun u ↦ by ring
  rw [e, integral_poly_eight]
  ring

/-- The weighted density on the ramp: `∫₀¹ (1 - (1 - u)³)² · 5 (ε + (1 - ε) u)² du`. -/
theorem integral_floor_weight_sq (ε : ℝ) :
    ∫ u in (0 : ℝ)..1, ((1 - (1 - u) ^ 3) ^ 2 * (5 * (ε + (1 - ε) * u) ^ 2))
      = 383 / 252 + 41 / 36 * ε + 5 / 9 * ε ^ 2 := by
  have e : (fun u : ℝ ↦ (1 - (1 - u) ^ 3) ^ 2 * (5 * (ε + (1 - ε) * u) ^ 2))
      = fun u ↦ 0 + 0 * u + (45 * ε ^ 2) * u ^ 2 + (90 * ε - 180 * ε ^ 2) * u ^ 3
        + (45 - 270 * ε + 300 * ε ^ 2) * u ^ 4 + (-90 + 330 * ε - 270 * ε ^ 2) * u ^ 5
        + (75 - 210 * ε + 140 * ε ^ 2) * u ^ 6 + (-30 + 70 * ε - 40 * ε ^ 2) * u ^ 7
        + (5 - 10 * ε + 5 * ε ^ 2) * u ^ 8 :=
    funext fun u ↦ by ring
  rw [e, integral_poly_eight]
  ring

/-- The edge density of the weight `1 - (1 - u)³` on the ramp, per unit slope squared. -/
theorem integral_floor_edge (ε : ℝ) :
    ∫ u in (0 : ℝ)..1, (45 * (1 - u) ^ 4 * (ε + (1 - ε) * u) ^ 2
        + 30 * (1 - ε) * (1 - (1 - u) ^ 3) * (1 - u) ^ 2 * (ε + (1 - ε) * u))
      = 31 / 14 + 25 / 7 * ε + 45 / 14 * ε ^ 2 := by
  have e : (fun u : ℝ ↦ 45 * (1 - u) ^ 4 * (ε + (1 - ε) * u) ^ 2
        + 30 * (1 - ε) * (1 - (1 - u) ^ 3) * (1 - u) ^ 2 * (ε + (1 - ε) * u))
      = fun u ↦ (45 * ε ^ 2) + (180 * ε - 360 * ε ^ 2) * u
        + (135 - 900 * ε + 1035 * ε ^ 2) * u ^ 2 + (-450 + 1740 * ε - 1470 * ε ^ 2) * u ^ 3
        + (570 - 1650 * ε + 1125 * ε ^ 2) * u ^ 4 + (-330 + 780 * ε - 450 * ε ^ 2) * u ^ 5
        + (75 - 150 * ε + 75 * ε ^ 2) * u ^ 6 + 0 * u ^ 7 + 0 * u ^ 8 :=
    funext fun u ↦ by ring
  rw [e, integral_poly_eight]
  ring

/-- The von Weizsäcker density on the ramp, per unit slope squared. -/
theorem integral_floor_weizsaecker (ε : ℝ) :
    ∫ u in (0 : ℝ)..1, (5 * (1 - ε) ^ 2 * (1 - (1 - (1 - u) ^ 3) ^ 2))
      = 25 / 14 * (1 - ε) ^ 2 := by
  have e : (fun u : ℝ ↦ 5 * (1 - ε) ^ 2 * (1 - (1 - (1 - u) ^ 3) ^ 2))
      = fun u ↦ (5 * (1 - ε) ^ 2) + 0 * u + (-45 * (1 - ε) ^ 2) * u ^ 2
        + (90 * (1 - ε) ^ 2) * u ^ 3 + (-75 * (1 - ε) ^ 2) * u ^ 4 + (30 * (1 - ε) ^ 2) * u ^ 5
        + (-5 * (1 - ε) ^ 2) * u ^ 6 + 0 * u ^ 7 + 0 * u ^ 8 :=
    funext fun u ↦ by ring
  rw [e, integral_poly_eight]
  ring

/-- The quartic majorant of `(φ²)^{5/3}` on the ramp. -/
theorem integral_floor_quartic (ε : ℝ) :
    ∫ u in (0 : ℝ)..1, ((ε + (1 - ε) * u) ^ 3 * (ε + (1 - ε) * u + 2) / 3)
      = 7 / 30 * (1 + ε + ε ^ 2 + ε ^ 3) + 1 / 15 * ε ^ 4 := by
  have e : (fun u : ℝ ↦ (ε + (1 - ε) * u) ^ 3 * (ε + (1 - ε) * u + 2) / 3)
      = fun u ↦ (2 / 3 * ε ^ 3 + 1 / 3 * ε ^ 4) + (2 * ε ^ 2 - 2 / 3 * ε ^ 3 - 4 / 3 * ε ^ 4) * u
        + (2 * ε - 2 * ε ^ 2 - 2 * ε ^ 3 + 2 * ε ^ 4) * u ^ 2
        + (2 / 3 - 2 / 3 * ε - 2 * ε ^ 2 + 10 / 3 * ε ^ 3 - 4 / 3 * ε ^ 4) * u ^ 3
        + (1 / 3 - 4 / 3 * ε + 2 * ε ^ 2 - 4 / 3 * ε ^ 3 + 1 / 3 * ε ^ 4) * u ^ 4 + 0 * u ^ 5
        + 0 * u ^ 6 + 0 * u ^ 7 + 0 * u ^ 8 :=
    funext fun u ↦ by ring
  rw [e, integral_poly_eight]
  ring

/-- The integrals of `H ∘ φ_{1,1/10}` over `[0, 1]` through the ramp integral `∫₀¹ H`. -/
theorem integral_trapPhi_tenth {H : ℝ → ℝ} (hH : Continuous H) :
    ∫ x in (0 : ℝ)..1, H (trapPhi 1 (1 / 10) x) = (∫ u in (0 : ℝ)..1, H u) / 5 + 4 / 5 * H 1 := by
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have e : ∫ x in (0 : ℝ)..1, H (trapPhi 1 (1 / 10) x)
      = ∫ x in (0 : ℝ)..1, H (trapProfile (1 / 10) x) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hy' : trapPhi 1 (1 / 10) y = trapProfile (1 / 10) y := by
      rcases eq_or_lt_of_le hy.2 with h | h
      · rw [h, trapPhi, Int.fract_one, trapProfile_zero ha, trapProfile_one ha, mul_zero]
      · rw [trapPhi, Int.fract_eq_self.2 ⟨hy.1, h⟩, Real.sqrt_one, one_mul]
    simp only [hy']
  rw [e, integral_trapProfile ha (by norm_num) hH]
  ring

/-- `(5 p²)^{5/3} ≤ 5^{5/3} p³ (p + 2)/3` for `p ≥ 0`: with `z = p^{1/3}` the gap is
`5^{5/3} z⁹ (z - 1)² (z + 2)/3`. -/
theorem rpow_five_thirds_le_quartic {p : ℝ} (hp : 0 ≤ p) :
    (5 * p ^ 2) ^ ((5 : ℝ) / 3) ≤ 5 ^ ((5 : ℝ) / 3) * (p ^ 3 * (p + 2) / 3) := by
  rw [Real.mul_rpow (by norm_num) (sq_nonneg p)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨z, hz0, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ^ 3 = p :=
    ⟨p ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hp _, Real.rpow_inv_natCast_pow hp (by norm_num)⟩
  have e1 : (z ^ 3) ^ 2 = z ^ ((6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    ring
  have e2 : ((6 : ℕ) : ℝ) * (5 / 3) = ((10 : ℕ) : ℝ) := by norm_num
  rw [e1, ← Real.rpow_mul hz0, e2, Real.rpow_natCast]
  nlinarith [mul_nonneg (pow_nonneg hz0 9)
    (mul_nonneg (sq_nonneg (z - 1)) (by linarith : (0 : ℝ) ≤ z + 2))]

/-- The margin of the floored trapezoid on `[0, 2/5]`: the difference is a polynomial of degree
`12` in `ε` whose Bernstein coefficients in `5 ε / 2` are positive, the least `195.29`. -/
theorem floored_margin {N M E V xb ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 2 / 5)
    (hN : N = 13 / 3 + 1 / 3 * ε + 1 / 3 * ε ^ 2)
    (hM : M = 5423 / 1260 + 41 / 180 * ε + 1 / 9 * ε ^ 2)
    (hE : E = 310 / 7 + 500 / 7 * ε + 450 / 7 * ε ^ 2) (hV : V = 250 / 7 * (1 - ε) ^ 2)
    (hxb : xb = 127 / 150 + 7 / 150 * ε + 7 / 150 * ε ^ 2 + 7 / 150 * ε ^ 3 + 1 / 75 * ε ^ 4) :
    91157 / 10000 * 5 ^ 5 * xb ^ 3
      ≤ 3 * N ^ 2 * (9869 / 1000 * (M ^ 3 / 3 + M ^ 2 / 2 + M / 6) - E + V) := by
  subst hN hM hE hV hxb
  have hs : 0 ≤ 5 * ε := by linarith
  have ht : 0 ≤ 2 - 5 * ε := by linarith
  linarith [mul_nonneg (pow_nonneg hs 0) (pow_nonneg ht 12),
    mul_nonneg (pow_nonneg hs 1) (pow_nonneg ht 11),
    mul_nonneg (pow_nonneg hs 2) (pow_nonneg ht 10),
    mul_nonneg (pow_nonneg hs 3) (pow_nonneg ht 9),
    mul_nonneg (pow_nonneg hs 4) (pow_nonneg ht 8),
    mul_nonneg (pow_nonneg hs 5) (pow_nonneg ht 7),
    mul_nonneg (pow_nonneg hs 6) (pow_nonneg ht 6),
    mul_nonneg (pow_nonneg hs 7) (pow_nonneg ht 5),
    mul_nonneg (pow_nonneg hs 8) (pow_nonneg ht 4),
    mul_nonneg (pow_nonneg hs 9) (pow_nonneg ht 3),
    mul_nonneg (pow_nonneg hs 10) (pow_nonneg ht 2),
    mul_nonneg (pow_nonneg hs 11) (pow_nonneg ht 1),
    mul_nonneg (pow_nonneg hs 12) (pow_nonneg ht 0)]

/-- The floored trapezoid closes the Dirichlet cell bound with the weight `1 - (1 - φ_{1,1/10})³`:
`K₃^cl X³ ≤ 3 N² (π² (M³/3 + M²/2 + M/6) - E + V)` from `X ≤ 5^{5/3} x̄`, the integrals `N`,
`M`, `E`, `V` and `x̄` in closed form, `π² ≥ 9869/1000` and `K₃^cl < 91157/10000`. -/
theorem floored_final {X N M E V xb ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 2 / 5) (hX0 : 0 ≤ X)
    (hX : X ≤ 5 ^ ((5 : ℝ) / 3) * xb) (hN : N = 13 / 3 + 1 / 3 * ε + 1 / 3 * ε ^ 2)
    (hM : M = 5423 / 1260 + 41 / 180 * ε + 1 / 9 * ε ^ 2)
    (hE : E = 310 / 7 + 500 / 7 * ε + 450 / 7 * ε ^ 2) (hV : V = 250 / 7 * (1 - ε) ^ 2)
    (hxb : xb = 127 / 150 + 7 / 150 * ε + 7 / 150 * ε ^ 2 + 7 / 150 * ε ^ 3 + 1 / 75 * ε ^ 4) :
    Kcl3 * X ^ 3 ≤ 3 * N ^ 2 * (π ^ 2 * (M ^ 3 / 3 + M ^ 2 / 2 + M / 6) - E + V) := by
  have hm := floored_margin h0 h1 hN hM hE hV hxb
  have hxb0 : 0 ≤ xb := by
    rw [hxb]
    linarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]
  have hM0 : 0 ≤ M := by
    rw [hM]
    linarith [pow_nonneg h0 2]
  have hcub : 0 ≤ M ^ 3 / 3 + M ^ 2 / 2 + M / 6 :=
    add_nonneg (add_nonneg (div_nonneg (pow_nonneg hM0 3) (by norm_num))
      (div_nonneg (sq_nonneg M) (by norm_num))) (div_nonneg hM0 (by norm_num))
  have hpi : (9869 / 1000 : ℝ) ≤ π ^ 2 := by
    have hp : (31415 / 10000 : ℝ) < π :=
      (by norm_num : (31415 / 10000 : ℝ) = 3.1415).trans_lt Real.pi_gt_d4
    nlinarith [Real.pi_pos]
  have hX3 : X ^ 3 ≤ 5 ^ 5 * xb ^ 3 := by
    have h := pow_le_pow_left₀ hX0 hX 3
    rwa [mul_pow, rpow_five_thirds_pow_three (by norm_num : (0 : ℝ) ≤ 5)] at h
  have hK := Kcl3_lt_sharp
  have hKp := Kcl3_pos
  have hN2 : 0 ≤ 3 * N ^ 2 := by positivity
  calc Kcl3 * X ^ 3 ≤ Kcl3 * (5 ^ 5 * xb ^ 3) := mul_le_mul_of_nonneg_left hX3 hKp.le
    _ ≤ 91157 / 10000 * (5 ^ 5 * xb ^ 3) :=
        mul_le_mul_of_nonneg_right hK.le (mul_nonneg (by norm_num) (pow_nonneg hxb0 3))
    _ = 91157 / 10000 * 5 ^ 5 * xb ^ 3 := by ring
    _ ≤ 3 * N ^ 2 * (9869 / 1000 * (M ^ 3 / 3 + M ^ 2 / 2 + M / 6) - E + V) := hm
    _ ≤ 3 * N ^ 2 * (π ^ 2 * (M ^ 3 / 3 + M ^ 2 / 2 + M / 6) - E + V) := by
        nlinarith [mul_nonneg (mul_nonneg hN2 hcub) (sub_nonneg.2 hpi)]

/-- The floored trapezoid `φ = √5 (ε + (1 - ε) φ_{1,1/10})` with `0 ≤ ε ≤ 2/5` satisfies
`JointLattice φ`: the Dirichlet cell bound with the weight `g = 1 - (1 - φ_{1,1/10})³` covers it.
For `ε > 0` the member is positive everywhere. -/
theorem jointLattice_floored_trapezoid {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 2 / 5) :
    JointLattice (fun y ↦ √5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) y)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun y ↦ √5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) y) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y ↦ 1 - (1 - trapPhi 1 (1 / 10) y) ^ 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set ℝ, K = range (fun k : ℤ ↦ (k : ℝ))
      ∪ range (fun k : ℤ ↦ (k : ℝ) + 1 / 10) ∪ range (fun k : ℤ ↦ (k : ℝ) + (1 - 1 / 10)) :=
    ⟨_, rfl⟩
  suffices h : JointLattice φ by rwa [hφ] at h
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have ha2 : (1 / 10 : ℝ) ≤ 1 / 2 := by norm_num
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq0 : ∀ y, 0 ≤ trapPhi 1 (1 / 10) y := trapPhi_one_nonneg ha
  have hq1 : ∀ y, trapPhi 1 (1 / 10) y ≤ 1 := trapPhi_one_le_one ha
  have hqc : Continuous (trapPhi 1 (1 / 10)) := (trapPhi_one_lipschitz ha).continuous
  have hφx : ∀ y, φ y = √5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) y) := fun y ↦ by rw [hφ]
  have hgx : ∀ y, g y = 1 - (1 - trapPhi 1 (1 / 10) y) ^ 3 := fun y ↦ by rw [hg]
  have hp0 : ∀ y, 0 ≤ ε + (1 - ε) * trapPhi 1 (1 / 10) y := fun y ↦
    add_nonneg h0 (mul_nonneg (by linarith) (hq0 y))
  have hφ0 : ∀ y, 0 ≤ φ y := fun y ↦ by
    rw [hφx y]
    exact mul_nonneg (Real.sqrt_nonneg 5) (hp0 y)
  have hφ2 : ∀ y, φ y ^ 2 = 5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) y) ^ 2 := fun y ↦ by
    rw [hφx y]
    linear_combination (ε + (1 - ε) * trapPhi 1 (1 / 10) y) ^ 2 * hs5
  have hper : Function.Periodic φ 1 := fun y ↦ by
    rw [hφx, hφx, trapPhi_periodic 1 (1 / 10) y]
  have hφc : Continuous φ := by
    rw [hφ]
    exact continuous_const.mul (continuous_const.add (continuous_const.mul hqc))
  have hgp : Function.Periodic g 1 := fun y ↦ by
    rw [hgx, hgx, trapPhi_periodic 1 (1 / 10) y]
  have hgc : Continuous g := by
    rw [hg]
    exact continuous_const.sub ((continuous_const.sub hqc).pow 3)
  have hg0 : g 0 = 0 := by
    rw [hgx, trapPhi_zero ha]
    norm_num
  have hKc : K.Countable := by
    rw [hK]
    exact ((countable_range _).union (countable_range _)).union (countable_range _)
  have hae : ∀ᵐ x ∂volume, x ∉ K := measure_eq_zero_iff_ae_notMem.1 (hKc.measure_zero volume)
  have hqd : ∀ x ∉ K, HasDerivAt (trapPhi 1 (1 / 10)) (deriv (trapPhi 1 (1 / 10)) x) x :=
    fun x hx ↦ (trapPhi_one_differentiableAt ha ha2 (by rwa [hK] at hx)).hasDerivAt
  have hpD : ∀ x ∉ K, HasDerivAt (fun y ↦ ε + (1 - ε) * trapPhi 1 (1 / 10) y)
      ((1 - ε) * deriv (trapPhi 1 (1 / 10)) x) x := fun x hx ↦
    ((hqd x hx).const_mul (1 - ε)).const_add ε
  have hgD : ∀ x ∉ K, HasDerivAt g
      (3 * (1 - trapPhi 1 (1 / 10) x) ^ 2 * deriv (trapPhi 1 (1 / 10)) x) x := fun x hx ↦ by
    have h3 : HasDerivAt (fun y ↦ (1 - trapPhi 1 (1 / 10) y) ^ 3)
        (3 * (1 - trapPhi 1 (1 / 10) x) ^ 2 * -deriv (trapPhi 1 (1 / 10)) x) x :=
      (((hqd x hx).const_sub 1).fun_pow 3).congr_deriv (by norm_num)
    rw [hg]
    exact ((hasDerivAt_const x (1 : ℝ)).sub h3).congr_deriv (by ring)
  have hgd : ∀ x ∉ K, DifferentiableAt ℝ g x := fun x hx ↦ (hgD x hx).differentiableAt
  have hD2 : ∀ x ∉ K, deriv (fun y ↦ φ y ^ 2) x
      = 10 * (1 - ε) * (ε + (1 - ε) * trapPhi 1 (1 / 10) x)
        * deriv (trapPhi 1 (1 / 10)) x := fun x hx ↦ by
    have h2 : HasDerivAt (fun y ↦ (ε + (1 - ε) * trapPhi 1 (1 / 10) y) ^ 2)
        (2 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) * ((1 - ε) * deriv (trapPhi 1 (1 / 10)) x)) x :=
      ((hpD x hx).fun_pow 2).congr_deriv (by norm_num)
    have h5 : HasDerivAt (fun y ↦ 5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) y) ^ 2)
        (10 * (1 - ε) * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) * deriv (trapPhi 1 (1 / 10)) x) x :=
      (h2.const_mul 5).congr_deriv (by ring)
    rw [show (fun y ↦ φ y ^ 2) = fun y ↦ 5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) y) ^ 2 from
      funext hφ2, h5.deriv]
  have hsq : (fun y ↦ √(φ y ^ 2)) = φ := funext fun y ↦ Real.sqrt_sq (hφ0 y)
  have hDs : ∀ x ∉ K, deriv (fun y ↦ √(φ y ^ 2)) x
      = √5 * ((1 - ε) * deriv (trapPhi 1 (1 / 10)) x) := fun x hx ↦ by
    rw [hsq, hφ]
    exact ((hpD x hx).const_mul √5).deriv
  have hqL : ∀ x y, |trapPhi 1 (1 / 10) x - trapPhi 1 (1 / 10) y| ≤ 10 * |x - y| := by
    intro x y
    have h := (trapPhi_one_lipschitz ha).dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal',
      max_eq_left (by norm_num : (0 : ℝ) ≤ (1 / 10)⁻¹),
      (by norm_num : ((1 : ℝ) / 10)⁻¹ = 10)] at h
  have hgL : LipschitzWith (Real.toNNReal 30) g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal', max_eq_left (by norm_num : (0 : ℝ) ≤ 30),
      hgx x, hgx y]
    have hL := hqL x y
    have hu0 := hq0 x
    have hu1 := hq1 x
    have hv0 := hq0 y
    have hv1 := hq1 y
    set u := trapPhi 1 (1 / 10) x
    set v := trapPhi 1 (1 / 10) y
    have e : 1 - (1 - u) ^ 3 - (1 - (1 - v) ^ 3)
        = (u - v) * ((1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2) := by ring
    have hS0 : 0 ≤ (1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
    have hS3 : (1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2 ≤ 3 := by
      nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 2 - u),
        mul_nonneg hv0 (by linarith : (0 : ℝ) ≤ 2 - v),
        mul_nonneg hv0 (by linarith : (0 : ℝ) ≤ 1 - u)]
    rw [e, abs_mul, abs_of_nonneg hS0]
    nlinarith [mul_le_mul_of_nonneg_left hS3 (abs_nonneg (u - v))]
  have hgC : ∀ x, |deriv g x| ≤ 30 := fun x ↦ by
    have h := norm_deriv_le_of_lipschitz (x₀ := x) hgL
    rwa [Real.norm_eq_abs, Real.coe_toNNReal', max_eq_left (by norm_num : (0 : ℝ) ≤ 30)] at h
  have hg1 : ∀ x, |g x| ≤ 1 := fun x ↦ by
    have hb0 : 0 ≤ 1 - trapPhi 1 (1 / 10) x := by linarith [hq1 x]
    have hb1 : 1 - trapPhi 1 (1 / 10) x ≤ 1 := by linarith [hq0 x]
    have c0 := pow_nonneg hb0 3
    have c1 : (1 - trapPhi 1 (1 / 10) x) ^ 3 ≤ 1 := pow_le_one₀ hb0 hb1
    rw [hgx x, abs_le]
    constructor <;> linarith
  have hEpt : ∀ x ∉ K, deriv g x ^ 2 * φ x ^ 2 + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x
      = deriv (trapPhi 1 (1 / 10)) x ^ 2
        * (45 * (1 - trapPhi 1 (1 / 10) x) ^ 4 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2
          + 30 * (1 - ε) * (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) * (1 - trapPhi 1 (1 / 10) x) ^ 2
            * (ε + (1 - ε) * trapPhi 1 (1 / 10) x)) := fun x hx ↦ by
    rw [(hgD x hx).deriv, hD2 x hx, hφ2 x, hgx x]
    ring
  have hVpt : ∀ x ∉ K, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2
      = deriv (trapPhi 1 (1 / 10)) x ^ 2
        * (5 * (1 - ε) ^ 2 * (1 - (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) ^ 2)) := fun x hx ↦ by
    rw [hDs x hx, hgx x]
    linear_combination (1 - (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) ^ 2)
      * ((1 - ε) * deriv (trapPhi 1 (1 / 10)) x) ^ 2 * hs5
  have hN : ∫ x in (0 : ℝ)..1, φ x ^ 2 = 13 / 3 + 1 / 3 * ε + 1 / 3 * ε ^ 2 := by
    have e1 : ∫ x in (0 : ℝ)..1, φ x ^ 2
        = ∫ x in (0 : ℝ)..1, 5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ hφ2 x
    have e2 : ∫ x in (0 : ℝ)..1, 5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2
        = (∫ u in (0 : ℝ)..1, 5 * (ε + (1 - ε) * u) ^ 2) / 5
          + 4 / 5 * (5 * (ε + (1 - ε) * 1) ^ 2) :=
      integral_trapPhi_tenth (H := fun u ↦ 5 * (ε + (1 - ε) * u) ^ 2) (by fun_prop)
    rw [e1, e2, integral_floor_sq]
    ring
  have hM : ∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2 = 5423 / 1260 + 41 / 180 * ε + 1 / 9 * ε ^ 2 := by
    have e1 : ∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2
        = ∫ x in (0 : ℝ)..1, (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) ^ 2
          * (5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by simp only [hgx x, hφ2 x]
    have e2 : ∫ x in (0 : ℝ)..1, (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) ^ 2
          * (5 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2)
        = (∫ u in (0 : ℝ)..1, (1 - (1 - u) ^ 3) ^ 2 * (5 * (ε + (1 - ε) * u) ^ 2)) / 5
          + 4 / 5 * ((1 - (1 - 1) ^ 3) ^ 2 * (5 * (ε + (1 - ε) * 1) ^ 2)) :=
      integral_trapPhi_tenth (H := fun u ↦ (1 - (1 - u) ^ 3) ^ 2 * (5 * (ε + (1 - ε) * u) ^ 2))
        (by fun_prop)
    rw [e1, e2, integral_floor_weight_sq]
    ring
  have hE : ∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
      + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x) = 310 / 7 + 500 / 7 * ε + 450 / 7 * ε ^ 2 := by
    have e1 : ∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
          + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x)
        = ∫ x in (0 : ℝ)..1, deriv (trapPhi 1 (1 / 10)) x ^ 2
          * (45 * (1 - trapPhi 1 (1 / 10) x) ^ 4 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2
            + 30 * (1 - ε) * (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) * (1 - trapPhi 1 (1 / 10) x) ^ 2
              * (ε + (1 - ε) * trapPhi 1 (1 / 10) x)) :=
      intervalIntegral.integral_congr_ae (by filter_upwards [hae] with x hx _ using hEpt x hx)
    have e2 : ∫ x in (0 : ℝ)..1, deriv (trapPhi 1 (1 / 10)) x ^ 2
          * (45 * (1 - trapPhi 1 (1 / 10) x) ^ 4 * (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 2
            + 30 * (1 - ε) * (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) * (1 - trapPhi 1 (1 / 10) x) ^ 2
              * (ε + (1 - ε) * trapPhi 1 (1 / 10) x))
        = 2 / (1 / 10) * ∫ u in (0 : ℝ)..1, (45 * (1 - u) ^ 4 * (ε + (1 - ε) * u) ^ 2
          + 30 * (1 - ε) * (1 - (1 - u) ^ 3) * (1 - u) ^ 2
            * (ε + (1 - ε) * u)) :=
      integral_deriv_sq_trapPhi_one ha ha2
        (H := fun u ↦ 45 * (1 - u) ^ 4 * (ε + (1 - ε) * u) ^ 2
          + 30 * (1 - ε) * (1 - (1 - u) ^ 3) * (1 - u) ^ 2
            * (ε + (1 - ε) * u)) (by fun_prop)
    rw [e1, e2, integral_floor_edge]
    ring
  have hV : ∫ x in (0 : ℝ)..1, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2
      = 250 / 7 * (1 - ε) ^ 2 := by
    have e1 : ∫ x in (0 : ℝ)..1, (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2
        = ∫ x in (0 : ℝ)..1, deriv (trapPhi 1 (1 / 10)) x ^ 2
          * (5 * (1 - ε) ^ 2 * (1 - (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) ^ 2)) :=
      intervalIntegral.integral_congr_ae (by filter_upwards [hae] with x hx _ using hVpt x hx)
    have e2 : ∫ x in (0 : ℝ)..1, deriv (trapPhi 1 (1 / 10)) x ^ 2
          * (5 * (1 - ε) ^ 2 * (1 - (1 - (1 - trapPhi 1 (1 / 10) x) ^ 3) ^ 2))
        = 2 / (1 / 10) * ∫ u in (0 : ℝ)..1, 5 * (1 - ε) ^ 2 * (1 - (1 - (1 - u) ^ 3) ^ 2) :=
      integral_deriv_sq_trapPhi_one ha ha2
        (H := fun u ↦ 5 * (1 - ε) ^ 2 * (1 - (1 - (1 - u) ^ 3) ^ 2)) (by fun_prop)
    rw [e1, e2, integral_floor_weizsaecker]
    ring
  have hXle : ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)
      ≤ 5 ^ ((5 : ℝ) / 3) * (127 / 150 + 7 / 150 * ε + 7 / 150 * ε ^ 2 + 7 / 150 * ε ^ 3
        + 1 / 75 * ε ^ 4) := by
    have hHc : Continuous fun u : ℝ ↦ (ε + (1 - ε) * u) ^ 3 * (ε + (1 - ε) * u + 2) / 3 := by
      fun_prop
    have hmono : ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)
        ≤ ∫ x in (0 : ℝ)..1, 5 ^ ((5 : ℝ) / 3) * ((ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 3
          * (ε + (1 - ε) * trapPhi 1 (1 / 10) x + 2) / 3) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x _ ↦ ?_
      · exact ((hφc.pow 2).rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 0 1
      · exact (continuous_const.mul (hHc.comp hqc)).intervalIntegrable 0 1
      · simp only [hφ2 x]
        exact rpow_five_thirds_le_quartic (hp0 x)
    have e2 : ∫ x in (0 : ℝ)..1, (ε + (1 - ε) * trapPhi 1 (1 / 10) x) ^ 3
          * (ε + (1 - ε) * trapPhi 1 (1 / 10) x + 2) / 3
        = (∫ u in (0 : ℝ)..1, (ε + (1 - ε) * u) ^ 3 * (ε + (1 - ε) * u + 2) / 3) / 5
          + 4 / 5 * ((ε + (1 - ε) * 1) ^ 3 * (ε + (1 - ε) * 1 + 2) / 3) :=
      integral_trapPhi_tenth hHc
    rw [intervalIntegral.integral_const_mul, e2, integral_floor_quartic] at hmono
    refine hmono.trans_eq ?_
    ring
  have hX0 : 0 ≤ ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  exact jointLattice_of_dirichletWeight hper hKc hgc hgp hg0 hgd hg1 hgC
    (floored_final h0 h1 hX0 hXle hN hM hE hV rfl)

end LiebThirringSum
