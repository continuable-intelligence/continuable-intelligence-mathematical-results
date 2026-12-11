import Mathlib

set_option autoImplicit false

/-!
# The distance of an oscillating radial function from radial polynomials
-/

namespace RidgeDepthSeparation

open MeasureTheory intervalIntegral

/-- The integral of `sin²` over a half period. -/
theorem integral_sin_sq_half {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    ∫ t in (j / (2 * M) : ℝ)..((j + 1) / (2 * M)), Real.sin (2 * Real.pi * M * t) ^ 2 =
      1 / (4 * M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : 2 * Real.pi * M ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hc, integral_sin_sq]
  have h1 : 2 * Real.pi * M * (j / (2 * M)) = j * Real.pi := by field_simp
  have h2 : 2 * Real.pi * M * ((j + 1) / (2 * M)) = ((j + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp
  rw [h1, h2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, smul_eq_mul]
  push_cast
  field_simp
  ring

theorem sin_nonneg_half {M : ℕ} (hM : 1 ≤ M) (k : ℕ) {t : ℝ} (h1 : (2 * k : ℕ) / (2 * M) ≤ t)
    (h2 : t ≤ ((2 * k : ℕ) + 1) / (2 * M)) : 0 ≤ Real.sin (2 * Real.pi * M * t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  push_cast at h1 h2
  rw [← Real.sin_sub_nat_mul_two_pi _ k]
  have := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)

theorem sin_nonpos_half {M : ℕ} (hM : 1 ≤ M) (k : ℕ) {t : ℝ}
    (h1 : (2 * k + 1 : ℕ) / (2 * M) ≤ t) (h2 : t ≤ ((2 * k + 1 : ℕ) + 1) / (2 * M)) :
    Real.sin (2 * Real.pi * M * t) ≤ 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  push_cast at h1 h2
  rw [← Real.sin_sub_nat_mul_two_pi _ (k + 1)]
  have := Real.pi_pos
  push_cast
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)

/-- A lower bound on a half period where the sine and `h` have opposite signs. -/
theorem half_period_bound {M : ℕ} (hM : 1 ≤ M) (j : ℕ) {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ∀ t ∈ Set.Ioo (j / (2 * M) : ℝ) ((j + 1) / (2 * M)),
      Real.sin (2 * Real.pi * M * t) * h t ≤ 0) :
    1 / (16 * M : ℝ) ≤ ∫ t in (j / (2 * M) : ℝ)..((j + 1) / (2 * M)),
      (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : (j / (2 * M) : ℝ) ≤ (j + 1) / (2 * M) := by gcongr; linarith
  have h1 : (1 / (16 * M : ℝ)) = ∫ t in (j / (2 * M) : ℝ)..((j + 1) / (2 * M)),
      1 / 4 * Real.sin (2 * Real.pi * M * t) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_half hM]
    field_simp
    norm_num
  rw [h1]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hle
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have := hs t ht
  nlinarith [sq_nonneg (h t)]

/-- A lower bound on a full period where `h` has no zero, or vanishes identically. -/
theorem period_bound {M : ℕ} (hM : 1 ≤ M) (k : ℕ) {h : ℝ → ℝ} (hc : Continuous h)
    (hz : (∀ t ∈ Set.Ioo ((2 * k : ℕ) / (2 * M) : ℝ) (((2 * k + 1 : ℕ) + 1) / (2 * M)), h t ≠ 0) ∨
      ∀ t ∈ Set.Ioo ((2 * k : ℕ) / (2 * M) : ℝ) (((2 * k + 1 : ℕ) + 1) / (2 * M)), h t = 0) :
    1 / (16 * M : ℝ) ≤ ∫ t in ((2 * k : ℕ) / (2 * M) : ℝ)..(((2 * k + 1 : ℕ) + 1) / (2 * M)),
      (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun t => (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have hmid : (((2 * k : ℕ) + 1) / (2 * M) : ℝ) = (2 * k + 1 : ℕ) / (2 * M) := by push_cast; rfl
  have hle1 : ((2 * k : ℕ) / (2 * M) : ℝ) ≤ ((2 * k : ℕ) + 1) / (2 * M) := by gcongr; linarith
  have hle2 : ((2 * k + 1 : ℕ) / (2 * M) : ℝ) ≤ ((2 * k + 1 : ℕ) + 1) / (2 * M) := by
    gcongr; linarith
  have hsplit := integral_add_adjacent_intervals
    (hi ((2 * k : ℕ) / (2 * M)) (((2 * k : ℕ) + 1) / (2 * M)))
    (hi (((2 * k : ℕ) + 1) / (2 * M)) (((2 * k + 1 : ℕ) + 1) / (2 * M)))
  rw [← hsplit]
  have hn1 : 0 ≤ ∫ t in ((2 * k : ℕ) / (2 * M) : ℝ)..(((2 * k : ℕ) + 1) / (2 * M)),
      (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2 :=
    integral_nonneg hle1 fun t _ => sq_nonneg _
  have hn2 : 0 ≤ ∫ t in ((2 * k + 1 : ℕ) / (2 * M) : ℝ)..(((2 * k + 1 : ℕ) + 1) / (2 * M)),
      (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2 :=
    integral_nonneg hle2 fun t _ => sq_nonneg _
  rw [hmid] at hn1 hsplit hle1 ⊢
  -- the sign of `h`
  have hsign : (∀ t ∈ Set.Ioo ((2 * k : ℕ) / (2 * M) : ℝ) (((2 * k + 1 : ℕ) + 1) / (2 * M)),
      0 ≤ h t) ∨
      ∀ t ∈ Set.Ioo ((2 * k : ℕ) / (2 * M) : ℝ) (((2 * k + 1 : ℕ) + 1) / (2 * M)), h t ≤ 0 := by
    rcases hz with hz | hz
    · by_contra hcon
      push Not at hcon
      obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hcon
      obtain ⟨z, hz1, hz2⟩ := isPreconnected_Ioo.intermediate_value hx hy hc.continuousOn
        ⟨hx0.le, hy0.le⟩
      exact hz z hz1 hz2
    · exact Or.inl fun t ht => (hz t ht).ge
  rcases hsign with hp | hp
  · have := half_period_bound hM (2 * k + 1) hc fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (sin_nonpos_half hM k ht.1.le ht.2.le)
        (hp t ⟨lt_of_le_of_lt hle1 ht.1, ht.2⟩)
    linarith
  · have := half_period_bound hM (2 * k) hc fun t ht =>
      mul_nonpos_of_nonneg_of_nonpos (sin_nonneg_half hM k ht.1.le ht.2.le)
        (hp t ⟨ht.1, lt_of_lt_of_le (ht.2.trans_eq hmid) hle2⟩)
    rw [hmid] at this
    linarith

/-- A continuous function with few zeros in `(0, 1)`, or the zero function, is far from an
oscillating sine. -/
theorem oscillation_bound {M : ℕ} (hM : 1 ≤ M) {h : ℝ → ℝ} (hc : Continuous h) (Z : Finset ℝ)
    (hZ : (∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = 0 → t ∈ Z) ∨ ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = 0) :
    ((M : ℝ) - Z.card) / (16 * M) ≤
      ∫ t in (0 : ℝ)..1, (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2 := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set f : ℝ → ℝ := fun t => (1 / 2 * Real.sin (2 * Real.pi * M * t) - h t) ^ 2
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have hsum := sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k / M : ℝ)) (n := M) fun k _ => hi _ _
  simp only [Nat.cast_zero, zero_div, div_self hM'.ne'] at hsum
  rw [← hsum]
  set bad := Z.image fun z => ⌊(M : ℝ) * z⌋₊
  have hcard : bad.card ≤ Z.card := Finset.card_image_le
  have e1 : ∀ k : ℕ, ((2 * k : ℕ) / (2 * M) : ℝ) = k / M := fun k => by push_cast; field_simp
  have e2 : ∀ k : ℕ, (((2 * k + 1 : ℕ) + 1) / (2 * M) : ℝ) = ((k + 1 : ℕ) : ℝ) / M := fun k => by
    push_cast; field_simp; ring
  have hk : ∀ k ∈ Finset.range M \ bad, 1 / (16 * M : ℝ) ≤
      ∫ t in (k / M : ℝ)..((k + 1 : ℕ) : ℝ) / M, f t := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_range] at hk
    have hsub : ∀ t ∈ Set.Ioo (k / M : ℝ) (((k + 1 : ℕ) : ℝ) / M), t ∈ Set.Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨lt_of_le_of_lt (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
      rw [div_le_one hM']
      exact_mod_cast hk.1
    have := period_bound hM k hc
    rw [e1, e2] at this
    refine this ?_
    rcases hZ with hZ | hZ
    · refine Or.inl fun t ht h0 => hk.2 ?_
      refine Finset.mem_image.2 ⟨t, hZ t (hsub t ht) h0, ?_⟩
      rw [Nat.floor_eq_iff (mul_nonneg hM'.le (hsub t ht).1.le)]
      have h1 := (div_lt_iff₀ hM').1 ht.1
      have h2 := (lt_div_iff₀ hM').1 ht.2
      push_cast at h2
      constructor <;> linarith
    · exact Or.inr fun t ht => hZ t (hsub t ht)
  have hnn : ∀ k ∈ Finset.range M, 0 ≤ ∫ t in (k / M : ℝ)..((k + 1 : ℕ) : ℝ) / M, f t :=
    fun k _ => integral_nonneg (by gcongr; exact_mod_cast k.le_succ) fun t _ => sq_nonneg _
  have hcard2 : M - Z.card ≤ (Finset.range M \ bad).card := by
    have := Finset.le_card_sdiff bad (Finset.range M)
    rw [Finset.card_range] at this
    omega
  have hcard3 : (M : ℝ) - Z.card ≤ (Finset.range M \ bad).card := by
    have : (M : ℝ) ≤ Z.card + (Finset.range M \ bad).card := by exact_mod_cast (by omega)
    linarith
  calc ((M : ℝ) - Z.card) / (16 * M) = ((M : ℝ) - Z.card) * (1 / (16 * M)) := by ring
    _ ≤ (Finset.range M \ bad).card * (1 / (16 * M)) := by gcongr
    _ = ∑ k ∈ Finset.range M \ bad, 1 / (16 * M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range M \ bad, ∫ t in (k / M : ℝ)..((k + 1 : ℕ) : ℝ) / M, f t :=
      Finset.sum_le_sum hk
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k hk _ => hnn k hk

/-- Integration of a radial function over the unit ball: `|x|^d` is uniform on `[0, 1]`. -/
theorem integral_radial_closedBall {d : ℕ} (hd : 1 ≤ d) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, F ‖x‖ =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ t in (0 : ℝ)..1, F (t ^ (d : ℝ)⁻¹) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : d ≠ 0 := by omega
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ((Set.Iic (1 : ℝ)).indicator F)
  have h2 : ∀ x : EuclideanSpace ℝ (Fin d), (Set.Iic (1 : ℝ)).indicator F ‖x‖ =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun x => F ‖x‖) x := by
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa using hx), Set.indicator_of_mem (by simpa using hx)]
    · rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_notMem (by simpa using hx)]
  have h3 : ∀ y : ℝ, y ^ (d - 1) • (Set.Iic (1 : ℝ)).indicator F y =
      (Set.Iic (1 : ℝ)).indicator (fun y => y ^ (d - 1) * F y) y := by
    intro y
    by_cases hy : y ∈ Set.Iic (1 : ℝ)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]
  simp only [h2, finrank_euclideanSpace_fin, h3] at h1
  rw [MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
    setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le zero_le_one] at h1
  have h4 : ∫ y in (0 : ℝ)..1, (fun t => F (t ^ (d : ℝ)⁻¹)) (y ^ d) * (d * y ^ (d - 1)) =
      ∫ t in (0 : ℝ) ^ d..1 ^ d, F (t ^ (d : ℝ)⁻¹) := by
    refine intervalIntegral.integral_comp_mul_deriv (f := fun y => y ^ d)
      (f' := fun y => d * y ^ (d - 1)) (g := fun t => F (t ^ (d : ℝ)⁻¹))
      (fun y _ => by simpa using hasDerivAt_pow d y) (by fun_prop) ?_
    exact hF.comp (Real.continuous_rpow_const (by positivity))
  have h5 : ∫ y in (0 : ℝ)..1, (fun t => F (t ^ (d : ℝ)⁻¹)) (y ^ d) * (d * y ^ (d - 1)) =
      d * ∫ y in (0 : ℝ)..1, y ^ (d - 1) * F y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp only []
    rw [Real.pow_rpow_inv_natCast hy.1 hd0]; ring
  rw [zero_pow hd0, one_pow] at h4
  rw [h1, ← h4, h5, nsmul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def,
    Measure.addHaar_closedBall_eq_addHaar_ball]
  ring

/-- The squared distance of `1 / 2 + sin (2 π M |x|^d) / 2` from the radial polynomials of degree
`< m` in `|x|²`, in `L²` of the unit ball. -/
theorem energy_bound {d : ℕ} (hd : 1 ≤ d) {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) (q : Polynomial ℝ)
    (hq : q.degree < m) :
    ((M : ℝ) - m + 1) / (16 * M) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * ‖x‖ ^ d) - q.eval (‖x‖ ^ 2)) ^ 2 := by
  classical
  have hM : 1 ≤ M := hm.trans hmM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hd0 : d ≠ 0 := by omega
  have hr : Continuous fun t : ℝ => t ^ (d : ℝ)⁻¹ := Real.continuous_rpow_const (by positivity)
  rw [integral_radial_closedBall hd (fun y => (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * y ^ d) -
    q.eval (y ^ 2)) ^ 2) (by have := q.continuous; fun_prop), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  set q' := q - Polynomial.C (1 / 2) with hq'
  have hdeg : q'.natDegree ≤ m - 1 := by
    have h1 : q'.degree < m := by
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt hq ?_)
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hm)
    rcases eq_or_ne q' 0 with h0 | h0
    · rw [h0]; simp
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).2 h1
      omega
  set Z : Finset ℝ := q'.roots.toFinset.image fun u => √u ^ d
  have hZc : Z.card ≤ m - 1 :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' q').trans hdeg))
  set h : ℝ → ℝ := fun t => q'.eval ((t ^ (d : ℝ)⁻¹) ^ 2) with hh
  have hcont : Continuous h := q'.continuous.comp (hr.pow 2)
  have hZ : (∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = 0 → t ∈ Z) ∨ ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = 0 := by
    rcases eq_or_ne q' 0 with h0 | h0
    · exact Or.inr fun t _ => by simp [hh, h0]
    · refine Or.inl fun t ht h1 => Finset.mem_image.2 ⟨(t ^ (d : ℝ)⁻¹) ^ 2, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]; exact h1
      · rw [Real.sqrt_sq (Real.rpow_nonneg ht.1.le _), Real.rpow_inv_natCast_pow ht.1.le hd0]
  have hb := oscillation_bound hM hcont Z hZ
  have hZc' : (Z.card : ℝ) ≤ m - 1 := by
    have : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [hm]; ring
    rw [← this]; exact_mod_cast hZc
  calc ((M : ℝ) - m + 1) / (16 * M) ≤ ((M : ℝ) - Z.card) / (16 * M) := by gcongr; linarith
    _ ≤ _ := hb
    _ = _ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [hh, hq', Polynomial.eval_sub, Polynomial.eval_C]
      rw [Real.rpow_inv_natCast_pow ht.1 hd0]
      ring

end RidgeDepthSeparation
