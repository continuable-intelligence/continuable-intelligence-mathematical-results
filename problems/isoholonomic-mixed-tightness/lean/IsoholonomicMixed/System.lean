import IsoholonomicMixed.Sphere

/-! # A finite system of horizontal columns

For columns with positive weights, the weighted length dominates the column bounds; equality forces
all columns to run with proportional speeds along one common parameter. -/

namespace IsoholonomicMixed

open Set MeasureTheory

theorem primitive_hasDeriv {g : ℝ → ℝ} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun u => ∫ x in (0 : ℝ)..u, g x) (g t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  exact intervalIntegral.integral_hasDerivWithinAt_right (hg.mono hsub).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

theorem eq_zero_of_integral {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hi : ∫ x in (0 : ℝ)..T, g x = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    g t = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (h0 t ht)
  have := intervalIntegral.integral_pos hT hg (fun x hx => h0 x (Ioc_subset_Icc_self hx))
    ⟨t, ht, h⟩
  exact this.ne' hi

/-- A normalized parameter from a nonnegative speed of positive integral. -/
theorem exists_parameter {g : ℝ → ℝ} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hg0 : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hpos : 0 < ∫ x in (0 : ℝ)..T, g x) :
    ∃ τ τ' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ τ' t) ∧ τ 0 = 0 ∧ τ T = 1 ∧
      ∀ t, g t = (∫ x in (0 : ℝ)..T, g x) * τ' t := by
  refine ⟨fun t => (∫ x in (0 : ℝ)..t, g x) / ∫ x in (0 : ℝ)..T, g x,
    fun t => g t / ∫ x in (0 : ℝ)..T, g x, fun t ht => (primitive_hasDeriv hg ht).div_const _,
    fun t ht => div_nonneg (hg0 t ht) hpos.le, by simp, div_self hpos.ne', fun t => ?_⟩
  field_simp

theorem linear_parameter {T : ℝ} (hT : 0 < T) :
    ∃ τ τ' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ τ' t) ∧ τ 0 = 0 ∧ τ T = 1 :=
  ⟨fun t => t / T, fun _ => 1 / T, fun t _ => (hasDerivWithinAt_id t _).div_const T,
    fun _ _ => by positivity, by simp, div_self hT.ne'⟩

variable {X G : Type*} [Fintype X] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem system_bound {w q : X → ℝ} {T : ℝ} (hT : 0 < T) (hw : ∀ x, 0 < w x)
    (h0 : ∀ x, 0 ≤ q x) (h1 : ∀ x, q x ≤ 1) {f f' : X → ℝ → G}
    (hf : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (f x) (f' x t) (Icc 0 T) t)
    (hfc : ∀ x, ContinuousOn (f' x) (Icc 0 T))
    (hn : ∀ x, ∀ t ∈ Icc 0 T, ‖f x t‖ = 1)
    (hh : ∀ x, ∀ t ∈ Icc 0 T, inner ℂ (f x t) (f' x t) = 0)
    (hend : ∀ x, f x T = Complex.exp (-(2 * Real.pi * Complex.I) * q x) • f x 0) :
    ∑ x, w x * (4 * Real.pi ^ 2 * (q x - q x ^ 2)) ≤
        (∫ t in (0 : ℝ)..T, √(∑ x, w x * ‖f' x t‖ ^ 2)) ^ 2 ∧
      ((∫ t in (0 : ℝ)..T, √(∑ x, w x * ‖f' x t‖ ^ 2)) ^ 2 =
          ∑ x, w x * (4 * Real.pi ^ 2 * (q x - q x ^ 2)) →
        ∃ τ τ' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t) ∧
          (∀ t ∈ Icc 0 T, 0 ≤ τ' t) ∧ τ 0 = 0 ∧ τ T = 1 ∧
          ∀ x, ∀ t ∈ Icc 0 T, ‖f' x t‖ = √(4 * Real.pi ^ 2 * (q x - q x ^ 2)) * τ' t) := by
  set s : X → ℝ → ℝ := fun x t => ‖f' x t‖ with hs
  have hsc : ∀ x, ContinuousOn (s x) (Icc 0 T) := fun x => (hfc x).norm
  have hs0 : ∀ x t, 0 ≤ s x t := fun x t => norm_nonneg _
  set ℓ : X → ℝ := fun x => ∫ t in (0 : ℝ)..T, s x t with hℓ
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x => intervalIntegral.integral_nonneg hT.le fun t _ => hs0 x t
  set b : X → ℝ := fun x => 4 * Real.pi ^ 2 * (q x - q x ^ 2) with hb
  have hb0 : ∀ x, 0 ≤ b x := fun x => by
    have : 0 ≤ q x - q x ^ 2 := by nlinarith [h0 x, h1 x]
    simp only [hb]; positivity
  have hint : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) → IntervalIntegrable g volume 0 T := by
    intro g hg
    exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT.le])
  -- the bound of one column
  have hcol : ∀ x, b x ≤ ℓ x ^ 2 := by
    intro x
    rcases (hℓ0 x).eq_or_lt with h | h
    · obtain ⟨τ, τ', hτ, hτ0, e0, e1⟩ := linear_parameter hT
      have := column_bound (L := 0) hT.le (hf x) (hn x) (hh x) (hend x) hτ hτ0 e0 e1
        (fun t ht => by
          rw [zero_mul]
          exact eq_zero_of_integral hT (hsc x) (fun t _ => hs0 x t) h.symm ht)
      rw [← h]
      exact this
    · obtain ⟨τ, τ', hτ, hτ0, e0, e1, hg⟩ := exists_parameter (hsc x) (fun t _ => hs0 x t) h
      exact column_bound hT.le (hf x) (hn x) (hh x) (hend x) hτ hτ0 e0 e1 fun t _ => hg t
  set v : ℝ → ℝ := fun t => √(∑ x, w x * s x t ^ 2) with hv
  have hvc : ContinuousOn v (Icc 0 T) :=
    (continuousOn_finsetSum _ fun x _ => ((hsc x).pow 2).const_smul (w x)).sqrt
  have hv0 : ∀ t, 0 ≤ v t := fun t => Real.sqrt_nonneg _
  have hvsq : ∀ t, v t ^ 2 = ∑ x, w x * s x t ^ 2 := fun t =>
    Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (sq_nonneg _))
  change ∑ x, w x * b x ≤ (∫ t in (0 : ℝ)..T, v t) ^ 2 ∧
    ((∫ t in (0 : ℝ)..T, v t) ^ 2 = ∑ x, w x * b x → _)
  set Λ := ∫ t in (0 : ℝ)..T, v t with hΛ
  have hΛ0 : 0 ≤ Λ := intervalIntegral.integral_nonneg hT.le fun t _ => hv0 t
  set M := √(∑ x, w x * ℓ x ^ 2) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = ∑ x, w x * ℓ x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (sq_nonneg _))
  -- Cauchy-Schwarz
  have hcs : ∀ t, ∑ x, w x * ℓ x * s x t ≤ M * v t := by
    intro t
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(w x) * ℓ x)
      (fun x => √(w x) * s x t)
    have e : ∀ x, √(w x) ^ 2 = w x := fun x => Real.sq_sqrt (hw x).le
    simp only [mul_pow, e] at h
    rw [← hMsq, ← hvsq, ← mul_pow] at h
    have e2 : ∑ x, √(w x) * ℓ x * (√(w x) * s x t) = ∑ x, w x * ℓ x * s x t :=
      Finset.sum_congr rfl fun x _ => by rw [← e x]; ring_nf; rw [Real.sqrt_sq_eq_abs]; simp [e]
    rw [e2] at h
    exact le_of_sq_le_sq h (mul_nonneg hM0 (hv0 t))
  have hsx : ∀ x, ContinuousOn (fun t => w x * ℓ x * s x t) (Icc 0 T) := fun x =>
    (hsc x).const_smul (w x * ℓ x)
  have hMv : ContinuousOn (fun t => M * v t) (Icc 0 T) := hvc.const_smul M
  have hsumc : ContinuousOn (fun t => ∑ x, w x * ℓ x * s x t) (Icc 0 T) :=
    continuousOn_finsetSum _ fun x _ => hsx x
  have hsumI : ∫ t in (0 : ℝ)..T, ∑ x, w x * ℓ x * s x t = M ^ 2 := by
    rw [intervalIntegral.integral_finsetSum fun x _ => hint (hsx x), hMsq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [hℓ]; ring
  have hvI : ∫ t in (0 : ℝ)..T, M * v t = M * Λ := intervalIntegral.integral_const_mul _ _
  have hMΛ : M ≤ Λ := by
    have h := intervalIntegral.integral_mono_on hT.le (hint hsumc) (hint hMv)
      fun t _ => hcs t
    have h' : M ^ 2 ≤ M * Λ := by
      rw [← hsumI, ← hvI]; exact h
    rcases hM0.eq_or_lt with h0 | h0
    · rw [← h0]; exact hΛ0
    · nlinarith
  have hbM : ∑ x, w x * b x ≤ M ^ 2 := by
    rw [hMsq]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcol x) (hw x).le
  refine ⟨hbM.trans (pow_le_pow_left₀ hM0 hMΛ 2), fun heq => ?_⟩
  have hMΛ2 : M ^ 2 = Λ ^ 2 :=
    le_antisymm (pow_le_pow_left₀ hM0 hMΛ 2) (heq ▸ hbM)
  have hMeq : M = Λ := (pow_left_inj₀ hM0 hΛ0 two_ne_zero).1 hMΛ2
  have hℓb : ∀ x, ℓ x = √(b x) := by
    have hz : ∑ x, (w x * ℓ x ^ 2 - w x * b x) = 0 := by
      rw [Finset.sum_sub_distrib, ← hMsq, hMΛ2, heq, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      sub_nonneg.2 (mul_le_mul_of_nonneg_left (hcol x) (hw x).le)).1 hz
    intro x
    have hx := this x (Finset.mem_univ x)
    have hx' : w x * (ℓ x ^ 2 - b x) = 0 := by linarith
    have hx2 : ℓ x ^ 2 = b x := by
      rcases mul_eq_zero.1 hx' with h | h
      · exact absurd h (hw x).ne'
      · linarith
    rw [← hx2, Real.sqrt_sq (hℓ0 x)]
  have hMs : ∀ x, ∀ t ∈ Icc 0 T, M * s x t = v t * ℓ x := by
    intro x t ht
    have hzero : M * v t - ∑ x, w x * ℓ x * s x t = 0 := by
      refine eq_zero_of_integral (g := fun t => M * v t - ∑ x, w x * ℓ x * s x t) hT
        (hMv.sub hsumc) (fun t _ => sub_nonneg.2 (hcs t)) ?_ ht
      rw [intervalIntegral.integral_sub (hint hMv) (hint hsumc), hsumI, hvI, hMeq]
      ring
    have hsq : ∑ x, w x * (M * s x t - v t * ℓ x) ^ 2 = 0 := by
      have e : ∑ x, w x * (M * s x t - v t * ℓ x) ^ 2 = M ^ 2 * (∑ x, w x * s x t ^ 2) -
          2 * M * v t * (∑ x, w x * ℓ x * s x t) + v t ^ 2 * ∑ x, w x * ℓ x ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, ← hvsq, ← hMsq, ← sub_eq_zero.1 hzero]
      ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (hw x).le (sq_nonneg _)).1 hsq x (Finset.mem_univ x)
    have h2 := (mul_eq_zero.1 this).resolve_left (hw x).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  rcases hΛ0.eq_or_lt with hz | hpos
  · obtain ⟨τ, τ', hτ, hτ0, e0, e1⟩ := linear_parameter hT
    refine ⟨τ, τ', hτ, hτ0, e0, e1, fun x t ht => ?_⟩
    have hℓz : ℓ x = 0 := by
      have hz2 : ∑ x, w x * ℓ x ^ 2 = 0 := by rw [← hMsq, hMeq, ← hz]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg (hw x).le (sq_nonneg _)).1 hz2 x (Finset.mem_univ x)
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (hw x).ne')
    have e : √(b x) = 0 := by rw [← hℓb, hℓz]
    change s x t = √(b x) * τ' t
    rw [e, zero_mul]
    exact eq_zero_of_integral hT (hsc x) (fun t _ => hs0 x t) hℓz ht
  · obtain ⟨τ, τ', hτ, hτ0, e0, e1, hg⟩ := exists_parameter hvc (fun t _ => hv0 t) hpos
    refine ⟨τ, τ', hτ, hτ0, e0, e1, fun x t ht => ?_⟩
    change s x t = √(b x) * τ' t
    have h1 := hMs x t ht
    have h2 : v t = Λ * τ' t := hg t
    rw [hMeq, h2, hℓb] at h1
    have h3 : Λ * s x t = Λ * (√(b x) * τ' t) := by rw [h1]; ring
    exact mul_left_cancel₀ hpos.ne' h3

/-- The equality case: the modes of the columns. -/
theorem system_equality [DecidableEq X] {w q : X → ℝ} {T : ℝ} (hT : 0 < T) (hw : ∀ x, 0 < w x)
    (h0 : ∀ x, 0 ≤ q x) (h1 : ∀ x, q x ≤ 1) {f f' : X → ℝ → G}
    (hf : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (f x) (f' x t) (Icc 0 T) t)
    (hfc : ∀ x, ContinuousOn (f' x) (Icc 0 T))
    (hort : ∀ x y, ∀ t ∈ Icc 0 T, inner ℂ (f x t) (f y t) = if x = y then 1 else 0)
    (hh : ∀ x, ∀ t ∈ Icc 0 T, inner ℂ (f x t) (f' x t) = 0)
    (hend : ∀ x, f x T = Complex.exp (-(2 * Real.pi * Complex.I) * q x) • f x 0)
    (heq : (∫ t in (0 : ℝ)..T, √(∑ x, w x * ‖f' x t‖ ^ 2)) ^ 2 =
      ∑ x, w x * (4 * Real.pi ^ 2 * (q x - q x ^ 2))) :
    ∃ A B : X → G, (∀ x, f x 0 = A x + B x) ∧
      (∀ x y, inner ℂ (A x) (B y) = 0) ∧
      (∀ x y, inner ℂ (A x) (A y) + inner ℂ (B x) (B y) = if x = y then 1 else 0) ∧
      ∀ x y, (∀ t ∈ Icc 0 T, inner ℂ (f x t) (f' y t) = 0) →
        inner ℂ (B x) (B y) = if x = y then (q x : ℂ) else 0 := by
  have hn : ∀ x, ∀ t ∈ Icc 0 T, ‖f x t‖ = 1 := by
    intro x t ht
    have h' : ‖f x t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hort x x t ht, if_pos rfl]
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  obtain ⟨τ, τ', hτ, hτ0, e0, e1, hsp⟩ := (system_bound hT hw h0 h1 hf hfc hn hh hend).2 heq
  have hex : ∀ x, ∃ A B : G, ∀ t ∈ Icc 0 T,
      Complex.exp (2 * Real.pi * Complex.I * (q x * τ t : ℝ)) • f x t =
        A + Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) • B := by
    intro x
    refine column_equality hT.le (hf x) (hn x) (hh x) (hend x) hτ hτ0 e0 e1 (hsp x) ?_
    refine Real.sq_sqrt ?_
    have : 0 ≤ q x - q x ^ 2 := by nlinarith [h0 x, h1 x]
    positivity
  choose A B hAB using hex
  have m0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hunit : ∀ r : ℝ, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (r : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℝ)) = 1 := by
    intro r
    have e : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (r : ℝ)) =
        -(2 * Real.pi * Complex.I * (r : ℝ)) := by
      rw [show 2 * Real.pi * Complex.I * (r : ℝ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_conj, e, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hXX : ∀ x y, ∀ t ∈ Icc 0 T,
      inner ℂ (A x + Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) • B x)
        (A y + Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) • B y) =
      if x = y then (1 : ℂ) else 0 := by
    intro x y t ht
    rw [← hAB x t ht, ← hAB y t ht, inner_smul_left, inner_smul_right, hort x y t ht]
    split_ifs with hxy
    · subst hxy
      rw [mul_one, hunit]
    · simp
  have hτc : ContinuousOn τ (Icc 0 T) := fun t ht => (hτ t ht).continuousWithinAt
  have hval : ∀ r ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc 0 T, τ t = r := by
    intro r hr
    exact intermediate_value_Icc hT.le hτc (by rwa [e0, e1])
  have key : ∀ x y, inner ℂ (A x) (B y) = 0 ∧
      inner ℂ (A x) (A y) + inner ℂ (B x) (B y) = if x = y then (1 : ℂ) else 0 := by
    intro x y
    obtain ⟨t2, ht2, r2⟩ := hval (1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨t4, ht4, r4⟩ := hval (1 / 4) ⟨by norm_num, by norm_num⟩
    have z0 : Complex.exp (2 * Real.pi * Complex.I * (τ 0 : ℝ)) = 1 := by rw [e0]; simp
    have z2 : Complex.exp (2 * Real.pi * Complex.I * (τ t2 : ℝ)) = -1 := by
      rw [r2, show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    have z4 : Complex.exp (2 * Real.pi * Complex.I * (τ t4 : ℝ)) = Complex.I := by
      rw [r4, show 2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) = Real.pi / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    have h0' := hXX x y 0 m0
    have h2' := hXX x y t2 ht2
    have h4' := hXX x y t4 ht4
    rw [z0] at h0'
    rw [z2] at h2'
    rw [z4] at h4'
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_one,
      map_neg, Complex.conj_I] at h0' h2' h4'
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    set a := inner ℂ (A x) (A y)
    set b := inner ℂ (B x) (B y)
    set c := inner ℂ (A x) (B y)
    set d := inner ℂ (B x) (A y)
    have s1 : c + d = 0 := by linear_combination (1 / 2 : ℂ) * h0' - (1 / 2 : ℂ) * h2'
    have s2 : a + b = if x = y then (1 : ℂ) else 0 := by
      linear_combination (1 / 2 : ℂ) * h0' + (1 / 2 : ℂ) * h2'
    have s3 : Complex.I * (c - d) = 0 := by
      linear_combination h4' - s2 + b * hI
    have s4 : c - d = 0 := (mul_eq_zero.1 s3).resolve_left Complex.I_ne_zero
    exact ⟨by linear_combination (1 / 2 : ℂ) * s1 + (1 / 2 : ℂ) * s4, s2⟩
  -- a point where the parameter moves
  obtain ⟨t, ht, hτt⟩ : ∃ t ∈ Icc 0 T, τ' t ≠ 0 := by
    by_contra hno
    push Not at hno
    have hc := constant_of_has_deriv_right_zero hτc (fun x hx => by
      have hx' := Ico_subset_Icc_self hx
      have := hτ x hx'
      rw [hno x hx'] at this
      exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)) T (right_mem_Icc.2 hT.le)
    rw [e0, e1] at hc
    exact one_ne_zero hc
  refine ⟨A, B, fun x => ?_, fun x y => (key x y).1, fun x y => (key x y).2, fun x y hxy => ?_⟩
  · have := hAB x 0 m0
    rw [e0] at this
    simpa using this
  · have hder : ∀ r : ℝ, HasDerivWithinAt
        (fun t => Complex.exp (2 * Real.pi * Complex.I * (r * τ t : ℝ)))
        (Complex.exp (2 * Real.pi * Complex.I * (r * τ t : ℝ)) *
          (2 * Real.pi * Complex.I * (r * τ' t : ℝ))) (Icc 0 T) t := fun r =>
      ((((hτ t ht).const_mul r).ofReal_comp).const_mul (2 * Real.pi * Complex.I)).cexp
    have d1 := (hder (q y)).smul (hf y t ht)
    have d2 : HasDerivWithinAt
        (fun t => A y + Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) • B y)
        ((Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) *
          (2 * Real.pi * Complex.I * (τ' t : ℝ))) • B y) (Icc 0 T) t := by
      have := ((hder 1).smul_const (B y)).const_add (A y)
      simpa only [one_mul] using this
    have hu : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
    have d3 := d2.congr (fun s hs => hAB y s hs) (hAB y t ht)
    have hE := hu.eq_deriv _ d1 d3
    have hin := congrArg (fun g => inner ℂ
      (Complex.exp (2 * Real.pi * Complex.I * (q x * τ t : ℝ)) • f x t) g) hE
    simp only [inner_add_right, inner_smul_right] at hin
    rw [inner_smul_left, inner_smul_left, hxy t ht, hort x y t ht, hAB x t ht, inner_add_left,
      inner_smul_left, (key x y).1] at hin
    have hu1 := hunit (τ t)
    have hn0 : (2 * Real.pi * Complex.I * (τ' t : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.two_pi_I_ne_zero ?_
      exact_mod_cast hτt
    split_ifs at hin ⊢ with hxy'
    · subst hxy'
      have hu2 := hunit (q x * τ t)
      refine mul_left_cancel₀ hn0 ?_
      push_cast at hin hu1 hu2 ⊢
      linear_combination -hin + (2 * Real.pi * Complex.I * q x * τ' t) * hu2 -
        (2 * Real.pi * Complex.I * τ' t * inner ℂ (B x) (B x)) * hu1
    · refine mul_left_cancel₀ hn0 ?_
      linear_combination -hin - (2 * Real.pi * Complex.I * τ' t * inner ℂ (B x) (B y)) * hu1

end IsoholonomicMixed
