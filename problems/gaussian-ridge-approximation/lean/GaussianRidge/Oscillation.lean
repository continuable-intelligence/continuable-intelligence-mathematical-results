import Mathlib

set_option autoImplicit false

/-!
# A function with few zeros is far from an oscillating sine
-/

namespace GaussianRidge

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

end GaussianRidge
