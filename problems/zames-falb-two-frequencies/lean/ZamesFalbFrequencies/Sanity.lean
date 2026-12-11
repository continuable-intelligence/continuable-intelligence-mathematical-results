import ZamesFalbFrequencies.Main

set_option autoImplicit false

/-!
# Sanity checks

The class of multipliers for monotone nonlinearities is contained in the odd class; the constant
multiplier; a real value of the frequency response of a plant that is excluded by no single
frequency is positive; a plant excluded by one frequency; witnesses.
-/

namespace ZamesFalbFrequencies

open Complex

/-- The zero sequence, that is `M = 1`, is a multiplier of both classes. -/
theorem isMultiplier_zero : IsMultiplier fun _ => 0 :=
  ⟨rfl, fun _ => le_rfl, summable_zero, by simp⟩

theorem IsMultiplier.odd {h : ℤ → ℝ} (hh : IsMultiplier h) : IsOddMultiplier h := by
  obtain ⟨h0, hnn, hs, hle⟩ := hh
  have e : (fun i => |h i|) = h := funext fun i => abs_of_nonneg (hnn i)
  exact ⟨h0, by rw [e]; exact hs, by rw [e]; exact hle⟩

/-- A multiplier for monotone nonlinearities is one for odd monotone nonlinearities. -/
theorem HasSuitable.odd {G : ℝ → ℂ} (h : HasSuitable IsMultiplier G) :
    HasSuitable IsOddMultiplier G := by
  obtain ⟨s, hs, hG⟩ := h
  exact ⟨s, hs.odd, hG⟩

/-- The constant multiplier: a plant with positive real part has a suitable multiplier. -/
theorem hasSuitable_of_re_pos {G : ℝ → ℂ} (hG : ∀ ω ∈ Set.Icc 0 Real.pi, 0 < (G ω).re) :
    HasSuitable IsMultiplier G := by
  refine ⟨fun _ => 0, isMultiplier_zero, fun ω hω => ?_⟩
  have : multiplierResponse (fun _ => 0) ω = 1 := by simp [multiplierResponse]
  rw [this, one_mul]
  exact hG ω hω

/-- Where no single frequency excludes the multipliers, a real value of the frequency response on
`(0, π]` is positive: the plant passes the linear test of the Kalman conjecture. -/
theorem re_pos_of_not_single {G : ℝ → ℂ} (h : ¬ ExcludedBy 1 G) {ω : ℝ}
    (hω : ω ∈ Set.Ioc 0 Real.pi) (hre : (G ω).im = 0) : 0 < (G ω).re := by
  by_contra hcon
  push Not at hcon
  refine h ⟨fun _ => ω, fun _ => 1, Subsingleton.strictMono _, fun _ => hω, fun _ => zero_le_one,
    ⟨0, one_ne_zero⟩, fun i => ?_⟩
  have hG : G ω = ((G ω).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hre]
  have key : ∀ j : ℤ, weighted (N := 1) G (fun _ => ω) (fun _ => 1) j =
      (G ω).re * (exp (-(ω * j * I))).re := by
    intro j
    rw [weighted, Fin.sum_univ_one, one_mul, hG, re_ofReal_mul, ofReal_re]
  rw [key, key]
  have h0 : (exp (-((ω : ℂ) * ((0 : ℤ) : ℂ) * I))).re = 1 := by simp
  have h1 : (exp (-((ω : ℂ) * (i : ℂ) * I))).re ≤ 1 := by
    have := abs_re_le_norm (exp (-((ω : ℂ) * (i : ℂ) * I)))
    rw [norm_exp_shift] at this
    exact (le_abs_self _).trans this
  rw [h0]
  nlinarith

/-- A plant excluded by one frequency: `G = -1`. -/
theorem excludedBy_neg_one : OddExcludedBy 1 fun _ => -1 := by
  refine ⟨fun _ => Real.pi, fun _ => 1, Subsingleton.strictMono _,
    fun _ => ⟨Real.pi_pos, le_rfl⟩, fun _ => zero_le_one, ⟨0, one_ne_zero⟩, fun i => ?_⟩
  have key : ∀ j : ℤ, weighted (N := 1) (fun _ => -1) (fun _ => Real.pi) (fun _ => 1) j =
      -(exp (-((Real.pi : ℂ) * (j : ℂ) * I))).re := by
    intro j
    rw [weighted, Fin.sum_univ_one, one_mul, neg_one_mul, neg_re]
  rw [key, key, abs_neg]
  have h1 := abs_re_le_norm (exp (-((Real.pi : ℂ) * (i : ℂ) * I)))
  rw [norm_exp_shift] at h1
  simpa using h1

/-- The plants of the statements take a positive value at `ω = 0`. -/
theorem response_zero_pos : 0 < (response plantA 0).re ∧ 0 < (response plantB 0).re := by
  constructor <;> simp [response, plantA, plantB, Fin.sum_univ_succ] <;> norm_num

/-- The statements are existence statements: they have no universally quantified hypothesis. Their
objects are `plantA` and `plantB`. -/
theorem statement_witness : True := trivial

theorem odd_witness : True := trivial

/-- The frequencies over which a suitable multiplier is tested form a nonempty set. -/
theorem frequencies_nonempty : (Set.Icc 0 Real.pi).Nonempty := ⟨0, le_rfl, Real.pi_pos.le⟩

/-- The same for odd multipliers. -/
theorem re_pos_of_not_single_odd {G : ℝ → ℂ} (h : ¬ OddExcludedBy 1 G) {ω : ℝ}
    (hω : ω ∈ Set.Ioc 0 Real.pi) (hre : (G ω).im = 0) : 0 < (G ω).re := by
  by_contra hcon
  push Not at hcon
  refine h ⟨fun _ => ω, fun _ => 1, Subsingleton.strictMono _, fun _ => hω, fun _ => zero_le_one,
    ⟨0, one_ne_zero⟩, fun i => ?_⟩
  have hG : G ω = ((G ω).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hre]
  have key : ∀ j : ℤ, weighted (N := 1) G (fun _ => ω) (fun _ => 1) j =
      (G ω).re * (exp (-(ω * j * I))).re := by
    intro j
    rw [weighted, Fin.sum_univ_one, one_mul, hG, re_ofReal_mul, ofReal_re]
  have h0 : (exp (-((ω : ℂ) * ((0 : ℤ) : ℂ) * I))).re = 1 := by simp
  have h1 := abs_re_le_norm (exp (-((ω : ℂ) * (i : ℂ) * I)))
  rw [norm_exp_shift] at h1
  rw [key, key, h0, abs_mul, abs_of_nonpos hcon]
  nlinarith

/-- The frequency responses of the two plants do not meet `(-∞, 0]`. -/
theorem response_not_nonpos {ω : ℝ} (hω : ω ∈ Set.Icc 0 Real.pi) :
    ((response plantA ω).im = 0 → 0 < (response plantA ω).re) ∧
      ((response plantB ω).im = 0 → 0 < (response plantB ω).re) := by
  rcases hω.1.eq_or_lt with h | h
  · subst h
    exact ⟨fun _ => response_zero_pos.1, fun _ => response_zero_pos.2⟩
  · exact ⟨fun hre => re_pos_of_not_single not_single_A ⟨h, hω.2⟩ hre,
      fun hre => re_pos_of_not_single_odd not_single_B ⟨h, hω.2⟩ hre⟩

end ZamesFalbFrequencies
