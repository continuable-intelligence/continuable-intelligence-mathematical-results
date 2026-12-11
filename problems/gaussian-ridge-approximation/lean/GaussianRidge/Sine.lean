import GaussianRidge.Ridge
import GaussianRidge.Chi
import GaussianRidge.Oscillation

set_option autoImplicit false

/-!
# The oscillating target
-/

namespace GaussianRidge

open MeasureTheory Polynomial Set

variable {d : ℕ}

theorem memLp_sine (d : ℕ) :
    MemLp (fun x : Space d => Real.sin (4 * Real.pi * √d * ‖x‖ ^ 2)) 2 (gauss d) :=
  memLp_of_le (by fun_prop) (C := 1) (k := 0) fun x => by simpa using Real.abs_sin_le_one _

/-- A polynomial of degree at most `n` has at most `n` roots, moved by an affine map. -/
theorem exists_roots (q : ℝ[X]) {n : ℕ} (hq : q.natDegree ≤ n) {L A : ℝ} (hL : L ≠ 0) :
    ∃ Z : Finset ℝ, Z.card ≤ n ∧
      ((∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 * q.eval (L * t + A) = 0 → t ∈ Z) ∨
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 * q.eval (L * t + A) = 0) := by
  classical
  rcases eq_or_ne q 0 with rfl | h0
  · exact ⟨∅, by simp, Or.inr fun t _ => by simp⟩
  · refine ⟨q.roots.toFinset.image fun t => (t - A) / L, ?_, Or.inl fun t _ ht => ?_⟩
    · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' q).trans hq))
    · refine Finset.mem_image.2 ⟨L * t + A, ?_, by field_simp; ring⟩
      rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def]
      linarith

/-- The target is far from the radial polynomials of degree below `d / 2`. -/
theorem sine_energy (hd : 8 ≤ d) {q : ℝ[X]} (hq : q.degree < ((d + 1) / 2 : ℕ)) :
    3 / 512 ≤ ∫ x : Space d,
      (Real.sin (4 * Real.pi * √d * ‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) ^ 2 ∂gauss d := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hss : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt (by linarith)
  obtain ⟨C, hC, h⟩ := exists_chi hd1
  set ψ : ℝ → ℝ := fun t => (Real.sin (4 * Real.pi * √d * t) - q.eval t) ^ 2 with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => sq_nonneg _
  change 3 / 512 ≤ ∫ x : Space d, ψ (‖x‖ ^ 2) ∂gauss d
  have hmem : MemLp (fun x : Space d =>
      Real.sin (4 * Real.pi * √d * ‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) 2 (gauss d) :=
    (memLp_sine d).sub (memLp_radial_poly q)
  have hint : Integrable (fun x : Space d => ψ (‖x‖ ^ 2)) (gauss d) := hmem.integrable_sq
  have hX0 : 0 ≤ ∫ x : Space d, ψ (‖x‖ ^ 2) ∂gauss d := integral_nonneg fun _ => hψ0 _
  -- integrability on the half line
  have hI : ∀ f : ℝ → ℝ, ∫ x : Space d, f (‖x‖ ^ 2) ∂gauss d ≠ 0 →
      IntegrableOn (fun t => C * wgt d t * f t) (Ioi 0) := fun f hne => by
    by_contra hcon
    exact hne ((h f).trans (integral_undef hcon))
  have i0 := hI (fun _ => 1) (by simp)
  have i1 := hI (fun t => ψ t + 1) (by
    rw [integral_add hint (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    positivity)
  have i2 : IntegrableOn (fun t => C * wgt d t * ψ t) (Ioi 0) := by
    refine (i1.sub i0).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  -- the window
  set p : ℝ := 1 / (2 * √d) with hp
  have hp0 : 0 < p := by positivity
  have hpd : 4 * Real.pi * √d * p = 2 * Real.pi := by rw [hp]; field_simp; ring
  set k : ℕ := ⌈((d : ℝ) - 2) / p⌉₊ with hk
  set N : ℕ := 2 * d - 5 with hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (N : ℝ) = 2 * d - 5 := by
    rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set A : ℝ := k * p with hA
  set L : ℝ := N * p with hL
  have hL0 : 0 < L := by positivity
  have hA1 : (d : ℝ) - 2 ≤ A := (div_le_iff₀ hp0).1 (Nat.le_ceil _)
  have hA2 : A < d - 2 + p := by
    have := Nat.ceil_lt_add_one (a := ((d : ℝ) - 2) / p) (div_nonneg (by linarith) hp0.le)
    calc A < (((d : ℝ) - 2) / p + 1) * p := mul_lt_mul_of_pos_right this hp0
      _ = d - 2 + p := by field_simp
  have hB : L + A ≤ d - 2 + √(d - 2) := by
    have h1 : L + p = (d - 2) / √d := by rw [hL, hNr, hp]; field_simp; ring
    have h2 : ((d : ℝ) - 2) / √d ≤ √(d - 2) := by
      rw [div_le_iff₀ hsd]
      have h3 : √((d : ℝ) - 2) ≤ √d := Real.sqrt_le_sqrt (by linarith)
      have h4 : √((d : ℝ) - 2) * √((d : ℝ) - 2) = d - 2 := Real.mul_self_sqrt (by linarith)
      have h5 := Real.sqrt_nonneg ((d : ℝ) - 2)
      nlinarith
    linarith
  -- the sine against the polynomial
  have hqd : q.natDegree ≤ (d + 1) / 2 - 1 := by
    rcases eq_or_ne q 0 with rfl | h0
    · simp
    · rw [degree_eq_natDegree h0] at hq
      have : q.natDegree < (d + 1) / 2 := by exact_mod_cast hq
      omega
  obtain ⟨Z, hZc, hZ⟩ := exists_roots q hqd (A := A) hL0.ne'
  have hosc := oscillation_bound hN1 (h := fun u => 1 / 2 * q.eval (L * u + A)) (by fun_prop) Z hZ
  have hsub : ∫ u in (0 : ℝ)..1, ψ (L * u + A) = 4 * ∫ u in (0 : ℝ)..1,
      (1 / 2 * Real.sin (2 * Real.pi * N * u) - 1 / 2 * q.eval (L * u + A)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have e : 4 * Real.pi * √d * (L * u + A) = 2 * Real.pi * N * u + k * (2 * Real.pi) := by
      calc 4 * Real.pi * √d * (L * u + A)
          = (4 * Real.pi * √d * p) * (N * u + k) := by rw [hL, hA]; ring
        _ = _ := by rw [hpd]; ring
    simp only [hψ]
    rw [e, Real.sin_add_nat_mul_two_pi]
    ring
  have hcv := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) ψ hL0.ne' A
  rw [mul_zero, zero_add, mul_one, hsub, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hL0.ne'] at hcv
  have hlow : d / (16 * √d) ≤ ∫ t in A..(L + A), ψ t := by
    rw [← hcv]
    have hZr : (Z.card : ℝ) ≤ (d - 1) / 2 + 1 / 2 := by
      have : 2 * Z.card ≤ d := by omega
      have : (2 * Z.card : ℝ) ≤ d := by exact_mod_cast this
      linarith
    calc d / (16 * √d) ≤ p * (N - Z.card) / 4 := by
          rw [hp, hNr, div_le_div_iff₀ (by positivity) (by norm_num)]
          have e : 1 / (2 * √(d : ℝ)) * (2 * d - 5 - Z.card) * (16 * √d) =
              8 * (2 * d - 5 - Z.card) := by field_simp; ring
          rw [e]
          linarith
      _ = L * (4 * ((N - Z.card) / (16 * N))) := by rw [hL]; field_simp; ring
      _ ≤ _ := by gcongr
  -- the density
  have hmode := le_mode (by omega) hC h
  have hden : ∀ t ∈ Ioc A (L + A), 3 / (32 * √d) * ψ t ≤ C * wgt d t * ψ t := by
    intro t ht
    refine mul_le_mul_of_nonneg_right ?_ (hψ0 t)
    have h1 := le_wgt (d := d) (by omega) (hA1.trans ht.1.le) (ht.2.trans hB)
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have e : 3 / (32 * √(d : ℝ)) = 3 / 4 * (1 / (8 * √d)) := by field_simp; norm_num
    rw [e]
    linarith
  have hAL : A ≤ L + A := by linarith
  have hsubset : Ioc A (L + A) ⊆ Ioi 0 := fun t ht => lt_of_le_of_lt (by linarith) ht.1
  rw [h ψ]
  calc (3 / 512 : ℝ) = 3 / (32 * √d) * (d / (16 * √d)) := by
        rw [div_mul_div_comm, show 32 * √(d : ℝ) * (16 * √d) = 512 * (√d * √d) by ring, hss]
        field_simp
    _ ≤ 3 / (32 * √d) * ∫ t in A..(L + A), ψ t := by gcongr
    _ = ∫ t in Ioc A (L + A), 3 / (32 * √d) * ψ t := by
        rw [intervalIntegral.integral_of_le hAL, integral_const_mul]
    _ ≤ ∫ t in Ioc A (L + A), C * wgt d t * ψ t :=
        setIntegral_mono_on ((hψc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
          (i2.mono_set hsubset) measurableSet_Ioc hden
    _ ≤ ∫ t in Ioi (0 : ℝ), C * wgt d t * ψ t := by
        refine setIntegral_mono_set i2 ?_ hsubset.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg hC.le (wgt_pos d ht).le) (hψ0 t)

/-- A radial function at squared distance at least `a` from the radial polynomials of degree
`< d / 2` is at squared distance at least `3 a / 4` from the sums of `2^(d-3)` ridge functions. -/
theorem ridge_bound_of_energy (hd : 1 ≤ d) {φ : ℝ → ℝ}
    (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ q : ℝ[X], q.degree < ((d + 1) / 2 : ℕ) →
      a ≤ ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂gauss d)
    {r : ℕ} (hr : 8 * r ≤ 2 ^ d) (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) :
    3 / 4 * a ≤ ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d := by
  have h1 : a ≤ polyDist (fun x : Space d => φ ‖x‖) d := le_polyDist_iff hd hφ h
  rw [polyDist_eq_even hd hφ] at h1
  refine le_trans ?_ (main d ((d + 1) / 2) r hd φ hφ w g hg)
  have h2 : r * sphereMoment d ((d + 1) / 2) ≤ r * (2 / 2 ^ d) :=
    mul_le_mul_of_nonneg_left (sphereMoment_half_le hd) (by positivity)
  have h3 : (r : ℝ) * (2 / 2 ^ d) ≤ 1 / 4 := by
    have h4 : (8 * r : ℝ) ≤ 2 ^ d := by exact_mod_cast hr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  exact mul_le_mul (by linarith) h1 ha (by linarith)

theorem sine_main : SineStatement := by
  refine ⟨9 / 2048, by norm_num, 8, fun d hd r hr w g hg => ?_⟩
  have h := ridge_bound_of_energy (d := d) (by omega)
    (φ := fun s : ℝ => Real.sin (4 * Real.pi * √d * s ^ 2)) (memLp_sine d)
    (a := 3 / 512) (by norm_num) (fun q hq => sine_energy hd hq) hr w g hg
  exact le_trans (by norm_num) h

end GaussianRidge
