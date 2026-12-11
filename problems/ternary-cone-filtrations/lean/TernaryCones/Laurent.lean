import Mathlib

set_option autoImplicit false

/-!
# Laurent polynomials below `U² + W² + U⁻² W⁻² - 3`
-/

namespace TernaryCones

open Filter Topology

variable {J : Type*} [Fintype J]

/-- The sum of the coefficients with the exponent `n`. -/
noncomputable def fiber (c : J → ℝ) (e : J → ℤ) (n : ℤ) : ℝ := ∑ j, if e j = n then c j else 0

theorem sum_eq_fiber (c : J → ℝ) (e : J → ℤ) (τ : ℝ) :
    ∑ j, c j * τ ^ e j = ∑ n ∈ Finset.univ.image e, fiber c e n * τ ^ n := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ.image e)
    fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fiber, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

theorem fiber_eq_zero {c : J → ℝ} {e : J → ℤ} {n : ℤ} (h : n ∉ Finset.univ.image e) :
    fiber c e n = 0 := by
  refine Finset.sum_eq_zero fun j _ => if_neg fun hj => h ?_
  rw [← hj]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

theorem tendsto_fiber {c : J → ℝ} {e : J → ℤ} {N : ℤ} (hN : ∀ n, N < n → fiber c e n = 0) :
    Tendsto (fun τ : ℝ => (∑ j, c j * τ ^ e j) * τ ^ (-N)) atTop (𝓝 (fiber c e N)) := by
  classical
  have h1 : Tendsto (fun τ : ℝ => ∑ n ∈ Finset.univ.image e, fiber c e n * τ ^ (n - N)) atTop
      (𝓝 (∑ n ∈ Finset.univ.image e, if n = N then fiber c e N else 0)) := by
    refine tendsto_finsetSum _ fun n _ => ?_
    split_ifs with h
    · subst h
      simp
    · rcases lt_or_gt_of_ne h with h | h
      · have := (tendsto_zpow_atTop_zero (𝕜 := ℝ) (show n - N < 0 by omega)).const_mul
          (fiber c e n)
        rwa [mul_zero] at this
      · simp [hN n h]
  have h2 : (∑ n ∈ Finset.univ.image e, if n = N then fiber c e N else 0) = fiber c e N := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (fiber_eq_zero h).symm
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [sum_eq_fiber, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc, ← zpow_add₀ hτ.ne', sub_eq_add_neg]

/-- Growth of a Laurent polynomial. -/
theorem laurent_growth {c : J → ℝ} {e : J → ℤ} {g : ℝ → ℝ}
    (h : ∀ τ : ℝ, 0 < τ → (∑ j, c j * τ ^ e j) ^ 2 ≤ g τ) {E : ℤ} {K : ℝ}
    (hg : Tendsto (fun τ : ℝ => g τ * τ ^ (-(2 * E))) atTop (𝓝 K)) :
    (∀ n, E < n → fiber c e n = 0) ∧ fiber c e E ^ 2 ≤ K := by
  classical
  have key : ∀ N, E ≤ N → (∀ n, N < n → fiber c e n = 0) →
      fiber c e N ^ 2 ≤ if N = E then K else 0 := by
    intro N hEN hN
    have h1 := (tendsto_fiber hN).pow 2
    have h2 : Tendsto (fun τ : ℝ => g τ * τ ^ (-(2 * E)) * τ ^ (2 * (E - N))) atTop
        (𝓝 (if N = E then K else 0)) := by
      split_ifs with hNE
      · subst hNE
        simpa using hg
      · have := hg.mul (tendsto_zpow_atTop_zero (𝕜 := ℝ) (show 2 * (E - N) < 0 by omega))
        rwa [mul_zero] at this
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    have e1 : τ ^ (-(2 * E)) * τ ^ (2 * (E - N)) = (τ ^ (-N)) ^ 2 := by
      rw [← zpow_add₀ hτ.ne', ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [mul_assoc, e1, mul_pow]
    exact mul_le_mul_of_nonneg_right (h τ hτ) (sq_nonneg _)
  have hzero : ∀ n, E < n → fiber c e n = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn, hne⟩ := hcon
    set S := (Finset.univ.image e).filter fun n => E < n ∧ fiber c e n ≠ 0 with hS
    have hmem : ∀ n, E < n → fiber c e n ≠ 0 → n ∈ S := fun n h1 h2 => by
      refine Finset.mem_filter.2 ⟨?_, h1, h2⟩
      by_contra h3
      exact h2 (fiber_eq_zero h3)
    have hSne : S.Nonempty := ⟨n, hmem n hn hne⟩
    have hmax := S.max'_mem hSne
    set N := S.max' hSne with hN
    have hN2 := (Finset.mem_filter.1 hmax).2
    have h1 := key N hN2.1.le fun n hn => by
      by_contra h2
      have := S.le_max' n (hmem n (hN2.1.trans hn) h2)
      omega
    rw [if_neg hN2.1.ne'] at h1
    exact hN2.2 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  refine ⟨hzero, ?_⟩
  have := key E le_rfl hzero
  rwa [if_pos rfl] at this

theorem fiber_neg (c : J → ℝ) (e : J → ℤ) (n : ℤ) :
    fiber c (fun j => -e j) n = fiber c e (-n) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [neg_eq_iff_eq_neg]

/-- The coefficient of a single term of a fibre. -/
theorem fiber_single {c : J → ℝ} {s r : J → ℤ} (hinj : ∀ i j, s i = s j → r i = r j → i = j)
    (j : J) : fiber (fun i => if s i = s j then c i else 0) r (r j) = c j := by
  rw [fiber, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    split_ifs with h1 h2
    · exact absurd (hinj i j h2 h1) hij
    · rfl
    · rfl
  · exact fun h => absurd (Finset.mem_univ j) h

theorem fiber_weighted (c : J → ℝ) (s r : J → ℤ) (n : ℤ) (W : ℝ) :
    fiber (fun j => c j * W ^ r j) s n = ∑ j, (if s j = n then c j else 0) * W ^ r j :=
  Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- A finite sum of monomials `U ^ s * W ^ r` whose square is at most `U² + W² + U⁻² W⁻² - 3` has no
terms with `s ≥ 1`. -/
theorem laurent_zero {c : J → ℝ} {s r : J → ℤ} (hinj : ∀ i j, s i = s j → r i = r j → i = j)
    (h : ∀ U W : ℝ, U ≠ 0 → W ≠ 0 →
      (∑ j, c j * W ^ r j * U ^ s j) ^ 2 ≤ U ^ 2 + W ^ 2 + (U ^ 2 * W ^ 2)⁻¹ - 3) :
    ∀ j, 1 ≤ s j → c j = 0 := by
  have hup : ∀ W : ℝ, 0 < W → (∀ n, 1 < n → fiber (fun j => c j * W ^ r j) s n = 0) ∧
      fiber (fun j => c j * W ^ r j) s 1 ^ 2 ≤ 1 := by
    intro W hW
    refine laurent_growth (g := fun τ => τ ^ 2 + W ^ 2 + (τ ^ 2 * W ^ 2)⁻¹ - 3)
      (fun τ hτ => h τ W hτ.ne' hW.ne') ?_
    have h1 : Tendsto (fun τ : ℝ => 1 + (W ^ 2 - 3) * τ ^ (-2 : ℤ) + (W ^ 2)⁻¹ * τ ^ (-4 : ℤ)) atTop
        (𝓝 (1 + (W ^ 2 - 3) * 0 + (W ^ 2)⁻¹ * 0)) :=
      ((tendsto_const_nhds.add ((tendsto_zpow_atTop_zero (by norm_num)).const_mul _))).add
        ((tendsto_zpow_atTop_zero (by norm_num)).const_mul _)
    rw [mul_zero, mul_zero, add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    have e2 : τ ^ (-2 : ℤ) = (τ ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    have e4 : τ ^ (-4 : ℤ) = (τ ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [show (-(2 * 1) : ℤ) = -2 by norm_num, e2, e4]
    field_simp
    ring
  have hdown : ∀ W : ℝ, 0 < W →
      (∀ n, 1 < n → fiber (fun j => c j * W ^ r j) s (-n) = 0) ∧
        fiber (fun j => c j * W ^ r j) s (-1) ^ 2 ≤ (W ^ 2)⁻¹ := by
    intro W hW
    have := laurent_growth (c := fun j => c j * W ^ r j) (e := fun j => -s j)
      (g := fun τ => (τ ^ 2)⁻¹ + W ^ 2 + τ ^ 2 * (W ^ 2)⁻¹ - 3) (E := 1) (K := (W ^ 2)⁻¹)
      (fun τ hτ => by
        have h1 := h τ⁻¹ W (inv_ne_zero hτ.ne') hW.ne'
        simp only [inv_zpow', inv_pow, mul_inv, inv_inv] at h1
        exact h1) ?_
    · simpa only [fiber_neg] using this
    have h1 : Tendsto (fun τ : ℝ => (W ^ 2)⁻¹ + (W ^ 2 - 3) * τ ^ (-2 : ℤ) + τ ^ (-4 : ℤ)) atTop
        (𝓝 ((W ^ 2)⁻¹ + (W ^ 2 - 3) * 0 + 0)) :=
      ((tendsto_const_nhds.add ((tendsto_zpow_atTop_zero (by norm_num)).const_mul _))).add
        (tendsto_zpow_atTop_zero (by norm_num))
    rw [mul_zero, add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    have e2 : τ ^ (-2 : ℤ) = (τ ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    have e4 : τ ^ (-4 : ℤ) = (τ ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [show (-(2 * 1) : ℤ) = -2 by norm_num, e2, e4]
    field_simp
    ring
  -- all terms with `|s| ≥ 2` vanish
  have hvanish : ∀ j, (∀ W : ℝ, 0 < W → fiber (fun j => c j * W ^ r j) s (s j) = 0) → c j = 0 := by
    intro j hj
    have := (laurent_growth (c := fun i => if s i = s j then c i else 0) (e := r) (g := fun _ => 0)
      (E := r j - 1) (K := 0) (fun τ hτ => by
        rw [← fiber_weighted, hj τ hτ]
        norm_num) (by simp)).1 (r j) (by omega)
    rwa [fiber_single hinj] at this
  have hs2 : ∀ j, 1 < s j → c j = 0 := fun j hj => hvanish j fun W hW => (hup W hW).1 _ hj
  have hsm2 : ∀ j, s j < -1 → c j = 0 := fun j hj => hvanish j fun W hW => by
    have := (hdown W hW).1 (-s j) (by omega)
    rwa [neg_neg] at this
  -- the terms with `s = 1`
  have hs1 : ∀ j, s j = 1 → r j ≠ 0 → c j = 0 := by
    intro j hj hr
    rcases lt_or_gt_of_ne hr with hr | hr
    · have := (laurent_growth (c := fun i => if s i = s j then c i else 0) (e := fun i => -r i)
        (g := fun _ => 1) (E := 0) (K := 1) (fun τ hτ => by
          have h1 := (hup τ⁻¹ (inv_pos.2 hτ)).2
          rw [fiber_weighted, ← hj] at h1
          simpa only [inv_zpow'] using h1) (by simp)).1 (-r j) (by omega)
      rwa [fiber_neg, neg_neg, fiber_single hinj] at this
    · have := (laurent_growth (c := fun i => if s i = s j then c i else 0) (e := r)
        (g := fun _ => 1) (E := 0) (K := 1) (fun τ hτ => by
          have h1 := (hup τ hτ).2
          rwa [fiber_weighted, ← hj] at h1) (by simp)).1 (r j) hr
      rwa [fiber_single hinj] at this
  -- the terms with `s = -1`
  have hsm1 : ∀ j, s j = -1 → r j ≠ -1 → c j = 0 := by
    intro j hj hr
    rcases lt_or_gt_of_ne hr with hr | hr
    · have := (laurent_growth (c := fun i => if s i = s j then c i else 0) (e := fun i => -r i)
        (g := fun τ => τ ^ 2) (E := 1) (K := 1) (fun τ hτ => by
          have h1 := (hdown τ⁻¹ (inv_pos.2 hτ)).2
          rw [fiber_weighted, ← hj] at h1
          simpa only [inv_zpow', inv_pow, inv_inv] using h1) (by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with τ hτ
          rw [show (-(2 * 1) : ℤ) = -2 by norm_num, zpow_neg]
          have : τ ^ (2 : ℤ) = τ ^ 2 := by norm_cast
          rw [this, mul_inv_cancel₀ (by positivity)])).1 (-r j) (by omega)
      rwa [fiber_neg, neg_neg, fiber_single hinj] at this
    · have := (laurent_growth (c := fun i => if s i = s j then c i else 0) (e := r)
        (g := fun τ => (τ ^ 2)⁻¹) (E := -1) (K := 1) (fun τ hτ => by
          have h1 := (hdown τ hτ).2
          rwa [fiber_weighted, ← hj] at h1) (by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with τ hτ
          rw [show (-(2 * -1) : ℤ) = 2 by norm_num]
          have : τ ^ (2 : ℤ) = τ ^ 2 := by norm_cast
          rw [this, inv_mul_cancel₀ (by positivity)])).1 (r j) hr
      rwa [fiber_single hinj] at this
  intro j hj
  rcases lt_or_eq_of_le hj with hj | hj
  · exact hs2 j hj
  by_cases hr : r j = 0
  swap
  · exact hs1 j hj.symm hr
  -- the four sign points
  have hsign : ∀ U W : ℝ, U ^ 2 = 1 → W ^ 2 = 1 → ∑ i, c i * W ^ r i * U ^ s i = 0 := by
    intro U W hU hW
    have hU0 : U ≠ 0 := by
      rintro rfl
      norm_num at hU
    have hW0 : W ≠ 0 := by
      rintro rfl
      norm_num at hW
    have h1 := h U W hU0 hW0
    rw [hU, hW] at h1
    have h2 : (∑ i, c i * W ^ r i * U ^ s i) ^ 2 ≤ 0 := h1.trans (by norm_num)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  have h4 : ∑ i, (c i * 1 ^ r i * 1 ^ s i - c i * 1 ^ r i * (-1) ^ s i +
      (c i * (-1) ^ r i * 1 ^ s i - c i * (-1) ^ r i * (-1) ^ s i)) = (0 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hsign 1 1 (by norm_num) (by norm_num), hsign (-1) 1 (by norm_num) (by norm_num),
      hsign 1 (-1) (by norm_num) (by norm_num), hsign (-1) (-1) (by norm_num) (by norm_num)]
    norm_num
  rw [Finset.sum_eq_single j] at h4
  · rw [hr, ← hj] at h4
    norm_num at h4
    linarith
  · intro i _ hij
    by_cases hi1 : 1 < s i
    · simp [hs2 i hi1]
    by_cases hi2 : s i < -1
    · simp [hsm2 i hi2]
    obtain hi | hi | hi : s i = 1 ∨ s i = 0 ∨ s i = -1 := by omega
    · by_cases hri : r i = 0
      · exact absurd (hinj i j (hi.trans hj) (hri.trans hr.symm)) hij
      · simp [hs1 i hi hri]
    · simp [hi]
    · by_cases hri : r i = -1
      · rw [hi, hri]
        norm_num
      · simp [hsm1 i hi hri]
  · exact fun hcon => absurd (Finset.mem_univ j) hcon

end TernaryCones
