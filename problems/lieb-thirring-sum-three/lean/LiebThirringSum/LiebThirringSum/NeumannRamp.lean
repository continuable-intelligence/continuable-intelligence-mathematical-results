import LiebThirringSum.NeumannWindow

/-!
# Neumann window with linear ramps

Where the density of states with occupations `0 ≤ ν ≤ 1` is the quadratic `κ (y - x₀)²` on an
interval avoiding `x₀`, the derivative of `ρ = ∑_j ν_j |u_j|²` is `2κ (y - x₀)` and
`0 ≤ |u_j - (y - x₀) u_j'|²` gives `κ ≤ ∑_j ν_j |u_j'|²` off the exceptional set, so the ramp
`[s, t]` carries kinetic energy at least `(t - s) κ`. On a `1`-periodic `φ` whose square is
`κ y²` on `[0, c]` and `κ (y - 1)²` on `[ℓ + c, 1]` the two ramps add `(1 - ℓ) κ` per period to
the Neumann window `[c, ℓ + c]`. On the trapezoid line `a = 3/26` with the window
`[1/11, 10/11]` this gives `JointLattice` at every height `A ≥ 82/5`.

* `kinetic_ge_of_quadratic_density`, `ramp_kinetic_quadratic`;
* `jointLattice_of_window_ramps`, `jointLattice_heightTail_ramp`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Pointwise kinetic bound under a quadratic density: if `∑_j ν_j |u_j|² = κ (y - x₀)²` near
`x ≠ x₀` and every `u_j` is differentiable at `x`, then `κ ≤ ∑_j ν_j |u_j'(x)|²`. -/
theorem kinetic_ge_of_quadratic_density {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν : Fin N → ℝ)
    (hν0 : ∀ j, 0 ≤ ν j) {x x0 κ : ℝ} (hd : ∀ j, HasDerivAt (u j) (u' j x) x) (hx : x ≠ x0)
    (hρ : (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) =ᶠ[nhds x] fun y ↦ κ * (y - x0) ^ 2) :
    κ ≤ ∑ j, ν j * ‖u' j x‖ ^ 2 := by
  have hD1 : HasDerivAt (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2)
      (∑ j, ν j * (2 * inner ℝ (u j x) (u' j x))) x :=
    HasDerivAt.fun_sum fun j _ ↦ ((hd j).norm_sq).const_mul (ν j)
  have hD2 : HasDerivAt (fun y ↦ κ * (y - x0) ^ 2) (κ * (2 * (x - x0))) x := by
    have h := (((hasDerivAt_id' (x := x)).sub_const x0).fun_pow 2).const_mul κ
    exact h.congr_deriv (by norm_num)
  have heq := hD1.unique (hD2.congr_of_eventuallyEq hρ)
  have hpt : ∀ j, 2 * (x - x0) * inner ℝ (u j x) (u' j x)
      ≤ ‖u j x‖ ^ 2 + (x - x0) ^ 2 * ‖u' j x‖ ^ 2 := by
    intro j
    have h := norm_sub_sq_real (u j x) ((x - x0) • u' j x)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    nlinarith [sq_nonneg ‖u j x - (x - x0) • u' j x‖]
  have hsum : (x - x0) * ∑ j, ν j * (2 * inner ℝ (u j x) (u' j x))
      ≤ (∑ j, ν j * ‖u j x‖ ^ 2) + (x - x0) ^ 2 * ∑ j, ν j * ‖u' j x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hpt j) (hν0 j)
    nlinarith [this]
  have hx0' : ∑ j, ν j * ‖u j x‖ ^ 2 = κ * (x - x0) ^ 2 := hρ.eq_of_nhds
  rw [heq, hx0'] at hsum
  have hpos : 0 < (x - x0) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hx)))
  have key : κ * (x - x0) ^ 2 ≤ (∑ j, ν j * ‖u' j x‖ ^ 2) * (x - x0) ^ 2 := by nlinarith [hsum]
  exact le_of_mul_le_mul_right key hpos

/-- The kinetic energy of a ramp: if `∑_j ν_j |u_j|² = κ (y - x₀)²` on `(s, t)` and
`x₀ ∉ (s, t)`, then `(t - s) κ ≤ ∑_j ν_j ∫_s^t |u_j'|²`. -/
theorem ramp_kinetic_quadratic {N : ℕ} (u u' : Fin N → ℝ → ℂ) (S : Set ℝ) (ν : Fin N → ℝ)
    (hS : S.Countable) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (hν0 : ∀ j, 0 ≤ ν j) {s t x0 κ : ℝ} (hst : s ≤ t) (hx0 : x0 ∉ Ioo s t)
    (hρ : ∀ y ∈ Ioo s t, ∑ j, ν j * ‖u j y‖ ^ 2 = κ * (y - x0) ^ 2) :
    (t - s) * κ ≤ ∑ j, ν j * ∫ x in s..t, ‖u' j x‖ ^ 2 := by
  have hint : ∀ j ∈ Finset.univ,
      IntervalIntegrable (fun x ↦ ν j * ‖u' j x‖ ^ 2) volume s t :=
    fun j _ ↦ (hi2 j s t).const_mul (ν j)
  have e : ∑ j, ν j * ∫ x in s..t, ‖u' j x‖ ^ 2 = ∫ x in s..t, ∑ j, ν j * ‖u' j x‖ ^ 2 := by
    rw [intervalIntegral.integral_finsetSum hint]
    exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  have hsum : IntervalIntegrable (fun x ↦ ∑ j, ν j * ‖u' j x‖ ^ 2) volume s t := by
    have h := IntervalIntegrable.sum Finset.univ hint
    rwa [Finset.sum_fn] at h
  have hS' : (S ∪ {s, t}).Countable := hS.union ((Set.countable_singleton t).insert s)
  have hae : ∀ᵐ x ∂(volume.restrict (Icc s t)), κ ≤ ∑ j, ν j * ‖u' j x‖ ^ 2 := by
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S ∪ {s, t} := hS'.ae_notMem volume
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with x hx hxI
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
    obtain ⟨hxS, hxs, hxt⟩ := hx
    have hxs' : s < x := lt_of_le_of_ne hxI.1 (Ne.symm hxs)
    have hxt' : x < t := lt_of_le_of_ne hxI.2 hxt
    have hxx0 : x ≠ x0 := fun h ↦ hx0 (by rw [← h]; exact ⟨hxs', hxt'⟩)
    exact kinetic_ge_of_quadratic_density u u' ν hν0 (fun j ↦ hd j x hxS) hxx0
      (Filter.eventually_of_mem (Ioo_mem_nhds hxs' hxt') fun y hy ↦ hρ y hy)
  rw [e]
  calc (t - s) * κ = ∫ _ in s..t, κ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ x in s..t, ∑ j, ν j * ‖u' j x‖ ^ 2 :=
        intervalIntegral.integral_mono_ae_restrict hst (continuous_const.intervalIntegrable s t)
          hsum hae

/-- One Neumann window and two ramps per period: a `1`-periodic `φ` with `φ² = κ y²` on `[0, c]`
and `φ² = κ (y - 1)²` on `[ℓ + c, 1]`, a window `[c, ℓ + c]` of mass `m = ∫_c^{ℓ+c} φ² ≥ 1` and
`K₃^cl X³ ≤ 3 N² (π² (m³/3 - m²/2 + m/6)/ℓ² + (1 - ℓ) κ)` give `JointLattice φ`. -/
theorem jointLattice_of_window_ramps {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) {ℓ c κ : ℝ}
    (hℓ : 0 < ℓ) (hc : 0 ≤ c) (hc1 : ℓ + c ≤ 1) (hm : 1 ≤ ∫ x in c..ℓ + c, φ x ^ 2)
    (hL : ∀ y ∈ Icc 0 c, φ y ^ 2 = κ * y ^ 2)
    (hR : ∀ y ∈ Icc (ℓ + c) 1, φ y ^ 2 = κ * (y - 1) ^ 2)
    (hnum : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (π ^ 2 * ((∫ x in c..ℓ + c, φ x ^ 2) ^ 3 / 3 - (∫ x in c..ℓ + c, φ x ^ 2) ^ 2 / 2
          + (∫ x in c..ℓ + c, φ x ^ 2) / 6) / ℓ ^ 2 + (1 - ℓ) * κ)) :
    JointLattice φ := by
  generalize hm0 : (∫ x in c..ℓ + c, φ x ^ 2) = m0 at hm hnum
  intro n hn N u u' S ν hS hu _ _ hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : ∀ (i : ℕ) (x : ℝ), φ (x + i) = φ x := fun i x ↦ by simpa using (hper.nat_mul i) x
  have hshift : ∀ (i : ℕ) (y : ℝ), φ y = φ (y - i) := fun i y ↦ by
    rw [← hpi i (y - i), sub_add_cancel]
  have hmass : ∀ i : ℕ, ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u j x‖ ^ 2 = m0 := by
    intro i
    have e1 : ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u j x‖ ^ 2
        = ∫ x in c + i..ℓ + (c + i), ∑ j, ν j * ‖u j x‖ ^ 2 := by
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
      · exact fun j _ ↦ (continuous_const.mul ((hu j).norm.pow 2)).intervalIntegrable _ _
    have e2 := intervalIntegral.integral_comp_add_right (fun x ↦ φ x ^ 2) (i : ℝ) (a := c)
      (b := ℓ + c)
    simp only [hpi i] at e2
    rw [e1, show ℓ + (c + (i : ℝ)) = ℓ + c + i by ring]
    simp only [hρ]
    rw [← e2, hm0]
  have hwin : ∀ i : ℕ, i < n → π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2
      ≤ ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2 := by
    intro i hi'
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi'
    have hw := neumann_window (L := (n : ℝ)) hℓ (add_nonneg hc (Nat.cast_nonneg i))
      (by linarith) u u' S ν hS hu hd hi hi2 horth hν0 hν1 ⌊m0 - 1⌋₊
    rw [hmass i] at hw
    have h2 := le_trans (mul_le_mul_of_nonneg_left (cubic_le_tail hm) (sq_nonneg π)) hw
    rw [div_le_iff₀ (pow_pos hℓ 2)]
    linarith
  have hleft : ∀ i : ℕ, ((c + i) - i) * κ ≤ ∑ j, ν j * ∫ x in (i : ℝ)..c + i, ‖u' j x‖ ^ 2 :=
    fun i ↦ ramp_kinetic_quadratic u u' S ν hS hd hi2 hν0 (x0 := (i : ℝ)) (by linarith)
      (fun h ↦ lt_irrefl _ h.1) fun y hy ↦ by
        rw [hρ y, hshift i y, hL (y - i) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  have hright : ∀ i : ℕ, ((1 + i) - (ℓ + (c + i))) * κ
      ≤ ∑ j, ν j * ∫ x in ℓ + (c + i)..1 + i, ‖u' j x‖ ^ 2 :=
    fun i ↦ ramp_kinetic_quadratic u u' S ν hS hd hi2 hν0 (x0 := 1 + (i : ℝ)) (by linarith)
      (fun h ↦ lt_irrefl _ h.2) fun y hy ↦ by
        rw [hρ y, hshift i y, hR (y - i) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
        ring
  have hsplit : ∀ (i : ℕ) (j : Fin N), ∫ x in (i : ℝ)..i + 1, ‖u' j x‖ ^ 2
      = (∫ x in (i : ℝ)..c + i, ‖u' j x‖ ^ 2) + (∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2)
        + ∫ x in ℓ + (c + i)..1 + i, ‖u' j x‖ ^ 2 := by
    intro i j
    rw [intervalIntegral.integral_add_adjacent_intervals (hi2 j (i : ℝ) (c + i))
        (hi2 j (c + i) (ℓ + (c + i))),
      intervalIntegral.integral_add_adjacent_intervals (hi2 j (i : ℝ) (ℓ + (c + i)))
        (hi2 j (ℓ + (c + i)) (1 + i)), add_comm (1 : ℝ)]
  have hper_i : ∀ i : ℕ, i < n →
      π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2 + (1 - ℓ) * κ
        ≤ ∑ j, ν j * ∫ x in (i : ℝ)..i + 1, ‖u' j x‖ ^ 2 := by
    intro i hi'
    have e : ∑ j, ν j * ∫ x in (i : ℝ)..i + 1, ‖u' j x‖ ^ 2
        = (∑ j, ν j * ∫ x in (i : ℝ)..c + i, ‖u' j x‖ ^ 2)
          + (∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2)
          + ∑ j, ν j * ∫ x in ℓ + (c + i)..1 + i, ‖u' j x‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsplit i j]; ring
    rw [e]
    have h1 := hleft i
    have h2 := hwin i hi'
    have h3 := hright i
    linarith
  have htot : ∀ j, ∑ i ∈ Finset.range n, ∫ x in (i : ℝ)..i + 1, ‖u' j x‖ ^ 2
      = ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
    intro j
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x ↦ ‖u' j x‖ ^ 2) (a := fun i : ℕ ↦ (i : ℝ)) (n := n) fun _ _ ↦ hi2 j _ _
    push_cast at hadj
    exact hadj
  have hT : (n : ℝ) * (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2 + (1 - ℓ) * κ)
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
    calc (n : ℝ) * (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2 + (1 - ℓ) * κ)
        = ∑ _i ∈ Finset.range n,
            (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2 + (1 - ℓ) * κ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range n, ∑ j, ν j * ∫ x in (i : ℝ)..i + 1, ‖u' j x‖ ^ 2 :=
          Finset.sum_le_sum fun i hi' ↦ hper_i i (Finset.mem_range.1 hi')
      _ = ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, htot j]
  have htw : 0 ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hν0 j)
  have h1 : π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2 + (1 - ℓ) * κ
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j) / n := by
    rw [le_div_iff₀ hnR]
    linarith
  calc Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2 + (1 - ℓ) * κ) := hnum
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The tail of the height line from `82/5`: `JointLattice φ_{A, 3/26}` for every `A ≥ 82/5`, by
the Neumann window `[1/11, 10/11]` of mass `κA`, `κ = 377731/467181`, and the ramps
`[0, 1/11]`, `[10/11, 1]` with `φ² = (676 A/9) y²` and `(676 A/9)(y - 1)²`; with
`K₃^cl < 91157/10000` and `π² ≥ 98696/10000` the final inequality is `A³ Q(A) ≥ 0`,
`Q(A) = c₂ (A - 82/5)² + (164 c₂/5 - c₁)(A - 82/5) + Q(82/5)` with positive coefficients. -/
theorem jointLattice_heightTail_ramp {A : ℝ} (hA : 82 / 5 ≤ A) :
    JointLattice (trapPhi A (3 / 26)) := by
  have hA0 : 0 ≤ A := by linarith
  have ha : (0 : ℝ) < 3 / 26 := by norm_num
  have ha2 : (3 / 26 : ℝ) ≤ 1 / 2 := by norm_num
  have hmass : ∫ x in (1 / 11 : ℝ)..9 / 11 + 1 / 11, trapPhi A (3 / 26) x ^ 2
      = A * (377731 / 467181) := by
    rw [show (9 / 11 : ℝ) + 1 / 11 = 1 - 1 / 11 by norm_num,
      trapPhi_window_mass (α := 1 / 11) hA0 ha ha2 (by norm_num) (by norm_num)]
    ring
  have hm1 : (1 : ℝ) ≤ A * (377731 / 467181) :=
    calc (1 : ℝ) ≤ 82 / 5 * (377731 / 467181) := by norm_num
      _ ≤ A * (377731 / 467181) := mul_le_mul_of_nonneg_right hA (by norm_num)
  refine jointLattice_of_window_ramps (trapPhi_periodic A (3 / 26)) (ℓ := 9 / 11)
    (c := 1 / 11) (κ := 676 * A / 9) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · rw [hmass]
    exact hm1
  · intro y hy
    rw [trapPhi_sq_of_mem hA0 ha ⟨hy.1, by linarith [hy.2]⟩,
      trapProfile_left ha ha2 ⟨hy.1, by linarith [hy.2]⟩]
    ring
  · intro y hy
    rw [trapPhi_sq_of_mem hA0 ha ⟨by linarith [hy.1], hy.2⟩,
      trapProfile_right ha ha2 ⟨by linarith [hy.1], hy.2⟩]
    ring
  · rw [hmass, trapPhi_sq_integral hA0 ha ha2, trapPhi_rpow_integral hA0 ha ha2, mul_pow,
      rpow_five_thirds_pow_three hA0,
      show (1 - 20 * (3 / 26 : ℝ) / 13) = 139 / 169 by norm_num,
      show (1 - 4 * (3 / 26 : ℝ) / 3) = 11 / 13 by norm_num]
    have hK := Kcl3_lt_sharp
    have hpi : (98696 / 10000 : ℝ) ≤ π ^ 2 := by
      have h : (3141592 / 1000000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d6
      nlinarith [h, Real.pi_pos]
    have hG := cubic_nonneg hm1
    have hQ : 0 ≤ (6289808934310426131209 / 12393667795772976570000 : ℝ) * A ^ 2
        - 10415691710353 / 1006244167500 * A + 2388257993 / 71077500 := by
      have h0 : 0 ≤ A - 82 / 5 := by linarith
      calc (0 : ℝ) ≤ (6289808934310426131209 / 12393667795772976570000 : ℝ) * (A - 82 / 5) ^ 2
            + (2 * (82 / 5) * (6289808934310426131209 / 12393667795772976570000 : ℝ)
              - 10415691710353 / 1006244167500) * (A - 82 / 5)
            + ((6289808934310426131209 / 12393667795772976570000 : ℝ) * (82 / 5) ^ 2
              - 10415691710353 / 1006244167500 * (82 / 5) + 2388257993 / 71077500) :=
            add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg (by norm_num) h0)) (by norm_num)
        _ = _ := by ring
    calc Kcl3 * (A ^ 5 * (139 / 169) ^ 3)
        ≤ 91157 / 10000 * (A ^ 5 * (139 / 169) ^ 3) :=
          mul_le_mul_of_nonneg_right hK.le (mul_nonneg (pow_nonneg hA0 5) (by norm_num))
      _ ≤ 91157 / 10000 * (A ^ 5 * (139 / 169) ^ 3)
            + A ^ 3 * ((6289808934310426131209 / 12393667795772976570000 : ℝ) * A ^ 2
              - 10415691710353 / 1006244167500 * A + 2388257993 / 71077500) :=
          le_add_of_nonneg_right (mul_nonneg (pow_nonneg hA0 3) hQ)
      _ = 3 * (A * (11 / 13)) ^ 2 * (98696 / 10000 * ((A * (377731 / 467181)) ^ 3 / 3
            - (A * (377731 / 467181)) ^ 2 / 2 + A * (377731 / 467181) / 6) / (9 / 11) ^ 2
            + (1 - 9 / 11) * (676 * A / 9)) := by
          ring
      _ ≤ 3 * (A * (11 / 13)) ^ 2 * (π ^ 2 * ((A * (377731 / 467181)) ^ 3 / 3
            - (A * (377731 / 467181)) ^ 2 / 2 + A * (377731 / 467181) / 6) / (9 / 11) ^ 2
            + (1 - 9 / 11) * (676 * A / 9)) :=
          mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpi hG) (by positivity)) le_rfl) (by positivity)

end LiebThirringSum
