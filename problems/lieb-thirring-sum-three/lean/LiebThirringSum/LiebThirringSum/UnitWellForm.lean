import LiebThirringSum.UnitWellWeak

set_option autoImplicit false

/-!
# The form of the unit well is bounded below by its bound states

For `t > 0`, `N = wellCount t`, the depths `d_n = wellDepth t n`, the bound states
`ψ_n = unitWellState t n` with mass `m_n = ∫ ψ_n² = 1/2 + 1/√d_n`, and every
`f : ℝ → E` (`E` a real inner product space, `E = ℂ` the complex case) differentiable on the
line with `f, f' ∈ L²`:
`∫ ‖f'‖² - t ∫_0^1 ‖f‖² ≥ -∑_{n=1}^{N} d_n ‖∫ ψ_n • f‖² / m_n`,
that is `q(f) ≥ -∑ d_n |⟨ψ̂_n, f⟩|²` for the normalised states `ψ̂_n = ψ_n / √m_n`.

If `v` vanishes at the nodes `(2 j + 1) / (2 N)`, `j < N`, then `[0, 1]` splits into `2 N`
halves of length `1 / (2 N)` with a zero of `v` at one end; on each the Riccati weight
`ω tan (ω (c - x))` gives `∫ ‖v'‖² ≥ ω² ∫ ‖v‖²` for `ω < N π`, so
`∫ ‖v'‖² ≥ (N π)² ∫_0^1 ‖v‖² ≥ t ∫_0^1 ‖v‖²`. The nodal matrix `ψ_n(x_j)` is invertible: a
combination `φ = ∑ ψ_n a_n` vanishing at the nodes has `0 ≤ q(φ) = -∑ d_n m_n a_n²`. So every `f`
is corrected by a combination to vanish at the nodes, and the weak eigen-identity gives
`q(f + φ) = q(f) - 2 ∑ d_n ⟪a_n, C_n⟫ - ∑ d_n m_n ‖a_n‖²`, `C_n = ∫ ψ_n • f`.

* `integrable_inner_of_memLp_two`, `integrable_norm_sq_of_memLp_two`: integrability in `L²`;
* `riccati_form_interval`: `u(b) ‖h b‖² - u(a) ‖h a‖² ≤ ∫_a^b (‖h'‖² - ω² ‖h‖²)` for
  `u' = -ω² - u²`;
* `hasDerivAt_tan_weight`, `form_piece_nonneg`: the tangent weight and a piece with a zero at
  an end;
* `nodal_interval_nonneg`, `nodal_interval_sq_le`, `nodal_form_nonneg`: the nodal bound
  `(N π)² ∫_0^1 ‖h‖² ≤ ∫_0^1 ‖h'‖²` and `t ∫_0^1 ‖h‖² ≤ ∫ ‖h'‖²`;
* `wellCount_sq_bound`: `t ≤ (N π)²`;
* `wellComb`, `wellCombDeriv`, `hasDerivAt_wellComb`, `memLp_wellComb`, `memLp_wellCombDeriv`:
  combinations of bound states;
* `wellComb_form`: `∫ ⟪φ', g'⟫ - t ∫_0^1 ⟪φ, g⟫ = -∑ d_n ⟪a_n, ∫ ψ_n • g⟫`;
* `integral_unitWellState_smul_wellComb`: `∫ ψ_n • φ = m_n • a_n`;
* `form_add`: `q(f + g) = q(f) + 2 B(g, f) + q(g)`;
* `wellNodal`, `wellNodal_mulVec_injective`, `exists_wellComb_nodal`: the nodal matrix;
* `neg_div_le_sq_add_inner`, `sum_Icc_one_eq_sum_fin`;
* `unitWell_form_lower_bound`, `unitWell_form_lower_bound_complex`: the lower bound.
-/

open Real Set Filter Topology MeasureTheory

namespace LiebThirringSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise inner product of two square-integrable functions is integrable. -/
theorem integrable_inner_of_memLp_two {f g : ℝ → E} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x ↦ inner ℝ (f x) (g x)) volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

omit [InnerProductSpace ℝ E] in
/-- The square of the norm of a square-integrable function is integrable. -/
theorem integrable_norm_sq_of_memLp_two {f : ℝ → E} (hf : MemLp f 2 volume) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hf.1).1 hf

/-- The Riccati form on `[a, b]`: if `u' = -ω² - u²` on `[a, b]` and `h` is differentiable on the
line with `h, h' ∈ L²`, then `u(b) ‖h b‖² - u(a) ‖h a‖² ≤ ∫_a^b (‖h'‖² - ω² ‖h‖²)`; the defect is
`∫_a^b ‖h' - u h‖²`. -/
theorem riccati_form_interval {u : ℝ → ℝ} {ω a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (-(ω ^ 2) - u x ^ 2) x) {h h' : ℝ → E}
    (hh : ∀ x, HasDerivAt h (h' x) x) (hh2 : MemLp h 2 volume) (hh'2 : MemLp h' 2 volume) :
    u b * ‖h b‖ ^ 2 - u a * ‖h a‖ ^ 2 ≤
      ∫ x in a..b, (‖h' x‖ ^ 2 - ω ^ 2 * ‖h x‖ ^ 2) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x ↦ (hh x).continuousAt
  have huc : ContinuousOn u (Icc a b) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hI : IntegrableOn (fun x ↦ 2 * inner ℝ (h x) (h' x)) (Icc a b) volume :=
    ((integrable_inner_of_memLp_two hh2 hh'2).const_mul 2).integrableOn
  have hA : IntegrableOn (fun x ↦ (-(ω ^ 2) - u x ^ 2) * ‖h x‖ ^ 2) (Icc a b) volume :=
    ((continuousOn_const.sub (huc.pow 2)).mul (hc.norm.pow 2).continuousOn).integrableOn_Icc
  have hC : IntegrableOn (fun x ↦ u x * (2 * inner ℝ (h x) (h' x))) (Icc a b) volume :=
    IntegrableOn.continuousOn_mul huc hI isCompact_Icc
  have hF' : IntervalIntegrable (fun x ↦ (-(ω ^ 2) - u x ^ 2) * ‖h x‖ ^ 2 +
      u x * (2 * inner ℝ (h x) (h' x))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (Integrable.add hA hC)
  have hG : IntervalIntegrable (fun x ↦ ‖h' x‖ ^ 2 - ω ^ 2 * ‖h x‖ ^ 2) volume a b :=
    ((integrable_norm_sq_of_memLp_two hh'2).sub
      ((integrable_norm_sq_of_memLp_two hh2).const_mul _)).intervalIntegrable
  have hD : ∀ x ∈ uIcc a b, HasDerivAt (fun y ↦ u y * ‖h y‖ ^ 2)
      ((-(ω ^ 2) - u x ^ 2) * ‖h x‖ ^ 2 + u x * (2 * inner ℝ (h x) (h' x))) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (hu x hx).mul (hh x).norm_sq
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hD hF']
  refine intervalIntegral.integral_mono_on hab hF' hG fun x _ ↦ ?_
  have e := norm_sub_sq_real (h' x) (u x • h x)
  rw [real_inner_smul_right, real_inner_comm (h x) (h' x), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at e
  nlinarith [sq_nonneg ‖h' x - u x • h x‖]

/-- The tangent weight `u(x) = ω tan (ω (c - x))` solves `u' = -ω² - u²` where
`cos (ω (c - x)) ≠ 0`. -/
theorem hasDerivAt_tan_weight {ω c x : ℝ} (hx : cos (ω * (c - x)) ≠ 0) :
    HasDerivAt (fun y ↦ ω * tan (ω * (c - y))) (-(ω ^ 2) - (ω * tan (ω * (c - x))) ^ 2) x := by
  have h1 : HasDerivAt (fun y ↦ ω * (c - y)) (ω * (-1)) x :=
    ((hasDerivAt_id' x).const_sub c).const_mul ω
  have h2 := ((Real.hasDerivAt_tan hx).comp x h1).const_mul ω
  have e : 1 / cos (ω * (c - x)) ^ 2 = 1 + tan (ω * (c - x)) ^ 2 := by
    rw [← Real.inv_one_add_tan_sq hx, one_div, inv_inv]
  refine h2.congr_deriv ?_
  rw [e]
  ring

/-- A piece `[a, b]` with `ω (b - a) < π / 2` and a zero of `h` at one end:
`0 ≤ ∫_a^b (‖h'‖² - ω² ‖h‖²)`. -/
theorem form_piece_nonneg {ω a b : ℝ} (hab : a ≤ b) (hω : 0 ≤ ω) (hωl : ω * (b - a) < π / 2)
    {h h' : ℝ → E} (hh : ∀ x, HasDerivAt h (h' x) x) (hh2 : MemLp h 2 volume)
    (hh'2 : MemLp h' 2 volume) (hz : h a = 0 ∨ h b = 0) :
    0 ≤ ∫ x in a..b, (‖h' x‖ ^ 2 - ω ^ 2 * ‖h x‖ ^ 2) := by
  rcases hz with hz | hz
  · have hcos : ∀ x ∈ Icc a b, cos (ω * (b - x)) ≠ 0 := by
      intro x hx
      have h1 : 0 ≤ ω * (b - x) := mul_nonneg hω (by linarith [hx.2])
      have h2 : ω * (b - x) ≤ ω * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hω
      exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
    have hr := riccati_form_interval hab (fun x hx ↦ hasDerivAt_tan_weight (hcos x hx)) hh hh2
      hh'2
    simpa [hz] using hr
  · have hcos : ∀ x ∈ Icc a b, cos (ω * (a - x)) ≠ 0 := by
      intro x hx
      have h1 : ω * (a - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hω (by linarith [hx.1])
      have h2 : ω * (a - b) ≤ ω * (a - x) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hω
      exact (cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩).ne'
    have hr := riccati_form_interval hab (fun x hx ↦ hasDerivAt_tan_weight (hcos x hx)) hh hh2
      hh'2
    simpa [hz] using hr

/-- If `h` vanishes at the nodes `(2 j + 1) / (2 N)`, `j < N`, then
`0 ≤ ∫_0^1 (‖h'‖² - ω² ‖h‖²)` for `0 ≤ ω < N π`. -/
theorem nodal_interval_nonneg {N : ℕ} (hN : 0 < N) {ω : ℝ} (hω : 0 ≤ ω) (hωN : ω < N * π)
    {h h' : ℝ → E} (hh : ∀ x, HasDerivAt h (h' x) x) (hh2 : MemLp h 2 volume)
    (hh'2 : MemLp h' 2 volume) (hz : ∀ j < N, h ((2 * j + 1) / (2 * N)) = 0) :
    0 ≤ ∫ x in (0 : ℝ)..1, (‖h' x‖ ^ 2 - ω ^ 2 * ‖h x‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hG : ∀ c d : ℝ,
      IntervalIntegrable (fun x ↦ ‖h' x‖ ^ 2 - ω ^ 2 * ‖h x‖ ^ 2) volume c d :=
    fun c d ↦ ((integrable_norm_sq_of_memLp_two hh'2).sub
      ((integrable_norm_sq_of_memLp_two hh2).const_mul _)).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / N) (n := N) (fun k _ ↦ hG _ _)
  simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at hsum
  rw [← hsum]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hz' := hz j (Finset.mem_range.1 hj)
  have e1 : (2 * (j : ℝ) + 1) / (2 * N) - j / N = 1 / (2 * N) := by
    field_simp
    ring
  have e2 : ((j + 1 : ℕ) : ℝ) / N - (2 * (j : ℝ) + 1) / (2 * N) = 1 / (2 * N) := by
    push_cast
    field_simp
    ring
  have hpos : (0 : ℝ) < 1 / (2 * N) := by positivity
  have hl : ω * (1 / (2 * N)) < π / 2 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    calc ω * 2 < (N * π) * 2 := by linarith
      _ = π * (2 * N) := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hG _ ((2 * (j : ℝ) + 1) / (2 * N))) (hG _ _)]
  exact add_nonneg
    (form_piece_nonneg (by linarith) hω (by rw [e1]; exact hl) hh hh2 hh'2 (Or.inr hz'))
    (form_piece_nonneg (by linarith) hω (by rw [e2]; exact hl) hh hh2 hh'2 (Or.inl hz'))

/-- The sharp nodal bound: `(N π)² ∫_0^1 ‖h‖² ≤ ∫_0^1 ‖h'‖²` when `h` vanishes at the nodes
`(2 j + 1) / (2 N)`, `j < N`. -/
theorem nodal_interval_sq_le {N : ℕ} (hN : 0 < N) {h h' : ℝ → E}
    (hh : ∀ x, HasDerivAt h (h' x) x) (hh2 : MemLp h 2 volume) (hh'2 : MemLp h' 2 volume)
    (hz : ∀ j < N, h ((2 * j + 1) / (2 * N)) = 0) :
    ((N : ℝ) * π) ^ 2 * ∫ x in (0 : ℝ)..1, ‖h x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖h' x‖ ^ 2 := by
  have hpos : (0 : ℝ) < N * π := mul_pos (Nat.cast_pos.2 hN) pi_pos
  have i1 : IntervalIntegrable (fun x ↦ ‖h' x‖ ^ 2) volume 0 1 :=
    (integrable_norm_sq_of_memLp_two hh'2).intervalIntegrable
  have i2 : IntervalIntegrable (fun x ↦ ‖h x‖ ^ 2) volume 0 1 :=
    (integrable_norm_sq_of_memLp_two hh2).intervalIntegrable
  have hle : ∀ ω : ℝ, 0 < ω → ω < N * π →
      ω ^ 2 * ∫ x in (0 : ℝ)..1, ‖h x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖h' x‖ ^ 2 := by
    intro ω h0 h1
    have hn := nodal_interval_nonneg hN h0.le h1 hh hh2 hh'2 hz
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _),
      intervalIntegral.integral_const_mul] at hn
    linarith
  have ht : Tendsto (fun ω : ℝ ↦ ω ^ 2 * ∫ x in (0 : ℝ)..1, ‖h x‖ ^ 2) (𝓝[<] ((N : ℝ) * π))
      (𝓝 (((N : ℝ) * π) ^ 2 * ∫ x in (0 : ℝ)..1, ‖h x‖ ^ 2)) :=
    (((continuous_pow 2).mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hpos).filter_mono nhdsWithin_le_nhds]
    with ω h1 h2
  exact hle ω h2 h1

/-- The form of a function vanishing at the nodes is nonnegative: for `t ≤ (N π)²`,
`t ∫_0^1 ‖h‖² ≤ ∫ ‖h'‖²`. -/
theorem nodal_form_nonneg {N : ℕ} (hN : 0 < N) {t : ℝ} (htN : t ≤ ((N : ℝ) * π) ^ 2)
    {h h' : ℝ → E} (hh : ∀ x, HasDerivAt h (h' x) x) (hh2 : MemLp h 2 volume)
    (hh'2 : MemLp h' 2 volume) (hz : ∀ j < N, h ((2 * j + 1) / (2 * N)) = 0) :
    t * ∫ x in (0 : ℝ)..1, ‖h x‖ ^ 2 ≤ ∫ x, ‖h' x‖ ^ 2 := by
  have h1 := nodal_interval_sq_le hN hh hh2 hh'2 hz
  have hB : 0 ≤ ∫ x in (0 : ℝ)..1, ‖h x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have h2 : ∫ x in (0 : ℝ)..1, ‖h' x‖ ^ 2 ≤ ∫ x, ‖h' x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_le_integral (integrable_norm_sq_of_memLp_two hh'2)
      (Eventually.of_forall fun x ↦ sq_nonneg ‖h' x‖)
  nlinarith [mul_le_mul_of_nonneg_right htN hB]

/-- The number of levels covers the depth: `t ≤ (N π)²` for `N = wellCount t`. -/
theorem wellCount_sq_bound {t : ℝ} (ht : 0 < t) : t ≤ ((wellCount t : ℝ) * π) ^ 2 := by
  have h1 : √t / π ≤ wellCount t := Nat.le_ceil _
  have h2 : √t ≤ wellCount t * π := by rwa [div_le_iff₀ pi_pos] at h1
  calc t = √t ^ 2 := (sq_sqrt ht.le).symm
    _ ≤ ((wellCount t : ℝ) * π) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg t) h2 2

/-- A square-integrable real profile times a fixed vector is square integrable. -/
theorem memLp_smul_const_of_memLp {φ : ℝ → ℝ} (hφ : MemLp φ 2 volume) (c : E) :
    MemLp (fun x ↦ φ x • c) 2 volume := by
  refine (hφ.const_mul ‖c‖).of_le (hφ.1.smul_const c) (Eventually.of_forall fun x ↦ ?_)
  have e : ‖φ x • c‖ = ‖‖c‖ * φ x‖ := by rw [norm_smul, norm_mul, norm_norm, mul_comm]
  exact e.le

/-- The combination `∑_i ψ_{i+1} • a_i` of the bound states of the unit well. -/
noncomputable def wellComb (t : ℝ) {N : ℕ} (a : Fin N → E) (x : ℝ) : E :=
  ∑ i : Fin N, unitWellState t ((i : ℕ) + 1) x • a i

/-- The derivative of `wellComb`. -/
noncomputable def wellCombDeriv (t : ℝ) {N : ℕ} (a : Fin N → E) (x : ℝ) : E :=
  ∑ i : Fin N, unitWellStateDeriv t ((i : ℕ) + 1) x • a i

theorem fin_level_bounds {t : ℝ} {N : ℕ} (hN : N ≤ wellCount t) (i : Fin N) :
    1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ wellCount t :=
  ⟨Nat.le_add_left 1 i, by have := i.isLt; omega⟩

theorem hasDerivAt_wellComb {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : N ≤ wellCount t)
    (a : Fin N → E) (x : ℝ) : HasDerivAt (wellComb t a) (wellCombDeriv t a x) x := by
  unfold wellComb wellCombDeriv
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_unitWellState ht (fin_level_bounds hN i).1
    (fin_level_bounds hN i).2 x).smul_const (a i)

theorem memLp_wellComb {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : N ≤ wellCount t) (a : Fin N → E) :
    MemLp (wellComb t a) 2 volume := by
  unfold wellComb
  exact memLp_finsetSum _ fun i _ ↦ memLp_smul_const_of_memLp
    (memLp_unitWellState ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2) (a i)

theorem memLp_wellCombDeriv {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : N ≤ wellCount t)
    (a : Fin N → E) : MemLp (wellCombDeriv t a) 2 volume := by
  unfold wellCombDeriv
  exact memLp_finsetSum _ fun i _ ↦ memLp_smul_const_of_memLp
    (memLp_unitWellStateDeriv ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2) (a i)

/-- The form of a combination against any `g` of the class: by the weak eigen-identity,
`∫ ⟪φ', g'⟫ - t ∫_0^1 ⟪φ, g⟫ = -∑_i d_{i+1} ⟪a_i, ∫ ψ_{i+1} • g⟫`. -/
theorem wellComb_form [CompleteSpace E] {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : N ≤ wellCount t)
    (a : Fin N → E) {g g' : ℝ → E} (hg : ∀ x, HasDerivAt g (g' x) x) (hg2 : MemLp g 2 volume)
    (hg'2 : MemLp g' 2 volume) :
    (∫ x, inner ℝ (wellCombDeriv t a x) (g' x)) -
        t * ∫ x in (0 : ℝ)..1, inner ℝ (wellComb t a x) (g x) =
      -∑ i : Fin N, wellDepth t ((i : ℕ) + 1) *
        inner ℝ (a i) (∫ x, unitWellState t ((i : ℕ) + 1) x • g x) := by
  have hA : ∀ i : Fin N,
      Integrable (fun x ↦ unitWellStateDeriv t ((i : ℕ) + 1) x • g' x) volume := fun i ↦
    integrable_smul_of_memLp_two
      (memLp_unitWellStateDeriv ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2) hg'2
  have hB : ∀ i : Fin N,
      Integrable (fun x ↦ unitWellState t ((i : ℕ) + 1) x • g x) volume := fun i ↦
    integrable_smul_of_memLp_two
      (memLp_unitWellState ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2) hg2
  have e1 : (fun x ↦ inner ℝ (wellCombDeriv t a x) (g' x)) =
      fun x ↦ ∑ i : Fin N, inner ℝ (a i) (unitWellStateDeriv t ((i : ℕ) + 1) x • g' x) := by
    funext x
    simp only [wellCombDeriv, sum_inner, real_inner_smul_left, real_inner_smul_right]
  have e2 : (fun x ↦ inner ℝ (wellComb t a x) (g x)) =
      fun x ↦ ∑ i : Fin N, inner ℝ (a i) (unitWellState t ((i : ℕ) + 1) x • g x) := by
    funext x
    simp only [wellComb, sum_inner, real_inner_smul_left, real_inner_smul_right]
  have I1 : ∫ x, inner ℝ (wellCombDeriv t a x) (g' x) =
      ∑ i : Fin N, inner ℝ (a i) (∫ x, unitWellStateDeriv t ((i : ℕ) + 1) x • g' x) := by
    rw [e1, integral_finsetSum _ fun i _ ↦ (hA i).const_inner (a i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_inner (hA i) (a i)
  have I2 : ∫ x in (0 : ℝ)..1, inner ℝ (wellComb t a x) (g x) =
      ∑ i : Fin N, inner ℝ (a i) (∫ x in (0 : ℝ)..1, unitWellState t ((i : ℕ) + 1) x • g x) := by
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    rw [e2, integral_finsetSum _ fun i _ ↦ ((hB i).const_inner (a i)).restrict]
    exact Finset.sum_congr rfl fun i _ ↦ integral_inner (hB i).restrict (a i)
  rw [I1, I2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw := unitWellState_weak_identity ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2
    hg hg2 hg'2
  rw [← real_inner_smul_right (a i) _ t, ← inner_sub_right, hw, inner_neg_right,
    real_inner_smul_right]

/-- The coefficients of a combination: `∫ ψ_{i+1} • φ = m_{i+1} • a_i`,
`m_n = 1/2 + 1/√d_n`. -/
theorem integral_unitWellState_smul_wellComb [CompleteSpace E] {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : N ≤ wellCount t) (a : Fin N → E) (i : Fin N) :
    ∫ x, unitWellState t ((i : ℕ) + 1) x • wellComb t a x =
      (1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1))) • a i := by
  have hP : ∀ k : Fin N, Integrable (fun x ↦ (unitWellState t ((i : ℕ) + 1) x *
      unitWellState t ((k : ℕ) + 1) x) • a k) volume := fun k ↦
    (integrable_smul_of_memLp_two
      (memLp_unitWellState ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2)
      (memLp_unitWellState ht (fin_level_bounds hN k).1 (fin_level_bounds hN k).2)).smul_const
      (a k)
  have e : (fun x ↦ unitWellState t ((i : ℕ) + 1) x • wellComb t a x) =
      fun x ↦ ∑ k : Fin N,
        (unitWellState t ((i : ℕ) + 1) x * unitWellState t ((k : ℕ) + 1) x) • a k := by
    funext x
    simp only [wellComb, Finset.smul_sum, smul_smul]
  rw [e, integral_finsetSum _ fun k _ ↦ hP k]
  simp only [integral_smul_const]
  rw [Finset.sum_eq_single i]
  · rw [← integral_unitWellState_sq ht (fin_level_bounds hN i).1 (fin_level_bounds hN i).2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (sq _).symm)
  · intro k _ hk
    rw [integral_unitWellState_mul_eq_zero ht (fin_level_bounds hN i).1
      (fin_level_bounds hN i).2 (fin_level_bounds hN k).1 (fin_level_bounds hN k).2
      (fun h ↦ hk (Fin.ext (by omega))), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Polarisation of the form: `q(f + g) = q(f) + 2 B(g, f) + q(g)`. -/
theorem form_add (t : ℝ) {f f' g g' : ℝ → E} (hfc : Continuous f) (hgc : Continuous g)
    (hf'2 : MemLp f' 2 volume) (hg'2 : MemLp g' 2 volume) :
    (∫ x, ‖f' x + g' x‖ ^ 2) - t * ∫ x in (0 : ℝ)..1, ‖f x + g x‖ ^ 2 =
      ((∫ x, ‖f' x‖ ^ 2) - t * ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) +
        2 * ((∫ x, inner ℝ (g' x) (f' x)) - t * ∫ x in (0 : ℝ)..1, inner ℝ (g x) (f x)) +
        ((∫ x, ‖g' x‖ ^ 2) - t * ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
  have i1 := integrable_norm_sq_of_memLp_two hf'2
  have i2 := integrable_norm_sq_of_memLp_two hg'2
  have i3 := integrable_inner_of_memLp_two hg'2 hf'2
  have j1 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 :=
    (hfc.norm.pow 2).intervalIntegrable 0 1
  have j2 : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume 0 1 :=
    (hgc.norm.pow 2).intervalIntegrable 0 1
  have j3 : IntervalIntegrable (fun x ↦ inner ℝ (g x) (f x)) volume 0 1 :=
    (hgc.inner hfc).intervalIntegrable 0 1
  have e1 : (fun x ↦ ‖f' x + g' x‖ ^ 2) =
      fun x ↦ ‖f' x‖ ^ 2 + 2 * inner ℝ (g' x) (f' x) + ‖g' x‖ ^ 2 := by
    funext x
    rw [norm_add_sq_real, real_inner_comm]
  have e2 : (fun x ↦ ‖f x + g x‖ ^ 2) =
      fun x ↦ ‖f x‖ ^ 2 + 2 * inner ℝ (g x) (f x) + ‖g x‖ ^ 2 := by
    funext x
    rw [norm_add_sq_real, real_inner_comm]
  have i13 : Integrable (fun x ↦ ‖f' x‖ ^ 2 + 2 * inner ℝ (g' x) (f' x)) volume :=
    i1.add (i3.const_mul 2)
  have j13 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2 + 2 * inner ℝ (g x) (f x)) volume 0 1 :=
    j1.add (j3.const_mul 2)
  rw [e1, e2, integral_add i13 i2, integral_add i1 (i3.const_mul 2), integral_const_mul,
    intervalIntegral.integral_add j13 j2, intervalIntegral.integral_add j1 (j3.const_mul 2),
    intervalIntegral.integral_const_mul]
  ring

/-- The nodal matrix `M j i = ψ_{i+1}((2 j + 1) / (2 N))` of the bound states. -/
noncomputable def wellNodal (t : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j i ↦ unitWellState t ((i : ℕ) + 1) ((2 * ((j : ℕ) : ℝ) + 1) / (2 * N))

/-- The form of a combination: `q(φ) = -∑_i d_{i+1} m_{i+1} ‖a_i‖²`. -/
theorem wellComb_form_self [CompleteSpace E] {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : N ≤ wellCount t) (a : Fin N → E) :
    (∫ x, ‖wellCombDeriv t a x‖ ^ 2) - t * ∫ x in (0 : ℝ)..1, ‖wellComb t a x‖ ^ 2 =
      -∑ i : Fin N, wellDepth t ((i : ℕ) + 1) *
        ((1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1))) * ‖a i‖ ^ 2) := by
  have h := wellComb_form ht hN a (hasDerivAt_wellComb ht hN a) (memLp_wellComb ht hN a)
    (memLp_wellCombDeriv ht hN a)
  simp only [real_inner_self_eq_norm_sq, integral_unitWellState_smul_wellComb ht hN a,
    real_inner_smul_right] at h
  exact h

/-- The nodal matrix is injective: a combination vanishing at the nodes has
`0 ≤ q(φ) = -∑ d m a²`, so `a = 0`. -/
theorem wellNodal_mulVec_injective {t : ℝ} (ht : 0 < t) :
    Function.Injective (wellNodal t (wellCount t)).mulVec := by
  intro b c hbc
  have hz : (wellNodal t (wellCount t)).mulVec (b - c) = 0 := by
    rw [Matrix.mulVec_sub, hbc, sub_self]
  have hnode : ∀ j < wellCount t,
      wellComb t (b - c) ((2 * j + 1) / (2 * wellCount t)) = 0 := by
    intro j hj
    have h := congrFun hz ⟨j, hj⟩
    simpa [Matrix.mulVec, dotProduct, wellNodal, wellComb, smul_eq_mul] using h
  have hv := nodal_form_nonneg (one_le_wellCount ht) (wellCount_sq_bound ht)
    (hasDerivAt_wellComb ht le_rfl (b - c)) (memLp_wellComb ht le_rfl (b - c))
    (memLp_wellCombDeriv ht le_rfl (b - c)) hnode
  have hQ := wellComb_form_self ht le_rfl (b - c)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (wellCount t))),
      0 ≤ wellDepth t ((i : ℕ) + 1) *
        ((1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1))) * ‖(b - c) i‖ ^ 2) := by
    intro i _
    have hd := wellDepth_pos ht (fin_level_bounds le_rfl i).1 (fin_level_bounds le_rfl i).2
    positivity
  have hsum0 : ∑ i : Fin (wellCount t), wellDepth t ((i : ℕ) + 1) *
      ((1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1))) * ‖(b - c) i‖ ^ 2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hterm)
  funext i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum0 i (Finset.mem_univ i)
  have hd := wellDepth_pos ht (fin_level_bounds le_rfl i).1 (fin_level_bounds le_rfl i).2
  have hm : 0 < 1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1)) := by positivity
  have h2 : ‖(b - c) i‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact h
  have h3 : (b - c) i = 0 := by simpa using h2
  simpa [sub_eq_zero] using h3

/-- Every function is corrected by a combination of bound states to vanish at the nodes. -/
theorem exists_wellComb_nodal [CompleteSpace E] {t : ℝ} (ht : 0 < t) (F : ℝ → E) :
    ∃ a : Fin (wellCount t) → E, ∀ j < wellCount t,
      F ((2 * j + 1) / (2 * wellCount t)) +
        wellComb t a ((2 * j + 1) / (2 * wellCount t)) = 0 := by
  set N := wellCount t with hNdef
  set M := wellNodal t N with hMdef
  have hU : IsUnit M := Matrix.mulVec_injective_iff_isUnit.1 (wellNodal_mulVec_injective ht)
  have hM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hU)
  set y : Fin N → E := fun k ↦ F ((2 * ((k : ℕ) : ℝ) + 1) / (2 * N)) with hy
  refine ⟨fun i ↦ -∑ k, M⁻¹ i k • y k, fun j hj ↦ ?_⟩
  have e : ∀ k, ∑ i, M ⟨j, hj⟩ i * M⁻¹ i k = (1 : Matrix (Fin N) (Fin N) ℝ) ⟨j, hj⟩ k := by
    intro k
    rw [← hM, Matrix.mul_apply]
  have key : ∑ i, M ⟨j, hj⟩ i • (-∑ k, M⁻¹ i k • y k) = -y ⟨j, hj⟩ := by
    simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, e, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hw : wellComb t (fun i ↦ -∑ k, M⁻¹ i k • y k) ((2 * j + 1) / (2 * N)) =
      ∑ i, M ⟨j, hj⟩ i • (-∑ k, M⁻¹ i k • y k) := rfl
  rw [hw, key]
  simp [hy]

/-- Completing the square: `-‖c‖² / m ≤ m ‖a‖² + 2 ⟪a, c⟫` for `m > 0`. -/
theorem neg_div_le_sq_add_inner {m : ℝ} (hm : 0 < m) (a c : E) :
    -(‖c‖ ^ 2 / m) ≤ m * ‖a‖ ^ 2 + 2 * inner ℝ a c := by
  have e := norm_add_sq_real (m • a) c
  rw [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
  have h0 : 0 ≤ m * (m * ‖a‖ ^ 2 + 2 * inner ℝ a c) + ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg ‖m • a + c‖]
  have key : -(‖c‖ ^ 2 / m) * m ≤ (m * ‖a‖ ^ 2 + 2 * inner ℝ a c) * m := by
    rw [neg_mul, div_mul_cancel₀ _ hm.ne']
    nlinarith [h0]
  exact le_of_mul_le_mul_right key hm

theorem sum_Icc_one_eq_sum_fin (F : ℕ → ℝ) :
    ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, F n = ∑ i : Fin N, F ((i : ℕ) + 1)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_eq_sum_fin F N, Fin.sum_univ_castSucc]
    simp

/-- The form of the unit well is bounded below by its bound states: for `t > 0` and every
`f : ℝ → E` differentiable on the line with `f, f' ∈ L²`,
`∫ ‖f'‖² - t ∫_0^1 ‖f‖² ≥ -∑_{n=1}^{N} d_n ‖∫ ψ_n • f‖² / (1/2 + 1/√d_n)`, `N = wellCount t`. -/
theorem unitWell_form_lower_bound [CompleteSpace E] {t : ℝ} (ht : 0 < t) {f f' : ℝ → E}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf2 : MemLp f 2 volume) (hf'2 : MemLp f' 2 volume) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        ‖∫ x, unitWellState t n x • f x‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖f' x‖ ^ 2) - t * ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  obtain ⟨a, ha⟩ := exists_wellComb_nodal ht f
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hφ := hasDerivAt_wellComb ht le_rfl a
  have hφc : Continuous (wellComb t a) :=
    continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt
  have hφ2 := memLp_wellComb ht le_rfl a
  have hφ'2 := memLp_wellCombDeriv ht le_rfl a
  have hv := nodal_form_nonneg (one_le_wellCount ht) (wellCount_sq_bound ht)
    (h := fun x ↦ f x + wellComb t a x) (h' := fun x ↦ f' x + wellCombDeriv t a x)
    (fun x ↦ (hf x).add (hφ x)) (hf2.add hφ2) (hf'2.add hφ'2) ha
  have hsplit := form_add t hfc hφc hf'2 hφ'2
  have hB := wellComb_form ht le_rfl a hf hf2 hf'2
  have hQ := wellComb_form_self ht le_rfl a
  have hsq : ∀ i ∈ (Finset.univ : Finset (Fin (wellCount t))),
      -(wellDepth t ((i : ℕ) + 1) * ‖∫ x, unitWellState t ((i : ℕ) + 1) x • f x‖ ^ 2 /
        (1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1)))) ≤
      wellDepth t ((i : ℕ) + 1) * ((1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1))) * ‖a i‖ ^ 2) +
        2 * (wellDepth t ((i : ℕ) + 1) *
          inner ℝ (a i) (∫ x, unitWellState t ((i : ℕ) + 1) x • f x)) := by
    intro i _
    have hd := wellDepth_pos ht (fin_level_bounds le_rfl i).1 (fin_level_bounds le_rfl i).2
    have hm : 0 < 1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1)) := by positivity
    have hc := mul_le_mul_of_nonneg_left
      (neg_div_le_sq_add_inner hm (a i) (∫ x, unitWellState t ((i : ℕ) + 1) x • f x)) hd.le
    have e : wellDepth t ((i : ℕ) + 1) *
        -(‖∫ x, unitWellState t ((i : ℕ) + 1) x • f x‖ ^ 2 /
          (1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1)))) =
        -(wellDepth t ((i : ℕ) + 1) * ‖∫ x, unitWellState t ((i : ℕ) + 1) x • f x‖ ^ 2 /
          (1 / 2 + 1 / √(wellDepth t ((i : ℕ) + 1)))) := by
      ring
    linarith
  have hsum := Finset.sum_le_sum hsq
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_Icc_one_eq_sum_fin (fun n ↦ wellDepth t n *
    ‖∫ x, unitWellState t n x • f x‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)))]
  linarith

/-- The complex case: for `f : ℝ → ℂ` differentiable on the line with `f, f' ∈ L²`,
`∫ |f'|² - t ∫_0^1 |f|² ≥ -∑_{n=1}^{N} d_n |∫ ψ_n f|² / (1/2 + 1/√d_n)`. -/
theorem unitWell_form_lower_bound_complex {t : ℝ} (ht : 0 < t) {f f' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf2 : MemLp f 2 volume) (hf'2 : MemLp f' 2 volume) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        ‖∫ x, (unitWellState t n x : ℂ) * f x‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖f' x‖ ^ 2) - t * ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  simpa only [Complex.real_smul] using unitWell_form_lower_bound (E := ℂ) ht hf hf2 hf'2

end LiebThirringSum
