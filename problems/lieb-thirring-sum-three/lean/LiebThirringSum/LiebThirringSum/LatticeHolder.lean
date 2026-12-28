import LiebThirringSum.TwistCopies
import LiebThirringSum.WindowSmoothLimit

/-!
# The exponent-3/2 law on the Bloch form

The `2r + 1` twisted copies of a torus state of `n` periods form a torus state of `(2r + 1) n`
periods with the same density, whose kinetic energy is at most `(2r + 1) n T`, where
`T = (T_n + (π²/(3n²)) ∑ ν)/n` is the kinetic energy per period of the Bloch form. The window
bound `three_sq_integral_sq_le_of_window` on these states, divided by `((2r + 1) n)²`, tends to
`3 Y² ≤ T N` as `r → ∞`. So the exponent-3/2 law holds on every state of `JointLattice`, and
`K₃^cl X³ ≤ 9 N Y²` gives `JointLattice φ`, beside the bathtub law `jointLattice_of_bathtub`.

* `three_sq_le_of_window_scaled`, `three_sq_le_of_tendsto_window`;
* `three_sq_integral_sq_le_lattice`;
* `jointLattice_of_holder`, `jointLattice_of_not_residual`.
-/

open MeasureTheory Set Real Filter Topology

namespace LiebThirringSum

/-- The window bound divided by `t²`: `T' ≤ t T` and `3 ((t - 2) Y)² ≤ (√T' + √(2N))² t N`
give `3 ((1 - 2/t) Y)² ≤ (√T + √(2N/t))² N`. -/
theorem three_sq_le_of_window_scaled {t Y N T T' : ℝ} (ht : 0 < t) (hN : 0 ≤ N)
    (hle : T' ≤ t * T)
    (hW : 3 * ((t - 2) * Y) ^ 2 ≤ (√T' + √(2 * N)) ^ 2 * (t * N)) :
    3 * ((1 - 2 * t⁻¹) * Y) ^ 2 ≤ (√T + √(2 * N * t⁻¹)) ^ 2 * N := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : √T' ≤ √t * √T := by
    rw [← Real.sqrt_mul ht.le]
    exact Real.sqrt_le_sqrt hle
  have h2 : √(2 * N) = √t * √(2 * N * t⁻¹) := by
    rw [← Real.sqrt_mul ht.le]
    congr 1
    field_simp
  have h3 : √T' + √(2 * N) ≤ √t * (√T + √(2 * N * t⁻¹)) := by
    rw [h2, mul_add]
    linarith
  have h4 : (√T' + √(2 * N)) ^ 2 ≤ t * (√T + √(2 * N * t⁻¹)) ^ 2 := by
    calc (√T' + √(2 * N)) ^ 2 ≤ (√t * (√T + √(2 * N * t⁻¹))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = t * (√T + √(2 * N * t⁻¹)) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
  have h5 := hW.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have e1 : 3 * ((t - 2) * Y) ^ 2 = t ^ 2 * (3 * ((1 - 2 * t⁻¹) * Y) ^ 2) := by
    field_simp
  have e2 : t * (√T + √(2 * N * t⁻¹)) ^ 2 * (t * N)
      = t ^ 2 * ((√T + √(2 * N * t⁻¹)) ^ 2 * N) := by ring
  rw [e1, e2] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- The limit of the scaled window bounds: if `x_r → 0` and eventually
`3 ((1 - 2 x_r) Y)² ≤ (√T + √(2N x_r))² N`, then `3 Y² ≤ T N`. -/
theorem three_sq_le_of_tendsto_window {Y N T : ℝ} (hT : 0 ≤ T) {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (h : ∀ᶠ r in atTop, 3 * ((1 - 2 * x r) * Y) ^ 2 ≤ (√T + √(2 * N * x r)) ^ 2 * N) :
    3 * Y ^ 2 ≤ T * N := by
  have hf : Tendsto (fun r ↦ 3 * ((1 - 2 * x r) * Y) ^ 2) atTop
      (𝓝 (3 * ((1 - 2 * 0) * Y) ^ 2)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ 3 * ((1 - 2 * s) * Y) ^ 2).tendsto 0).comp hx
  have hg : Tendsto (fun r ↦ (√T + √(2 * N * x r)) ^ 2 * N) atTop
      (𝓝 ((√T + √(2 * N * 0)) ^ 2 * N)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ (√T + √(2 * N * s)) ^ 2 * N).tendsto 0).comp hx
  have hl := le_of_tendsto_of_tendsto hf hg h
  have e1 : 3 * ((1 - 2 * 0) * Y) ^ 2 = 3 * Y ^ 2 := by ring
  have e2 : (√T + √(2 * N * 0)) ^ 2 * N = T * N := by
    rw [mul_zero, Real.sqrt_zero, add_zero, Real.sq_sqrt hT]
  rwa [e1, e2] at hl

/-- The exponent-3/2 law on the Bloch form: every torus state of `n` periods in the class of
`JointLattice` with a `1`-periodic density `φ²` has `3 Y² ≤ T N`, where
`T = (T_n + (π²/(3n²)) ∑ ν)/n`, `N = ∫₀¹ φ²` and `Y = ∫₀¹ φ⁴`. The `2r + 1` twisted copies
satisfy the window bound on `(2r + 1) n` periods with the same `N` and `Y` and kinetic energy at
most `(2r + 1) n T`; the bound divided by `((2r + 1) n)²` tends to `3 Y² ≤ T N`. -/
theorem three_sq_integral_sq_le_lattice {n : ℕ} (hn : 0 < n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    {S : Set ℝ} (ν : Fin m → ℝ) (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hup : ∀ j, Function.Periodic (u j) n) (hu'p : ∀ j, Function.Periodic (u' j) n)
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n
        * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 ≤ ∫ x in (0 : ℝ)..1, φ x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hsν : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun j _ ↦ hν0 j
  have hTn : 0 ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν0 j)
      (intervalIntegral.integral_nonneg hnR.le fun x _ ↦ sq_nonneg _)
  have hT0 : 0 ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
      + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n :=
    div_nonneg (add_nonneg hTn (mul_nonneg (by positivity) hsν)) hnR.le
  have hmono : Tendsto (fun r : ℕ ↦ (2 * r + 1) * n) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ le_trans (by omega : r ≤ 2 * r + 1)
      (Nat.le_mul_of_pos_right _ hn)) tendsto_id
  have hx : Tendsto (fun r : ℕ ↦ ((((2 * r + 1) * n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hmono).inv_tendsto_atTop
  refine three_sq_le_of_tendsto_window hT0 hx (eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩)
  set e : Fin m × Fin (2 * r + 1) ≃ Fin (m * (2 * r + 1)) := finProdFinEquiv with he
  set v : Fin (m * (2 * r + 1)) → ℝ → ℂ := fun i ↦ twistCopy r n u (e.symm i) with hv
  set v' : Fin (m * (2 * r + 1)) → ℝ → ℂ := fun i ↦ twistCopyDeriv r n u u' (e.symm i)
    with hv'
  set μ : Fin (m * (2 * r + 1)) → ℝ := fun i ↦ ν (e.symm i).1 with hμ
  have hn2 : 2 ≤ (2 * r + 1) * n :=
    le_trans (by omega : 2 ≤ 2 * r + 1) (Nat.le_mul_of_pos_right _ hn)
  have hcast : (((2 * r + 1) * n : ℕ) : ℝ) = (2 * r + 1) * (n : ℝ) := by push_cast; ring
  have hcont : ∀ i, Continuous (v i) := fun i ↦ by
    have := hu (e.symm i).1
    change Continuous fun x ↦ twistCopy r n u (e.symm i) x
    simp only [twistCopy]
    fun_prop
  have hder : ∀ i, ∀ x ∉ S, HasDerivAt (v i) (v' i x) x := fun i ↦
    twistCopy_hasDerivAt r n hd (e.symm i)
  have hint : ∀ i a b, IntervalIntegrable (v' i) volume a b := by
    intro i a b
    have hc : Continuous fun x ↦
        (twistFreq r n (e.symm i).2 : ℂ) * Complex.I * u (e.symm i).1 x := by
      have := hu (e.symm i).1
      fun_prop
    have h1 := (hi (e.symm i).1 a b).add (hc.intervalIntegrable a b)
    have hexp : Continuous fun x : ℝ ↦
        Complex.exp ((twistFreq r n (e.symm i).2 : ℂ) * x * Complex.I) := by fun_prop
    exact (h1.continuousOn_mul hexp.continuousOn).const_mul _
  have hint2 : ∀ i a b, IntervalIntegrable (fun x ↦ ‖v' i x‖ ^ 2) volume a b := by
    intro i a b
    simp only [hv', norm_twistCopyDeriv_sq]
    exact (intervalIntegrable_twist_sq (hu _) (hi _ a b) (hi2 _ a b) _).const_mul _
  have horth' : ∀ i j, ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ),
      starRingEnd ℂ (v i x) * v j x = if i = j then 1 else 0 := by
    intro i j
    rw [hcast]
    simp only [hv]
    rw [twistCopy_inner r hnR hu hup horth]
    simp only [e.symm.injective.eq_iff]
  have hdens : ∀ x, ∑ i, μ i * ‖v i x‖ ^ 2 = φ x ^ 2 := by
    intro x
    rw [← hρ x, ← twistCopy_density r n u ν x]
    exact e.symm.sum_comp (fun p ↦ ν p.1 * ‖twistCopy r n u p x‖ ^ 2)
  have hkin : ∑ i, μ i * ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ), ‖v' i x‖ ^ 2
      = (2 * r + 1) * ((∑ a, ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a) := by
    rw [hcast, ← twistCopy_kinetic r hnR hu hup hu'p hi hi2 horth ν]
    exact e.symm.sum_comp (fun p ↦ ν p.1 * ∫ x in (0 : ℝ)..(2 * r + 1) * n,
      ‖twistCopyDeriv r n u u' p x‖ ^ 2)
  have hW := three_sq_integral_sq_le_of_window hn2 v v' hS hcont hder (fun i ↦ hint i 0 _)
    (fun i ↦ hint2 i 0 _) horth' μ (fun i ↦ hν0 _) (fun i ↦ hν1 _) hper hdens
  have hM : (0 : ℝ) < 2 * r + 1 := by positivity
  have hlat : π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a
      ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ a, ν a := by
    rw [show π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a
      = (1 - 1 / (2 * r + 1) ^ 2) * (π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ a, ν a) by ring]
    refine mul_le_of_le_one_left (by positivity) ?_
    have : (0 : ℝ) ≤ 1 / (2 * r + 1) ^ 2 := by positivity
    linarith
  have hle : ∑ i, μ i * ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ), ‖v' i x‖ ^ 2
      ≤ (((2 * r + 1) * n : ℕ) : ℝ) * (((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
        + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n) := by
    rw [hkin, hcast]
    have e : (2 * r + 1) * (n : ℝ) * (((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
        + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n)
        = (2 * r + 1) * ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
          + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hM.le
  have hpos : (0 : ℝ) < (((2 * r + 1) * n : ℕ) : ℝ) := by
    rw [hcast]
    positivity
  exact three_sq_le_of_window_scaled hpos hN0 hle hW

/-- The exponent-3/2 half of the covers: a `1`-periodic `φ` with `K₃^cl X³ ≤ 9 N Y²`
satisfies `JointLattice φ`, since `9 N Y² = 3 N (3 Y²) ≤ 3 N² T` on every state. -/
theorem jointLattice_of_holder {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 9 * (∫ x in (0 : ℝ)..1, φ x ^ 2) * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2) :
    JointLattice φ := by
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hP := three_sq_integral_sq_le_lattice hn u u' ν hS hu hup hu'p hd hi hi2 horth hν0 hν1
    hper hρ
  have hN0 : 0 ≤ ∫ x in (0 : ℝ)..1, φ x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hP
    (by positivity : (0 : ℝ) ≤ 3 * ∫ x in (0 : ℝ)..1, φ x ^ 2)
  refine h.trans ?_
  linarith

/-- The union of the two covers: a `1`-periodic `φ` with `K₃^cl X³ ≤ 9 N Y²` or
`K₃^cl X³ ≤ π² N⁵` satisfies `JointLattice φ`. -/
theorem jointLattice_of_not_residual {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
        ≤ 9 * (∫ x in (0 : ℝ)..1, φ x ^ 2) * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2 ∨
      Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
        ≤ π ^ 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 5) :
    JointLattice φ :=
  h.elim (jointLattice_of_holder hper) (jointLattice_of_bathtub hper)

end LiebThirringSum
