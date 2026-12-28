import LiebThirringSum.NeumannPlateau
import LiebThirringSum.PauliSplit
import LiebThirringSum.ExchangeProd

/-!
# The joint inequality at the density of the trapezoid wave

The joint inequality asks `K₃^cl X³ ≤ 3 N² T` for every `1`-periodic density matrix `0 ≤ γ ≤ 1` on
the line (`N = ∫ ρ`, `X = ∫ ρ^{5/3}`, `T` per period): the classical three-dimensional kinetic
inequality for the product state `γ ⊗ γ ⊗ γ`. `JointAt φ` is its part at one density `ρ = φ²`,
stated on the torus of `n` periods for finite families with derivatives off a countable set; this
class contains families with the density `trapWave²`, which has corners.

At `φ = trapWave` the period `[k + 403/1000, k + 1403/1000]` is a descending ramp, the bottom, an
ascending ramp and the plateau of length `P = 403/500` where `φ = hi = 1331/1000`. On the ramps
`φ' = ∓κ`, `κ = 7315603/656250`, and the von Weizsäcker law gives `∑_j ν_j ‖u_j'‖² ≥ κ²`; on the
plateau the Neumann law with one free mode gives `12 (hi² P - 1)`. So `T ≥ V + 12 (hi² P - 1)`
per period, `V = 2 (21/500) κ²`, and the exact fractions close the joint inequality at this density
with room.

* `trapWave_ge_lo`, `trapWave_shift`, `trapWave_down`, `trapWave_up`, `trapWave_plateau`,
  `trapWave_hasDerivAt_down`, `trapWave_hasDerivAt_up`: the wave on the pieces of a period;
* `ramp_kinetic`: `(b - a) k² ≤ ∑_j ν_j ∫ₐᵇ ‖u_j'‖²` where `φ' = k` and `φ > 0` on `(a, b)`;
* `JointAt`: the joint inequality at the density `φ²`;
* `cell_kinetic`: `V + 12 (hi² P - 1) ≤ ∑_j ν_j ∫ ‖u_j'‖²` over one period;
* `jointAt_trapWave`: `JointAt trapWave`.
-/

open MeasureTheory Set Real Filter Topology

namespace LiebThirringSum

/-- `lo ≤ trapWave` everywhere, `lo = (119/125)³`. -/
theorem trapWave_ge_lo (x : ℝ) : 1685159 / 1953125 ≤ trapWave x := by
  have h1 : trapWave (x - (⌊x⌋ : ℝ) * 1) = trapWave x := trapWave_periodic.sub_int_mul_eq ⌊x⌋
  rw [mul_one, Int.self_sub_floor] at h1
  rw [← h1]
  exact (trapWave_bounds (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).1

/-- Translation by a whole number of periods. -/
theorem trapWave_shift (k : ℕ) (x : ℝ) : trapWave (x - k) = trapWave x := by
  simpa using trapWave_periodic.sub_nat_mul_eq (x := x) k

/-- The descending ramp of the cell `[k + 403/1000, k + 1403/1000]`. -/
theorem trapWave_down (k : ℕ) {x : ℝ} (hx : x ∈ Icc ((k : ℝ) + 403 / 1000) (k + 89 / 200)) :
    trapWave x = 1331 / 1000 + -(7315603 / 656250) * (x - k - 403 / 1000) := by
  rw [← trapWave_shift k x,
    trapWave_pieces.2.1 (x - k) ⟨by linarith [hx.1], by linarith [hx.2]⟩]

/-- The ascending ramp of the cell `[k + 403/1000, k + 1403/1000]`. -/
theorem trapWave_up (k : ℕ) {x : ℝ} (hx : x ∈ Icc ((k : ℝ) + 111 / 200) (k + 597 / 1000)) :
    trapWave x = 1685159 / 1953125 + 7315603 / 656250 * (x - k - 111 / 200) := by
  rw [← trapWave_shift k x,
    trapWave_pieces.2.2.2.1 (x - k) ⟨by linarith [hx.1], by linarith [hx.2]⟩]

/-- The plateau `[k + 597/1000, k + 1403/1000]`, of length `403/500`, where the wave is `hi`. -/
theorem trapWave_plateau (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) + 597 / 1000) (k + 1403 / 1000)) : trapWave x = 1331 / 1000 := by
  rcases le_total x (k + 1) with h | h
  · rw [← trapWave_shift k x]
    exact trapWave_pieces.2.2.2.2 (x - k) ⟨by linarith [hx.1], by linarith⟩
  · rw [← trapWave_shift (k + 1) x]
    push_cast
    exact trapWave_pieces.1 (x - (k + 1)) ⟨by linarith, by linarith [hx.2]⟩

theorem trapWave_hasDerivAt_down (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) + 403 / 1000) (k + 89 / 200)) :
    HasDerivAt trapWave (-(7315603 / 656250)) x := by
  have hg : HasDerivAt (fun y : ℝ ↦ 1331 / 1000 + -(7315603 / 656250) * (y - k - 403 / 1000))
      (-(7315603 / 656250)) x := by
    have h := ((((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (403 / 1000)).const_mul
      (-(7315603 / 656250 : ℝ))).const_add (1331 / 1000)
    simpa using h
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact trapWave_down k hy

theorem trapWave_hasDerivAt_up (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) + 111 / 200) (k + 597 / 1000)) :
    HasDerivAt trapWave (7315603 / 656250) x := by
  have hg : HasDerivAt (fun y : ℝ ↦ 1685159 / 1953125 + 7315603 / 656250 * (y - k - 111 / 200))
      (7315603 / 656250) x := by
    have h := ((((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (111 / 200)).const_mul
      (7315603 / 656250 : ℝ)).const_add (1685159 / 1953125)
    simpa using h
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact trapWave_up k hy

/-- The ramp law: where `ρ = φ²` has `φ' = k` and `φ > 0` on `(a, b)`, and the family has
derivatives off a countable set, `(b - a) k² ≤ ∑_j ν_j ∫ₐᵇ ‖u_j'‖²`. -/
theorem ramp_kinetic {N : ℕ} (u u' : Fin N → ℝ → ℂ) {S : Set ℝ} (hS : S.Countable)
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j)
    {φ : ℝ → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2)
    {a b k : ℝ} (hab : a ≤ b) (hφd : ∀ x ∈ Ioo a b, HasDerivAt φ k x)
    (hφpos : ∀ x ∈ Ioo a b, 0 < φ x)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) :
    (b - a) * k ^ 2 ≤ ∑ j, ν j * ∫ x in a..b, ‖u' j x‖ ^ 2 := by
  have hpt : ∀ x ∈ Ioo a b, x ∉ S → k ^ 2 ≤ ∑ j, ν j * ‖u' j x‖ ^ 2 := by
    intro x hx hxS
    have hφx := hφpos x hx
    have hpos : 0 < ∑ j, ν j * ‖u j x‖ ^ 2 := by rw [hρ x]; positivity
    have h1 := sqrt_density_hasDerivAt ν u (fun j ↦ u' j x) (fun j ↦ hd j x hxS) hpos
    have hfun : (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) = φ := funext fun y ↦ by
      rw [hρ y, Real.sqrt_sq (hφ0 y)]
    rw [hfun, hρ x, Real.sqrt_sq (hφ0 x)] at h1
    have hk := (hφd x hx).unique h1
    have hj : ∑ j, ν j * inner ℝ (u j x) (u' j x) = φ x * k := by
      rw [hk]
      field_simp
    have key := pauli_pointwise ν (fun j ↦ u j x) (fun j ↦ u' j x) hφx.ne' (hρ x) hj
    have hP : 0 ≤ ∑ j, ν j * ‖u' j x - (k / φ x) • u j x‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν0 j) (sq_nonneg _)
    linarith
  have hnull : volume (S ∪ {a, b}) = 0 :=
    measure_union_null (hS.measure_zero volume) ((Set.toFinite _).measure_zero volume)
  have hsum : IntervalIntegrable (fun x ↦ ∑ j, ν j * ‖u' j x‖ ^ 2) volume a b := by
    have h := IntervalIntegrable.sum Finset.univ
      (f := fun j x ↦ ν j * ‖u' j x‖ ^ 2) fun j _ ↦ (hi2 j).const_mul (ν j)
    have e : (∑ j, fun x ↦ ν j * ‖u' j x‖ ^ 2) = fun x ↦ ∑ j, ν j * ‖u' j x‖ ^ 2 :=
      funext fun x ↦ Finset.sum_apply x _ _
    rwa [e] at h
  have hmono : ∫ x in a..b, k ^ 2 ≤ ∫ x in a..b, ∑ j, ν j * ‖u' j x‖ ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const hsum ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with x hx hxn
    have hxS : x ∉ S := fun h ↦ hxn (Or.inl h)
    have hxa : x ≠ a := fun h ↦ hxn (Or.inr (Or.inl h))
    have hxb : x ≠ b := fun h ↦ hxn (Or.inr (Or.inr h))
    exact hpt x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩ hxS
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_finsetSum (f := fun j x ↦ ν j * ‖u' j x‖ ^ 2)
      fun j _ ↦ (hi2 j).const_mul (ν j)] at hmono
  simpa only [intervalIntegral.integral_const_mul] using hmono

/-- The joint inequality at the density `φ²` on the torus `ℝ/nℤ` of `n` periods: for every finite
family `u_j` of continuous `n`-periodic functions with `n`-periodic derivatives `u_j'` off a
countable set, orthonormal in `L²(0, n)`, and occupations `0 ≤ ν_j ≤ 1` with density
`∑_j ν_j ‖u_j‖² = φ²`, the kinetic energy per period `T = (1/n) ∑_j ν_j ∫₀ⁿ ‖u_j'‖²` satisfies
`K₃^cl X³ ≤ 3 N² T`, `N = ∫₀¹ φ²`, `X = ∫₀¹ (φ²)^{5/3}`. -/
def JointAt (φ : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (m : ℕ) (u u' : Fin m → ℝ → ℂ) (S : Set ℝ) (ν : Fin m → ℝ),
    S.Countable → (∀ j, Continuous (u j)) → (∀ j, Function.Periodic (u j) n) →
    (∀ j, Function.Periodic (u' j) n) → (∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) →
    (∀ j a b, IntervalIntegrable (u' j) volume a b) →
    (∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) →
    (∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0) →
    (∀ j, 0 ≤ ν j) → (∀ j, ν j ≤ 1) → (∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) →
    Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n)

/-- One period `[k + 403/1000, k + 1403/1000]` of the window `[403/1000, 403/1000 + n]`, cut into
the descending ramp, the bottom, the ascending ramp and the plateau: the ramps carry the von
Weizsäcker energy `2 (21/500) k² = V` and the plateau the Neumann gain `12 (hi² P - 1)`. -/
theorem cell_kinetic {n m : ℕ} (u u' : Fin m → ℝ → ℂ) {S : Set ℝ} (hS : S.Countable)
    (hu : ∀ j, Continuous (u j)) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (403 / 1000 : ℝ)..403 / 1000 + n, starRingEnd ℂ (u i x) * u j x
      = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = trapWave x ^ 2) {k : ℕ} (hk : k < n) :
    2 * (21 / 500) * (7315603 / 656250) ^ 2 + 12 * ((1331 / 1000) ^ 2 * (403 / 500) - 1)
      ≤ ∑ j, ν j * ∫ x in ((k : ℝ) + 403 / 1000)..(k + 1403 / 1000), ‖u' j x‖ ^ 2 := by
  have hsplit : ∀ j, ∫ x in ((k : ℝ) + 403 / 1000)..(k + 1403 / 1000), ‖u' j x‖ ^ 2
      = (∫ x in ((k : ℝ) + 403 / 1000)..(k + 89 / 200), ‖u' j x‖ ^ 2)
        + (∫ x in ((k : ℝ) + 89 / 200)..(k + 111 / 200), ‖u' j x‖ ^ 2)
        + (∫ x in ((k : ℝ) + 111 / 200)..(k + 597 / 1000), ‖u' j x‖ ^ 2)
        + ∫ x in ((k : ℝ) + 597 / 1000)..(k + 1403 / 1000), ‖u' j x‖ ^ 2 := fun j ↦ by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi2 j _ _) (hi2 j _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi2 j _ _) (hi2 j _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi2 j _ _) (hi2 j _ _)]
  simp only [hsplit, mul_add, Finset.sum_add_distrib]
  have hA := ramp_kinetic u u' hS hd ν hν0 trapWave_nonneg hρ
    (a := (k : ℝ) + 403 / 1000) (b := k + 89 / 200) (by linarith)
    (fun x hx ↦ trapWave_hasDerivAt_down k hx)
    (fun x _ ↦ lt_of_lt_of_le (by norm_num) (trapWave_ge_lo x)) (fun j ↦ hi2 j _ _)
  have hC := ramp_kinetic u u' hS hd ν hν0 trapWave_nonneg hρ
    (a := (k : ℝ) + 111 / 200) (b := k + 597 / 1000) (by linarith)
    (fun x hx ↦ trapWave_hasDerivAt_up k hx)
    (fun x _ ↦ lt_of_lt_of_le (by norm_num) (trapWave_ge_lo x)) (fun j ↦ hi2 j _ _)
  have eA : ((k : ℝ) + 89 / 200 - (k + 403 / 1000)) * (-(7315603 / 656250 : ℝ)) ^ 2
      = 21 / 500 * (7315603 / 656250) ^ 2 := by ring
  have eC : ((k : ℝ) + 597 / 1000 - (k + 111 / 200)) * (7315603 / 656250 : ℝ) ^ 2
      = 21 / 500 * (7315603 / 656250) ^ 2 := by ring
  rw [eA] at hA
  rw [eC] at hC
  have hB : 0 ≤ ∑ j, ν j * ∫ x in ((k : ℝ) + 89 / 200)..(k + 111 / 200), ‖u' j x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν0 j)
      (intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ sq_nonneg _)
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have hD := plateau_kinetic u u' hu hS hd horth ν hν0 hν1
    (a := (k : ℝ) + 597 / 1000) (b := k + 1403 / 1000) (α := 6) (by linarith)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith) (by norm_num)
    (by norm_num) (fun j ↦ hi j _ _) (fun j ↦ hi2 j _ _)
  have heq : EqOn (fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2) (fun _ ↦ (1331 / 1000 : ℝ) ^ 2)
      (uIcc ((k : ℝ) + 597 / 1000) (k + 1403 / 1000)) := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx
    change ∑ j, ν j * ‖u j x‖ ^ 2 = (1331 / 1000) ^ 2
    rw [hρ x, trapWave_plateau k hx]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul] at hD
  have eD : ((k : ℝ) + 1403 / 1000 - (k + 597 / 1000)) * (1331 / 1000) ^ 2
      = (1331 / 1000) ^ 2 * (403 / 500) := by ring
  rw [eD] at hD
  linarith

/-- The joint inequality holds at the density of the trapezoid wave, on every torus of `n` periods:
the kinetic energy per period is at least `V + 12 (hi² P - 1)`, `hi² P = (1331/1000)² (403/500)`,
and `K₃^cl X³ < (98697/10000) X³ ≤ 3 N² (V + 12 (hi² P - 1))` in exact fractions. -/
theorem jointAt_trapWave : JointAt trapWave := by
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have horth' : ∀ i j, ∫ x in (403 / 1000 : ℝ)..403 / 1000 + n,
      starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0 := by
    intro i j
    have hp : Function.Periodic (fun x ↦ starRingEnd ℂ (u i x) * u j x) n := fun x ↦ by
      simp only [hup i x, hup j x]
    rw [hp.intervalIntegral_add_eq (403 / 1000) 0, zero_add]
    exact horth i j
  have hT : ∀ j, ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2
      = ∑ k ∈ Finset.range n,
          ∫ x in ((k : ℝ) + 403 / 1000)..(k + 1403 / 1000), ‖u' j x‖ ^ 2 := by
    intro j
    have hp : Function.Periodic (fun x ↦ ‖u' j x‖ ^ 2) n := fun x ↦ by
      simp only [hu'p j x]
    have h1 := hp.intervalIntegral_add_eq 0 (403 / 1000)
    rw [zero_add] at h1
    rw [h1]
    have h2 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) + 403 / 1000) (n := n) (f := fun x ↦ ‖u' j x‖ ^ 2)
      (μ := volume) fun k _ ↦ hi2 j _ _
    have e1 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) + 403 / 1000 = (k : ℝ) + 1403 / 1000 := fun k ↦ by
      push_cast
      ring
    simp only [e1, Nat.cast_zero, zero_add] at h2
    rw [add_comm (403 / 1000 : ℝ) (n : ℝ), ← h2]
  have hcells : ∀ k ∈ Finset.range n,
      2 * (21 / 500) * (7315603 / 656250) ^ 2
        + 12 * ((1331 / 1000) ^ 2 * (403 / 500) - 1)
      ≤ ∑ j, ν j * ∫ x in ((k : ℝ) + 403 / 1000)..(k + 1403 / 1000), ‖u' j x‖ ^ 2 :=
    fun k hk ↦ cell_kinetic u u' hS hu hd hi hi2 horth' ν hν0 hν1 hρ (Finset.mem_range.1 hk)
  have hTot : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2
      = ∑ k ∈ Finset.range n,
          ∑ j, ν j * ∫ x in ((k : ℝ) + 403 / 1000)..(k + 1403 / 1000), ‖u' j x‖ ^ 2 := by
    simp only [hT, Finset.mul_sum]
    exact Finset.sum_comm
  have hlow : (n : ℝ) * (2 * (21 / 500) * (7315603 / 656250) ^ 2
        + 12 * ((1331 / 1000) ^ 2 * (403 / 500) - 1))
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
    rw [hTot]
    have h := Finset.sum_le_sum hcells
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hW : 2 * (21 / 500) * (7315603 / 656250) ^ 2 + 12 * ((1331 / 1000) ^ 2 * (403 / 500) - 1)
      ≤ (∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n := by
    rw [le_div_iff₀ hnR]
    linarith
  rw [trapWave_rpow_integral, trapWave_sq_integral]
  have hπ2 : Real.pi ^ 2 < 98697 / 10000 := by
    have := Real.pi_lt_d6
    nlinarith [Real.pi_pos]
  have hK : Kcl3 ≤ 98697 / 10000 := (Kcl3_lt_pi_sq.trans hπ2).le
  have hnum : (98697 / 10000 : ℝ) * (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3
      ≤ 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
        * (2 * (21 / 500) * (7315603 / 656250) ^ 2
        + 12 * ((1331 / 1000) ^ 2 * (403 / 500) - 1)) := by
    norm_num
  calc Kcl3 * (2793113037069786603070369070028971 / 1225636959075927734375000000000000 : ℝ) ^ 3
      ≤ 98697 / 10000 * (2793113037069786603070369070028971 /
          1225636959075927734375000000000000 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
          * (2 * (21 / 500) * (7315603 / 656250) ^ 2
        + 12 * ((1331 / 1000) ^ 2 * (403 / 500) - 1)) := hnum
    _ ≤ 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
          * ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n) :=
        mul_le_mul_of_nonneg_left hW (by positivity)

end LiebThirringSum
