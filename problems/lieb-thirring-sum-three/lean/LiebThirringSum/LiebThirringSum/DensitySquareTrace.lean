import Mathlib
import LiebThirringSum.LevelTrace
import LiebThirringSum.ThreeHalvesProd

set_option autoImplicit false

/-!
# The square of the density of an orthonormal decaying family

For an orthonormal family `u_1, …, u_N` of the decaying class with density `ρ = ∑_j u_j²` and
kinetic energy `T = ∑_j ∫ u_j'²`: `3 (∫ ρ²)² ≤ T N`.

The trace bound `trace_cube_le_of_decaying` at the potential `V = t c ρ`, with `c` continuous,
`0 ≤ c ≤ 1` and `c = 0` on `|x| ≥ R`, gives `(max (t Y - T) 0)³ ≤ (3/16)² t⁴ Y² N` with
`Y = ∫ c ρ²`, since `c² ≤ c`; the Legendre point `t = 12 Y / N` of
`t ↦ t Y - (3/16)^{2/3} (t⁴ Y² N)^{1/3}` gives `3 Y² ≤ T N`. The ramps
`c_n x = max 0 (min 1 (n + 1 - |x|))` and dominated convergence pass to `c = 1`.

* `IsExpBounded.finset_sum`: a finite sum of exponentially bounded functions;
* `three_sq_integral_cut_le`: `3 (∫ c ρ²)² ≤ T N`;
* `tendsto_integral_ramp_mul`: `∫ c_n f → ∫ f` for integrable `f`;
* `three_sq_integral_density_sq_le`: `3 (∫ ρ²)² ≤ T N`;
* `prod_of_decaying`: `9 (∫ ρ^{5/3})³ ≤ 3 T N²`, the hypothesis of `prod_of_three_halves` met on
  the line with `M = N = ∫ ρ`.
-/

open MeasureTheory Set Filter Topology

namespace LiebThirringSum

/-- A finite sum of exponentially bounded functions is exponentially bounded. -/
theorem IsExpBounded.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ j ∈ s, IsExpBounded (f j)) : IsExpBounded fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, one_pos, fun x => by simp⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun x => (Finset.sum_insert (f := fun j => f j x) ha).symm

/-- The bound with a cut: for `c` continuous, `0 ≤ c ≤ 1`, `c = 0` on `|x| ≥ R`, and an
orthonormal family `u_j`, `j ∈ s`, of decaying functions, `3 (∫ c ρ²)² ≤ T N`. -/
theorem three_sq_integral_cut_le {c : ℝ → ℝ} {R : ℝ} (hc : Continuous c) (hR : 0 < R)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hsupp : ∀ x, R ≤ |x| → c x = 0)
    {ι : Type*} (s : Finset ι) (u du : ι → ℝ → ℝ)
    (hu : ∀ j ∈ s, IsDecaying (u j) (du j)) (hnorm : ∀ j ∈ s, ∫ x, u j x ^ 2 = 1)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∫ x, u j x * u k x = 0) :
    3 * (∫ x, c x * (∑ j ∈ s, u j x ^ 2) ^ 2) ^ 2 ≤
      (∑ j ∈ s, ∫ x, du j x ^ 2) * s.card := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    simp
  have hρc : Continuous fun x => ∑ j ∈ s, u j x ^ 2 :=
    continuous_finsetSum s fun j hj => (hu j hj).continuous.pow 2
  have hρe : IsExpBounded fun x => ∑ j ∈ s, u j x ^ 2 :=
    IsExpBounded.finset_sum s fun j hj => (hu j hj).2.2.1.sq
  have hcb : ∃ B, ∀ x, |c x| ≤ B := ⟨1, fun x => by rw [abs_of_nonneg (hc0 x)]; exact hc1 x⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ x, c x * (∑ j ∈ s, u j x ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ s, ∫ x, du j x ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = s.card := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast hpos
  rw [← hY, ← hT, ← hN]
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => mul_nonneg (hc0 x) (sq_nonneg _)
  obtain ⟨t, ht⟩ : ∃ t, t = 12 * Y / N := ⟨_, rfl⟩
  have hV : Continuous fun x => t * (c x * ∑ j ∈ s, u j x ^ 2) :=
    continuous_const.mul (hc.mul hρc)
  have hVs : ∀ x, R ≤ |x| → t * (c x * ∑ j ∈ s, u j x ^ 2) = 0 := fun x hx => by
    rw [hsupp x hx, zero_mul, mul_zero]
  have hVe : IsExpBounded fun x => t * (c x * ∑ j ∈ s, u j x ^ 2) :=
    (hρe.mul_bounded hcb).const_mul t
  have h5 := trace_cube_le_of_decaying hV hR hVs s u du hu hnorm horth
  have hi1 : ∀ j ∈ s, Integrable fun x => t * (c x * ∑ k ∈ s, u k x ^ 2) * u j x ^ 2 :=
    fun j hj => ((hu j hj).2.2.1.sq.mul_bounded (bounded_of_support hV hVs)).integrable
      (hV.mul ((hu j hj).continuous.pow 2))
  have hi2 : ∀ j ∈ s, Integrable fun x => du j x ^ 2 :=
    fun j hj => (hu j hj).2.2.2.sq.integrable ((hu j hj).2.1.pow 2)
  have hsum : ∑ j ∈ s, ∫ x, (t * (c x * ∑ k ∈ s, u k x ^ 2) * u j x ^ 2 - du j x ^ 2) =
      t * Y - T := by
    rw [Finset.sum_congr rfl fun j hj => integral_sub (hi1 j hj) (hi2 j hj),
      Finset.sum_sub_distrib, ← integral_finsetSum s hi1, hT, hY, ← integral_const_mul]
    congr 1
    congr 1
    ext x
    rw [← Finset.mul_sum]
    ring
  rw [hsum, ← hN] at h5
  have hV2 : ∫ x, (t * (c x * ∑ j ∈ s, u j x ^ 2)) ^ 2 ≤ t ^ 2 * Y := by
    have hci : Integrable fun x => c x * (∑ j ∈ s, u j x ^ 2) ^ 2 :=
      (hρe.sq.mul_bounded hcb).integrable (hc.mul (hρc.pow 2))
    rw [hY, ← integral_const_mul]
    refine integral_mono (hVe.sq.integrable (hV.pow 2)) (hci.const_mul _) fun x => ?_
    have hcc : c x ^ 2 ≤ c x := by nlinarith [hc0 x, hc1 x]
    have hr : 0 ≤ t ^ 2 * (∑ j ∈ s, u j x ^ 2) ^ 2 := by positivity
    calc (t * (c x * ∑ j ∈ s, u j x ^ 2)) ^ 2 =
        c x ^ 2 * (t ^ 2 * (∑ j ∈ s, u j x ^ 2) ^ 2) := by ring
      _ ≤ c x * (t ^ 2 * (∑ j ∈ s, u j x ^ 2) ^ 2) := mul_le_mul_of_nonneg_right hcc hr
      _ = t ^ 2 * (c x * (∑ j ∈ s, u j x ^ 2) ^ 2) := by ring
  have hI0 : 0 ≤ ∫ x, (t * (c x * ∑ j ∈ s, u j x ^ 2)) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have h7 : (∫ x, (t * (c x * ∑ j ∈ s, u j x ^ 2)) ^ 2) ^ 2 ≤ (t ^ 2 * Y) ^ 2 :=
    pow_le_pow_left₀ hI0 hV2 2
  have e3 : (3 / 16 : ℝ) ^ 2 * (t ^ 2 * Y) ^ 2 * N = (9 * Y ^ 2 / N) ^ 3 := by
    rw [ht]
    field_simp
    ring
  have h6 : (max (t * Y - T) 0) ^ 3 ≤ (9 * Y ^ 2 / N) ^ 3 := by
    rw [← e3]
    exact h5.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by positivity)) hNpos.le)
  have h8 : max (t * Y - T) 0 ≤ 9 * Y ^ 2 / N :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) h6
  have h9 : t * Y - T ≤ 9 * Y ^ 2 / N := le_trans (le_max_left _ _) h8
  have e4 : t * Y = 12 * Y ^ 2 / N := by
    rw [ht]
    ring
  rw [e4] at h9
  have h10 : 3 * Y ^ 2 / N ≤ T := by
    have : 12 * Y ^ 2 / N - 9 * Y ^ 2 / N = 3 * Y ^ 2 / N := by ring
    linarith
  rwa [div_le_iff₀ hNpos] at h10

/-- The ramps `c_n x = max 0 (min 1 (n + 1 - |x|))`: `∫ c_n f → ∫ f` for integrable `f`. -/
theorem tendsto_integral_ramp_mul {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x, max 0 (min 1 ((n : ℝ) + 1 - |x|)) * f x) atTop
      (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun n => ?_) hf.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · have hc : Continuous fun x : ℝ => max 0 (min 1 ((n : ℝ) + 1 - |x|)) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · have h0 : 0 ≤ max 0 (min 1 ((n : ℝ) + 1 - |x|)) := le_max_left _ _
    have h1 : max 0 (min 1 ((n : ℝ) + 1 - |x|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · obtain ⟨n0, hn0⟩ := exists_nat_ge |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 - |x| := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one, one_mul]

/-- The square of the density: for an orthonormal family `u_j`, `j ∈ s`, of decaying functions,
`3 (∫ ρ²)² ≤ T N` with `ρ = ∑_j u_j²`, `T = ∑_j ∫ u_j'²` and `N` the number of members. -/
theorem three_sq_integral_density_sq_le {ι : Type*} (s : Finset ι) (u du : ι → ℝ → ℝ)
    (hu : ∀ j ∈ s, IsDecaying (u j) (du j)) (hnorm : ∀ j ∈ s, ∫ x, u j x ^ 2 = 1)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∫ x, u j x * u k x = 0) :
    3 * (∫ x, (∑ j ∈ s, u j x ^ 2) ^ 2) ^ 2 ≤ (∑ j ∈ s, ∫ x, du j x ^ 2) * s.card := by
  have hρc : Continuous fun x => ∑ j ∈ s, u j x ^ 2 :=
    continuous_finsetSum s fun j hj => (hu j hj).continuous.pow 2
  have hρe : IsExpBounded fun x => ∑ j ∈ s, u j x ^ 2 :=
    IsExpBounded.finset_sum s fun j hj => (hu j hj).2.2.1.sq
  have hint : Integrable fun x => (∑ j ∈ s, u j x ^ 2) ^ 2 := hρe.sq.integrable (hρc.pow 2)
  have hcont : Continuous fun y : ℝ => 3 * y ^ 2 := continuous_const.mul (continuous_pow 2)
  refine le_of_tendsto' ((hcont.tendsto _).comp (tendsto_integral_ramp_mul hint)) fun n => ?_
  have hc : Continuous fun x : ℝ => max 0 (min 1 ((n : ℝ) + 1 - |x|)) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact three_sq_integral_cut_le hc hR (fun x => le_max_left _ _)
    (fun x => max_le zero_le_one (min_le_left _ _))
    (fun x hx => max_eq_left (le_trans (min_le_right _ _) (by linarith))) s u du hu hnorm horth

/-- The hypothesis of `prod_of_three_halves` on the line: for an orthonormal family `u_j`,
`j ∈ s`, `s` nonempty, of decaying functions, `9 (∫ ρ^{5/3})³ ≤ 3 T N²`. -/
theorem prod_of_decaying {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u du : ι → ℝ → ℝ)
    (hu : ∀ j ∈ s, IsDecaying (u j) (du j)) (hnorm : ∀ j ∈ s, ∫ x, u j x ^ 2 = 1)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∫ x, u j x * u k x = 0) :
    9 * (∫ x, (∑ j ∈ s, u j x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 ≤
      3 * (∑ j ∈ s, ∫ x, du j x ^ 2) * (s.card : ℝ) ^ 2 := by
  have hρc : Continuous fun x => ∑ j ∈ s, u j x ^ 2 :=
    continuous_finsetSum s fun j hj => (hu j hj).continuous.pow 2
  have hρe : IsExpBounded fun x => ∑ j ∈ s, u j x ^ 2 :=
    IsExpBounded.finset_sum s fun j hj => (hu j hj).2.2.1.sq
  have hρ1 : Integrable fun x => ∑ j ∈ s, u j x ^ 2 := hρe.integrable hρc
  have hρ2 : Integrable fun x => (∑ j ∈ s, u j x ^ 2) ^ 2 := hρe.sq.integrable (hρc.pow 2)
  have hN : ∫ x, ∑ j ∈ s, u j x ^ 2 = s.card := by
    rw [integral_finsetSum s fun j hj =>
      (hu j hj).2.2.1.sq.integrable ((hu j hj).continuous.pow 2), Finset.sum_congr rfl hnorm]
    simp
  have hM : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := prod_of_three_halves (μ := volume) (fun x => Finset.sum_nonneg fun j _ =>
    sq_nonneg (u j x)) hρc.measurable hρ1 hρ2 hM hN.symm.le
    (three_sq_integral_density_sq_le s u du hu hnorm horth)
  rwa [hN] at h

end LiebThirringSum
