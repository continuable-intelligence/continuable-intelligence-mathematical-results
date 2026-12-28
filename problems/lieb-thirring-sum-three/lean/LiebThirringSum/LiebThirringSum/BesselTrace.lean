import Mathlib
import LiebThirringSum.DensitySquareTrace

set_option autoImplicit false

/-!
# The square of the density of a finite-rank state dominated by the identity

A finite family `f_j` of decaying functions with weights `ν_j ≥ 0` is dominated by the identity
when `∑_j ν_j (∫ ψ f_j)² ≤ ∫ ψ²` for every decaying `ψ`: the operator `γ = ∑_j ν_j |f_j⟩⟨f_j|`
satisfies `0 ≤ γ ≤ 1` on the decaying class. Orthonormal families with occupations
`0 ≤ ν_j ≤ 1` are dominated, and so are cut and smoothed copies of such families, which are no
longer orthonormal. With `ρ = ∑_j ν_j f_j²`, `T = ∑_j ν_j ∫ f_j'²` and `∫ ρ = ∑_j ν_j ∫ f_j²`:

* `trace_cube_le_of_bessel`: `(max (∑_j ν_j ∫ (V f_j² - f_j'²)) 0)³ ≤ (3/16)² (∫ V²)² ∫ ρ`
  for `V` continuous and vanishing on `|x| ≥ R`;
* `three_sq_integral_cut_le_of_bessel`: `3 (∫ c ρ²)² ≤ T ∫ ρ` for a cut `c`;
* `three_sq_integral_density_sq_le_of_bessel`: `3 (∫ ρ²)² ≤ T ∫ ρ`;
* `three_sq_integral_density_sq_le_of_occupation`: the same for an orthonormal decaying family
  with occupations `0 ≤ ν_j ≤ 1`, where `∫ ρ = ∑_j ν_j`;
* `prod_of_bessel`: `9 (∫ ρ^{5/3})³ ≤ 3 T (∫ ρ)²`, the hypothesis of `prod_of_three_halves`
  met with `M = ∫ ρ`.

The levels `μ > m` of `V` bound each member (`exists_levels_form_bound`); the column weights
`W_μ = ∑_j ν_j (∫ ψ_μ f_j)² / ∫ ψ_μ²` lie in `[0, 1]` by domination and add up to at most
`∫ ρ`, so `(∑_μ μ² W_μ)³ ≤ (∑_μ μ³)² ∑_μ W_μ³ ≤ ((3/16) ∫ V²)² ∫ ρ`; then `m → 0`.
-/

open MeasureTheory Set Filter Topology

namespace LiebThirringSum

/-- The trace bound for a family dominated by the identity: for `V` continuous and vanishing on
`|x| ≥ R`, `(max (∑_j ν_j ∫ (V f_j² - f_j'²)) 0)³ ≤ (3/16)² (∫ V²)² ∑_j ν_j ∫ f_j²`. -/
theorem trace_cube_le_of_bessel {V : ℝ → ℝ} {R : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) {ι : Type*} (s : Finset ι) (f df : ι → ℝ → ℝ)
    (ν : ι → ℝ) (hf : ∀ j ∈ s, IsDecaying (f j) (df j)) (hν : ∀ j ∈ s, 0 ≤ ν j)
    (hB : ∀ ψ dψ, IsDecaying ψ dψ →
      ∑ j ∈ s, ν j * (∫ x, ψ x * f j x) ^ 2 ≤ ∫ x, ψ x ^ 2) :
    (max (∑ j ∈ s, ν j * ∫ x, (V x * f j x ^ 2 - df j x ^ 2)) 0) ^ 3 ≤
      (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * ∑ j ∈ s, ν j * ∫ x, f j x ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ j ∈ s, ν j * ∫ x, (V x * f j x ^ 2 - df j x ^ 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ s, ν j * ∫ x, f j x ^ 2 := ⟨_, rfl⟩
  rw [← hQ, ← hM]
  have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun j hj =>
    mul_nonneg (hν j hj) (integral_nonneg fun x => sq_nonneg _)
  have hbound : ∀ m : ℝ, 0 < m →
      (max (Q - M * m ^ 2) 0) ^ 3 ≤ (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * M := by
    intro m hm
    obtain ⟨S, ψ, hS, hEX⟩ := exists_levels_form_bound hV hR hsupp hm
    have hN : ∀ μ ∈ S, 0 < ∫ x, ψ μ x ^ 2 := fun μ hμ =>
      integral_sq_pos_of_isBoundState (hS μ hμ).2
    have hμ0 : ∀ μ ∈ S, 0 ≤ μ := fun μ hμ => (hm.trans (hS μ hμ).1).le
    obtain ⟨w, hw⟩ : ∃ w : ι → ℝ → ℝ,
        w = fun j μ => (∫ x, ψ μ x * f j x) ^ 2 / ∫ x, ψ μ x ^ 2 := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun μ => ∑ j ∈ s, ν j * w j μ := ⟨_, rfl⟩
    have hw0 : ∀ j, ∀ μ ∈ S, 0 ≤ w j μ := fun j μ hμ => by
      rw [hw]
      exact div_nonneg (sq_nonneg _) (hN μ hμ).le
    have hW0 : ∀ μ ∈ S, 0 ≤ W μ := fun μ hμ => by
      rw [hW]
      exact Finset.sum_nonneg fun j hj => mul_nonneg (hν j hj) (hw0 j μ hμ)
    have hW1 : ∀ μ ∈ S, W μ ≤ 1 := by
      intro μ hμ
      obtain ⟨dψ, hψd, -⟩ := (hS μ hμ).2.exists_isDecaying hR.le
      have h := hB (ψ μ) dψ hψd
      have e : W μ = (∑ j ∈ s, ν j * (∫ x, ψ μ x * f j x) ^ 2) / ∫ x, ψ μ x ^ 2 := by
        rw [hW, hw, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, div_le_one (hN μ hμ)]
      exact h
    have hrow : ∀ j ∈ s, ∑ μ ∈ S, w j μ ≤ ∫ x, f j x ^ 2 := fun j hj => by
      rw [hw]
      exact (hEX (f j) (df j) (hf j hj)).2
    have hWsum : ∑ μ ∈ S, W μ ≤ M := by
      have e : ∑ μ ∈ S, W μ = ∑ j ∈ s, ν j * ∑ μ ∈ S, w j μ := by
        rw [hW, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      rw [e, hM]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj) (hν j hj)
    have hq : ∀ j ∈ s, ∫ x, (V x * f j x ^ 2 - df j x ^ 2) ≤
        ∑ μ ∈ S, μ ^ 2 * w j μ + m ^ 2 * ∫ x, f j x ^ 2 := by
      intro j hj
      have h := (hEX (f j) (df j) (hf j hj)).1
      have hneg : ∫ x, (V x * f j x ^ 2 - df j x ^ 2) =
          -∫ x, (df j x ^ 2 - V x * f j x ^ 2) := by
        rw [← integral_neg]
        congr 1
        ext x
        ring
      rw [hneg, hw]
      exact h
    have hQle : Q - M * m ^ 2 ≤ ∑ μ ∈ S, μ ^ 2 * W μ := by
      have hsum : Q ≤ ∑ j ∈ s, ν j * (∑ μ ∈ S, μ ^ 2 * w j μ + m ^ 2 * ∫ x, f j x ^ 2) := by
        rw [hQ]
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hq j hj) (hν j hj)
      have e1 : ∑ j ∈ s, ν j * (∑ μ ∈ S, μ ^ 2 * w j μ + m ^ 2 * ∫ x, f j x ^ 2) =
          ∑ μ ∈ S, μ ^ 2 * W μ + M * m ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [hW]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => by ring
        · rw [hM, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1] at hsum
      linarith
    have hH : (∑ μ ∈ S, μ ^ 2 * W μ) ^ 3 ≤ (∑ μ ∈ S, μ ^ 3) ^ 2 * ∑ μ ∈ S, W μ ^ 3 :=
      sum_sq_mul_cube_le S hμ0 hW0
    have hW3 : ∑ μ ∈ S, W μ ^ 3 ≤ ∑ μ ∈ S, W μ := Finset.sum_le_sum fun μ hμ => by
      have h0 := hW0 μ hμ
      have h1 := hW1 μ hμ
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ 1 + W μ)]
    have hc := sum_cube_le_of_levels hV hR hsupp S (fun μ hμ => ⟨ψ μ, (hS μ hμ).2⟩)
    have hc0 : 0 ≤ ∑ μ ∈ S, μ ^ 3 := Finset.sum_nonneg fun μ hμ => pow_nonneg (hμ0 μ hμ) 3
    have hP0 : 0 ≤ ∑ μ ∈ S, μ ^ 2 * W μ :=
      Finset.sum_nonneg fun μ hμ => mul_nonneg (sq_nonneg _) (hW0 μ hμ)
    have hmax : max (Q - M * m ^ 2) 0 ≤ ∑ μ ∈ S, μ ^ 2 * W μ := max_le hQle hP0
    have h2 : (∑ μ ∈ S, μ ^ 3) ^ 2 ≤ (3 / 16 * ∫ x, V x ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have hW3' : 0 ≤ ∑ μ ∈ S, W μ ^ 3 :=
      Finset.sum_nonneg fun μ hμ => pow_nonneg (hW0 μ hμ) 3
    calc (max (Q - M * m ^ 2) 0) ^ 3 ≤ (∑ μ ∈ S, μ ^ 2 * W μ) ^ 3 :=
          pow_le_pow_left₀ (le_max_right _ _) hmax 3
      _ ≤ (∑ μ ∈ S, μ ^ 3) ^ 2 * ∑ μ ∈ S, W μ ^ 3 := hH
      _ ≤ (3 / 16 * ∫ x, V x ^ 2) ^ 2 * M :=
          mul_le_mul h2 (hW3.trans hWsum) hW3' (sq_nonneg _)
      _ = (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * M := by ring
  have hcont : Continuous fun m : ℝ => (max (Q - M * m ^ 2) 0) ^ 3 :=
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).max
      continuous_const).pow 3
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle := le_of_tendsto ht (eventually_nhdsWithin_of_forall fun m hm => hbound m hm)
  simpa using hle

/-- The cut form for a family dominated by the identity: for `c` continuous, `0 ≤ c ≤ 1`,
`c = 0` on `|x| ≥ R`, `3 (∫ c ρ²)² ≤ T ∫ ρ` with `ρ = ∑_j ν_j f_j²`, `T = ∑_j ν_j ∫ f_j'²`. -/
theorem three_sq_integral_cut_le_of_bessel {c : ℝ → ℝ} {R : ℝ} (hc : Continuous c) (hR : 0 < R)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hsupp : ∀ x, R ≤ |x| → c x = 0)
    {ι : Type*} (s : Finset ι) (f df : ι → ℝ → ℝ) (ν : ι → ℝ)
    (hf : ∀ j ∈ s, IsDecaying (f j) (df j)) (hν : ∀ j ∈ s, 0 ≤ ν j)
    (hB : ∀ ψ dψ, IsDecaying ψ dψ →
      ∑ j ∈ s, ν j * (∫ x, ψ x * f j x) ^ 2 ≤ ∫ x, ψ x ^ 2) :
    3 * (∫ x, c x * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2) ^ 2 ≤
      (∑ j ∈ s, ν j * ∫ x, df j x ^ 2) * ∑ j ∈ s, ν j * ∫ x, f j x ^ 2 := by
  have hρc : Continuous fun x => ∑ j ∈ s, ν j * f j x ^ 2 :=
    continuous_finsetSum s fun j hj => continuous_const.mul ((hf j hj).continuous.pow 2)
  have hρe : IsExpBounded fun x => ∑ j ∈ s, ν j * f j x ^ 2 :=
    IsExpBounded.finset_sum s fun j hj => (hf j hj).2.2.1.sq.const_mul (ν j)
  have hcb : ∃ B, ∀ x, |c x| ≤ B := ⟨1, fun x => by rw [abs_of_nonneg (hc0 x)]; exact hc1 x⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ x, c x * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ s, ν j * ∫ x, df j x ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ j ∈ s, ν j * ∫ x, f j x ^ 2 := ⟨_, rfl⟩
  rw [← hY, ← hT, ← hN]
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => mul_nonneg (hc0 x) (sq_nonneg _)
  have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun j hj =>
    mul_nonneg (hν j hj) (integral_nonneg fun x => sq_nonneg _)
  have hN0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun j hj =>
    mul_nonneg (hν j hj) (integral_nonneg fun x => sq_nonneg _)
  have key : ∀ t : ℝ, (max (t * Y - T) 0) ^ 3 ≤ (3 / 16) ^ 2 * (t ^ 2 * Y) ^ 2 * N := by
    intro t
    have hV : Continuous fun x => t * (c x * ∑ j ∈ s, ν j * f j x ^ 2) :=
      continuous_const.mul (hc.mul hρc)
    have hVs : ∀ x, R ≤ |x| → t * (c x * ∑ j ∈ s, ν j * f j x ^ 2) = 0 := fun x hx => by
      rw [hsupp x hx, zero_mul, mul_zero]
    have hVe : IsExpBounded fun x => t * (c x * ∑ j ∈ s, ν j * f j x ^ 2) :=
      (hρe.mul_bounded hcb).const_mul t
    have h5 := trace_cube_le_of_bessel hV hR hVs s f df ν hf hν hB
    have hi1 : ∀ j ∈ s,
        Integrable fun x => t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) * f j x ^ 2 :=
      fun j hj => ((hf j hj).2.2.1.sq.mul_bounded (bounded_of_support hV hVs)).integrable
        (hV.mul ((hf j hj).continuous.pow 2))
    have hi2 : ∀ j ∈ s, Integrable fun x => df j x ^ 2 :=
      fun j hj => (hf j hj).2.2.2.sq.integrable ((hf j hj).2.1.pow 2)
    have hsum : ∑ j ∈ s, ν j * ∫ x, (t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) * f j x ^ 2 -
        df j x ^ 2) = t * Y - T := by
      have e1 : ∀ j ∈ s, ν j * ∫ x, (t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) * f j x ^ 2 -
          df j x ^ 2) = (∫ x, ν j * (t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) * f j x ^ 2)) -
            ν j * ∫ x, df j x ^ 2 := fun j hj => by
        rw [integral_sub (hi1 j hj) (hi2 j hj), mul_sub, integral_const_mul]
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← hT,
        ← integral_finsetSum s fun j hj => (hi1 j hj).const_mul (ν j), hY,
        ← integral_const_mul]
      congr 1
      congr 1
      ext x
      have e2 : ∑ j ∈ s, ν j * (t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) * f j x ^ 2) =
          t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) * ∑ j ∈ s, ν j * f j x ^ 2 := by
        generalize t * (c x * ∑ k ∈ s, ν k * f k x ^ 2) = A
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2]
      ring
    rw [hsum, ← hN] at h5
    have hV2 : ∫ x, (t * (c x * ∑ j ∈ s, ν j * f j x ^ 2)) ^ 2 ≤ t ^ 2 * Y := by
      have hci : Integrable fun x => c x * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2 :=
        (hρe.sq.mul_bounded hcb).integrable (hc.mul (hρc.pow 2))
      rw [hY, ← integral_const_mul]
      refine integral_mono (hVe.sq.integrable (hV.pow 2)) (hci.const_mul _) fun x => ?_
      have hcc : c x ^ 2 ≤ c x := by nlinarith [hc0 x, hc1 x]
      have hr : 0 ≤ t ^ 2 * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2 := by positivity
      calc (t * (c x * ∑ j ∈ s, ν j * f j x ^ 2)) ^ 2 =
          c x ^ 2 * (t ^ 2 * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2) := by ring
        _ ≤ c x * (t ^ 2 * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_right hcc hr
        _ = t ^ 2 * (c x * (∑ j ∈ s, ν j * f j x ^ 2) ^ 2) := by ring
    have hI0 : 0 ≤ ∫ x, (t * (c x * ∑ j ∈ s, ν j * f j x ^ 2)) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have h7 : (∫ x, (t * (c x * ∑ j ∈ s, ν j * f j x ^ 2)) ^ 2) ^ 2 ≤ (t ^ 2 * Y) ^ 2 :=
      pow_le_pow_left₀ hI0 hV2 2
    exact h5.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by positivity)) hN0)
  rcases eq_or_lt_of_le hY0 with hYz | hYpos
  · rw [← hYz]
    have : 0 ≤ T * N := mul_nonneg hT0 hN0
    linarith
  rcases eq_or_lt_of_le hN0 with hNz | hNpos
  · exfalso
    have h := key ((T + 1) / Y)
    rw [← hNz, mul_zero, div_mul_cancel₀ _ hYpos.ne'] at h
    have h1 : max (T + 1 - T) 0 = 1 := by
      rw [show T + 1 - T = 1 by ring]
      exact max_eq_left zero_le_one
    rw [h1] at h
    norm_num at h
  have h6 := key (12 * Y / N)
  have e3 : (3 / 16 : ℝ) ^ 2 * ((12 * Y / N) ^ 2 * Y) ^ 2 * N = (9 * Y ^ 2 / N) ^ 3 := by
    field_simp
    ring
  rw [e3] at h6
  have h8 : max (12 * Y / N * Y - T) 0 ≤ 9 * Y ^ 2 / N :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) h6
  have h9 : 12 * Y / N * Y - T ≤ 9 * Y ^ 2 / N := le_trans (le_max_left _ _) h8
  have e4 : 12 * Y / N * Y = 12 * Y ^ 2 / N := by ring
  rw [e4] at h9
  have h10 : 3 * Y ^ 2 / N ≤ T := by
    have : 12 * Y ^ 2 / N - 9 * Y ^ 2 / N = 3 * Y ^ 2 / N := by ring
    linarith
  rwa [div_le_iff₀ hNpos] at h10

/-- The square of the density of a family dominated by the identity: `3 (∫ ρ²)² ≤ T ∫ ρ` with
`ρ = ∑_j ν_j f_j²`, `T = ∑_j ν_j ∫ f_j'²` and `∫ ρ = ∑_j ν_j ∫ f_j²`. -/
theorem three_sq_integral_density_sq_le_of_bessel {ι : Type*} (s : Finset ι)
    (f df : ι → ℝ → ℝ) (ν : ι → ℝ) (hf : ∀ j ∈ s, IsDecaying (f j) (df j))
    (hν : ∀ j ∈ s, 0 ≤ ν j)
    (hB : ∀ ψ dψ, IsDecaying ψ dψ →
      ∑ j ∈ s, ν j * (∫ x, ψ x * f j x) ^ 2 ≤ ∫ x, ψ x ^ 2) :
    3 * (∫ x, (∑ j ∈ s, ν j * f j x ^ 2) ^ 2) ^ 2 ≤
      (∑ j ∈ s, ν j * ∫ x, df j x ^ 2) * ∑ j ∈ s, ν j * ∫ x, f j x ^ 2 := by
  have hρc : Continuous fun x => ∑ j ∈ s, ν j * f j x ^ 2 :=
    continuous_finsetSum s fun j hj => continuous_const.mul ((hf j hj).continuous.pow 2)
  have hρe : IsExpBounded fun x => ∑ j ∈ s, ν j * f j x ^ 2 :=
    IsExpBounded.finset_sum s fun j hj => (hf j hj).2.2.1.sq.const_mul (ν j)
  have hint : Integrable fun x => (∑ j ∈ s, ν j * f j x ^ 2) ^ 2 :=
    hρe.sq.integrable (hρc.pow 2)
  have hcont : Continuous fun y : ℝ => 3 * y ^ 2 := continuous_const.mul (continuous_pow 2)
  refine le_of_tendsto' ((hcont.tendsto _).comp (tendsto_integral_ramp_mul hint)) fun n => ?_
  have hc : Continuous fun x : ℝ => max 0 (min 1 ((n : ℝ) + 1 - |x|)) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact three_sq_integral_cut_le_of_bessel hc hR (fun x => le_max_left _ _)
    (fun x => max_le zero_le_one (min_le_left _ _))
    (fun x hx => max_eq_left (le_trans (min_le_right _ _) (by linarith))) s f df ν hf hν hB

/-- Occupations: for an orthonormal decaying family `u_j` and `0 ≤ ν_j ≤ 1`,
`3 (∫ ρ²)² ≤ T ∑_j ν_j` with `ρ = ∑_j ν_j u_j²` and `T = ∑_j ν_j ∫ u_j'²`. -/
theorem three_sq_integral_density_sq_le_of_occupation {ι : Type*} (s : Finset ι)
    (u du : ι → ℝ → ℝ) (ν : ι → ℝ) (hu : ∀ j ∈ s, IsDecaying (u j) (du j))
    (hnorm : ∀ j ∈ s, ∫ x, u j x ^ 2 = 1)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∫ x, u j x * u k x = 0)
    (hν0 : ∀ j ∈ s, 0 ≤ ν j) (hν1 : ∀ j ∈ s, ν j ≤ 1) :
    3 * (∫ x, (∑ j ∈ s, ν j * u j x ^ 2) ^ 2) ^ 2 ≤
      (∑ j ∈ s, ν j * ∫ x, du j x ^ 2) * ∑ j ∈ s, ν j := by
  have h := three_sq_integral_density_sq_le_of_bessel s u du ν hu hν0 fun ψ dψ hψ => by
    have hB := sum_sq_integral_mul_le s (f := ψ) (e := u)
      (hψ.2.2.1.sq.integrable (hψ.continuous.pow 2))
      (fun j hj => (hψ.2.2.1.mul (hu j hj).2.2.1).integrable
        (hψ.continuous.mul (hu j hj).continuous))
      (fun j hj k hk => ((hu j hj).2.2.1.mul (hu k hk).2.2.1).integrable
        ((hu j hj).continuous.mul (hu k hk).continuous))
      hnorm horth
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) hB
    exact mul_le_of_le_one_left (sq_nonneg _) (hν1 j hj)
  have e : ∑ j ∈ s, ν j * ∫ x, u j x ^ 2 = ∑ j ∈ s, ν j :=
    Finset.sum_congr rfl fun j hj => by rw [hnorm j hj, mul_one]
  rwa [e] at h

/-- The hypothesis of `prod_of_three_halves` for a family dominated by the identity, with
`M = ∫ ρ = ∑_j ν_j ∫ f_j² > 0`: `9 (∫ ρ^{5/3})³ ≤ 3 T (∫ ρ)²`. -/
theorem prod_of_bessel {ι : Type*} (s : Finset ι) (f df : ι → ℝ → ℝ) (ν : ι → ℝ)
    (hf : ∀ j ∈ s, IsDecaying (f j) (df j)) (hν : ∀ j ∈ s, 0 ≤ ν j)
    (hB : ∀ ψ dψ, IsDecaying ψ dψ →
      ∑ j ∈ s, ν j * (∫ x, ψ x * f j x) ^ 2 ≤ ∫ x, ψ x ^ 2)
    (hM : 0 < ∑ j ∈ s, ν j * ∫ x, f j x ^ 2) :
    9 * (∫ x, (∑ j ∈ s, ν j * f j x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 ≤
      3 * (∑ j ∈ s, ν j * ∫ x, df j x ^ 2) * (∑ j ∈ s, ν j * ∫ x, f j x ^ 2) ^ 2 := by
  have hρc : Continuous fun x => ∑ j ∈ s, ν j * f j x ^ 2 :=
    continuous_finsetSum s fun j hj => continuous_const.mul ((hf j hj).continuous.pow 2)
  have hρe : IsExpBounded fun x => ∑ j ∈ s, ν j * f j x ^ 2 :=
    IsExpBounded.finset_sum s fun j hj => (hf j hj).2.2.1.sq.const_mul (ν j)
  have hρ1 : Integrable fun x => ∑ j ∈ s, ν j * f j x ^ 2 := hρe.integrable hρc
  have hρ2 : Integrable fun x => (∑ j ∈ s, ν j * f j x ^ 2) ^ 2 :=
    hρe.sq.integrable (hρc.pow 2)
  have hN : ∫ x, ∑ j ∈ s, ν j * f j x ^ 2 = ∑ j ∈ s, ν j * ∫ x, f j x ^ 2 := by
    rw [integral_finsetSum s fun j hj =>
      ((hf j hj).2.2.1.sq.integrable ((hf j hj).continuous.pow 2)).const_mul (ν j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have h := prod_of_three_halves (μ := volume) (fun x => Finset.sum_nonneg fun j hj =>
    mul_nonneg (hν j hj) (sq_nonneg (f j x))) hρc.measurable hρ1 hρ2 hM hN.symm.le
    (three_sq_integral_density_sq_le_of_bessel s f df ν hf hν hB)
  rwa [hN] at h

end LiebThirringSum
