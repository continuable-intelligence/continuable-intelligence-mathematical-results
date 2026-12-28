import Mathlib
import LiebThirringSum.TrialForm

set_option autoImplicit false

/-!
# The sum of the cubes of the levels

For `V` continuous and vanishing on `|x| ≥ R` and a finite set `S` of levels `-μ²` of
`-d² - V`: `∑_{μ ∈ S} μ³ ≤ (3/16) ∫ V²`, the one-dimensional Lieb-Thirring inequality at the
exponent `3/2` with the constant `3/16` on this class.

The descent: a level of `V` gives a trial function with negative form
(`exists_negative_form_of_isBoundState`), hence a `κ ≥ max S` and the partner `Ṽ` with
`(3/16) ∫ Ṽ² = (3/16) ∫ V² - κ³`, which carries every level of `S` other than `-κ²`
(`exists_partner_levels`). The real measure `(3/16) ∫ V² / (min S)³` falls by at least one at
each step, so the descent ends; no bound on the number of levels is used.

* `exists_ground_level`: in the class of `exists_ground_state_riccati`, `-κ²` is a level,
  `ψ = exp (-∫₀ˣ F)`;
* `level_class_nonempty`: a potential of the class with a level;
* `sum_cube_le_of_levels_aux`: the descent on `n` with `(3/16) ∫ V² < n m³`;
* `sum_cube_le_of_levels`: `∑_{μ ∈ S} μ³ ≤ (3/16) ∫ V²`.
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- In the class of `exists_ground_state_riccati` the ground energy `-κ²` is a level: with
`G` the Riccati solution on the line, `ψ = exp (-∫₀ˣ G)` solves `ψ'' = (κ² - V) ψ` and has the
decaying tails. -/
theorem exists_ground_level {V : ℝ → ℝ} (hV : Continuous V) {R L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) {u du : ℝ → ℝ}
    (hdu : ContinuousOn du (uIcc (-L) L)) (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x)
    (hua : u (-L) = 0) (hub : u L = 0)
    (hneg : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ κ > 0, ∃ ψ, IsBoundState V R κ ψ := by
  obtain ⟨κ, hκ, F, hF, ha, hb⟩ :=
    exists_ground_state_riccati hV hR hRL hsupp hdu hu hua hub hneg
  have hG := hasDerivAt_riccatiExtension hR hsupp hF ha hb
  have hGc : Continuous (riccatiExtension F κ R) := continuous_riccatiExtension hR hsupp hF ha hb
  have hP : ∀ x, HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, riccatiExtension F κ R t)
      (riccatiExtension F κ R x) x :=
    fun x => (hGc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hψ : ∀ x, HasDerivAt (fun y => Real.exp (-∫ t in (0 : ℝ)..y, riccatiExtension F κ R t))
      (-riccatiExtension F κ R x * Real.exp (-∫ t in (0 : ℝ)..x, riccatiExtension F κ R t)) x :=
    fun x => ((hP x).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  refine ⟨κ, hκ, fun y => Real.exp (-∫ t in (0 : ℝ)..y, riccatiExtension F κ R t), hκ,
    ⟨0, (Real.exp_pos _).ne'⟩,
    fun y => -riccatiExtension F κ R y * Real.exp (-∫ t in (0 : ℝ)..y, riccatiExtension F κ R t),
    hψ, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((hG x).neg.mul (hψ x)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  · beta_reduce
    rw [riccatiExtension_of_le x hx]
    ring
  · beta_reduce
    rw [riccatiExtension_of_ge hR x hx]
    ring

/-- The class has a potential with a level: `V = 3 max(0, 1 - x²)` on `|x| < 1`. -/
theorem level_class_nonempty :
    ∃ V : ℝ → ℝ, Continuous V ∧ (∀ x, 1 ≤ |x| → V x = 0) ∧ ∃ μ ψ, IsBoundState V 1 μ ψ := by
  obtain ⟨V, hV, hsupp, u, du, hdu, hu, hua, hub, hneg⟩ := ground_state_class_nonempty
  obtain ⟨κ, -, ψ, hψ⟩ := exists_ground_level hV one_pos le_rfl hsupp hdu hu hua hub hneg
  exact ⟨V, hV, hsupp, κ, ψ, hψ⟩

/-- The descent with the measure `n`: if `(3/16) ∫ V² < n m³` and every level in `S` is at
least `m > 0`, then `∑_{μ ∈ S} μ³ ≤ (3/16) ∫ V²`. -/
theorem sum_cube_le_of_levels_aux (n : ℕ) :
    ∀ (V : ℝ → ℝ) (R m : ℝ) (S : Finset ℝ), Continuous V → 0 < R →
      (∀ x, R ≤ |x| → V x = 0) → 0 < m → (∀ μ ∈ S, m ≤ μ) →
      (∀ μ ∈ S, ∃ ψ, IsBoundState V R μ ψ) → 3 / 16 * (∫ x, V x ^ 2) < n * m ^ 3 →
      ∑ μ ∈ S, μ ^ 3 ≤ 3 / 16 * ∫ x, V x ^ 2 := by
  induction n with
  | zero =>
    intro V R m S _ _ _ _ _ _ hn
    have hI : 0 ≤ ∫ x, V x ^ 2 := integral_nonneg fun x => sq_nonneg _
    norm_num at hn
    linarith
  | succ n ih =>
    intro V R m S hV hR hsupp hm hmS hS hn
    have hI : 0 ≤ ∫ x, V x ^ 2 := integral_nonneg fun x => sq_nonneg _
    rcases S.eq_empty_or_nonempty with hSe | ⟨μ0, hμ0⟩
    · rw [hSe, Finset.sum_empty]
      linarith
    obtain ⟨ψ0, hψ0⟩ := hS μ0 hμ0
    obtain ⟨L, hRL, u, du, hdu, hu, hua, hub, hneg⟩ :=
      exists_negative_form_of_isBoundState hV hR hsupp hψ0
    obtain ⟨κ, hκ, F, hcont, hsupp', hint, hle, hfwd, -⟩ :=
      exists_partner_levels hV hR hRL hsupp hdu hu hua hub hneg
    have hmκ : m ≤ κ := le_trans (hmS μ0 hμ0) (hle μ0 ψ0 hψ0)
    have hm3 : m ^ 3 ≤ κ ^ 3 := pow_le_pow_left₀ hm.le hmκ 3
    have hκ3 : 0 < κ ^ 3 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) * m ^ 3 = (n : ℝ) * m ^ 3 + m ^ 3 := by
      push_cast
      ring
    have hmeas : 3 / 16 * (∫ x, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) < (n : ℝ) * m ^ 3 := by
      rw [hint]
      linarith
    have hstep : ∑ μ ∈ S.erase κ, μ ^ 3 ≤
        3 / 16 * ∫ x, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 :=
      ih (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) R m (S.erase κ) hcont hR hsupp' hm
        (fun μ hμ => hmS μ (Finset.mem_of_mem_erase hμ))
        (fun μ hμ => by
          obtain ⟨ψ, hψ⟩ := hS μ (Finset.mem_of_mem_erase hμ)
          exact hfwd μ ψ hψ (Finset.ne_of_mem_erase hμ))
        hmeas
    rw [hint] at hstep
    by_cases hκS : κ ∈ S
    · rw [← Finset.add_sum_erase S _ hκS]
      linarith
    · rw [Finset.erase_eq_of_notMem hκS] at hstep
      linarith

/-- The one-dimensional Lieb-Thirring inequality at the exponent `3/2` with the constant
`3/16`, for every finite set of levels of a continuous `V` vanishing on `|x| ≥ R`:
`∑_{μ ∈ S} μ³ ≤ (3/16) ∫ V²`. -/
theorem sum_cube_le_of_levels {V : ℝ → ℝ} {R : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (S : Finset ℝ)
    (hS : ∀ μ ∈ S, ∃ ψ, IsBoundState V R μ ψ) :
    ∑ μ ∈ S, μ ^ 3 ≤ 3 / 16 * ∫ x, V x ^ 2 := by
  rcases S.eq_empty_or_nonempty with hSe | hne
  · rw [hSe, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  obtain ⟨ψ, hψ⟩ := hS (S.min' hne) (S.min'_mem hne)
  have hm : 0 < S.min' hne := hψ.1
  have hm3 : 0 < (S.min' hne) ^ 3 := by positivity
  apply sum_cube_le_of_levels_aux (⌊3 / 16 * (∫ x, V x ^ 2) / (S.min' hne) ^ 3⌋₊ + 1) V R
    (S.min' hne) S hV hR hsupp hm (fun μ hμ => S.min'_le μ hμ) hS
  have h := Nat.lt_floor_add_one (3 / 16 * (∫ x, V x ^ 2) / (S.min' hne) ^ 3)
  rw [div_lt_iff₀ hm3] at h
  push_cast
  exact h

end LiebThirringSum
