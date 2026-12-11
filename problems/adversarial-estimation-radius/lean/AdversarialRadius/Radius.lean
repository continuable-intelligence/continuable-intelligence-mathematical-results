import Mathlib

set_option autoImplicit false

/-!
# Radius transfer

If `‖x i - x j‖ ≤ L * ‖u i - u j‖` for all indices and every `u i` lies in the ball of radius `ρ`
about the origin, then one closed ball of radius `L * ρ` contains every `x i`.

For a finite family the centre is the barycentre `∑ p i • x i` at a maximiser `p` of the variance
`∑ p i * ‖x i‖ ^ 2 - ‖∑ p i • x i‖ ^ 2` over the standard simplex: the first-order condition at the
maximiser bounds every distance to the barycentre by the maximal variance, and the variance of `x`
is at most `L ^ 2` times the variance of `u`, which is at most `ρ ^ 2`. For an arbitrary family the
closed balls have the finite intersection property and are compact.
-/

namespace AdversarialRadius

open Finset

section Variance

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The weighted variance identity. -/
theorem sum_sum_norm_sub_sq {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∑ i, p i = 1)
    (y : ι → F) :
    ∑ i, ∑ j, p i * p j * ‖y i - y j‖ ^ 2 =
      2 * ∑ i, p i * ‖y i‖ ^ 2 - 2 * ‖∑ i, p i • y i‖ ^ 2 := by
  have e1 : ∑ i, ∑ j, p i * p j * ‖y i‖ ^ 2 = ∑ i, p i * ‖y i‖ ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, ← mul_sum, hp, mul_one]
  have e2 : ∑ i, ∑ j, p i * p j * ‖y j‖ ^ 2 = ∑ j, p j * ‖y j‖ ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_mul, hp, one_mul]
  have e3 : ‖∑ i, p i • y i‖ ^ 2 = ∑ i, ∑ j, p i * p j * inner ℝ (y i) (y j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  calc ∑ i, ∑ j, p i * p j * ‖y i - y j‖ ^ 2
      = ∑ i, ∑ j, (p i * p j * ‖y i‖ ^ 2 + p i * p j * ‖y j‖ ^ 2 -
          2 * (p i * p j * inner ℝ (y i) (y j))) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [norm_sub_sq_real]
        ring
    _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        rw [e1, e2, e3]
        ring

end Variance

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Radius transfer for a finite family. -/
theorem exists_center_finite {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → E) (u : ι → W)
    {L ρ : ℝ} (hL : 0 ≤ L) (hxu : ∀ i j, ‖x i - x j‖ ≤ L * ‖u i - u j‖)
    (hu : ∀ i, ‖u i‖ ≤ ρ) : ∃ c, ∀ i, ‖x i - c‖ ≤ L * ρ := by
  classical
  have := Fintype.ofFinite ι
  let g : (ι → ℝ) → ℝ := fun p => ∑ i, p i * ‖x i‖ ^ 2 - ‖∑ i, p i • x i‖ ^ 2
  have hcont : Continuous g := by fun_prop
  obtain ⟨p, hp, hmax⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩ hcont.continuousOn
  set c := ∑ i, p i • x i with hc
  refine ⟨c, fun b => ?_⟩
  -- the first-order condition at the maximiser
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (‖x b - c‖ ^ 2 - g p) ≤ t ^ 2 * ‖x b - c‖ ^ 2 := by
    intro t ht0 ht1
    have hmem : (1 - t) • p + t • (Pi.single b 1 : ι → ℝ) ∈ stdSimplex ℝ ι :=
      convex_stdSimplex ℝ ι hp (single_mem_stdSimplex ℝ b) (by linarith) ht0 (by ring)
    have hle : g ((1 - t) • p + t • (Pi.single b 1 : ι → ℝ)) ≤ g p := hmax hmem
    have hs1 : ∑ i, ((1 - t) • p + t • (Pi.single b 1 : ι → ℝ)) i * ‖x i‖ ^ 2 =
        (1 - t) * ∑ i, p i * ‖x i‖ ^ 2 + t * ‖x b‖ ^ 2 := by
      simp [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, Pi.single_apply]
    have hs2 : ∑ i, ((1 - t) • p + t • (Pi.single b 1 : ι → ℝ)) i • x i =
        (1 - t) • c + t • x b := by
      simp [add_smul, sum_add_distrib, mul_smul, ← smul_sum, Pi.single_apply, hc]
    have hn : ‖(1 - t) • c + t • x b‖ ^ 2 =
        (1 - t) ^ 2 * ‖c‖ ^ 2 + 2 * ((1 - t) * t) * inner ℝ c (x b) + t ^ 2 * ‖x b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hd : ‖x b - c‖ ^ 2 = ‖x b‖ ^ 2 - 2 * inner ℝ c (x b) + ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    simp only [g, hs1, hs2, hn] at hle
    simp only [g, hd, ← hc]
    linarith
  have h1 : ‖x b - c‖ ^ 2 ≤ g p := by
    refine le_of_not_gt fun hlt => ?_
    set D := ‖x b - c‖ ^ 2
    have hD : 0 ≤ D := sq_nonneg _
    set e := D - g p
    have he : 0 < e := by linarith
    have ht0 : 0 < e / (e + D) := div_pos he (by linarith)
    have ht1 : e / (e + D) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 := key _ ht0.le ht1
    have h3 : e ≤ e / (e + D) * D := by
      have h4 : e / (e + D) * e ≤ e / (e + D) * (e / (e + D) * D) := by
        rw [← mul_assoc, ← sq]
        exact h2
      exact le_of_mul_le_mul_left h4 ht0
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h3
    nlinarith
  -- the variance of `x` is at most `(L * ρ) ^ 2`
  have hp0 : ∀ i, 0 ≤ p i := hp.1
  have hp1 : ∑ i, p i = 1 := hp.2
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hu b)
  have hx2 := sum_sum_norm_sub_sq p hp1 x
  have hu2 := sum_sum_norm_sub_sq p hp1 u
  have hle : ∑ i, ∑ j, p i * p j * ‖x i - x j‖ ^ 2 ≤
      L ^ 2 * ∑ i, ∑ j, p i * p j * ‖u i - u j‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hsq : ‖x i - x j‖ ^ 2 ≤ L ^ 2 * ‖u i - u j‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hxu i j) 2
    calc p i * p j * ‖x i - x j‖ ^ 2 ≤ p i * p j * (L ^ 2 * ‖u i - u j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (hp0 i) (hp0 j))
      _ = L ^ 2 * (p i * p j * ‖u i - u j‖ ^ 2) := by ring
  have hsu : ∑ i, p i * ‖u i‖ ^ 2 ≤ ρ ^ 2 := by
    calc ∑ i, p i * ‖u i‖ ^ 2 ≤ ∑ i, p i * ρ ^ 2 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) (hp0 i)
      _ = ρ ^ 2 := by rw [← sum_mul, hp1, one_mul]
  have hg : g p ≤ (L * ρ) ^ 2 := by
    have hq := sq_nonneg ‖∑ i, p i • u i‖
    have hm := mul_nonneg (sq_nonneg L) (by linarith : 0 ≤ ρ ^ 2 - ∑ i, p i * ‖u i‖ ^ 2 +
      ‖∑ i, p i • u i‖ ^ 2)
    simp only [g]
    rw [mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hL hρ) two_ne_zero).1 (h1.trans hg)

/-- Radius transfer for an arbitrary family in a proper space. -/
theorem exists_center [ProperSpace E] {ι : Type*} (x : ι → E) (u : ι → W) {L ρ : ℝ}
    (hL : 0 ≤ L) (hxu : ∀ i j, ‖x i - x j‖ ≤ L * ‖u i - u j‖) (hu : ∀ i, ‖u i‖ ≤ ρ) :
    ∃ c, ∀ i, ‖x i - c‖ ≤ L * ρ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · exact ⟨0, fun i => (IsEmpty.false i).elim⟩
  have hne := (isCompact_closedBall (x i0) (L * ρ)).inter_iInter_nonempty
    (fun i => Metric.closedBall (x i) (L * ρ)) (fun _ => Metric.isClosed_closedBall)
    (fun s => by
      have : Nonempty (insert i0 s : Finset ι) := ⟨⟨i0, mem_insert_self _ _⟩⟩
      obtain ⟨c, hc⟩ := exists_center_finite (ι := (insert i0 s : Finset ι))
        (fun j => x j) (fun j => u j) hL (fun j k => hxu j k) (fun j => hu j)
      refine ⟨c, ?_, Set.mem_iInter₂.2 fun j hj => ?_⟩
      · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact hc ⟨i0, mem_insert_self _ _⟩
      · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact hc ⟨j, mem_insert_of_mem hj⟩)
  obtain ⟨c, -, hc⟩ := hne
  refine ⟨c, fun i => ?_⟩
  have := Set.mem_iInter.1 hc i
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this

end AdversarialRadius
