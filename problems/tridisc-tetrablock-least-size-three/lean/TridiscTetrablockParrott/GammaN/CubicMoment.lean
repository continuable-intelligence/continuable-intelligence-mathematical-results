import Mathlib

/-!
# The cubic moment row on the closed polydisc

For `z` in the closed unit polydisc of `ℂⁿ` let `m = (∑ zᵢ)/n` be the mean (`meanC`),
`W = (∑ |zᵢ − m|²)/n` the real variance (`realVar`) and `P₃ = (∑ zᵢ (zᵢ − m)²)/n` the cubic
moment (`cubicMoment`). `P₃ = μ₃ − 2 m μ₂ + m³` (`μ_k` the mean of `zᵢᵏ`) is the coefficient of
`λ³` in `A + A² + A³ + ⋯ = A/(1 − A)`, `A = (1/n) ∑ zᵢλ/(1 + zᵢλ)` (Costara's function).

* `(1/n) ∑ |zᵢ|² = |m|² + W`, so `|m|² + W ≤ 1` (`normSq_meanC_add_realVar_le_one`);
* `|P₃| ≤ W` (`norm_cubicMoment_le_realVar`);
* `W ≥ 1/2` and `|m|² + |P₃|² ≥ 1` force `m = 0` and `zᵢ³ = P₃` for every `i`, and `n` points
  with equal cubes and vanishing sum number a multiple of `3` (`three_dvd_of_sum_eq_zero`):
  with `uᵢ = zᵢ/z₁` one has `uᵢ² = ūᵢ`, `∑ (1 + uᵢ + uᵢ²) = n` and `1 + u + u² ∈ {0, 3}`;
* hence, for `3 ∤ n`, there is `c > 1` with `|m|² + c |P₃|² ≤ 1` on the closed polydisc
  (`exists_cubicRow_bound`): on `W ≤ 1/2` from the first two items, on the compact set
  `W ≥ 1/2` by the maximum of `|m|² + |P₃|²`, which is `< 1` there.
-/

set_option autoImplicit false

open Finset

namespace TridiscTetrablockParrott.GammaN

/-- The mean `m(z) = (∑ zᵢ)/n`. -/
noncomputable def meanC {n : ℕ} (z : Fin n → ℂ) : ℂ := (∑ i, z i) / n

/-- The real variance `W(z) = (∑ |zᵢ − m|²)/n`. -/
noncomputable def realVar {n : ℕ} (z : Fin n → ℂ) : ℝ := (∑ i, ‖z i - meanC z‖ ^ 2) / n

/-- The cubic moment `P₃(z) = (∑ zᵢ (zᵢ − m)²)/n`. -/
noncomputable def cubicMoment {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  (∑ i, z i * (z i - meanC z) ^ 2) / n

theorem sum_eq_mul_meanC {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) : ∑ i, z i = n * meanC z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold meanC
  field_simp

/-- `∑ |zᵢ − m|² = ∑ |zᵢ|² − n |m|²`. -/
theorem sum_norm_sub_meanC_sq {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    ∑ i, ‖z i - meanC z‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 - n * ‖meanC z‖ ^ 2 := by
  have key : ∀ i, ‖z i - meanC z‖ ^ 2
      = ‖z i‖ ^ 2 + ‖meanC z‖ ^ 2 - 2 * (z i * (starRingEnd ℂ) (meanC z)).re := by
    intro i
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have hre : ∑ i, (z i * (starRingEnd ℂ) (meanC z)).re = n * ‖meanC z‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, sum_eq_mul_meanC hn, mul_assoc, Complex.mul_conj,
      Complex.sq_norm]
    simp
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem realVar_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ realVar z := by
  unfold realVar
  positivity

/-- `|m|² + W ≤ 1` on the closed polydisc. -/
theorem normSq_meanC_add_realVar_le_one {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) : ‖meanC z‖ ^ 2 + realVar z ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ i, ‖z i‖ ^ 2 ≤ n := by
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact pow_le_one₀ (norm_nonneg _) (hz i)
      _ = n := by simp
  unfold realVar
  rw [sum_norm_sub_meanC_sq hn, sub_div, mul_div_cancel_left₀ _ hn'.ne']
  have : (∑ i, ‖z i‖ ^ 2) / n ≤ 1 := (div_le_one hn').2 h1
  linarith

/-- `|P₃| ≤ W` on the closed polydisc. -/
theorem norm_cubicMoment_le_realVar {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖cubicMoment z‖ ≤ realVar z := by
  unfold cubicMoment realVar
  rw [norm_div, Complex.norm_natCast]
  gcongr
  calc ‖∑ i, z i * (z i - meanC z) ^ 2‖ ≤ ∑ i, ‖z i * (z i - meanC z) ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖z i - meanC z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow]
      have h0 : 0 ≤ ‖z i - meanC z‖ ^ 2 := by positivity
      calc ‖z i‖ * ‖z i - meanC z‖ ^ 2 ≤ 1 * ‖z i - meanC z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hz i) h0
        _ = ‖z i - meanC z‖ ^ 2 := one_mul _

/-- A complex number of the closed unit disc with real part `1` is `1`. -/
theorem eq_one_of_norm_le_one_of_re_eq_one {w : ℂ} (hw : ‖w‖ ≤ 1) (hre : w.re = 1) :
    w = 1 := by
  have h2 : Complex.normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hw
  rw [Complex.normSq_apply, hre] at h2
  have hii : w.im * w.im ≤ 0 := by linarith
  have him : w.im = 0 := mul_self_eq_zero.mp (le_antisymm hii (mul_self_nonneg _))
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- `n` points of the closed unit disc with vanishing sum and `|∑ zᵢ³| = n`: `3 ∣ n`. -/
theorem three_dvd_of_sum_eq_zero {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hsum : ∑ i, z i = 0) (hcube : ‖∑ i, z i ^ 3‖ = n) : 3 ∣ n := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact h0 ▸ dvd_zero 3
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set c : ℂ := (∑ i, z i ^ 3) / n with hc
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_div, hcube, Complex.norm_natCast]
    exact div_self hnR
  have hns : Complex.normSq c = 1 := by
    rw [← Complex.sq_norm, hcn]
    norm_num
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, hns]
    simp
  have hnorm3 : ∀ i, ‖(starRingEnd ℂ) c * z i ^ 3‖ ≤ 1 := by
    intro i
    rw [norm_mul, Complex.norm_conj, hcn, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz i)
  have hre_le : ∀ i ∈ (univ : Finset (Fin n)), ((starRingEnd ℂ) c * z i ^ 3).re ≤ 1 :=
    fun i _ => (Complex.re_le_norm _).trans (hnorm3 i)
  have hsum3 : ∑ i, z i ^ 3 = n * c := by
    rw [hc]
    field_simp
  have hsum_re : ∑ i, ((starRingEnd ℂ) c * z i ^ 3).re = ∑ _i : Fin n, (1 : ℝ) := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hsum3]
    have : (starRingEnd ℂ) c * (n * c) = n * (c * (starRingEnd ℂ) c) := by ring
    rw [this, hcc]
    simp
  have hall := (Finset.sum_eq_sum_iff_of_le hre_le).1 hsum_re
  have hzc : ∀ i, z i ^ 3 = c := by
    intro i
    have hw := eq_one_of_norm_le_one_of_re_eq_one (hnorm3 i) (hall i (mem_univ i))
    calc z i ^ 3 = c * ((starRingEnd ℂ) c * z i ^ 3) := by rw [← mul_assoc, hcc, one_mul]
      _ = c := by rw [hw, mul_one]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact zero_ne_one hcn
  set i0 : Fin n := ⟨0, hn⟩
  have hzn : ∀ i, ‖z i‖ = 1 := by
    intro i
    have h3 : ‖z i‖ ^ 3 = 1 := by rw [← norm_pow, hzc i, hcn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h3
  set u : Fin n → ℂ := fun i => z i / z i0 with hu
  have hu3 : ∀ i, u i ^ 3 = 1 := by
    intro i
    simp only [hu, div_pow, hzc i, hzc i0]
    exact div_self hc0
  have hun : ∀ i, ‖u i‖ = 1 := by
    intro i
    simp only [hu, norm_div, hzn i, hzn i0, div_one]
  have hconj : ∀ i, u i ^ 2 = (starRingEnd ℂ) (u i) := by
    intro i
    have h1 : u i * (starRingEnd ℂ) (u i) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hun i]
      simp
    calc u i ^ 2 = u i ^ 2 * (u i * (starRingEnd ℂ) (u i)) := by rw [h1, mul_one]
      _ = u i ^ 3 * (starRingEnd ℂ) (u i) := by ring
      _ = (starRingEnd ℂ) (u i) := by rw [hu3 i, one_mul]
  have hsumu : ∑ i, u i = 0 := by
    simp only [hu]
    rw [← Finset.sum_div, hsum, zero_div]
  have hsumu2 : ∑ i, u i ^ 2 = 0 := by
    simp_rw [hconj]
    rw [← map_sum, hsumu, map_zero]
  have htotal : ∑ i, (1 + u i + u i ^ 2) = (n : ℂ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumu, hsumu2]
    simp
  have hterm : ∀ i, 1 + u i + u i ^ 2 = if u i = 1 then (3 : ℂ) else 0 := by
    intro i
    split_ifs with h
    · rw [h]
      norm_num
    · have hfac : (u i - 1) * (1 + u i + u i ^ 2) = 0 := by
        linear_combination hu3 i
      rcases mul_eq_zero.1 hfac with h' | h'
      · exact absurd (sub_eq_zero.1 h') h
      · exact h'
  have hcount : (n : ℂ) = 3 * ((univ.filter (fun i => u i = 1)).card : ℂ) := by
    rw [← htotal]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul]
    ring
  have hnat : n = 3 * (univ.filter (fun i => u i = 1)).card := by exact_mod_cast hcount
  exact ⟨_, hnat⟩

/-- On the closed polydisc, `W ≥ 1/2` and `|m|² + |P₃|² ≥ 1` force `3 ∣ n`. -/
theorem three_dvd_of_extremal {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hW : 1 / 2 ≤ realVar z) (h1 : 1 ≤ ‖meanC z‖ ^ 2 + ‖cubicMoment z‖ ^ 2) : 3 ∣ n := by
  have hA := normSq_meanC_add_realVar_le_one hn hz
  have hB := norm_cubicMoment_le_realVar hz
  have hm0 : 0 ≤ ‖meanC z‖ ^ 2 := by positivity
  have hP2 : ‖cubicMoment z‖ ^ 2 ≤ realVar z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hq : realVar z ≤ realVar z ^ 2 := by linarith
  have hge : 1 ≤ realVar z := by nlinarith
  have hW1 : realVar z = 1 := by linarith
  have hm : ‖meanC z‖ ^ 2 = 0 := by linarith
  have hP1 : ‖cubicMoment z‖ = 1 := by
    have hle : ‖cubicMoment z‖ ≤ 1 := hW1 ▸ hB
    have hsq : 1 ≤ ‖cubicMoment z‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (cubicMoment z)]
  have hm' : meanC z = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hm)
  apply three_dvd_of_sum_eq_zero hz
  · rw [sum_eq_mul_meanC hn, hm', mul_zero]
  · have hcm : cubicMoment z = (∑ i, z i ^ 3) / n := by
      unfold cubicMoment
      rw [hm']
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h' : ‖(∑ i, z i ^ 3) / (n : ℂ)‖ = 1 := by rw [← hcm, hP1]
    rw [norm_div, Complex.norm_natCast, div_eq_one_iff_eq hnR.ne'] at h'
    exact h'

theorem continuous_meanC (n : ℕ) : Continuous (fun z : Fin n → ℂ => meanC z) := by
  unfold meanC
  fun_prop

theorem continuous_realVar (n : ℕ) : Continuous (fun z : Fin n → ℂ => realVar z) := by
  unfold realVar meanC
  fun_prop

theorem continuous_cubicMoment (n : ℕ) : Continuous (fun z : Fin n → ℂ => cubicMoment z) := by
  unfold cubicMoment meanC
  fun_prop

/-- The cubic row: for `3 ∤ n` there is `c > 1` with `|m|² + c |P₃|² ≤ 1` on the closed
polydisc. -/
theorem exists_cubicRow_bound {n : ℕ} (h3 : ¬ 3 ∣ n) :
    ∃ c : ℝ, 1 < c ∧ ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖meanC z‖ ^ 2 + c * ‖cubicMoment z‖ ^ 2 ≤ 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => h3 (h ▸ dvd_zero 3))
  set S : Set (Fin n → ℂ) := {z | (∀ i, ‖z i‖ ≤ 1) ∧ 1 / 2 ≤ realVar z} with hS
  have hSc : IsCompact S := by
    have hcl : IsClosed S := by
      have heq : {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ 1} = Metric.closedBall 0 1 := by
        ext z
        rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      have h1 : IsClosed {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ 1} := heq ▸ Metric.isClosed_closedBall
      exact h1.inter (isClosed_le continuous_const (continuous_realVar n))
    apply (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset hcl
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hz.1
  obtain ⟨δ, hδ0, hδ1, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ z ∈ S, ‖meanC z‖ ^ 2 + ‖cubicMoment z‖ ^ 2 ≤ 1 - δ := by
    rcases S.eq_empty_or_nonempty with hE | hne
    · refine ⟨1 / 2, by norm_num, le_rfl, fun z hz => ?_⟩
      rw [hE] at hz
      exact hz.elim
    · have hφ : Continuous (fun z : Fin n → ℂ => ‖meanC z‖ ^ 2 + ‖cubicMoment z‖ ^ 2) :=
        ((continuous_meanC n).norm.pow 2).add ((continuous_cubicMoment n).norm.pow 2)
      obtain ⟨z₀, hz₀, hmax⟩ := hSc.exists_isMaxOn hne hφ.continuousOn
      have hlt : ‖meanC z₀‖ ^ 2 + ‖cubicMoment z₀‖ ^ 2 < 1 := by
        by_contra hge
        exact h3 (three_dvd_of_extremal hn hz₀.1 hz₀.2 (not_lt.1 hge))
      refine ⟨min (1 / 2) (1 - (‖meanC z₀‖ ^ 2 + ‖cubicMoment z₀‖ ^ 2)),
        lt_min (by norm_num) (by linarith), min_le_left _ _, fun z hz => ?_⟩
      have hle := isMaxOn_iff.1 hmax z hz
      have hmin := min_le_right (1 / 2 : ℝ) (1 - (‖meanC z₀‖ ^ 2 + ‖cubicMoment z₀‖ ^ 2))
      linarith
  have hpos : 0 < 1 - δ := by linarith
  refine ⟨1 / (1 - δ), ?_, fun z hz => ?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith
  · have hA := normSq_meanC_add_realVar_le_one hn hz
    have hB := norm_cubicMoment_le_realVar hz
    have hW0 := realVar_nonneg z
    have hm0 : 0 ≤ ‖meanC z‖ ^ 2 := by positivity
    have hP2 : ‖cubicMoment z‖ ^ 2 ≤ realVar z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
    have key : ‖cubicMoment z‖ ^ 2 ≤ (1 - δ) * (1 - ‖meanC z‖ ^ 2) := by
      by_cases hW : 1 / 2 ≤ realVar z
      · have h := hδS z ⟨hz, hW⟩
        have hδm : 0 ≤ δ * ‖meanC z‖ ^ 2 := mul_nonneg hδ0.le hm0
        nlinarith
      · replace hW : realVar z < 1 / 2 := not_le.1 hW
        have hq : 0 ≤ realVar z * (1 / 2 - realVar z) := mul_nonneg hW0 (by linarith)
        have hr : 0 ≤ (1 / 2 - δ) * (1 - ‖meanC z‖ ^ 2) := mul_nonneg (by linarith) (by linarith)
        nlinarith
    have h' : 1 / (1 - δ) * ‖cubicMoment z‖ ^ 2 ≤ 1 - ‖meanC z‖ ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hpos]
      exact key
    linarith

end TridiscTetrablockParrott.GammaN
