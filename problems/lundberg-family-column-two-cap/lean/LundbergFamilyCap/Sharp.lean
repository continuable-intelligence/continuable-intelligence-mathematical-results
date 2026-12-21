import LundbergFamilyCap.OddCap
import WilmshurstColumnTwo.Main

set_option autoImplicit false

/-!
# Sharpness: the cap `capValue n` is the maximum of the family

The member `q = (w²/4) z² + w z + 1/2`, `w = exp(iπ/(8n))`, `p = ε z^n + q` of the family
(`familyP_eq_pPoly`, `familyQ_eq_qPoly`) carries, for a suitable small `ε ≠ 0`,

* at least `3n` zeros for every `n ≥ 3` (`exists_eps_three_mul`): three on each line for odd `n`;
  for even `n`, two on each line and two more on each line with `ε(−1)^j a_j < 0`, the sign of `ε`
  being the majority sign of `(−1)^j a_j`;
* at least `3n + 2` zeros for `n ≡ 2 (mod 4)` (`exists_eps_three_mul_add_two`): the lines `j` and
  `j + n/2` carry the same sign (`WilmshurstColumnTwo.good_pairs`), so the majority over `n/2`
  (odd) lines doubles to `n/2 + 1` good lines.

These are the constructions of the companion projects, taken out of their existential statements
for the explicit member. With the cap `cap_all` they give `capValue_attained`: the maximum of the
zero count over the family is exactly `capValue n` for every `n ≥ 3` (`isGreatest_familyCounts`,
`sSup_familyCounts`), and the maximum divided by `n` tends to `3` (`tendsto_sSup_familyCounts_div`).
-/

namespace LundbergFamilyCap

open Polynomial Filter Topology

open HarmonicValenceTwo in
/-- For every `n ≥ 3` some `ε ≠ 0` gives the member `pPoly n ε + conj (qPoly n)` a finite zero set
with at least `3n` points. -/
theorem exists_eps_three_mul (n : ℕ) (hn : 3 ≤ n) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (zeroSet (pPoly n ε) (qPoly n)).Finite ∧
      3 * n ≤ (zeroSet (pPoly n ε) (qPoly n)).ncard := by
  have hev := eventually_lines n hn
  have hc : ∀ j, (-1 : ℝ) ^ j * lineA n j ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (lineA_ne_zero n j (by omega))
  rcases Nat.even_or_odd n with heven | hodd
  · set P := (Finset.range n).filter (fun j => 0 < (-1 : ℝ) ^ j * lineA n j) with hP
    set N := (Finset.range n).filter (fun j => ¬ 0 < (-1 : ℝ) ^ j * lineA n j) with hN
    have hPN : P.card + N.card = n := by
      rw [hP, hN, Finset.card_filter_add_card_filter_not, Finset.card_range]
    by_cases hbig : n ≤ 2 * P.card
    · have hmono : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_lt hx
      obtain ⟨ε, hlines, hεneg⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
      have hεneg' : ε < 0 := hεneg
      have hgood : ∀ j ∈ P, ε * (-1) ^ j * lineA n j < 0 := by
        intro j hj
        rw [mul_assoc]
        exact mul_neg_of_neg_of_pos hεneg' (Finset.mem_filter.mp hj).2
      obtain ⟨-, -, hfin, -, hcount⟩ := valence_lower n hn ε hεneg'.ne hlines P
        (Finset.filter_subset _ _) hgood
      exact ⟨ε, hεneg'.ne, hfin, by have := hcount heven; omega⟩
    · have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
      obtain ⟨ε, hlines, hεpos⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
      have hεpos' : 0 < ε := hεpos
      have hgood : ∀ j ∈ N, ε * (-1) ^ j * lineA n j < 0 := by
        intro j hj
        rw [mul_assoc]
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 : (-1 : ℝ) ^ j * lineA n j < 0 := lt_of_le_of_ne (not_lt.mp h1) (hc j)
        exact mul_neg_of_pos_of_neg hεpos' h2
      obtain ⟨-, -, hfin, -, hcount⟩ := valence_lower n hn ε hεpos'.ne' hlines N
        (Finset.filter_subset _ _) hgood
      exact ⟨ε, hεpos'.ne', hfin, by have := hcount heven; omega⟩
  · obtain ⟨ε, hlines, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨-, -, hfin, hcount, -⟩ := valence_lower n hn ε hε hlines ∅
      (Finset.empty_subset _) (by simp)
    exact ⟨ε, hε, hfin, hcount hodd⟩

open WilmshurstColumnTwo in
/-- For every `n ≥ 3` with `n ≡ 2 (mod 4)` some `ε ≠ 0` gives the member
`pPoly n ε + conj (qPoly n)` a finite zero set with at least `3n + 2` points. -/
theorem exists_eps_three_mul_add_two (n : ℕ) (hn : 3 ≤ n) (hmod : n % 4 = 2) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (zeroSet (pPoly n ε) (qPoly n)).Finite ∧
      3 * n + 2 ≤ (zeroSet (pPoly n ε) (qPoly n)).ncard := by
  obtain ⟨h, hnh⟩ : ∃ h, n = 2 * h := ⟨n / 2, by omega⟩
  have hodd : Odd h := ⟨h / 2, by omega⟩
  have heven : Even n := ⟨h, by omega⟩
  have hev := eventually_lines n hn
  have hc : ∀ j, (-1 : ℝ) ^ j * lineA n j ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (lineA_ne_zero n j (by omega))
  set P := (Finset.range h).filter (fun j => 0 < (-1 : ℝ) ^ j * lineA n j) with hP
  set N := (Finset.range h).filter (fun j => ¬ 0 < (-1 : ℝ) ^ j * lineA n j) with hN
  have hPN : P.card + N.card = h := by
    rw [hP, hN, Finset.card_filter_add_card_filter_not, Finset.card_range]
  by_cases hbig : h < 2 * P.card
  · have hmono : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_lt hx
    obtain ⟨ε, hlines, hεneg⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
    have hεneg' : ε < 0 := hεneg
    obtain ⟨G, hG, hGc, hgood⟩ := good_pairs n h hnh hodd ε P (Finset.filter_subset _ _)
      (fun j hj => mul_neg_of_neg_of_pos hεneg' (Finset.mem_filter.mp hj).2)
    obtain ⟨-, -, hfin, -, hcount⟩ := valence_lower n hn ε hεneg'.ne hlines G hG hgood
    exact ⟨ε, hεneg'.ne, hfin, by have := hcount heven; omega⟩
  · have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
    obtain ⟨ε, hlines, hεpos⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
    have hεpos' : 0 < ε := hεpos
    obtain ⟨G, hG, hGc, hgood⟩ := good_pairs n h hnh hodd ε N (Finset.filter_subset _ _)
      (fun j hj => mul_neg_of_pos_of_neg hεpos'
        (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (hc j)))
    obtain ⟨-, -, hfin, -, hcount⟩ := valence_lower n hn ε hεpos'.ne' hlines G hG hgood
    have hNbig : h < 2 * N.card := by
      rcases hodd with ⟨t, ht⟩
      omega
    exact ⟨ε, hεpos'.ne', hfin, by have := hcount heven; omega⟩

/-- The member of the companion project on `n ≡ 2 (mod 4)` is the member of the family with
`α = w²/4`, `β = w`, `γ = 1/2`: the two zero sets are the same set. -/
theorem zeroSet_family_eq_wilmshurst (n : ℕ) (ε : ℝ) :
    HarmonicValenceTwo.zeroSet
        (familyP n ε (WilmshurstColumnTwo.rot n ^ 2 / 4) (WilmshurstColumnTwo.rot n) (1 / 2))
        (familyQ (WilmshurstColumnTwo.rot n ^ 2 / 4) (WilmshurstColumnTwo.rot n) (1 / 2)) =
      WilmshurstColumnTwo.zeroSet (WilmshurstColumnTwo.pPoly n ε) (WilmshurstColumnTwo.qPoly n) :=
  rfl

/-- `3n ≤ capValue n ≤ 3n + 2` for `n ≥ 1`. -/
theorem capValue_bounds (n : ℕ) (hn : 1 ≤ n) : 3 * n ≤ capValue n ∧ capValue n ≤ 3 * n + 2 := by
  unfold capValue HarmonicValenceTwo.wilmshurst
  split_ifs <;> omega

/-- For every `n ≥ 3` some member of the family (`ε ≠ 0`, `α ≠ 0`) has a finite zero set with
exactly `capValue n` points. -/
theorem capValue_attained_all (n : ℕ) (hn : 3 ≤ n) :
    ∃ (ε : ℝ) (α β γ : ℂ), ε ≠ 0 ∧ α ≠ 0 ∧
      (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite ∧
      (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard = capValue n := by
  by_cases hmod : n % 4 = 2
  · obtain ⟨ε, hε, hfin, hk⟩ := exists_eps_three_mul_add_two n hn hmod
    have hα : WilmshurstColumnTwo.rot n ^ 2 / 4 ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (WilmshurstColumnTwo.rot_ne_zero n)) (by norm_num)
    refine ⟨ε, WilmshurstColumnTwo.rot n ^ 2 / 4, WilmshurstColumnTwo.rot n, 1 / 2, hε, hα, ?_, ?_⟩
    · rw [zeroSet_family_eq_wilmshurst]
      exact hfin
    · refine le_antisymm (cap_all n hn ε _ _ _ hε hα) ?_
      rw [zeroSet_family_eq_wilmshurst, capValue_of_mod_four_eq_two n hmod]
      exact hk
  · obtain ⟨ε, hε, hfin, hk⟩ := exists_eps_three_mul n hn
    have hα : HarmonicValenceTwo.rot n ^ 2 / 4 ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (HarmonicValenceTwo.rot_ne_zero n)) (by norm_num)
    refine ⟨ε, HarmonicValenceTwo.rot n ^ 2 / 4, HarmonicValenceTwo.rot n, 1 / 2, hε, hα, ?_, ?_⟩
    · rw [familyP_eq_pPoly, familyQ_eq_qPoly]
      exact hfin
    · refine le_antisymm (cap_all n hn ε _ _ _ hε hα) ?_
      have hcap : capValue n = 3 * n := by
        unfold capValue HarmonicValenceTwo.wilmshurst
        rw [if_neg hmod]
        omega
      rw [familyP_eq_pPoly, familyQ_eq_qPoly, hcap]
      exact hk

/-- Sharpness of `Statement`: for every even `n ≥ 4` some member of the family (`ε ≠ 0`,
`α ≠ 0`) has a finite zero set with exactly `capValue n` points. -/
theorem capValue_attained : ∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
    ∃ (ε : ℝ) (α β γ : ℂ), ε ≠ 0 ∧ α ≠ 0 ∧
      (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite ∧
      (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard = capValue n :=
  fun n h4 _ => capValue_attained_all n (by omega)

/-- The zero counts of the members of the family at degree `n` (`ε ≠ 0`, `α ≠ 0`, finite zero
set). -/
def familyCounts (n : ℕ) : Set ℕ :=
  {k | ∃ (ε : ℝ) (α β γ : ℂ), ε ≠ 0 ∧ α ≠ 0 ∧
    (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite ∧
    (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard = k}

/-- For every `n ≥ 3` the largest zero count of the family is `capValue n`. -/
theorem isGreatest_familyCounts (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest (familyCounts n) (capValue n) := by
  refine ⟨capValue_attained_all n hn, ?_⟩
  rintro k ⟨ε, α, β, γ, hε, hα, -, rfl⟩
  exact cap_all n hn ε α β γ hε hα

/-- For every `n ≥ 3`, `sSup (familyCounts n) = capValue n`. -/
theorem sSup_familyCounts (n : ℕ) (hn : 3 ≤ n) : sSup (familyCounts n) = capValue n :=
  (isGreatest_familyCounts n hn).csSup_eq

/-- The maximum zero count of the family divided by `n` tends to `3`. -/
theorem tendsto_sSup_familyCounts_div :
    Tendsto (fun n : ℕ => ((sSup (familyCounts n) : ℕ) : ℝ) / n) atTop (𝓝 3) := by
  have hup : Tendsto (fun n : ℕ => (3 : ℝ) + 2 / n) atTop (𝓝 3) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [sSup_familyCounts n hn]
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ hpos]
    exact_mod_cast (capValue_bounds n (by omega)).1
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [sSup_familyCounts n hn]
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast (capValue_bounds n (by omega)).2

end LundbergFamilyCap
