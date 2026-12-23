import Mathlib

set_option autoImplicit false

/-!
# A convex function below an affine one on the hypersimplex

Let `Φ` be convex and `Ψ` concave along segments of the box `[0, 1]^ι` (values in
`ℝ≥0∞`). If `Φ ≤ Ψ` at every vertex of the hypersimplex `{x ∈ [0, 1]^ι : ∑ x = N}`, i.e. at
every `0/1` vector with exactly `N` ones, then `Φ ≤ Ψ` on the whole hypersimplex. The proof
moves a point with two fractional coordinates `i ≠ j` along `e_i - e_j` to the two ends of the
segment inside the box; each end has fewer fractional coordinates, and the point is a convex
combination of the two ends. A point of the hypersimplex never has exactly one fractional
coordinate, since its coordinate sum is an integer.
-/

open Finset

namespace LiebThirringPair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertex of the hypersimplex with ones on `S`. -/
def vertexOf (S : Finset ι) : ι → ℝ := fun k ↦ if k ∈ S then 1 else 0

/-- The set of fractional coordinates of `x`. -/
noncomputable def fracSet (x : ι → ℝ) : Finset ι := univ.filter fun k ↦ 0 < x k ∧ x k < 1

omit [DecidableEq ι] in
/-- A point of the box with integer coordinate sum has no single fractional coordinate. -/
theorem exists_second_frac {N : ℕ} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hs : ∑ k, x k = N) {i : ι} (hi0 : 0 < x i) (hi1 : x i < 1) :
    ∃ j, j ≠ i ∧ 0 < x j ∧ x j < 1 := by
  by_contra hno
  classical
  push Not at hno
  have h01 : ∀ k ∈ univ.erase i, x k = if x k = 1 then 1 else 0 := by
    intro k hk
    have hki := Finset.ne_of_mem_erase hk
    by_cases h1 : x k = 1
    · simp [h1]
    · have : x k = 0 := by
        rcases (hx k).1.lt_or_eq with h | h
        · exact absurd (lt_of_le_of_ne (hx k).2 h1) (not_lt.2 (hno k hki h))
        · exact h.symm
      simp [this]
  have hsum : ∑ k ∈ univ.erase i, x k = ((univ.erase i).filter fun k ↦ x k = 1).card := by
    rw [Finset.sum_congr rfl h01, Finset.sum_boole]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum] at hs
  set c := ((univ.erase i).filter fun k ↦ x k = 1).card
  have hxi : x i = ((N - c : ℤ) : ℝ) := by push_cast; linarith
  rw [hxi] at hi0 hi1
  have h0 : (0 : ℤ) < N - c := by exact_mod_cast hi0
  have h1 : (N - c : ℤ) < 1 := by exact_mod_cast hi1
  omega

/-- **Hypersimplex lemma.** A function convex on the box lies below a function concave on the box on
the whole hypersimplex as soon as it does at its vertices. -/
theorem le_on_hypersimplex (N : ℕ) (Φ Ψ : (ι → ℝ) → ENNReal)
    (hΦ : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        Φ (θ • x + (1 - θ) • y) ≤ ENNReal.ofReal θ * Φ x + ENNReal.ofReal (1 - θ) * Φ y)
    (hΨ : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ENNReal.ofReal θ * Ψ x + ENNReal.ofReal (1 - θ) * Ψ y ≤ Ψ (θ • x + (1 - θ) • y))
    (hv : ∀ S : Finset ι, S.card = N → Φ (vertexOf S) ≤ Ψ (vertexOf S))
    (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hs : ∑ k, x k = N) : Φ x ≤ Ψ x := by
  suffices H : ∀ n, ∀ x : ι → ℝ, (fracSet x).card = n → (∀ k, 0 ≤ x k ∧ x k ≤ 1) →
      ∑ k, x k = N → Φ x ≤ Ψ x from H _ x rfl hx hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx hs
  by_cases hF : ∃ i, 0 < x i ∧ x i < 1
  · obtain ⟨i, hi0, hi1⟩ := hF
    obtain ⟨j, hji, hj0, hj1⟩ := exists_second_frac hx hs hi0 hi1
    set a := min (x i) (1 - x j) with ha
    set b := min (1 - x i) (x j) with hb
    have ha0 : 0 < a := lt_min hi0 (by linarith)
    have hb0 : 0 < b := lt_min (by linarith) hj0
    let d : ι → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hdi : d i = 1 := by simp [d, hji.symm]
    have hdj : d j = -1 := by simp [d, hji]
    have hdk : ∀ k, k ≠ i → k ≠ j → d k = 0 := by intro k h1 h2; simp [d, h1, h2]
    have hdsum : ∑ k, d k = 0 := by simp [d, Finset.sum_sub_distrib]
    let y : ι → ℝ := fun k ↦ x k + b * d k
    let z : ι → ℝ := fun k ↦ x k - a * d k
    have hab : 0 < a + b := by linarith
    set θ := a / (a + b) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hab]; linarith
    have hxyz : θ • y + (1 - θ) • z = x := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, z, hθ]
      field_simp
      ring
    have hbi : b ≤ 1 - x i := min_le_left _ _
    have hbj : b ≤ x j := min_le_right _ _
    have hai : a ≤ x i := min_le_left _ _
    have haj : a ≤ 1 - x j := min_le_right _ _
    have hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [y, hdi]; constructor <;> linarith
      by_cases hkj : k = j
      · subst hkj; simp only [y, hdj]; constructor <;> linarith
      simp only [y, hdk k hki hkj, mul_zero, add_zero]; exact hx k
    have hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [z, hdi]; constructor <;> linarith
      by_cases hkj : k = j
      · subst hkj; simp only [z, hdj]; constructor <;> linarith
      simp only [z, hdk k hki hkj, mul_zero, sub_zero]; exact hx k
    have hys : ∑ k, y k = N := by
      simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, hdsum, mul_zero, add_zero, hs]
    have hzs : ∑ k, z k = N := by
      simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, hdsum, mul_zero, sub_zero, hs]
    have hiF : i ∈ fracSet x := by simp [fracSet, hi0, hi1]
    have hjF : j ∈ fracSet x := by simp [fracSet, hj0, hj1]
    -- each end has strictly fewer fractional coordinates
    have hsub : ∀ w : ι → ℝ, (∀ k, k ≠ i → k ≠ j → w k = x k) → (w i ∉ Set.Ioo 0 1 ∨
        w j ∉ Set.Ioo 0 1) → (fracSet w).card < n := by
      intro w hw hij
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
      · by_cases hki : k = i
        · exact hki ▸ hiF
        by_cases hkj : k = j
        · exact hkj ▸ hjF
        simpa [fracSet, hw k hki hkj] using hk
      · rcases hij with h | h
        · rw [← heq] at hiF
          exact h (by simpa [fracSet] using hiF)
        · rw [← heq] at hjF
          exact h (by simpa [fracSet] using hjF)
    have hyc : (fracSet y).card < n := by
      refine hsub y (fun k h1 h2 ↦ by simp [y, hdk k h1 h2]) ?_
      simp only [y, hdi, hdj, Set.mem_Ioo, not_and_or, not_lt]
      rcases min_choice (1 - x i) (x j) with h | h
      · left; right; rw [hb, h]; linarith
      · right; left; rw [hb, h]; linarith
    have hzc : (fracSet z).card < n := by
      refine hsub z (fun k h1 h2 ↦ by simp [z, hdk k h1 h2]) ?_
      simp only [z, hdi, hdj, Set.mem_Ioo, not_and_or, not_lt]
      rcases min_choice (x i) (1 - x j) with h | h
      · left; left; rw [ha, h]; linarith
      · right; right; rw [ha, h]; linarith
    have hyΦ := ih _ hyc y rfl hy hys
    have hzΦ := ih _ hzc z rfl hz hzs
    calc Φ x = Φ (θ • y + (1 - θ) • z) := by rw [hxyz]
      _ ≤ ENNReal.ofReal θ * Φ y + ENNReal.ofReal (1 - θ) * Φ z := hΦ y z hy hz θ hθ0 hθ1
      _ ≤ ENNReal.ofReal θ * Ψ y + ENNReal.ofReal (1 - θ) * Ψ z := by gcongr
      _ ≤ Ψ (θ • y + (1 - θ) • z) := hΨ y z hy hz θ hθ0 hθ1
      _ = Ψ x := by rw [hxyz]
  · push Not at hF
    set S := univ.filter fun k ↦ x k = 1
    have hxS : x = vertexOf S := by
      funext k
      by_cases h1 : x k = 1
      · simp [vertexOf, S, h1]
      · have : x k = 0 := by
          rcases (hx k).1.lt_or_eq with h | h
          · exact absurd (hF k h) (not_le.2 (lt_of_le_of_ne (hx k).2 h1))
          · exact h.symm
        simp [vertexOf, S, this]
    have hcard : S.card = N := by
      have h := hs
      rw [hxS] at h
      simp only [vertexOf, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
      exact_mod_cast h
    rw [hxS]
    exact hv S hcard

end LiebThirringPair
