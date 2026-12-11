import ExactUnbalance.Base

/-! # The infinite chain of subroutines -/

set_option autoImplicit false

namespace ExactUnbalance

variable {X ι : Type} [Fintype ι]

/-- The constants of the subroutines on `8 + 2 j` variables. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 0
  | j + 1 => next (10 + 2 * j) (gam j)

theorem next_nonneg (m : ℝ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : 0 ≤ next m γ := by
  have : 0 ≤ γ / (1 - γ) := div_nonneg h0 (by linarith)
  unfold next
  positivity

theorem next_mono (m : ℝ) {γ b : ℝ} (h : γ ≤ b) (hb : b < 1) : next m γ ≤ next m b := by
  have h1 : γ / (1 - γ) ≤ b / (1 - b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  unfold next
  gcongr

theorem gam_step {j : ℕ} {b c : ℝ} (h0 : 0 ≤ gam j) (h : gam j ≤ b) (hb : b < 1)
    (hc : next (10 + 2 * j) b ≤ c) : 0 ≤ gam (j + 1) ∧ gam (j + 1) ≤ c :=
  ⟨next_nonneg _ h0 (h.trans_lt hb), (next_mono _ h hb).trans hc⟩

theorem gam_small :
    (0 ≤ gam 0 ∧ gam 0 ≤ 0) ∧ (0 ≤ gam 1 ∧ gam 1 ≤ 37 / 1000) ∧
    (0 ≤ gam 2 ∧ gam 2 ≤ 50 / 1000) ∧ (0 ≤ gam 3 ∧ gam 3 ≤ 54 / 1000) ∧
    (0 ≤ gam 4 ∧ gam 4 ≤ 55 / 1000) ∧ (0 ≤ gam 5 ∧ gam 5 ≤ 54 / 1000) ∧
    (0 ≤ gam 6 ∧ gam 6 ≤ 52 / 1000) ∧ (0 ≤ gam 7 ∧ gam 7 ≤ 1 / 20) := by
  have h0 : 0 ≤ gam 0 ∧ gam 0 ≤ 0 := ⟨le_rfl, le_rfl⟩
  have h1 := gam_step (c := 37 / 1000) h0.1 h0.2 (by norm_num) (by norm_num [next])
  have h2 := gam_step (c := 50 / 1000) h1.1 h1.2 (by norm_num) (by norm_num [next])
  have h3 := gam_step (c := 54 / 1000) h2.1 h2.2 (by norm_num) (by norm_num [next])
  have h4 := gam_step (c := 55 / 1000) h3.1 h3.2 (by norm_num) (by norm_num [next])
  have h5 := gam_step (c := 54 / 1000) h4.1 h4.2 (by norm_num) (by norm_num [next])
  have h6 := gam_step (c := 52 / 1000) h5.1 h5.2 (by norm_num) (by norm_num [next])
  have h7 := gam_step (c := 1 / 20) h6.1 h6.2 (by norm_num) (by norm_num [next])
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem envelope (j : ℕ) (hj : 7 ≤ j) :
    next (10 + 2 * j) (1 / (13 + (j : ℝ))) ≤ 1 / (14 + (j : ℝ)) := by
  have hj' : (7 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨t, ht, hjt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (j : ℝ) = 7 + t := ⟨j - 7, by linarith, by ring⟩
  have h1 : 1 / (13 + (j : ℝ)) / (1 - 1 / (13 + (j : ℝ))) = 1 / (12 + (j : ℝ)) := by
    have h13 : (13 + (j : ℝ)) ≠ 0 := by linarith
    rw [div_div, mul_sub, mul_one, mul_one_div, div_self h13]
    congr 1
    ring
  rw [next, h1, div_le_div_iff₀ (by
    have : (0 : ℝ) < (10 + 2 * (j : ℝ)) ^ 2 - 16 := by nlinarith
    positivity) (by linarith), one_mul, mul_one_div, div_add' _ _ _ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ (by linarith), hjt]
  have e : ((10 + 2 * (7 + t)) ^ 2 - 16) ^ 2 * (12 + (7 + t)) -
      ((10 + 2 * (7 + t)) ^ 2 * (10 + 2 * (7 + t) - 2) ^ 2 + 256 * (12 + (7 + t))) *
        (14 + (7 + t)) = 1792 + 27264 * t + 3888 * t ^ 2 + 144 * t ^ 3 := by
    ring
  have : 0 ≤ 1792 + 27264 * t + 3888 * t ^ 2 + 144 * t ^ 3 := by positivity
  linarith

theorem gam_bound (j : ℕ) : 0 ≤ gam j ∧ gam j < 1 := by
  by_cases hj : j < 7
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ := gam_small
    interval_cases j
    · exact ⟨h0.1, by linarith [h0.2]⟩
    · exact ⟨h1.1, by linarith [h1.2]⟩
    · exact ⟨h2.1, by linarith [h2.2]⟩
    · exact ⟨h3.1, by linarith [h3.2]⟩
    · exact ⟨h4.1, by linarith [h4.2]⟩
    · exact ⟨h5.1, by linarith [h5.2]⟩
    · exact ⟨h6.1, by linarith [h6.2]⟩
  · have key : ∀ j : ℕ, 7 ≤ j → 0 ≤ gam j ∧ gam j ≤ 1 / (13 + (j : ℝ)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        obtain ⟨_, _, _, _, _, _, _, h7⟩ := gam_small
        refine ⟨h7.1, h7.2.trans ?_⟩
        norm_num
      | succ j hj ih =>
        have hj' : (7 : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : 1 / (13 + (j : ℝ)) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        have := gam_step ih.1 ih.2 h1 (envelope j hj)
        refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
        push_cast
        congr 1
        ring
    obtain ⟨h1, h2⟩ := key j (by omega)
    refine ⟨h1, h2.trans_lt ?_⟩
    have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [div_lt_one (by linarith)]
    linarith

theorem R_chain [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f) (j : ℕ) :
    R χ f (8 + 2 * j) (gam j) (4 + j) := by
  induction j with
  | zero => exact R_eight hχ hf
  | succ j ih =>
    have h := R_succ hχ hf (m := 8 + 2 * (j + 1)) (by omega) (gam_bound j).1 (gam_bound j).2
      (T := 4 + j) (by
        rw [show 8 + 2 * (j + 1) - 2 = 8 + 2 * j by omega]
        exact ih)
    have e : ((8 + 2 * (j + 1) : ℕ) : ℝ) = 10 + 2 * j := by
      push_cast
      ring
    rw [e] at h
    exact h

theorem U_four {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f) : U χ f 4 3 := by
  classical
  exact U_succ hχ (by norm_num) zero_le_one (R_four hχ hf)
    (U_mono (by norm_num) (U_zero hχ hf (by norm_num)))

theorem U_six {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f) : U χ f 6 4 := by
  classical
  exact U_succ hχ (by norm_num) zero_le_one (R_six hχ hf) (U_four hχ hf)

theorem U_chain {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f) (j : ℕ) :
    U χ f (8 + 2 * j) (5 + j) := by
  classical
  induction j with
  | zero => exact U_succ hχ (by norm_num) zero_le_one (R_eight hχ hf) (U_six hχ hf)
  | succ j ih =>
    have h := U_succ hχ (m := 8 + 2 * (j + 1)) (by omega) (gam_bound (j + 1)).2.le
      (T := 5 + j) (by
        have := R_chain hχ hf (j + 1)
        rwa [show 4 + (j + 1) = 5 + j by omega] at this) (by
        rw [show 8 + 2 * (j + 1) - 2 = 8 + 2 * j by omega]
        exact ih)
    rwa [show 5 + j + 1 = 5 + (j + 1) by omega] at h

/-- The main routine on `2 p ≥ 4` variables needs `p + 1` queries. -/
theorem U_even {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f) (p : ℕ)
    (hp : 2 ≤ p) : U χ f (2 * p) (p + 1) := by
  by_cases h2 : p = 2
  · subst h2; exact U_four hχ hf
  by_cases h3 : p = 3
  · subst h3; exact U_six hχ hf
  obtain ⟨j, rfl⟩ : ∃ j, p = 4 + j := ⟨p - 4, by omega⟩
  have := U_chain hχ hf j
  rwa [show 8 + 2 * j = 2 * (4 + j) by ring, show 5 + j = 4 + j + 1 by omega] at this

end ExactUnbalance
