import Mathlib

set_option autoImplicit false

/-!
# Coefficients of an exponential sum from its values on a progression

If `∑ b i * z i ^ n` is at most `M` in absolute value for `n < N`, with `N` nodes `z i` in the unit
interval at pairwise distance at least `γ`, then `|b k| ≤ (2 / γ) ^ (N - 1) * M`.
-/

namespace BarrierDegreeMargin

variable {ι : Type*}

theorem abs_sum_mul_prod_le (u : Finset ι) (b z : ι → ℝ) (M : ℝ) (N : ℕ)
    (hz : ∀ i ∈ u, |z i| ≤ 1) (hM : ∀ n < N, |∑ i ∈ u, b i * z i ^ n| ≤ M) (s : Finset ι)
    (hs : s ⊆ u) : ∀ m : ℕ, m + s.card < N →
      |∑ i ∈ u, b i * (z i ^ m * ∏ l ∈ s, (z i - z l))| ≤ 2 ^ s.card * M := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simpa using hM m (by simpa using hm)
  | insert k s hk ih =>
    intro m hm
    rw [Finset.card_insert_of_notMem hk] at hm ⊢
    have hks : k ∈ u := hs (Finset.mem_insert_self k s)
    have hsu : s ⊆ u := fun i hi => hs (Finset.mem_insert_of_mem hi)
    have e : ∑ i ∈ u, b i * (z i ^ m * ∏ l ∈ insert k s, (z i - z l)) =
        (∑ i ∈ u, b i * (z i ^ (m + 1) * ∏ l ∈ s, (z i - z l))) -
          z k * ∑ i ∈ u, b i * (z i ^ m * ∏ l ∈ s, (z i - z l)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert hk]; ring
    have h1 := ih hsu (m + 1) (by omega)
    have h2 := ih hsu m (by omega)
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h3 := mul_le_mul (hz k hks) h2 (abs_nonneg _) zero_le_one
    rw [pow_succ]
    linarith

theorem abs_coeff_le (u : Finset ι) (b z : ι → ℝ) (M γ : ℝ) (hγ : 0 < γ)
    (hz : ∀ i ∈ u, |z i| ≤ 1) (hM : ∀ n < u.card, |∑ i ∈ u, b i * z i ^ n| ≤ M)
    (hgap : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → γ ≤ |z i - z j|) (k : ι) (hk : k ∈ u) :
    |b k| ≤ (2 / γ) ^ (u.card - 1) * M := by
  classical
  have hc : (u.erase k).card = u.card - 1 := Finset.card_erase_of_mem hk
  have hpos : 0 < u.card := Finset.card_pos.2 ⟨k, hk⟩
  have h := abs_sum_mul_prod_le u b z M u.card hz hM (u.erase k) (Finset.erase_subset k u) 0
    (by omega)
  rw [Finset.sum_eq_single_of_mem k hk, hc] at h
  · rw [pow_zero, one_mul, abs_mul, Finset.abs_prod] at h
    have hp : γ ^ (u.card - 1) ≤ ∏ l ∈ u.erase k, |z k - z l| := by
      rw [← hc, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => hγ.le) fun l hl => ?_
      exact hgap k hk l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm
    have hg : 0 < γ ^ (u.card - 1) := pow_pos hγ _
    have h4 : |b k| * γ ^ (u.card - 1) ≤ 2 ^ (u.card - 1) * M :=
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hg]
    exact h4
  · intro i hi hik
    have : ∏ l ∈ u.erase k, (z i - z l) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hik, hi⟩) (sub_self _)
    rw [this]; simp

/-- Two values of `exp (-(τ * ·))` at points of `[0, T]` are at least `τ * exp (-(τ * T))` times the
distance of the points apart. -/
theorem exp_gap {τ T s t : ℝ} (hτ : 0 ≤ τ) (hs : s ≤ T) (ht : t ≤ T) :
    τ * Real.exp (-(τ * T)) * |s - t| ≤ |Real.exp (-(τ * s)) - Real.exp (-(τ * t))| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm s t, abs_sub_comm (Real.exp _)]
    exact this ht hs (le_of_not_ge h)
  have h1 : Real.exp (-(τ * T)) ≤ Real.exp (-(τ * t)) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left ht hτ
    linarith
  have h2 : Real.exp (-(τ * s)) = Real.exp (-(τ * t)) * Real.exp (τ * (t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (τ * (t - s))
  have h4 : 0 ≤ τ * (t - s) := mul_nonneg hτ (sub_nonneg.2 h)
  have h5 := Real.exp_pos (-(τ * t))
  rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h), h2]
  refine le_trans ?_ (le_abs_self _)
  calc τ * Real.exp (-(τ * T)) * (t - s) = Real.exp (-(τ * T)) * (τ * (t - s)) := by ring
    _ ≤ Real.exp (-(τ * t)) * (τ * (t - s)) := mul_le_mul_of_nonneg_right h1 h4
    _ ≤ Real.exp (-(τ * t)) * (Real.exp (τ * (t - s)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h5.le
    _ = _ := by ring

end BarrierDegreeMargin
