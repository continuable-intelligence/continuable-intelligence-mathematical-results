import Mathlib

/-!
# The recurrence of the eigenvectors of an alternating threshold Seidel matrix
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Finset

/-- The sign `(-1)^i`. -/
def sgn (i : ℕ) : ℝ := (-1) ^ i

theorem sgn_even {i : ℕ} (h : Even i) : sgn i = 1 := h.neg_one_pow

theorem sgn_odd {i : ℕ} (h : Odd i) : sgn i = -1 := h.neg_one_pow

theorem sgn_succ (i : ℕ) : sgn (i + 1) = -sgn i := by simp [sgn, pow_succ]

theorem sgn_cases (i : ℕ) : sgn i = 1 ∨ sgn i = -1 := neg_one_pow_eq_or ℝ i

/-- The entries `(-1)^{max(i, j)}` off the diagonal. -/
def entry (i j : ℕ) : ℝ := if i = j then 0 else sgn (max i j)

theorem entry_diff {m i : ℕ} (hi : i + 1 < m) (X : ℕ → ℝ) :
    (∑ j ∈ range m, entry i j * X j) - ∑ j ∈ range m, entry (i + 1) j * X j =
      2 * sgn i * (∑ j ∈ range i, X j) + sgn i * X i - sgn i * X (i + 1) := by
  rw [← Finset.sum_sub_distrib]
  have ht : ∀ j ∈ range m, entry i j * X j - entry (i + 1) j * X j =
      (if j < i then 2 * sgn i * X j else 0) + (if j = i then sgn i * X j else 0) +
        (if j = i + 1 then -(sgn i * X j) else 0) := by
    intro j _
    unfold entry
    rcases lt_trichotomy j i with h | h | h
    · rw [if_neg h.ne', if_neg (by omega), if_pos h, if_neg h.ne, if_neg (by omega),
        max_eq_left h.le, max_eq_left (by omega), sgn_succ]
      ring
    · subst h
      rw [if_pos rfl, if_neg (by omega), if_neg (lt_irrefl _), if_pos rfl, if_neg (by omega),
        max_eq_left (by omega), sgn_succ]
      ring
    · rcases Nat.lt_or_ge (i + 1) j with h' | h'
      · rw [if_neg h.ne, if_neg h'.ne, if_neg (by omega), if_neg h.ne', if_neg h'.ne',
          max_eq_right h.le, max_eq_right h'.le]
        ring
      · obtain rfl : j = i + 1 := by omega
        rw [if_neg h.ne, if_pos rfl, if_neg (by omega), if_neg h.ne', if_pos rfl,
          max_eq_right h.le, sgn_succ]
        ring
  rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range m) i, Finset.sum_ite_eq' (range m) (i + 1),
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr hi), ← Finset.sum_filter]
  have hf : (range m).filter (fun j => j < i) = range i := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hf, ← Finset.mul_sum]
  ring

theorem entry_last {m : ℕ} (X : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), entry m j * X j = sgn m * ∑ j ∈ range m, X j := by
  rw [sum_range_succ, Finset.mul_sum]
  have : entry m m = 0 := if_pos rfl
  rw [this, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [entry, if_neg hj.ne', max_eq_left hj.le]

/-- A solution of the eigenvector equations is determined by one coordinate. -/
theorem chain {p : ℕ} {θ : ℝ} {X : ℕ → ℝ}
    (h : ∀ i, i < 2 * p + 2 → ∑ j ∈ range (2 * p + 2), entry i j * X j = θ * X i)
    (h0 : θ ≠ -1 → X 0 = 0) (h1 : θ = -1 → X (2 * p + 1) = 0) :
    ∀ j, j < 2 * p + 2 → X j = 0 := by
  have hd : ∀ i, i + 1 < 2 * p + 2 →
      (θ - sgn i) * (X i - X (i + 1)) = 2 * sgn i * ∑ j ∈ range i, X j := by
    intro i hi
    have := entry_diff hi X
    rw [h i (by omega), h (i + 1) hi] at this
    linear_combination this
  have hl : θ * X (2 * p + 1) = sgn (2 * p + 1) * ∑ j ∈ range (2 * p + 1), X j := by
    rw [← h (2 * p + 1) (by omega), ← entry_last]
  have hz : ∀ i, (∀ j, j < i → X j = 0) → ∑ j ∈ range i, X j = 0 := fun i hi =>
    Finset.sum_eq_zero fun j hj => hi j (mem_range.mp hj)
  by_cases hm : θ = -1
  · have hlast := h1 hm
    -- the coordinates below `2 q` vanish for `q ≤ p`
    have hq : ∀ q, q ≤ p → ∀ j, j < 2 * q → X j = 0 := by
      intro q
      induction q with
      | zero => intro _ j hj; omega
      | succ q ih =>
        intro hqp
        have hi := ih (by omega)
        have hs := hd (2 * q + 1) (by omega)
        rw [sgn_odd ⟨q, rfl⟩, hm, sub_self, zero_mul, sum_range_succ, hz _ hi] at hs
        have hx : X (2 * q) = 0 := by linarith
        have ht := hd (2 * q) (by omega)
        rw [hz _ hi, hm, sgn_even ⟨q, by ring⟩, hx] at ht
        have hy : X (2 * q + 1) = 0 := by linarith
        intro j hj
        rcases Nat.lt_or_ge j (2 * q) with hj' | hj'
        · exact hi j hj'
        · rcases Nat.lt_or_ge j (2 * q + 1) with hj'' | hj''
          · obtain rfl : j = 2 * q := by omega
            exact hx
          · obtain rfl : j = 2 * q + 1 := by omega
            exact hy
    have hi := hq p le_rfl
    have ht := hd (2 * p) (by omega)
    rw [hz _ hi, hm, sgn_even ⟨p, by ring⟩, hlast] at ht
    intro j hj
    rcases Nat.lt_or_ge j (2 * p) with hj' | hj'
    · exact hi j hj'
    · rcases Nat.lt_or_ge j (2 * p + 1) with hj'' | hj''
      · obtain rfl : j = 2 * p := by omega
        linarith
      · obtain rfl : j = 2 * p + 1 := by omega
        exact hlast
  · have hx0 := h0 hm
    by_cases ho : θ = 1
    · have hq : ∀ q, q ≤ p → ∀ j, j < 2 * q + 1 → X j = 0 := by
        intro q
        induction q with
        | zero =>
          intro _ j hj
          obtain rfl : j = 0 := by omega
          exact hx0
        | succ q ih =>
          intro hqp
          have hi := ih (by omega)
          have hs := hd (2 * q + 2) (by omega)
          rw [sgn_even ⟨q + 1, by ring⟩, ho, sub_self, zero_mul, sum_range_succ,
            hz _ hi] at hs
          have hx : X (2 * q + 1) = 0 := by linarith
          have ht := hd (2 * q + 1) (by omega)
          rw [hz _ hi, ho, sgn_odd ⟨q, rfl⟩, hx] at ht
          have hy : X (2 * q + 2) = 0 := by linarith
          intro j hj
          rcases Nat.lt_or_ge j (2 * q + 1) with hj' | hj'
          · exact hi j hj'
          · rcases Nat.lt_or_ge j (2 * q + 2) with hj'' | hj''
            · obtain rfl : j = 2 * q + 1 := by omega
              exact hx
            · obtain rfl : j = 2 * q + 2 := by omega
              exact hy
      have hi := hq p le_rfl
      rw [hz _ hi, ho, one_mul, mul_zero] at hl
      intro j hj
      rcases Nat.lt_or_ge j (2 * p + 1) with hj' | hj'
      · exact hi j hj'
      · obtain rfl : j = 2 * p + 1 := by omega
        exact hl
    · have hne : ∀ i, θ - sgn i ≠ 0 := by
        intro i hi
        rcases sgn_cases i with hh | hh <;> rw [hh] at hi
        · exact ho (by linarith)
        · exact hm (by linarith)
      have hq : ∀ q, q < 2 * p + 2 → ∀ j, j < q + 1 → X j = 0 := by
        intro q
        induction q with
        | zero =>
          intro _ j hj
          obtain rfl : j = 0 := by omega
          exact hx0
        | succ q ih =>
          intro hqp j hj
          have hi := ih (by omega)
          rcases Nat.lt_or_ge j (q + 1) with hj' | hj'
          · exact hi j hj'
          · obtain rfl : j = q + 1 := by omega
            have hs := hd q hqp
            rw [hz q fun j hj => hi j (by omega), mul_zero] at hs
            have := (mul_eq_zero.mp hs).resolve_left (hne q)
            rw [hi q (by omega)] at this
            linarith
      exact fun j hj => hq j hj j (by omega)

end SeidelVolumeSampling
