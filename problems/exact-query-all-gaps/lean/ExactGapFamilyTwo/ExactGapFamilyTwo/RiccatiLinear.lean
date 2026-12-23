import ExactGapFamilyTwo.RiccatiStrip

/-!
# The recursion of `R` as a linear three-term recurrence

`next d m` is a Möbius map of `γ`: `next d m γ = ((a - b) γ + b)/(1 - γ)` with
`a = m²(m - 2)²/(m² - d²)²` and `b = d⁴/(m² - d²)²`. Writing `γ = 1 - Q'/Q` turns the chain into the
linear recurrence `Q'' = (1 + a - b) Q' - a Q` (`next_mobius`), and the chain stays in `[0, 1)`
exactly while `Q` stays positive.

* `R_linear`, `U_linear`: a solution `Q` of the recurrence, positive on `0, …, i + 1`, with
  `Q 1 ≤ Q 0`, carries `R(m₀, 1 - Q 1/Q 0, T₀)` (and `U(m₀, T₀ + 1)`) to `m₀ + 2i`.
* `column_linear`: the promise problems for `2 ≤ j ≤ j₀`, the `γ = 0` promise at `m₀ = d + 2j₀`,
  and the positivity of the solution with `Q 0 = Q 1 = 1` on `0, …, N + 1` give
  `U(d + 2j, d + j - 1)` for every `1 ≤ j ≤ j₀ + N`.

No `decide`; `omega` only for sizes and budgets.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The leading coefficient `a` of the Möbius step. -/
noncomputable def mobA (d m : ℝ) : ℝ := m ^ 2 * (m - 2) ^ 2 / (m ^ 2 - d ^ 2) ^ 2

/-- The free coefficient `b` of the Möbius step. -/
noncomputable def mobB (d m : ℝ) : ℝ := d ^ 4 / (m ^ 2 - d ^ 2) ^ 2

/-- **The step in linear coordinates**: `γ = 1 - Q'/Q` goes to `1 - Q''/Q'` with
`Q'' = (1 + a - b) Q' - a Q`. -/
theorem next_mobius {d m Q Q' : ℝ} (hQ : Q ≠ 0) (hQ' : Q' ≠ 0) :
    next d m (1 - Q' / Q) =
      1 - ((1 + mobA d m - mobB d m) * Q' - mobA d m * Q) / Q' := by
  have h1 : 1 - (1 - Q' / Q) = Q' / Q := by ring
  have h2 : (1 - Q' / Q) / (Q' / Q) = (Q - Q') / Q' := by
    rw [div_eq_div_iff (div_ne_zero hQ' hQ) hQ']
    field_simp
  unfold next mobA mobB
  rw [h1, h2]
  by_cases hD : (m ^ 2 - d ^ 2) ^ 2 = 0
  · rw [hD]
    simp only [div_zero]
    rw [show (1 + 0 - 0) * Q' - 0 * Q = Q' by ring, div_self hQ']
    ring
  · field_simp
    ring

/-- **The chain of `R` along a positive solution of the linear recurrence.** -/
theorem R_linear [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) {m0 T0 : ℕ} (hdm : d < m0) (hm2 : 2 < m0) (Q : ℕ → ℝ)
    (hrec : ∀ i, Q (i + 2) =
      (1 + mobA d (m0 + 2 * (i + 1) : ℕ) - mobB d (m0 + 2 * (i + 1) : ℕ)) * Q (i + 1) -
        mobA d (m0 + 2 * (i + 1) : ℕ) * Q i)
    (h01 : Q 1 ≤ Q 0) (hR : R χ f m0 (1 - Q 1 / Q 0) T0) :
    ∀ i : ℕ, (∀ k, k ≤ i + 1 → 0 < Q k) →
      0 ≤ 1 - Q (i + 1) / Q i ∧ R χ f (m0 + 2 * i) (1 - Q (i + 1) / Q i) (T0 + i) := by
  intro i
  induction i with
  | zero =>
    intro hpos
    change 0 ≤ 1 - Q 1 / Q 0 ∧ R χ f m0 (1 - Q 1 / Q 0) T0
    refine ⟨?_, hR⟩
    rw [sub_nonneg, div_le_one (hpos 0 (by omega))]
    exact h01
  | succ i ih =>
    intro hpos
    change 0 ≤ 1 - Q (i + 2) / Q (i + 1) ∧
      R χ f (m0 + 2 * (i + 1)) (1 - Q (i + 2) / Q (i + 1)) (T0 + (i + 1))
    obtain ⟨hγ0, hRi⟩ := ih (fun k hk => hpos k (by omega))
    have hQi := hpos i (by omega)
    have hQi1 := hpos (i + 1) (by omega)
    have hγ1 : 1 - Q (i + 1) / Q i < 1 := by
      have : 0 < Q (i + 1) / Q i := div_pos hQi1 hQi
      linarith
    have hm : m0 + 2 * (i + 1) - 2 = m0 + 2 * i := by omega
    have hR' : R χ f (m0 + 2 * (i + 1) - 2) (1 - Q (i + 1) / Q i) (T0 + i) := by
      rw [hm]
      exact hRi
    have hS := R_succ hχ hf (m := m0 + 2 * (i + 1)) (by omega) (by omega) hγ0 hγ1 hR'
    have hmob := next_mobius (d := (d : ℝ)) (m := ((m0 + 2 * (i + 1) : ℕ) : ℝ)) hQi.ne' hQi1.ne'
    rw [← hrec i] at hmob
    rw [hmob] at hS
    refine ⟨?_, ?_⟩
    · rw [← hmob]
      exact next_nonneg hγ0 hγ1
    · have e : T0 + i + 1 = T0 + (i + 1) := by omega
      rw [e] at hS
      exact hS

/-- **The main routine along a positive solution of the linear recurrence.** -/
theorem U_linear [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) {m0 T0 : ℕ} (hdm : d < m0) (hm2 : 2 < m0) (Q : ℕ → ℝ)
    (hrec : ∀ i, Q (i + 2) =
      (1 + mobA d (m0 + 2 * (i + 1) : ℕ) - mobB d (m0 + 2 * (i + 1) : ℕ)) * Q (i + 1) -
        mobA d (m0 + 2 * (i + 1) : ℕ) * Q i)
    (h01 : Q 1 ≤ Q 0) (hR : R χ f m0 (1 - Q 1 / Q 0) T0) (hU : U χ f m0 (T0 + 1)) :
    ∀ i : ℕ, (∀ k, k ≤ i + 1 → 0 < Q k) → U χ f (m0 + 2 * i) (T0 + 1 + i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact hU
  | succ i ih =>
    intro hpos
    obtain ⟨_, hRi⟩ := R_linear hχ hf hdm hm2 Q hrec h01 hR (i + 1) hpos
    have hQi := hpos (i + 1) (by omega)
    have hQi2 := hpos (i + 2) (by omega)
    have hγ1 : 1 - Q (i + 1 + 1) / Q (i + 1) ≤ 1 := by
      have : 0 < Q (i + 1 + 1) / Q (i + 1) := div_pos hQi2 hQi
      linarith
    have hm : m0 + 2 * (i + 1) - 2 = m0 + 2 * i := by omega
    have hU' : U χ f (m0 + 2 * (i + 1) - 2) (T0 + 1 + i) := by
      rw [hm]
      exact ih (fun k hk => hpos k (by omega))
    have e : T0 + (i + 1) = T0 + 1 + i := by omega
    rw [e] at hRi
    have e3 : T0 + 1 + (i + 1) = T0 + 1 + i + 1 := by omega
    rw [e3]
    exact U_succ hχ (by omega) hγ1 hRi hU'

/-- **The column from the `γ = 0` promise and the positivity of the linear recurrence.** -/
theorem column_linear [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hf : IsUnb χ f d) (hd : 2 ≤ d) {j0 : ℕ} (hj0 : 2 ≤ j0)
    (hP : ∀ j, 2 ≤ j → j ≤ j0 → ∃ b, 1 ≤ b ∧ b ≤ d + 2 * j ∧ Prom χ f d j b)
    (hZ : Prom χ f d j0 (d + 2 * j0)) (Q : ℕ → ℝ) (hQ0 : Q 0 = 1) (hQ1 : Q 1 = 1)
    (hrec : ∀ i, Q (i + 2) =
      (1 + mobA d (d + 2 * j0 + 2 * (i + 1) : ℕ) - mobB d (d + 2 * j0 + 2 * (i + 1) : ℕ)) *
          Q (i + 1) -
        mobA d (d + 2 * j0 + 2 * (i + 1) : ℕ) * Q i)
    (N : ℕ) (hpos : ∀ k, k ≤ N + 1 → 0 < Q k) :
    ∀ j, 1 ≤ j → j ≤ j0 + N → U χ f (d + 2 * j) (d + j - 1) := by
  classical
  intro j hj hjN
  have hcol := column_of_prom_le hχ hd hf hP
  by_cases hjj : j ≤ j0
  · exact hcol j hj hjj
  · have hR0 : R χ f (d + 2 * j0) 0 (d + j0 - 2) := (R_zero_iff_prom rfl).2 hZ
    have hR1 : R χ f (d + 2 * j0) (1 - Q 1 / Q 0) (d + j0 - 2) := by
      rw [hQ0, hQ1, div_one, sub_self]
      exact hR0
    have hU0 : U χ f (d + 2 * j0) (d + j0 - 2 + 1) := by
      have e : d + j0 - 2 + 1 = d + j0 - 1 := by omega
      rw [e]
      exact hcol j0 (by omega) le_rfl
    obtain ⟨i, rfl⟩ : ∃ i, j = j0 + i := ⟨j - j0, by omega⟩
    have h := U_linear hχ hf (m0 := d + 2 * j0) (T0 := d + j0 - 2) (by omega) (by omega) Q hrec
      (le_of_eq (by rw [hQ0, hQ1])) hR1 hU0 i (fun k hk => hpos k (by omega))
    have e1 : d + 2 * j0 + 2 * i = d + 2 * (j0 + i) := by ring
    have e2 : d + j0 - 2 + 1 + i = d + (j0 + i) - 1 := by omega
    rw [e1, e2] at h
    exact h

end ExactGapFamilyTwo
