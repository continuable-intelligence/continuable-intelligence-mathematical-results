import ExactGapFamilyTwo.LawBlock

/-!
# The separatrix of the recursion of `R`

`R_succ` sends `γ` at `m - 2` to `next d m γ` at `m`. In the scaling `z = d²/m`, `γ = h/d²` the
recursion tends to a Riccati equation whose solution through `h = 0` at `m = d²/2` is
`h = z (2 - z)` (the case `a = 0`), that is

`sep d m = (2m - d²)/m²` (the separatrix).

The discrete step keeps the chain below it: with `Q = d²`, `t = m - Q/2`, the inequality
`next d m (sep d (m - 2)) ≤ sep d m` is, after clearing the positive denominators, the polynomial
`8t³(Q² - t²) + 4t³Q² + 16t⁴ + 4t²Q²(2Q - 7) + 16tQ² + Q³(t(3Q/2 - 12) - Q) ≥ 0` (`sep_num`),
whose six terms are nonnegative for `2 ≤ t ≤ Q`, `Q ≥ 16` (`sep_num_nonneg`).

* `riccati_step`: `4 ≤ d`, `d² + 4 ≤ 2m ≤ 3d²`, `γ ≤ sep d (m - 2)` give `next d m γ ≤ sep d m`.
* `R_sep`, `U_sep`: from one base `R(m₀, γ₀, T₀)` with `d² ≤ 2m₀`, `0 ≤ γ₀ ≤ sep d m₀` the chain
  stays under the separatrix up to `2m ≤ 3d²`, and with `U(m₀, T₀ + 1)` the main routine follows.
* `column_sep`: for `d ≥ 4` the promise problems `PROM(d, j, b_j)` for `2 ≤ j ≤ j₀` and the
  `γ = 0` promise `PROM(d, j₀, m₀)` at a size `m₀ = d + 2j₀ ≥ d²/2` give `U(d + 2j, d + j - 1)` for
  every `j ≥ 1` with `2(d + 2j) ≤ 3d²`: the strip `d²/2 ≤ m ≤ 3d²/2` needs no base of its own.

No `decide`; `omega` and `linarith` only for sizes and budgets.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- **The separatrix** `(2m - d²)/m²` of the recursion `next`. -/
noncomputable def sep (d m : ℝ) : ℝ := (2 * m - d ^ 2) / m ^ 2

/-- The numerator identity of the step under the separatrix (`M = t + Q/2`). -/
theorem sep_num (t Q : ℝ) :
    (2 * (t + Q / 2) - Q) * ((t + Q / 2) ^ 2 - Q) ^ 2 *
        ((t + Q / 2) ^ 2 - 6 * (t + Q / 2) + 8 + Q) -
      (t + Q / 2) ^ 4 * (t + Q / 2 - 2) ^ 2 * (2 * (t + Q / 2 - 2) - Q) -
      Q ^ 2 * (t + Q / 2) ^ 2 * ((t + Q / 2) ^ 2 - 6 * (t + Q / 2) + 8 + Q) =
    8 * t ^ 3 * (Q ^ 2 - t ^ 2) + 4 * t ^ 3 * Q ^ 2 + 16 * t ^ 4 +
      4 * t ^ 2 * Q ^ 2 * (2 * Q - 7) + 16 * t * Q ^ 2 + Q ^ 3 * (t * (3 / 2 * Q - 12) - Q) := by
  ring

/-- The six terms of `sep_num` are nonnegative for `2 ≤ t ≤ Q`, `16 ≤ Q`. -/
theorem sep_num_nonneg {t Q : ℝ} (ht : 2 ≤ t) (htQ : t ≤ Q) (hQ : 16 ≤ Q) :
    0 ≤ 8 * t ^ 3 * (Q ^ 2 - t ^ 2) + 4 * t ^ 3 * Q ^ 2 + 16 * t ^ 4 +
      4 * t ^ 2 * Q ^ 2 * (2 * Q - 7) + 16 * t * Q ^ 2 + Q ^ 3 * (t * (3 / 2 * Q - 12) - Q) := by
  have ht0 : 0 ≤ t := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : 0 ≤ Q ^ 2 - t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 htQ) (add_nonneg hQ0 ht0)]
  have h2 : 0 ≤ 2 * Q - 7 := by linarith
  have h3 : 0 ≤ t * (3 / 2 * Q - 12) - Q := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (show (0 : ℝ) ≤ 3 / 2 * Q - 12 by linarith)]
  have t3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have a1 : 0 ≤ 8 * t ^ 3 * (Q ^ 2 - t ^ 2) := mul_nonneg (by positivity) h1
  have a2 : 0 ≤ 4 * t ^ 3 * Q ^ 2 := by positivity
  have a3 : 0 ≤ 16 * t ^ 4 := by positivity
  have a4 : 0 ≤ 4 * t ^ 2 * Q ^ 2 * (2 * Q - 7) := mul_nonneg (by positivity) h2
  have a5 : 0 ≤ 16 * t * Q ^ 2 := by positivity
  have a6 : 0 ≤ Q ^ 3 * (t * (3 / 2 * Q - 12) - Q) := mul_nonneg (pow_nonneg hQ0 3) h3
  linarith

/-- The separatrix stays below `1`. -/
theorem sep_lt_one {d x : ℝ} (hd : 4 ≤ d ^ 2) (hx : 0 < x) : sep d x < 1 := by
  unfold sep
  rw [div_lt_one (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

/-- `next` is nonnegative on `[0, 1)`. -/
theorem next_nonneg {d m γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : 0 ≤ next d m γ := by
  unfold next
  have hg : 0 ≤ γ / (1 - γ) := div_nonneg h0 (by linarith)
  exact div_nonneg (add_nonneg (mul_nonneg (by positivity) hg) (by positivity)) (by positivity)

/-- **One step under the separatrix** (`d ≥ 4`, `d² + 4 ≤ 2m ≤ 3d²`). -/
theorem riccati_step {d m : ℕ} (hd : 4 ≤ d) (hlo : d ^ 2 + 4 ≤ 2 * m) (hhi : 2 * m ≤ 3 * d ^ 2)
    {γ : ℝ} (hγ : γ ≤ sep d ((m : ℝ) - 2)) : next d m γ ≤ sep d m := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hQ16 : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hlo' : (d : ℝ) ^ 2 + 4 ≤ 2 * (m : ℝ) := by exact_mod_cast hlo
  have hhi' : 2 * (m : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by exact_mod_cast hhi
  unfold next sep at *
  rw [show (d : ℝ) ^ 4 = ((d : ℝ) ^ 2) ^ 2 by ring]
  generalize (m : ℝ) = M at *
  generalize (d : ℝ) ^ 2 = Q at *
  obtain ⟨t, ht⟩ : ∃ t, t = M - Q / 2 := ⟨_, rfl⟩
  have hMt : t + Q / 2 = M := by
    rw [ht]
    ring
  have ht2 : 2 ≤ t := by linarith
  have htQ : t ≤ Q := by linarith
  have hM2 : 0 < (M - 2) ^ 2 := pow_pos (by linarith) 2
  have hE : 0 < M ^ 2 - 6 * M + 8 + Q := by nlinarith
  have hMsq : 0 < M ^ 2 := pow_pos (by linarith) 2
  have hden : 0 < (M ^ 2 - Q) ^ 2 := pow_pos (by nlinarith) 2
  have hγ' : γ * (M - 2) ^ 2 ≤ 2 * (M - 2) - Q := (le_div_iff₀ hM2).1 hγ
  have hγ1 : γ < 1 := by
    by_contra h
    have h' : 1 ≤ γ := not_lt.1 h
    nlinarith [mul_le_mul_of_nonneg_right h' (le_of_lt hM2)]
  obtain ⟨G, hG⟩ : ∃ G, G = (2 * (M - 2) - Q) / (M ^ 2 - 6 * M + 8 + Q) := ⟨_, rfl⟩
  have hGE : G * (M ^ 2 - 6 * M + 8 + Q) = 2 * (M - 2) - Q := by
    rw [hG]
    exact div_mul_cancel₀ _ (ne_of_gt hE)
  have hg : γ / (1 - γ) ≤ G := by
    rw [hG, div_le_div_iff₀ (by linarith) hE]
    nlinarith [hγ']
  have hnum := sep_num t Q
  rw [hMt] at hnum
  have hN := sep_num_nonneg ht2 htQ hQ16
  rw [← hnum] at hN
  have hX : 0 ≤ (2 * M - Q) * (M ^ 2 - Q) ^ 2 - (M ^ 2 * (M - 2) ^ 2 * G + Q ^ 2) * M ^ 2 := by
    have hEX : (M ^ 2 - 6 * M + 8 + Q) *
        ((2 * M - Q) * (M ^ 2 - Q) ^ 2 - (M ^ 2 * (M - 2) ^ 2 * G + Q ^ 2) * M ^ 2) =
        (2 * M - Q) * (M ^ 2 - Q) ^ 2 * (M ^ 2 - 6 * M + 8 + Q) -
          M ^ 4 * (M - 2) ^ 2 * (2 * (M - 2) - Q) -
          Q ^ 2 * M ^ 2 * (M ^ 2 - 6 * M + 8 + Q) := by
      linear_combination (-(M ^ 4 * (M - 2) ^ 2)) * hGE
    nlinarith [hEX, hN, hE]
  rw [div_le_div_iff₀ hden hMsq]
  have hw : 0 ≤ M ^ 2 * (M - 2) ^ 2 * M ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hg hw]

/-- **The chain of `R` under the separatrix** from one base `R(m₀, γ₀, T₀)`. -/
theorem R_sep [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) (hd : 4 ≤ d) {m0 T0 : ℕ} (hm0 : d ^ 2 ≤ 2 * m0) {γ0 : ℝ}
    (h0 : 0 ≤ γ0) (hs0 : γ0 ≤ sep d m0) (hR : R χ f m0 γ0 T0) :
    ∀ i : ℕ, 2 * (m0 + 2 * i) ≤ 3 * d ^ 2 →
      ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ sep d ((m0 + 2 * i : ℕ) : ℝ) ∧ R χ f (m0 + 2 * i) γ (T0 + i) := by
  have hd1 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have h4d : 4 * d ≤ d ^ 2 := by nlinarith
  have hdm : 2 * d ≤ m0 := by linarith
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨γ0, h0, by simpa using hs0, by simpa using hR⟩
  | succ i ih =>
    intro hi
    obtain ⟨γ, hγ0, hγs, hRi⟩ := ih (by linarith)
    have hm : m0 + 2 * (i + 1) - 2 = m0 + 2 * i := by omega
    have hpos : (0 : ℝ) < ((m0 + 2 * i : ℕ) : ℝ) := by
      have : 0 < m0 + 2 * i := by omega
      exact_mod_cast this
    have hγ1 : γ < 1 := lt_of_le_of_lt hγs (sep_lt_one hd1 hpos)
    have hcast : (((m0 + 2 * (i + 1) : ℕ) : ℝ) - 2) = ((m0 + 2 * i : ℕ) : ℝ) := by
      push_cast
      ring
    refine ⟨next d ((m0 + 2 * (i + 1) : ℕ) : ℝ) γ, next_nonneg hγ0 hγ1, ?_, ?_⟩
    · refine riccati_step hd (by linarith) hi ?_
      rw [hcast]
      exact hγs
    · have hR' : R χ f (m0 + 2 * (i + 1) - 2) γ (T0 + i) := by
        rw [hm]
        exact hRi
      exact R_succ hχ hf (by omega) (by omega) hγ0 hγ1 hR'

/-- **The main routine along the separatrix**: with `U(m₀, T₀ + 1)` as well. -/
theorem U_sep [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) (hd : 4 ≤ d) {m0 T0 : ℕ} (hm0 : d ^ 2 ≤ 2 * m0) {γ0 : ℝ}
    (h0 : 0 ≤ γ0) (hs0 : γ0 ≤ sep d m0) (hR : R χ f m0 γ0 T0) (hU : U χ f m0 (T0 + 1)) :
    ∀ i : ℕ, 2 * (m0 + 2 * i) ≤ 3 * d ^ 2 → U χ f (m0 + 2 * i) (T0 + 1 + i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa using hU
  | succ i ih =>
    intro hi
    obtain ⟨γ, _, hγs, hRi⟩ := R_sep hχ hf hd hm0 h0 hs0 hR (i + 1) hi
    have hd1 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hpos : (0 : ℝ) < ((m0 + 2 * (i + 1) : ℕ) : ℝ) := by
      have : 0 < m0 + 2 * (i + 1) := by omega
      exact_mod_cast this
    have hγ1 : γ ≤ 1 := le_of_lt (lt_of_le_of_lt hγs (sep_lt_one hd1 hpos))
    have hm : m0 + 2 * (i + 1) - 2 = m0 + 2 * i := by omega
    have hU' : U χ f (m0 + 2 * (i + 1) - 2) (T0 + 1 + i) := by
      rw [hm]
      exact ih (by linarith)
    have e : T0 + (i + 1) = T0 + 1 + i := by omega
    rw [e] at hRi
    exact U_succ hχ (by omega) hγ1 hRi hU'

/-- The column of promise problems up to a bound `J` (the block step by induction on `j ≤ J`). -/
theorem column_of_prom_le [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d J : ℕ}
    (hd : 2 ≤ d) (hf : IsUnb χ f d)
    (hP : ∀ j, 2 ≤ j → j ≤ J → ∃ b, 1 ≤ b ∧ b ≤ d + 2 * j ∧ Prom χ f d j b) :
    ∀ j, 1 ≤ j → j ≤ J → U χ f (d + 2 * j) (d + j - 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    have h1 := U_minority_all hχ hd hf
    have e1 : d + 2 * 1 = d + 2 := by omega
    have e2 : d + 1 - 1 = d := by omega
    rw [e1, e2]
    exact h1
  | succ j hj ih =>
    intro hjJ
    obtain ⟨b, hb1, hbm, hPb⟩ := hP (j + 1) (by omega) hjJ
    have e1 : d + 2 * (j + 1) - 2 = d + 2 * j := by omega
    have e2 : d + (j + 1) - 2 = d + j - 1 := by omega
    have hU : U χ f (d + 2 * (j + 1) - 2) (d + (j + 1) - 2) := by
      rw [e1, e2]
      exact ih (by omega)
    exact U_of_baseYb hχ hb1 hbm (by omega) hU (baseYb_iff_prom.2 hPb)

/-- **The strip from the `γ = 0` promise at the onset** (`d ≥ 4`): promise problems for
`2 ≤ j ≤ j₀` and `PROM(d, j₀, m₀)` with `m₀ = d + 2j₀ ≥ d²/2` give the main routine
`U(d + 2j, d + j - 1)` for every `j ≥ 1` with `2(d + 2j) ≤ 3d²`. -/
theorem column_sep [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) (hd : 4 ≤ d) {j0 : ℕ} (hj0 : 2 ≤ j0)
    (hm0 : d ^ 2 ≤ 2 * (d + 2 * j0))
    (hP : ∀ j, 2 ≤ j → j ≤ j0 → ∃ b, 1 ≤ b ∧ b ≤ d + 2 * j ∧ Prom χ f d j b)
    (hZ : Prom χ f d j0 (d + 2 * j0)) :
    ∀ j, 1 ≤ j → 2 * (d + 2 * j) ≤ 3 * d ^ 2 → U χ f (d + 2 * j) (d + j - 1) := by
  classical
  intro j hj hjm
  have hcol := column_of_prom_le hχ (by omega) hf hP
  by_cases hjj : j ≤ j0
  · exact hcol j hj hjj
  · have hR0 : R χ f (d + 2 * j0) 0 (d + j0 - 2) := (R_zero_iff_prom rfl).2 hZ
    have hU0 : U χ f (d + 2 * j0) (d + j0 - 2 + 1) := by
      have e : d + j0 - 2 + 1 = d + j0 - 1 := by omega
      rw [e]
      exact hcol j0 (by omega) le_rfl
    have hs0 : (0 : ℝ) ≤ sep d ((d + 2 * j0 : ℕ) : ℝ) := by
      unfold sep
      have h2 : ((d : ℝ)) ^ 2 ≤ 2 * ((d + 2 * j0 : ℕ) : ℝ) := by exact_mod_cast hm0
      exact div_nonneg (by linarith) (by positivity)
    obtain ⟨i, rfl⟩ : ∃ i, j = j0 + i := ⟨j - j0, by omega⟩
    have h := U_sep hχ hf hd hm0 le_rfl hs0 hR0 hU0 i (by
      have e : d + 2 * j0 + 2 * i = d + 2 * (j0 + i) := by ring
      rw [e]
      exact hjm)
    have e1 : d + 2 * j0 + 2 * i = d + 2 * (j0 + i) := by ring
    have e2 : d + j0 - 2 + 1 + i = d + (j0 + i) - 1 := by omega
    rw [e1, e2] at h
    exact h

end ExactGapFamilyTwo
