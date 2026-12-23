import ZarembaSeven.OddRow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The growth law of the gcd defect.

The gcd defect of a name is `g U = gcd (s (X 1 U) * s (Y 1 U)) (s U)` (`gDefect`). A bound on the
defect is `QK C`: `g U ≤ C` along every odd word. This module proves the law that ties the defect of a
child to its parent, for every base `r > 0` at once (in particular the primes `r = 2` and
`r = 3`).

* `defect_growth_core` (integers): if `GcdClosed (s_U; s_P, s_Q)`, the odd height window
  `13 s_P s_Q ≤ 294 s_U` holds, `s_U = r ^ a o` with `r ∤ o`, `r ^ j ∣ s_P` and `r ^ j ∤ s_U`, then
  `a < j`, `r ^ a ∥ s_Q`, `13 r ^ j ≤ 294 o` and `13 s_P r ^ a ≤ 294 s_U`.
* `defect_growth_left`, `defect_growth_right`: the same at every name of a lettered binary carried
  system, for the odd halves `X 1 U` and `Y 1 U` (inputs: `odd_row_data`).
* `gDefect`, `defect_potential_left`, `defect_potential_right`: if `r ^ j` divides the defect of a
  child and not the defect of the parent `U`, then `13 r ^ j ≤ 294 o` with `o` the `r`-free part of
  `s U`, and the child's cofactor obeys `13 s_child r ^ a ≤ 294 s_U`. So a growth of the `r`-part
  of the defect is paid by the `r`-free part of the parent's cofactor.
* `gDefect_le`, `qk_of_bound`: `g U ≤ s U`, so a bound on the cofactors (the cofactor bound) bounds the defect
  (`QK`).

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (Growth law of a gcd-closed triple under the odd height window) If the `r`-part of the child
cofactor `s_P` reaches `r ^ j` while `r ^ j ∤ s_U`, with `s_U = r ^ a o`, `r ∤ o`, then
`a < j`, the sibling carries exactly `r ^ a`, and `13 r ^ j ≤ 294 o`, `13 s_P r ^ a ≤ 294 s_U`. -/
theorem defect_growth_core {r sU sP sQ o : ℤ} {a j : ℕ} (hr0 : 0 < r)
    (hP : 0 < sP) (hQ : 0 < sQ) (hU : sU = r ^ a * o) (hro : ¬ r ∣ o)
    (hG : GcdClosed sU sP sQ) (hwin : 13 * (sP * sQ) ≤ 294 * sU)
    (hj : r ^ j ∣ sP) (hnj : ¬ r ^ j ∣ sU) :
    a < j ∧ r ^ a ∣ sQ ∧ ¬ r ^ (a + 1) ∣ sQ ∧ 13 * r ^ j ≤ 294 * o ∧
      13 * sP * r ^ a ≤ 294 * sU := by
  have ha : a < j := by
    by_contra h
    exact hnj ((pow_dvd_pow r (Nat.le_of_not_lt h)).trans ⟨o, hU⟩)
  have hpa : (0 : ℤ) < r ^ a := pow_pos hr0 a
  have haQ : r ^ a ∣ sQ := (hG (r ^ a)).1 ⟨o, hU⟩ ((pow_dvd_pow r ha.le).trans hj)
  have hna : ¬ r ^ (a + 1) ∣ sQ := by
    intro h
    have hU' : r ^ (a + 1) ∣ sU := (hG _).2.2 ((pow_dvd_pow r ha).trans hj) h
    rw [hU, pow_succ] at hU'
    exact hro ((mul_dvd_mul_iff_left hpa.ne').1 hU')
  obtain ⟨t, ht⟩ := haQ
  have ht0 : 0 < t := by
    rw [ht] at hQ
    exact pos_of_mul_pos_right hQ hpa.le
  have hjP : r ^ j ≤ sP := Int.le_of_dvd hP hj
  have hw : r ^ a * (13 * sP * t) ≤ r ^ a * (294 * o) := by
    rw [ht, hU] at hwin
    linarith
  have hw' : 13 * sP * t ≤ 294 * o := le_of_mul_le_mul_left hw hpa
  refine ⟨ha, ⟨t, ht⟩, hna, ?_, ?_⟩
  · nlinarith
  · have e : 13 * (sP * (r ^ a * t)) = 13 * sP * r ^ a * t := by ring
    have h1 : 13 * sP * r ^ a * 1 ≤ 13 * sP * r ^ a * t :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [ht, e] at hwin
    linarith

/-- (Growth law at the left odd half) At every name `U` of a lettered binary carried system, if
`r ^ j ∣ s (X 1 U)` and `r ^ j ∤ s U` with `s U = r ^ a o`, `r ∤ o`, then `a < j`,
`r ^ a ∥ s (Y 1 U)`, `13 r ^ j ≤ 294 o` and `13 s (X 1 U) r ^ a ≤ 294 s U`. -/
theorem defect_growth_left {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (U : ι)
    {r o : ℤ} {a j : ℕ} (hr0 : 0 < r) (hU : s U = r ^ a * o) (hro : ¬ r ∣ o)
    (hj : r ^ j ∣ s (X 1 U)) (hnj : ¬ r ^ j ∣ s U) :
    a < j ∧ r ^ a ∣ s (Y 1 U) ∧ ¬ r ^ (a + 1) ∣ s (Y 1 U) ∧ 13 * r ^ j ≤ 294 * o ∧
      13 * s (X 1 U) * r ^ a ≤ 294 * s U := by
  obtain ⟨hwin, -, hG⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends U
  exact defect_growth_core hr0 (hs _) (hs _) hU hro hG hwin hj hnj

/-- (Growth law at the right odd half) The mirror of `defect_growth_left` at `Y 1 U`. -/
theorem defect_growth_right {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (U : ι)
    {r o : ℤ} {a j : ℕ} (hr0 : 0 < r) (hU : s U = r ^ a * o) (hro : ¬ r ∣ o)
    (hj : r ^ j ∣ s (Y 1 U)) (hnj : ¬ r ^ j ∣ s U) :
    a < j ∧ r ^ a ∣ s (X 1 U) ∧ ¬ r ^ (a + 1) ∣ s (X 1 U) ∧ 13 * r ^ j ≤ 294 * o ∧
      13 * s (Y 1 U) * r ^ a ≤ 294 * s U := by
  obtain ⟨hwin, -, hG⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends U
  rw [mul_comm (s (X 1 U))] at hwin
  exact defect_growth_core hr0 (hs _) (hs _) hU hro hG.swap hwin hj hnj

/-- The gcd defect of a name: `gcd (s (X 1 U) * s (Y 1 U)) (s U)`, the `g U` of the defect
bound `QK`. -/
def gDefect {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) : ℤ :=
  (Int.gcd (s (X 1 U) * s (Y 1 U)) (s U) : ℤ)

/-- A divisor of the defect of a name divides its cofactor. -/
theorem dvd_of_dvd_gDefect {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) {d : ℤ}
    (h : d ∣ gDefect s X Y U) : d ∣ s U := by
  unfold gDefect at h
  exact h.trans (Int.gcd_dvd_right _ _)

/-- If `d` divides the cofactor of the left odd half and `s U`, it divides the defect of `U`. -/
theorem dvd_gDefect_of_left {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) {d : ℤ}
    (hP : d ∣ s (X 1 U)) (hU : d ∣ s U) : d ∣ gDefect s X Y U := by
  unfold gDefect
  exact Int.dvd_coe_gcd (hP.mul_right _) hU

/-- If `d` divides the cofactor of the right odd half and `s U`, it divides the defect of `U`. -/
theorem dvd_gDefect_of_right {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) {d : ℤ}
    (hQ : d ∣ s (Y 1 U)) (hU : d ∣ s U) : d ∣ gDefect s X Y U := by
  unfold gDefect
  exact Int.dvd_coe_gcd (hQ.mul_left _) hU

/-- (Potential law of the defect, left child) If `r ^ j` divides the defect of `X 1 U` and not the
defect of `U`, with `s U = r ^ a o`, `r ∤ o`, then `a < j`, `13 r ^ j ≤ 294 o` and
`13 s (X 1 U) r ^ a ≤ 294 s U`: a growth of the `r`-part of the defect is paid by the `r`-free
part of the parent's cofactor. -/
theorem defect_potential_left {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (U : ι)
    {r o : ℤ} {a j : ℕ} (hr0 : 0 < r) (hU : s U = r ^ a * o) (hro : ¬ r ∣ o)
    (hj : r ^ j ∣ gDefect s X Y (X 1 U)) (hnj : ¬ r ^ j ∣ gDefect s X Y U) :
    a < j ∧ 13 * r ^ j ≤ 294 * o ∧ 13 * s (X 1 U) * r ^ a ≤ 294 * s U := by
  have hjP := dvd_of_dvd_gDefect s X Y _ hj
  have hnU : ¬ r ^ j ∣ s U := fun h => hnj (dvd_gDefect_of_left s X Y U hjP h)
  obtain ⟨h1, -, -, h4, h5⟩ :=
    defect_growth_left N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends U hr0 hU hro hjP hnU
  exact ⟨h1, h4, h5⟩

/-- (Potential law of the defect, right child) The mirror of `defect_potential_left` at
`Y 1 U`. -/
theorem defect_potential_right {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (U : ι)
    {r o : ℤ} {a j : ℕ} (hr0 : 0 < r) (hU : s U = r ^ a * o) (hro : ¬ r ∣ o)
    (hj : r ^ j ∣ gDefect s X Y (Y 1 U)) (hnj : ¬ r ^ j ∣ gDefect s X Y U) :
    a < j ∧ 13 * r ^ j ≤ 294 * o ∧ 13 * s (Y 1 U) * r ^ a ≤ 294 * s U := by
  have hjQ := dvd_of_dvd_gDefect s X Y _ hj
  have hnU : ¬ r ^ j ∣ s U := fun h => hnj (dvd_gDefect_of_right s X Y U hjQ h)
  obtain ⟨h1, -, -, h4, h5⟩ :=
    defect_growth_right N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends U hr0 hU hro hjQ hnU
  exact ⟨h1, h4, h5⟩

/-- The defect of a name is at most its cofactor. -/
theorem gDefect_le {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) (hU : 0 < s U) :
    gDefect s X Y U ≤ s U :=
  Int.le_of_dvd hU (dvd_of_dvd_gDefect s X Y U dvd_rfl)

/-- (QK from a size bound) On any set of names where the cofactors are bounded by `B`, the defect
is bounded by `B`: the cofactor bound (`Reach = OddReach X Y star`) gives QK B. The converse holds at the
level of the rows, so `QK C` and the cofactor bound have the same row-level obstruction objects. -/
theorem qk_of_bound {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (Reach : ι → Prop) (B : ℤ)
    (hs : ∀ U, 0 < s U) (hB : ∀ U, Reach U → s U ≤ B) :
    ∀ U, Reach U → gDefect s X Y U ≤ B :=
  fun U hU => (gDefect_le s X Y U (hs U)).trans (hB U hU)

end ZarembaSeven
