import RootLines.Statement

/-! # Signed tournaments

For every ordered pair `(i, j)` of distinct indices there are numbers `x i j ∈ {-1, 0, 1}`; for
every pair exactly one of `x i j` and `x j i` is not zero.
-/

set_option autoImplicit false

namespace RootLines

variable {k : ℕ}

/-- A signed tournament. -/
structure IsTour (x : Fin k → Fin k → ℤ) : Prop where
  diag : ∀ i, x i i = 0
  pair : ∀ i j, i ≠ j → (x i j = 1 ∧ x j i = 0) ∨ (x i j = -1 ∧ x j i = 0) ∨
    (x i j = 0 ∧ x j i = 1) ∨ (x i j = 0 ∧ x j i = -1)

/-- Twice the number of points that `i` has in common for `x` and `y` at the pair `(i, j)`. -/
def tt (x y : Fin k → Fin k → ℤ) (i j : Fin k) : ℤ := |x i j + y i j|

/-- A draw: the nonzero entries of `x` and `y` are on different sides. -/
def dr (x y : Fin k → Fin k → ℤ) (i j : Fin k) : ℤ := |x i j * y j i| + |x j i * y i j|

/-- A null: the nonzero entries are on the same side with opposite signs; `nl x y i j = 1` if they
are at `(i, j)`. -/
def nl (x y : Fin k → Fin k → ℤ) (i j : Fin k) : ℤ := if x i j * y i j = -1 then 1 else 0

/-- The states of a pair: `(t i j, t j i, d, n i j, n j i, ω i j, ω j i, x y + x y)`. -/
theorem states {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (hy : IsTour y) {i j : Fin k}
    (hij : i ≠ j) :
    (tt x y i j = 2 ∧ tt x y j i = 0 ∧ dr x y i j = 0 ∧ nl x y i j = 0 ∧ nl x y j i = 0 ∧
      x i j - y i j = 0 ∧ x j i - y j i = 0 ∧ x i j * y i j + x j i * y j i = 1) ∨
    (tt x y i j = 0 ∧ tt x y j i = 2 ∧ dr x y i j = 0 ∧ nl x y i j = 0 ∧ nl x y j i = 0 ∧
      x i j - y i j = 0 ∧ x j i - y j i = 0 ∧ x i j * y i j + x j i * y j i = 1) ∨
    (tt x y i j = 1 ∧ tt x y j i = 1 ∧ dr x y i j = 1 ∧ nl x y i j = 0 ∧ nl x y j i = 0 ∧
      (x i j - y i j) % 2 = 1 ∧ (x j i - y j i) % 2 = 1 ∧
        x i j * y i j + x j i * y j i = 0) ∨
    (tt x y i j = 0 ∧ tt x y j i = 0 ∧ dr x y i j = 0 ∧ nl x y i j = 1 ∧ nl x y j i = 0 ∧
      (x i j - y i j = 2 ∨ x i j - y i j = -2) ∧ x j i - y j i = 0 ∧
        x i j * y i j + x j i * y j i = -1) ∨
    (tt x y i j = 0 ∧ tt x y j i = 0 ∧ dr x y i j = 0 ∧ nl x y i j = 0 ∧ nl x y j i = 1 ∧
      x i j - y i j = 0 ∧ (x j i - y j i = 2 ∨ x j i - y j i = -2) ∧
        x i j * y i j + x j i * y j i = -1) := by
  unfold tt dr nl
  rcases hx.pair i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hy.pair i j hij with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> norm_num

/-- The loss of a triple at the vertex `i`: `1` for two draws, `4` for a null and a null or a draw,
in both orders. -/
def phi (x y : Fin k → Fin k → ℤ) (i j l : Fin k) : ℤ :=
  dr x y i j * dr x y i l + 4 * (dr x y i j * (nl x y i l + nl x y l i)) +
    4 * ((nl x y i j + nl x y j i) * dr x y i l) +
    4 * ((nl x y i j + nl x y j i) * (nl x y i l + nl x y l i))

theorem dr_comm (x y : Fin k → Fin k → ℤ) (i j : Fin k) : dr x y i j = dr x y j i := by
  unfold dr
  ring

/-- **Triples.** -/
theorem triple {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (hy : IsTour y) {i j l : Fin k}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    3 * (tt x y i j * tt x y i l + tt x y j l * tt x y j i + tt x y l i * tt x y l j) +
      (phi x y i j l + phi x y j l i + phi x y l i j) ≤ 12 := by
  unfold phi
  rw [dr_comm x y j i, dr_comm x y l i, dr_comm x y l j]
  rcases states hx hy hij with h | h | h | h | h <;>
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := h <;>
    rcases states hx hy hil with h | h | h | h | h <;>
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := h <;>
    rcases states hx hy hjl with h | h | h | h | h <;>
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := h <;>
    rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, c1, c2, c3, c4, c5] <;> norm_num

/-- A triple with two nulls at `i` and a decisive pair is not tight. -/
theorem triple_null {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (hy : IsTour y) {i j l : Fin k}
    (hij : i ≠ j) (hil : i ≠ l) (h1 : nl x y i j = 1) (h2 : nl x y i l = 1)
    (h3 : dr x y j l = 0) (h4 : nl x y j l = 0) (h5 : nl x y l j = 0) :
    3 * (tt x y i j * tt x y i l + tt x y j l * tt x y j i + tt x y l i * tt x y l j) +
      (phi x y i j l + phi x y j l i + phi x y l i j) < 12 := by
  unfold phi
  rw [dr_comm x y j i, dr_comm x y l i, dr_comm x y l j]
  rcases states hx hy hij with h | h | h | h | h <;>
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := h <;> first | omega | skip
  rcases states hx hy hil with h | h | h | h | h <;>
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := h <;> first | omega | skip
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, h3, h4, h5]
  norm_num

/-- What the summation needs from the states of a pair. -/
theorem pair_facts {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (hy : IsTour y) {i j : Fin k}
    (hij : i ≠ j) :
    0 ≤ dr x y i j ∧ dr x y i j * dr x y i j = dr x y i j ∧ 0 ≤ nl x y i j ∧
      dr x y i j * (nl x y i j + nl x y j i) = 0 ∧
      (nl x y i j + nl x y j i) * (nl x y i j + nl x y j i) = nl x y i j + nl x y j i ∧
      tt x y i j * tt x y i j + tt x y j i * tt x y j i =
        4 - 2 * dr x y i j - 4 * (nl x y i j + nl x y j i) ∧
      x i j * y i j + x j i * y j i = 1 - dr x y i j - 2 * (nl x y i j + nl x y j i) ∧
      2 ∣ (x i j - y i j) - dr x y i j ∧
      (dr x y i j = 0 → 4 ∣ (x i j - y i j) - 2 * nl x y i j) := by
  rcases states hx hy hij with h | h | h | h | h <;>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h <;>
    rw [a1, a2, a3, a4, a5] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem tt_diag {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (hy : IsTour y) (i : Fin k) :
    tt x y i i = 0 := by
  simp [tt, hx.diag, hy.diag]

theorem dr_diag {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (i : Fin k) : dr x y i i = 0 := by
  simp [dr, hx.diag]

theorem nl_diag {x y : Fin k → Fin k → ℤ} (hx : IsTour x) (i : Fin k) : nl x y i i = 0 := by
  simp [nl, hx.diag]

/-- **The inequality at a vertex.** -/
theorem vertex {g h p v : ℤ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hph : p ≤ h) (hv : 2 ∣ v - g)
    (h0 : g = 0 → 4 ∣ v - 2 * p) :
    0 ≤ g * (g - 2) + 8 * (g * h) + 4 * (h * (h - 1)) - 4 * p + 3 * (v * v) := by
  have hh : 0 ≤ h := hp.trans hph
  have hvv : 0 ≤ v * v := mul_self_nonneg v
  rcases eq_or_lt_of_le hg with rfl | hg0
  · rcases lt_or_ge h 2 with h2 | h2
    · rcases eq_or_lt_of_le hp with rfl | hp0
      · interval_cases h <;> linarith
      · have hp1 : p = 1 := by omega
        have hh1 : h = 1 := by omega
        subst hp1 hh1
        have h4 := h0 rfl
        have : 4 ≤ v * v := by
          rcases le_or_gt v 0 with hv0 | hv0
          · have : v ≤ -2 := by omega
            nlinarith
          · have : 2 ≤ v := by omega
            nlinarith
        linarith
    · nlinarith [mul_nonneg hh (sub_nonneg.2 h2)]
  · rcases eq_or_lt_of_le (show 1 ≤ g by omega) with rfl | hg1
    · have : 1 ≤ v * v := by
        rcases le_or_gt v 0 with hv0 | hv0
        · have : v ≤ -1 := by omega
          nlinarith
        · nlinarith
      nlinarith [mul_self_nonneg h]
    · have h3 : 0 ≤ g * (g - 2) := mul_nonneg hg (by omega)
      have h4 : 2 * h ≤ g * h := mul_le_mul_of_nonneg_right (by omega) hh
      have h5 : 0 ≤ h * (h - 1) := by
        rcases eq_or_lt_of_le hh with rfl | hh1
        · norm_num
        · exact mul_nonneg hh (by omega)
      linarith

/-- The equality cases at a vertex. -/
theorem vertex_eq {g h p v : ℤ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hph : p ≤ h) (hv : 2 ∣ v - g)
    (h0 : g = 0 → 4 ∣ v - 2 * p)
    (he : g * (g - 2) + 8 * (g * h) + 4 * (h * (h - 1)) - 4 * p + 3 * (v * v) = 0) :
    (g = 0 ∨ g = 2) ∧ (p = 0 ∨ (p = 2 ∧ h = 2 ∧ g = 0)) ∧ (h = 0 ∨ g = 0) ∧
      (p = 0 → h ≤ 1) := by
  have hh : 0 ≤ h := hp.trans hph
  have hvv : 0 ≤ v * v := mul_self_nonneg v
  rcases eq_or_lt_of_le hg with rfl | hg0
  · refine ⟨Or.inl rfl, ?_, Or.inr rfl, ?_⟩
    · rcases eq_or_lt_of_le hp with hp0 | hp0
      · exact Or.inl hp0.symm
      · right
        rcases lt_or_ge h 2 with h2 | h2
        · exfalso
          have hp1 : p = 1 := by omega
          have hh1 : h = 1 := by omega
          subst hp1 hh1
          have h4 := h0 rfl
          have : 4 ≤ v * v := by
            rcases le_or_gt v 0 with hv0 | hv0
            · have : v ≤ -2 := by omega
              nlinarith
            · have : 2 ≤ v := by omega
              nlinarith
          linarith
        · have h3 : h = 2 := by
            by_contra hne
            have : 3 ≤ h := by omega
            nlinarith [mul_nonneg hh (sub_nonneg.2 this)]
          subst h3
          refine ⟨?_, rfl, rfl⟩
          nlinarith
    · intro hp0
      subst hp0
      by_contra hlt
      have : 2 ≤ h := by omega
      nlinarith [mul_nonneg hh (sub_nonneg.2 this)]
  · rcases eq_or_lt_of_le (show 1 ≤ g by omega) with hg1 | hg1
    · exfalso
      subst hg1
      have : 1 ≤ v * v := by
        rcases le_or_gt v 0 with hv0 | hv0
        · have : v ≤ -1 := by omega
          nlinarith
        · nlinarith
      nlinarith [mul_self_nonneg h]
    · have h3 : 0 ≤ g * (g - 2) := mul_nonneg hg (by omega)
      have h4 : 2 * h ≤ g * h := mul_le_mul_of_nonneg_right (by omega) hh
      have h5 : 0 ≤ h * (h - 1) := by
        rcases eq_or_lt_of_le hh with hh0 | hh1
        · rw [← hh0]; norm_num
        · exact mul_nonneg hh (by omega)
      have h6 : h = 0 := by linarith
      subst h6
      have h7 : g = 2 := by
        by_contra hne
        have : 3 ≤ g := by omega
        nlinarith
      refine ⟨Or.inr h7, Or.inl (by omega), Or.inl rfl, fun _ => by norm_num⟩

end RootLines
