import ZarembaSeven.InsertionNorm

set_option autoImplicit false

namespace ZarembaSeven

/-! The unit orbits of the norm class of the letter two.

A row `r = (q, b)` of integers stands for `q - (1 + √2) b` in `ℤ[√2]`: the product of rows
is `rowMul`, the conjugate is `(q - 2 b, -b)`, and `twoForm q b = q ^ 2 - 2 q b - b ^ 2` is the
norm. The letter two appended to a word acts on its row as the unit `1 + √2` (`twoStep`).
A word row of norm `± 1` is a power of that unit (`unit_word_rows`), and for every unit one of
`± e`, `± ē` is a word row (`unit_cone`). Two word rows outside the sector `2 b ≤ q ≤ 3 b` with
norms `± M` and an integral quotient are equal (`norm_class_root_unique`): the quotient is a unit,
a power of `1 + √2` up to sign and conjugation, and a positive power carries a row into the
sector.

At a level `a ≥ 2` two prefixes of the class of the letter two on one branch modulo seven and
with one value of `|F|` have one row (`two_insertion_roots_unique`): the class has at most four
prefixes per level. At `a = 3` the four roots are `(13, 4)`, `(6, 5)`, `(17, 9)`, `(11, 1)`; each
forces a letter at least six in `x` or in `y`, so no word of denominator `7 ^ 3` with letters
from one to five is one letter inserted into a word of denominator `j * 7 ^ 2`
(`one_letter_insertion_level_three_empty`).

Decide sites: none. -/

/-- The norm form of `ℤ[√2]` on rows. -/
def twoForm (q b : ℤ) : ℤ := q ^ 2 - 2 * q * b - b ^ 2

/-- The letter two appended to a row. -/
def twoStep (r : ℤ × ℤ) : ℤ × ℤ := (2 * r.1 + r.2, r.1)

/-- The product of rows. -/
def rowMul (r s : ℤ × ℤ) : ℤ × ℤ :=
  (r.1 * s.1 + r.2 * s.2, r.1 * s.2 + r.2 * s.1 - 2 * r.2 * s.2)

/-- The rows of words with positive letters. -/
def WordRow (r : ℤ × ℤ) : Prop := 0 ≤ r.2 ∧ r.2 ≤ r.1 ∧ 1 ≤ r.1

theorem twoStep_eq (r : ℤ × ℤ) : twoStep r = rowMul r (2, 1) := by
  simp only [twoStep, rowMul, Prod.mk.injEq]; constructor <;> ring

theorem rowMul_assoc (r s t : ℤ × ℤ) : rowMul (rowMul r s) t = rowMul r (rowMul s t) := by
  simp only [rowMul, Prod.mk.injEq]; constructor <;> ring

theorem iterate_twoStep (m : ℕ) (r : ℤ × ℤ) :
    twoStep^[m] r = rowMul r (twoStep^[m] (1, 0)) := by
  induction m with
  | zero => simp only [Function.iterate_zero, id]; ext <;> simp [rowMul]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, twoStep_eq (rowMul _ _),
      twoStep_eq (twoStep^[m] (1, 0)), rowMul_assoc]

theorem wordRow_twoStep (r : ℤ × ℤ) (h : WordRow r) : WordRow (twoStep r) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [WordRow, twoStep]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem wordRow_iterate (m : ℕ) (r : ℤ × ℤ) (h : WordRow r) : WordRow (twoStep^[m] r) := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact wordRow_twoStep _ ih

theorem wordRow_mat (w : List ℕ) (hw : Pos w) : WordRow ((mat w).q, (mat w).b) := by
  obtain ⟨h1, h2⟩ := mat_row_bounds w hw
  refine ⟨h1, h2, ?_⟩
  rcases w with _ | ⟨k, l⟩
  · simp [mat]
  · obtain ⟨h3, h4, -⟩ := mat_bounds (k :: l) (List.cons_ne_nil _ _) hw
    simp only
    linarith

/-- A word row of norm `± 1` is the row of a word of letters two. -/
theorem unit_word_rows (n : ℕ) : ∀ r : ℤ × ℤ, r.1.toNat ≤ n → WordRow r →
    (twoForm r.1 r.2 = 1 ∨ twoForm r.1 r.2 = -1) → ∃ m : ℕ, twoStep^[m] (1, 0) = r := by
  induction n with
  | zero =>
    intro r hn hr _
    obtain ⟨-, -, h1⟩ := hr
    omega
  | succ n ih =>
    intro r hn hr hf
    obtain ⟨h2, h3, h1⟩ := hr
    by_cases hsec : 2 * r.2 ≤ r.1 ∧ r.1 ≤ 3 * r.2
    · obtain ⟨hs1, hs2⟩ := hsec
      have hb1 : 1 ≤ r.2 := by omega
      have e : twoForm r.2 (r.1 - 2 * r.2) = -twoForm r.1 r.2 := by simp only [twoForm]; ring
      obtain ⟨m, hm⟩ := ih (r.2, r.1 - 2 * r.2) (by simp only; omega)
        ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
        (by simp only; rw [e]; rcases hf with hf | hf <;> rw [hf] <;> norm_num)
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm]
      simp only [twoStep]
      ext <;> simp
    · rw [not_and_or, not_le, not_le] at hsec
      rcases eq_or_lt_of_le h2 with hb0 | hb0
      · refine ⟨0, ?_⟩
        simp only [twoForm, ← hb0] at hf
        have hq : r.1 = 1 := by rcases hf with hf | hf <;> nlinarith
        simp only [Function.iterate_zero, id]
        ext <;> simp [hq, ← hb0]
      · exfalso
        simp only [twoForm] at hf
        rcases hsec with hs | hs
        · have hg : 0 ≤ 2 * r.2 - 1 - r.1 := by omega
          have hqb : 0 ≤ r.1 - r.2 := by omega
          have hb1 : 0 ≤ r.2 - 1 := by omega
          rcases hf with hf | hf <;>
            nlinarith [mul_nonneg hqb hg, mul_nonneg hb1 hg, mul_pos hb0 hb0]
        · have hd : 0 ≤ r.1 - 3 * r.2 - 1 := by omega
          rcases hf with hf | hf <;>
            nlinarith [mul_nonneg hd hd, mul_nonneg hd (le_of_lt hb0), mul_pos hb0 hb0]

/-- For a unit `e` one of `e`, `-e`, `ē`, `-ē` is the row of a word of letters two. -/
theorem unit_cone (e : ℤ × ℤ) (he : twoForm e.1 e.2 = 1 ∨ twoForm e.1 e.2 = -1) :
    ∃ m : ℕ, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      (twoStep^[m] (1, 0) = (c * e.1, c * e.2) ∨
        twoStep^[m] (1, 0) = (c * (e.1 - 2 * e.2), c * -e.2)) := by
  have hwr : ∀ r : ℤ × ℤ, WordRow r → (twoForm r.1 r.2 = 1 ∨ twoForm r.1 r.2 = -1) →
      ∃ m : ℕ, twoStep^[m] (1, 0) = r := fun r hr hf => unit_word_rows r.1.toNat r le_rfl hr hf
  have hneg : twoForm (-e.1) (-e.2) = twoForm e.1 e.2 := by simp only [twoForm]; ring
  have hcj : twoForm (e.1 - 2 * e.2) (-e.2) = twoForm e.1 e.2 := by simp only [twoForm]; ring
  have hcjn : twoForm (-(e.1 - 2 * e.2)) e.2 = twoForm e.1 e.2 := by simp only [twoForm]; ring
  rcases lt_trichotomy e.2 0 with h2 | h2 | h2
  · rcases le_or_gt 0 e.1 with h1 | h1
    · obtain ⟨m, hm⟩ := hwr (e.1 - 2 * e.2, -e.2)
        ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
        (by simp only; rw [hcj]; exact he)
      exact ⟨m, 1, Or.inl rfl, Or.inr (by rw [hm]; ext <;> simp)⟩
    · rcases le_or_gt (-e.2) (-e.1) with h3 | h3
      · obtain ⟨m, hm⟩ := hwr (-e.1, -e.2)
          ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
          (by simp only; rw [hneg]; exact he)
        exact ⟨m, -1, Or.inr rfl, Or.inl (by rw [hm]; ext <;> simp)⟩
      · exfalso
        simp only [twoForm] at he
        have hq : 0 < -e.1 := by linarith
        have hh : 0 < e.1 - e.2 := by linarith
        rcases he with he | he <;> nlinarith [mul_pos hq hh, mul_pos hq hq, mul_pos hh hh]
  · simp only [twoForm, h2] at he
    have h1 : e.1 = 1 ∨ e.1 = -1 := by
      rcases he with he | he
      · have : (e.1 - 1) * (e.1 + 1) = 0 := by linear_combination he
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      · nlinarith
    refine ⟨0, e.1, h1, Or.inl ?_⟩
    simp only [Function.iterate_zero, id, h2]
    rcases h1 with h | h <;> rw [h] <;> norm_num
  · rcases le_or_gt e.2 e.1 with h1 | h1
    · obtain ⟨m, hm⟩ := hwr e ⟨by linarith, h1, by linarith⟩ he
      exact ⟨m, 1, Or.inl rfl, Or.inl (by rw [hm]; ext <;> simp)⟩
    · rcases le_or_gt e.1 0 with h3 | h3
      · obtain ⟨m, hm⟩ := hwr (-(e.1 - 2 * e.2), e.2)
          ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
          (by simp only; rw [hcjn]; exact he)
        exact ⟨m, -1, Or.inr rfl, Or.inr (by rw [hm]; ext <;> simp)⟩
      · exfalso
        simp only [twoForm] at he
        have hh : 0 < e.2 - e.1 := by linarith
        rcases he with he | he <;> nlinarith [mul_pos h3 hh, mul_pos h3 h3, mul_pos hh hh]

/-- A positive number of letters two appended to a word row lands in the sector
`2 b ≤ q ≤ 3 b`; so a word row equal up to sign to such an image of a word row outside the
sector is that word row itself. -/
theorem step_root_eq (m : ℕ) (r s : ℤ × ℤ) (c : ℤ) (hc : c = 1 ∨ c = -1) (hr : WordRow r)
    (hs : WordRow s) (hroot : 3 * s.2 < s.1 ∨ s.1 < 2 * s.2)
    (h : twoStep^[m] r = (c * s.1, c * s.2)) : r = s := by
  obtain ⟨hs2, hs3, hs1⟩ := hs
  rcases m with _ | k
  · simp only [Function.iterate_zero, id] at h
    obtain ⟨hr2, hr3, hr1⟩ := hr
    rcases hc with rfl | rfl
    · rw [h]; ext <;> simp
    · exfalso
      have := congrArg Prod.fst h
      simp only at this
      linarith
  · exfalso
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨u2, u3, u1⟩ := wordRow_iterate k r hr
    simp only [twoStep, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rcases hc with rfl | rfl
    · rcases hroot with h' | h' <;> linarith
    · linarith

/-- Two word rows outside the sector `2 b ≤ q ≤ 3 b` with norms in `{M, -M}`, `M ≥ 1`, whose
quotient `s r̄ / M` is integral, are equal. -/
theorem norm_class_root_unique (M : ℤ) (hM : 1 ≤ M) (r s : ℤ × ℤ) (hr : WordRow r)
    (hs : WordRow s) (hr0 : 3 * r.2 < r.1 ∨ r.1 < 2 * r.2) (hs0 : 3 * s.2 < s.1 ∨ s.1 < 2 * s.2)
    (hfr : twoForm r.1 r.2 = M ∨ twoForm r.1 r.2 = -M)
    (hfs : twoForm s.1 s.2 = M ∨ twoForm s.1 s.2 = -M)
    (h0 : M ∣ s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2) (h1 : M ∣ s.2 * r.1 - s.1 * r.2) :
    r = s := by
  obtain ⟨e0, he0⟩ := h0
  obtain ⟨e1, he1⟩ := h1
  have hM0 : M ≠ 0 := by omega
  obtain ⟨t, ht, hFr⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ twoForm r.1 r.2 = t * M := by
    rcases hfr with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨t', ht', hFs⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ twoForm s.1 s.2 = t * M := by
    rcases hfs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hA1 : e0 * r.1 + e1 * r.2 = t * s.1 := by
    apply mul_left_cancel₀ hM0
    have e : M * (e0 * r.1 + e1 * r.2) = s.1 * twoForm r.1 r.2 := by
      simp only [twoForm]; linear_combination (-r.1) * he0 + (-r.2) * he1
    rw [e, hFr]; ring
  have hA2 : e0 * r.2 + e1 * r.1 - 2 * e1 * r.2 = t * s.2 := by
    apply mul_left_cancel₀ hM0
    have e : M * (e0 * r.2 + e1 * r.1 - 2 * e1 * r.2) = s.2 * twoForm r.1 r.2 := by
      simp only [twoForm]; linear_combination (-r.2) * he0 + (-(r.1 - 2 * r.2)) * he1
    rw [e, hFr]; ring
  have hFe : twoForm e0 e1 = 1 ∨ twoForm e0 e1 = -1 := by
    have key : M ^ 2 * twoForm e0 e1 = twoForm s.1 s.2 * twoForm r.1 r.2 := by
      simp only [twoForm]
      linear_combination
        (-((s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2) + M * e0) + 2 * (M * e1)) * he0
        + (2 * (s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2) + (s.2 * r.1 - s.1 * r.2) + M * e1) * he1
    rw [hFr, hFs] at key
    have e : twoForm e0 e1 = t' * t := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hM0); linear_combination key
    rw [e]
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> norm_num
  obtain ⟨m, c, hc, hT | hT⟩ := unit_cone (e0, e1) hFe
  · have hstep : twoStep^[m] r = (c * t * s.1, c * t * s.2) := by
      rw [iterate_twoStep, hT]
      simp only [rowMul]
      ext
      · simp only; linear_combination c * hA1
      · simp only; linear_combination c * hA2
    exact step_root_eq m r s (c * t)
      (by rcases hc with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num) hr hs hs0 hstep
  · have hstep : twoStep^[m] s = (c * t * twoForm e0 e1 * r.1, c * t * twoForm e0 e1 * r.2) := by
      rw [iterate_twoStep, hT]
      simp only [rowMul, twoForm]
      ext
      · simp only
        linear_combination (-c * t * (e0 - 2 * e1)) * hA1 + (c * t * e1) * hA2
          + (-c * ((e0 - 2 * e1) * s.1 - e1 * s.2)) * ht2
      · simp only
        linear_combination (c * t * e1) * hA1 + (-c * t * e0) * hA2
          + (-c * (e0 * s.2 - e1 * s.1)) * ht2
    refine (step_root_eq m s r (c * t * twoForm e0 e1) ?_ hs hr hr0 hstep).symm
    rcases hc with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hFe with h | h <;>
      rw [h] <;> norm_num

/-- Seven divides no second coordinate of a primitive zero of the form modulo seven. -/
theorem seven_not_dvd_of_form (p r : ℤ) (hc : IsCoprime p r)
    (h : (7 : ℤ) ∣ twoForm p r) : ¬ (7 : ℤ) ∣ r := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  intro hr
  have hP2 : (7 : ℤ) ∣ p ^ 2 := by
    have e : p ^ 2 = twoForm p r + r * (2 * p + r) := by simp only [twoForm]; ring
    rw [e]; exact dvd_add h (dvd_mul_of_dvd_left hr _)
  exact hp7.not_isUnit (hc.isUnit_of_dvd' (hp7.dvd_of_dvd_pow hP2) hr)

/-- On one branch modulo seven, with norms in `{M, -M}` for `M = 7 ^ n` or `M = 2 * 7 ^ n`, the
quotient of two primitive rows is integral. -/
theorem two_branch_cross_dvd (n : ℕ) (hn : 1 ≤ n) (M : ℤ) (hM : M = 7 ^ n ∨ M = 2 * 7 ^ n)
    (r s : ℤ × ℤ) (hcr : IsCoprime r.1 r.2) (hcs : IsCoprime s.1 s.2)
    (hfr : twoForm r.1 r.2 = M ∨ twoForm r.1 r.2 = -M)
    (hfs : twoForm s.1 s.2 = M ∨ twoForm s.1 s.2 = -M)
    (h7 : (7 : ℤ) ∣ r.1 * s.2 - s.1 * r.2) :
    M ∣ s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2 ∧ M ∣ s.2 * r.1 - s.1 * r.2 := by
  have h7M : (7 : ℤ) ^ n ∣ M := by
    rcases hM with rfl | rfl
    · exact dvd_rfl
    · exact dvd_mul_left _ _
  have hdr : (7 : ℤ) ^ n ∣ twoForm r.1 r.2 := by
    rcases hfr with h | h <;> rw [h]
    · exact h7M
    · exact (dvd_neg).mpr h7M
  have hds : (7 : ℤ) ^ n ∣ twoForm s.1 s.2 := by
    rcases hfs with h | h <;> rw [h]
    · exact h7M
    · exact (dvd_neg).mpr h7M
  have hc1 : (7 : ℤ) ^ n ∣ s.2 * r.1 - s.1 * r.2 := by
    have := two_form_zero_lift n hn r.1 r.2 s.1 s.2 hcr hcs hdr hds h7
    have e : s.2 * r.1 - s.1 * r.2 = r.1 * s.2 - s.1 * r.2 := by ring
    rw [e]; exact this
  have hs7 : ¬ (7 : ℤ) ∣ s.2 :=
    seven_not_dvd_of_form s.1 s.2 hcs ((dvd_pow_self 7 (by omega)).trans hds)
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hc0 : (7 : ℤ) ^ n ∣ s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2 := by
    have hcop : IsCoprime ((7 : ℤ) ^ n) s.2 :=
      ((Irreducible.coprime_iff_not_dvd hp7.irreducible).mpr hs7).pow_left
    have hprod : (7 : ℤ) ^ n ∣ (s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2) * s.2 := by
      have e : (s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2) * s.2 =
          s.1 * (s.2 * r.1 - s.1 * r.2) + r.2 * twoForm s.1 s.2 := by simp only [twoForm]; ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right hc1 _) (dvd_mul_of_dvd_right hds _)
    exact hcop.dvd_of_dvd_mul_right hprod
  rcases hM with rfl | rfl
  · exact ⟨hc0, hc1⟩
  · have h2 : ∀ p q : ℤ, (2 : ℤ) ∣ twoForm p q → (2 : ℤ) ∣ p - q := by
      intro p q hpq
      have e : (p - q) ^ 2 = twoForm p q + 2 * q ^ 2 := by simp only [twoForm]; ring
      have : (2 : ℤ) ∣ (p - q) ^ 2 := by rw [e]; exact dvd_add hpq (dvd_mul_right 2 _)
      exact Int.prime_two.dvd_of_dvd_pow this
    have h2M : (2 : ℤ) ∣ 2 * 7 ^ n := dvd_mul_right 2 _
    have hr2 : (2 : ℤ) ∣ r.1 - r.2 := h2 _ _ (by rcases hfr with h | h <;> rw [h] <;> simp)
    have hs2 : (2 : ℤ) ∣ s.1 - s.2 := h2 _ _ (by rcases hfs with h | h <;> rw [h] <;> simp)
    have hcop2 : IsCoprime (2 : ℤ) (7 ^ n) := by
      refine ((Irreducible.coprime_iff_not_dvd Int.prime_two.irreducible).mpr ?_)
      intro hd
      have : (2 : ℤ) ∣ 7 := Int.prime_two.dvd_of_dvd_pow hd
      norm_num at this
    refine ⟨hcop2.mul_dvd ?_ hc0, hcop2.mul_dvd ?_ hc1⟩
    · have e : s.1 * r.1 - 2 * s.1 * r.2 - s.2 * r.2 =
          s.1 * (r.1 - r.2) + r.2 * (s.1 - s.2) - 2 * (s.1 * r.2) := by ring
      rw [e]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hr2 _) (dvd_mul_of_dvd_right hs2 _))
        (dvd_mul_right 2 _)
    · have e : s.2 * r.1 - s.1 * r.2 = s.2 * (r.1 - r.2) - r.2 * (s.1 - s.2) := by ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hr2 _) (dvd_mul_of_dvd_right hs2 _)

/-- The norm of the prefix row of a member of the class of the letter two. -/
theorem two_insertion_form_cases (a : ℕ) (ha : 1 ≤ a) (x y : List ℕ)
    (hd : den (x ++ y) = 3 * 7 ^ (a - 1)) (h : den (x ++ [2] ++ y) = 7 ^ a) :
    (twoForm (mat x).q (mat x).b = 7 ^ (a - 1) ∨ twoForm (mat x).q (mat x).b = -7 ^ (a - 1)) ∨
      (twoForm (mat x).q (mat x).b = 2 * 7 ^ (a - 1) ∨
        twoForm (mat x).q (mat x).b = -(2 * 7 ^ (a - 1))) := by
  obtain ⟨μ, hμ, -, -, hn⟩ := two_insertion_column a ha x y hd h
  have hpos : (0 : ℤ) < 7 ^ (a - 1) := by positivity
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hn
  have hle : μ ≤ 2 := Int.le_of_dvd two_pos hμ
  have hge : -μ ≤ 2 := Int.le_of_dvd two_pos ((neg_dvd).mpr hμ)
  simp only [twoForm]
  rcases (show μ = 1 ∨ μ = -1 ∨ μ = 2 ∨ μ = -2 by omega) with rfl | rfl | rfl | rfl
  · right; left; linarith
  · right; right; linarith
  · left; left; linarith
  · left; right; linarith

/-- Two members of the class of the letter two at the level `a ≥ 2`, on one branch modulo
seven and with one value of `|F|`, have one prefix row. -/
theorem two_insertion_roots_unique (a : ℕ) (ha : 2 ≤ a) (x₁ y₁ x₂ y₂ : List ℕ)
    (hx₁ : Letters x₁) (hy₁ : Letters y₁) (hx₂ : Letters x₂) (hy₂ : Letters y₂)
    (hd₁ : den (x₁ ++ y₁) = 3 * 7 ^ (a - 1)) (h₁ : den (x₁ ++ [2] ++ y₁) = 7 ^ a)
    (hd₂ : den (x₂ ++ y₂) = 3 * 7 ^ (a - 1)) (h₂ : den (x₂ ++ [2] ++ y₂) = 7 ^ a)
    (hbr : (7 : ℤ) ∣ (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b)
    (hF : twoForm (mat x₂).q (mat x₂).b = twoForm (mat x₁).q (mat x₁).b ∨
      twoForm (mat x₂).q (mat x₂).b = -twoForm (mat x₁).q (mat x₁).b) :
    (mat x₁).q = (mat x₂).q ∧ (mat x₁).b = (mat x₂).b := by
  have key : ∀ M : ℤ, (M = 7 ^ (a - 1) ∨ M = 2 * 7 ^ (a - 1)) →
      (twoForm (mat x₁).q (mat x₁).b = M ∨ twoForm (mat x₁).q (mat x₁).b = -M) →
      (mat x₁).q = (mat x₂).q ∧ (mat x₁).b = (mat x₂).b := by
    intro M hM hf1
    have hf2 : twoForm (mat x₂).q (mat x₂).b = M ∨ twoForm (mat x₂).q (mat x₂).b = -M := by
      rcases hF with e | e <;> rcases hf1 with f | f <;> rw [e, f]
      · left; rfl
      · right; rfl
      · right; rfl
      · left; ring
    have hM1 : 1 ≤ M := by
      have : (1 : ℤ) ≤ 7 ^ (a - 1) := one_le_pow₀ (by norm_num)
      rcases hM with rfl | rfl <;> linarith
    obtain ⟨c0, c1⟩ := two_branch_cross_dvd (a - 1) (by omega) M hM ((mat x₁).q, (mat x₁).b)
      ((mat x₂).q, (mat x₂).b) (isCoprime_mat_b_q x₁).symm (isCoprime_mat_b_q x₂).symm hf1 hf2
      hbr
    have e := norm_class_root_unique M hM1 ((mat x₁).q, (mat x₁).b) ((mat x₂).q, (mat x₂).b)
      (wordRow_mat x₁ (pos_of_letters hx₁)) (wordRow_mat x₂ (pos_of_letters hx₂))
      (two_insertion_sector a ha x₁ y₁ hx₁ hy₁ hd₁ h₁)
      (two_insertion_sector a ha x₂ y₂ hx₂ hy₂ hd₂ h₂) hf1 hf2 c0 c1
    simp only [Prod.mk.injEq] at e
    exact e
  rcases two_insertion_form_cases a (by omega) x₁ y₁ hd₁ h₁ with (f | f) | (f | f)
  · exact key _ (Or.inl rfl) (Or.inl f)
  · exact key _ (Or.inl rfl) (Or.inr f)
  · exact key _ (Or.inr rfl) (Or.inl f)
  · exact key _ (Or.inr rfl) (Or.inr f)

/-- The first letter of a word with letters from one to five, read from its column. -/
theorem col_peel (y : List ℕ) (hy : Letters y) (hy0 : y ≠ []) :
    ∃ k l, y = k :: l ∧ 1 ≤ k ∧ k ≤ 5 ∧ Letters l ∧
      (mat y).q = k * (mat l).q + (mat l).a ∧ (mat y).a = (mat l).q ∧
      0 ≤ (mat l).a ∧ (mat l).a ≤ (mat l).q := by
  obtain ⟨k, l, rfl⟩ := List.exists_cons_of_ne_nil hy0
  have hl : Letters l := fun z hz => hy z (List.mem_cons_of_mem _ hz)
  have hk := hy k List.mem_cons_self
  have hb : 0 ≤ (mat l).a ∧ (mat l).a ≤ (mat l).q := by
    rcases l with _ | ⟨k', l'⟩
    · simp [mat]
    · obtain ⟨-, -, h3, h4, h5⟩ :=
        mat_bounds (k' :: l') (List.cons_ne_nil _ _) (pos_of_letters hl)
      exact ⟨by linarith, h5⟩
  exact ⟨k, l, rfl, hk.1, hk.2, hl, rfl, rfl, hb.1, hb.2⟩

/-- The last letter of a word with letters from one to five, read from its row. -/
theorem row_peel (x : List ℕ) (hx : Letters x) (hx0 : x ≠ []) :
    ∃ (t : List ℕ) (k : ℕ), x = t ++ [k] ∧ 1 ≤ k ∧ k ≤ 5 ∧ Letters t ∧
      (mat x).q = k * (mat t).q + (mat t).b ∧ (mat x).b = (mat t).q ∧
      0 ≤ (mat t).b ∧ (mat t).b ≤ (mat t).q := by
  obtain ⟨t, k, rfl⟩ : ∃ (t : List ℕ) (k : ℕ), x = t ++ [k] :=
    ⟨x.dropLast, x.getLast hx0, (List.dropLast_append_getLast hx0).symm⟩
  have ht : Letters t := fun z hz => hx z (List.mem_append_left _ hz)
  have hk := hx k (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨h1, h2⟩ := mat_row_bounds t (pos_of_letters ht)
  refine ⟨t, k, rfl, hk.1, hk.2, ht, ?_, ?_, h1, h2⟩
  · rw [mat_append, mat_single]; simp only [Mat.mul]; ring
  · rw [mat_append, mat_single]; simp only [Mat.mul]; ring

/-- No word of denominator `7 ^ 3` with letters from one to five is the letter two inserted
into a word of denominator `3 * 7 ^ 2`: the four roots `(13, 4)`, `(6, 5)`, `(17, 9)`,
`(11, 1)` force the letters `11`, `8`, `8`, `11`. -/
theorem two_insertion_level_three_empty (x y : List ℕ) (hx : Letters x) (hy : Letters y)
    (hd : den (x ++ y) = 3 * 7 ^ 2) : den (x ++ [2] ++ y) ≠ 7 ^ 3 := by
  intro h
  have hd' : den (x ++ y) = 3 * 7 ^ (3 - 1) := hd
  obtain ⟨μ, -, hq2, ha2, hn⟩ := two_insertion_column 3 (by norm_num) x y hd' h
  have hs := two_insertion_sector 3 (by norm_num) x y hx hy hd' h
  have hcop := (isCoprime_mat_b_q x).symm
  have hwr := wordRow_mat x (pos_of_letters hx)
  have hfc := two_insertion_form_cases 3 (by norm_num) x y hd' h
  have h49 : (7 : ℤ) ^ (3 - 1) = 49 := by norm_num
  rw [h49] at hn hfc
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hbr : (7 : ℤ) ∣ (mat x).q - 4 * (mat x).b ∨ (7 : ℤ) ∣ (mat x).q - 5 * (mat x).b := by
    have h7F : (7 : ℤ) ∣ twoForm (mat x).q (mat x).b := by
      rcases hfc with (f | f) | (f | f) <;> rw [f] <;> norm_num
    have e : ((mat x).q - 4 * (mat x).b) * ((mat x).q - 5 * (mat x).b) =
        twoForm (mat x).q (mat x).b - 7 * ((mat x).q * (mat x).b - 3 * (mat x).b ^ 2) := by
      simp only [twoForm]; ring
    exact hp7.dvd_or_dvd (by rw [e]; exact dvd_sub h7F (dvd_mul_right 7 _))
  have root : ∀ (M q b : ℤ), (M = 7 ^ 2 ∨ M = 2 * 7 ^ 2) → 1 ≤ M → WordRow (q, b) →
      (3 * b < q ∨ q < 2 * b) → IsCoprime q b → (twoForm q b = M ∨ twoForm q b = -M) →
      (twoForm (mat x).q (mat x).b = M ∨ twoForm (mat x).q (mat x).b = -M) →
      (7 : ℤ) ∣ (mat x).q * b - q * (mat x).b → (mat x).q = q ∧ (mat x).b = b := by
    intro M q b hM hM1 hw hr hc hfs hfr h7
    obtain ⟨c0, c1⟩ := two_branch_cross_dvd 2 (by norm_num) M hM ((mat x).q, (mat x).b) (q, b)
      hcop hc hfr hfs h7
    have e := norm_class_root_unique M hM1 _ _ hwr hw hs hr hfr hfs c0 c1
    simp only [Prod.mk.injEq] at e
    exact e
  have hrow : ((mat x).q = 13 ∧ (mat x).b = 4) ∨ ((mat x).q = 6 ∧ (mat x).b = 5) ∨
      ((mat x).q = 17 ∧ (mat x).b = 9) ∨ ((mat x).q = 11 ∧ (mat x).b = 1) := by
    rcases hfc with f | f <;> rcases hbr with b4 | b5
    · right; left
      refine root 49 6 5 (Or.inl (by norm_num)) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩ (Or.inr (by norm_num)) ⟨1, -1, by norm_num⟩
        (Or.inr (by norm_num [twoForm])) f ?_
      have e : (mat x).q * 5 - 6 * (mat x).b =
          5 * ((mat x).q - 4 * (mat x).b) + 7 * (2 * (mat x).b) := by ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right b4 _) (dvd_mul_right 7 _)
    · left
      refine root 49 13 4 (Or.inl (by norm_num)) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩ (Or.inl (by norm_num)) ⟨1, -3, by norm_num⟩
        (Or.inl (by norm_num [twoForm])) f ?_
      have e : (mat x).q * 4 - 13 * (mat x).b =
          4 * ((mat x).q - 5 * (mat x).b) + 7 * (mat x).b := by ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right b5 _) (dvd_mul_right 7 _)
    · right; right; right
      refine root (2 * 49) 11 1 (Or.inr (by norm_num)) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩ (Or.inl (by norm_num)) ⟨0, 1, by norm_num⟩
        (Or.inl (by norm_num [twoForm])) f ?_
      have e : (mat x).q * 1 - 11 * (mat x).b =
          ((mat x).q - 4 * (mat x).b) - 7 * (mat x).b := by ring
      rw [e]; exact dvd_sub b4 (dvd_mul_right 7 _)
    · right; right; left
      refine root (2 * 49) 17 9 (Or.inr (by norm_num)) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩ (Or.inr (by norm_num)) ⟨-1, 2, by norm_num⟩
        (Or.inr (by norm_num [twoForm])) f ?_
      have e : (mat x).q * 9 - 17 * (mat x).b =
          9 * ((mat x).q - 5 * (mat x).b) + 7 * (4 * (mat x).b) := by ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right b5 _) (dvd_mul_right 7 _)
  rcases hrow with ⟨hq, hb⟩ | ⟨hq, hb⟩ | ⟨hq, hb⟩ | ⟨hq, hb⟩
  · rw [hq, hb] at hn hq2 ha2
    have hμ : μ = 2 := by linarith
    subst hμ
    have hqy : (mat y).q = 11 := by linarith
    have hay : (mat y).a = 1 := by linarith
    have hy0 : y ≠ [] := by rintro rfl; simp [mat] at hay
    obtain ⟨k, l, -, -, hk5, -, e1, e2, e3, e4⟩ := col_peel y hy hy0
    have ql : (mat l).q = 1 := by linarith
    rw [hqy, ql] at e1
    rw [ql] at e4
    omega
  · rw [hq, hb] at hn hq2 ha2
    have hμ : μ = -2 := by linarith
    subst hμ
    have hqy : (mat y).q = 17 := by linarith
    have hay : (mat y).a = 9 := by linarith
    have hy0 : y ≠ [] := by rintro rfl; simp [mat] at hay
    obtain ⟨k, l, -, hk1, -, hl, e1, e2, e3, e4⟩ := col_peel y hy hy0
    have ql : (mat l).q = 9 := by linarith
    rw [hqy, ql] at e1
    rw [ql] at e4
    have al : (mat l).a = 8 := by omega
    have hl0 : l ≠ [] := by rintro rfl; simp [mat] at ql
    obtain ⟨k₂, l₂, -, hk₂, -, hl₂, f1, f2, f3, f4⟩ := col_peel l hl hl0
    have ql₂ : (mat l₂).q = 8 := by linarith
    rw [ql, ql₂] at f1
    rw [ql₂] at f4
    have al₂ : (mat l₂).a = 1 := by omega
    have hl₂0 : l₂ ≠ [] := by rintro rfl; simp [mat] at ql₂
    obtain ⟨k₃, l₃, -, -, hk₃, -, g1, g2, g3, g4⟩ := col_peel l₂ hl₂ hl₂0
    have ql₃ : (mat l₃).q = 1 := by linarith
    rw [ql₂, ql₃] at g1
    rw [ql₃] at g4
    omega
  · have hx0 : x ≠ [] := by rintro rfl; simp [mat] at hb
    obtain ⟨t, k, -, hk1, -, ht, e1, e2, e3, e4⟩ := row_peel x hx hx0
    have qt : (mat t).q = 9 := by linarith
    rw [hq, qt] at e1
    rw [qt] at e4
    have bt : (mat t).b = 8 := by omega
    have ht0 : t ≠ [] := by rintro rfl; simp [mat] at qt
    obtain ⟨t₂, k₂, -, hk₂, -, ht₂, f1, f2, f3, f4⟩ := row_peel t ht ht0
    have qt₂ : (mat t₂).q = 8 := by linarith
    rw [qt, qt₂] at f1
    rw [qt₂] at f4
    have bt₂ : (mat t₂).b = 1 := by omega
    have ht₂0 : t₂ ≠ [] := by rintro rfl; simp [mat] at qt₂
    obtain ⟨t₃, k₃, -, -, hk₃, -, g1, g2, g3, g4⟩ := row_peel t₂ ht₂ ht₂0
    have qt₃ : (mat t₃).q = 1 := by linarith
    rw [qt₂, qt₃] at g1
    rw [qt₃] at g4
    omega
  · have hx0 : x ≠ [] := by rintro rfl; simp [mat] at hb
    obtain ⟨t, k, -, -, hk5, -, e1, e2, e3, e4⟩ := row_peel x hx hx0
    have qt : (mat t).q = 1 := by linarith
    rw [hq, qt] at e1
    rw [qt] at e4
    omega

/-- One letter from one to five inserted into a word of denominator `j * 7 ^ 2` with letters from
one to five on both sides never gives the denominator `7 ^ 3`. -/
theorem one_letter_insertion_level_three_empty (j k : ℕ) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hd : den (x ++ y) = j * 7 ^ 2) :
    den (x ++ [k] ++ y) ≠ 7 ^ 3 := by
  intro h
  obtain ⟨rfl, rfl⟩ := one_letter_insertion_index 3 j k (by norm_num) x y hx hy hk1 hk5 hd h
  exact two_insertion_level_three_empty x y hx hy hd h

end ZarembaSeven
