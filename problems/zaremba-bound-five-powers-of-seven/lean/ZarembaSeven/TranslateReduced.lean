import ZarembaSeven.FoldTranslate
import ZarembaSeven.ReverseState
import ZarembaSeven.Twisted

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The partner of a pure word.

For a word `p` with `(mat p).q = 7 ^ a` the six translates `s b_p + ε 7 ^ a`, `s ∈ {2, 3, 4}`,
`ε = ± 1`, of its upper right entry are prime to `s 7 ^ a` (`translate_reduced`), and each of them
strictly between zero and `s 7 ^ a` is the upper right entry of a word of positive letters whose
upper left entry is `s 7 ^ a` (`partner_word`). So the row of `fold_translate_iff` puts no residue
or valuation condition on a pure word: what remains is that the partner word be a shaped list. -/

/-- The upper right entry of the matrix of a word is prime to its upper left entry. -/
theorem b_coprime_q (w : List ℕ) : IsCoprime (mat w).b (mat w).q := by
  have hd := det_mat_sq w
  refine ⟨-(det (mat w) * (mat w).a), det (mat w) * (mat w).s, ?_⟩
  simp only [det] at hd ⊢
  linear_combination hd

/-- The translate `s b + ε 7 ^ a` of the upper right entry of a word of `7 ^ a`,
`s ∈ {2, 3, 4}`, `ε = ± 1`, is prime to `s 7 ^ a`: the value `b / 7 ^ a + ε / s` is a reduced
fraction with the denominator `s 7 ^ a`. -/
theorem translate_reduced (a : ℕ) (p : List ℕ) (hq : (mat p).q = 7 ^ a) {s ε : ℤ}
    (hs : s = 2 ∨ s = 3 ∨ s = 4) (hε : ε = 1 ∨ ε = -1) :
    IsCoprime (s * (mat p).b + ε * 7 ^ a) (s * 7 ^ a) := by
  have hb : IsCoprime (mat p).b (7 ^ a) := by rw [← hq]; exact b_coprime_q p
  have hs7 : IsCoprime s (7 ^ a) := by
    apply IsCoprime.pow_right
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hεs : IsCoprime ε s := by
    rcases hε with rfl | rfl
    · exact isCoprime_one_left
    · exact isCoprime_one_left.neg_left
  have h1 : IsCoprime (s * (mat p).b + ε * 7 ^ a) s := by
    have := (hεs.mul_left hs7.symm).add_mul_left_left (mat p).b
    rwa [add_comm] at this
  have h2 : IsCoprime (s * (mat p).b + ε * 7 ^ a) (7 ^ a) := by
    have := (hs7.mul_left hb).add_mul_left_left ε
    rwa [mul_comm ((7 : ℤ) ^ a) ε] at this
  exact h1.mul_right h2

/-- Each translate strictly between zero and `s 7 ^ a` is the upper right entry of a nonempty word
of positive letters with the upper left entry `s 7 ^ a` (the reversal of the word of its
continued fraction). -/
theorem partner_word (a : ℕ) (p : List ℕ) (hq : (mat p).q = 7 ^ a) {s ε : ℤ}
    (hs : s = 2 ∨ s = 3 ∨ s = 4) (hε : ε = 1 ∨ ε = -1) (h0 : 0 < s * (mat p).b + ε * 7 ^ a)
    (h1 : s * (mat p).b + ε * 7 ^ a < s * 7 ^ a) :
    ∃ r : List ℕ, r ≠ [] ∧ Pos r ∧ (mat r).q = s * 7 ^ a ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ a := by
  have hco := Int.isCoprime_iff_gcd_eq_one.1 (translate_reduced a p hq hs hε)
  have hd0 : 0 < s * 7 ^ a := lt_trans h0 h1
  obtain ⟨u, hu0, hup, huq, hua, -⟩ := exists_word_det (s * 7 ^ a).natAbs
    (s * (mat p).b + ε * 7 ^ a).natAbs (Int.natAbs_pos.2 h0.ne')
    (Int.natAbs_lt_natAbs_of_nonneg_of_lt h0.le h1) hco 1 (Or.inl rfl)
  refine ⟨u.reverse, by simpa using hu0, fun x hx => hup x (List.mem_reverse.1 hx), ?_, ?_⟩
  · rw [mat_reverse]
    simp only [tr]
    rw [huq]
    exact Int.natAbs_of_nonneg hd0.le
  · rw [mat_reverse]
    simp only [tr]
    rw [hua]
    exact Int.natAbs_of_nonneg h0.le

/-- At the level `37`: for a word `p` of `7 ^ 37` the six partner values
`(s b_p + ε 7 ^ 37) / (s 7 ^ 37)`, `s ∈ {2, 3, 4}`, `ε = ± 1`, are reduced fractions. -/
theorem translate_reduced_thirty_seven (p : List ℕ) (hp : den p = 7 ^ 37) {s ε : ℤ}
    (hs : s = 2 ∨ s = 3 ∨ s = 4) (hε : ε = 1 ∨ ε = -1) :
    IsCoprime (s * (mat p).b + ε * 7 ^ 37) (s * 7 ^ 37) :=
  translate_reduced 37 p (by rw [(mat_den p).1, hp]; push_cast) hs hε

end ZarembaSeven
