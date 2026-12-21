import LundbergFamilyCap.Count
import LundbergFamilyCap.Arc
import LundbergFamilyCap.Sanity

set_option autoImplicit false

/-!
# The good-line bound and `main`: the cap `capValue n` in Lundberg's family for even `n ≥ 4`

Write `n = 2N`. The coefficient `a_j = 2 Re(α ω_j²)` equals `2‖α‖ cos(2πj/n + arg α)`
(`re_mul_dir_sq`). Splitting `j < 2N` into `j = 2k` and `j = 2k + 1` (`sum_range_two_mul`, by
induction on `N`), the good lines `ε(−1)^j a_j < 0` are counted by two arcs of `N` equally spaced
angles: `ε cos(2πk/N + arg α) < 0` and `(−ε) cos(2πk/N + arg α + π/N) < 0`, each at most
`(N + 1)/2` by `arc_count_sign`. Hence `G ≤ 2((N + 1)/2)` (`good_lines_le`) and, with
`ncard_zeroSet_le_count`,
`|Z| ≤ 4N + 4((N + 1)/2)`, which is `3n` for `N` even and `3n + 2` for `N` odd: `capValue n`.
-/

namespace LundbergFamilyCap

open Polynomial Complex HarmonicValenceTwo Real

/-- `Re(α ω_j²) = ‖α‖ cos(2πj/n + arg α)`. -/
theorem re_mul_dir_sq (n j : ℕ) (α : ℂ) :
    (α * dir n j ^ 2).re = ‖α‖ * Real.cos (2 * π * j / n + arg α) := by
  have h : α * dir n j ^ 2 = ↑‖α‖ * exp (↑(2 * π * j / n + arg α) * I) := by
    have h1 : dir n j ^ 2 = exp (↑(2 * π * j / n) * I) := by
      rw [dir, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I α]
    rw [show (↑(2 * π * j / n + arg α) : ℂ) * I = ↑(arg α) * I + ↑(2 * π * j / n) * I by
      push_cast; ring, Complex.exp_add]
    ring
  rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- A sum over `j < 2N` split into even and odd indices. -/
theorem sum_range_two_mul (f : ℕ → ℕ) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- At most `2((N + 1)/2)` good lines among the `2N` lines. -/
theorem good_lines_le (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : ε ≠ 0) (α : ℂ) (hα : α ≠ 0) :
    ∑ j ∈ Finset.range (2 * N),
        (if ε * (-1) ^ j * (2 * (α * dir (2 * N) j ^ 2).re) < 0 then 1 else 0) ≤
      2 * ((N + 1) / 2) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα' : 0 < 2 * ‖α‖ := by have := norm_pos_iff.mpr hα; positivity
  have heven : ∀ k : ℕ,
      (if ε * (-1) ^ (2 * k) * (2 * (α * dir (2 * N) (2 * k) ^ 2).re) < 0 then 1 else 0) ≤
        (if ε * Real.cos (2 * π * k / N + arg α) < 0 then 1 else 0) := by
    intro k
    split_ifs with h1 h2 <;> try omega
    exfalso
    apply h2
    rw [re_mul_dir_sq] at h1
    have ea : 2 * π * ((2 * k : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) + arg α =
        2 * π * k / N + arg α := by
      push_cast
      field_simp
    rw [ea, pow_mul, neg_one_sq, one_pow, mul_one] at h1
    have h3 : (2 * ‖α‖) * (ε * Real.cos (2 * π * k / N + arg α)) < 0 := by
      rw [show (2 * ‖α‖) * (ε * Real.cos (2 * π * k / N + arg α)) =
        ε * (2 * (‖α‖ * Real.cos (2 * π * k / N + arg α))) by ring]
      exact h1
    exact neg_of_mul_neg_right h3 hα'.le
  have hodd : ∀ k : ℕ,
      (if ε * (-1) ^ (2 * k + 1) * (2 * (α * dir (2 * N) (2 * k + 1) ^ 2).re) < 0 then 1
        else 0) ≤
        (if (-ε) * Real.cos (2 * π * k / N + (arg α + π / N)) < 0 then 1 else 0) := by
    intro k
    split_ifs with h1 h2 <;> try omega
    exfalso
    apply h2
    rw [re_mul_dir_sq] at h1
    have ea : 2 * π * ((2 * k + 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) + arg α =
        2 * π * k / N + (arg α + π / N) := by
      push_cast
      field_simp
      ring
    rw [ea, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h1
    have h3 : (2 * ‖α‖) * ((-ε) * Real.cos (2 * π * k / N + (arg α + π / N))) < 0 := by
      rw [show (2 * ‖α‖) * ((-ε) * Real.cos (2 * π * k / N + (arg α + π / N))) =
        ε * -1 * (2 * (‖α‖ * Real.cos (2 * π * k / N + (arg α + π / N)))) by ring]
      exact h1
    exact neg_of_mul_neg_right h3 hα'.le
  rw [sum_range_two_mul]
  refine (Finset.sum_le_sum fun k _ => add_le_add (heven k) (hodd k)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
  have h1 := arc_count_sign N hN ε hε (arg α)
  have h2 := arc_count_sign N hN (-ε) (neg_ne_zero.mpr hε) (arg α + π / N)
  omega

/-- The cap: for every even `n ≥ 4` every member `εz^n + q + conj q` (`ε ≠ 0`, `α ≠ 0`) of
Lundberg's family has at most `capValue n` zeros (`3n` for `n ≡ 0 (mod 4)`, `3n + 2` for
`n ≡ 2 (mod 4)`). -/
theorem main : Statement := by
  intro n h3 h2 ε α β γ hε hα _hfin
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n / 2, by omega⟩
  have hcount := ncard_zeroSet_le_count (2 * N) (by omega) (even_two_mul N) ε hε α β γ
  have hG := good_lines_le N (by omega) ε hε α hα
  have hcap : 2 * (2 * N) + 2 * (2 * ((N + 1) / 2)) ≤ capValue (2 * N) := by
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [capValue_of_mod_four_eq_zero _ (by omega) (by omega)]
      omega
    · rw [capValue_of_mod_four_eq_two _ (by omega)]
      omega
  omega

end LundbergFamilyCap
