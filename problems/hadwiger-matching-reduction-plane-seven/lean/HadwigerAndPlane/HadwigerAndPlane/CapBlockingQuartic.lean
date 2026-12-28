import HadwigerAndPlane.CapBlockingCubic

set_option autoImplicit false

/-!
# The fourth moment of a cap and the quartic blocking law

For a finite `ZMod 2`-module `W`, a finite set `X` and
`s φ = ∑_{x ∈ X} bitSign (φ x)`, the fourth moment over the dual is at least
`(3 |X|² - 2 |X|) |W*|`: adding a point `x ∉ X` adds `|W*| + 6 |X| |W*|` and two
nonnegative correlations. For a cap whose sections `X ∩ ker φ` have at least `g` points and
`m = |X| - 2 g`, the polynomial `(s + m) (n - s) (s - m + 2)²` is nonnegative at every `φ`;
with `∑ s = 0`, `∑ s² = n |W*|`, `∑ s³ = 0` and the fourth-moment row its sum is at most
`|W*| n (m - 1) ((m - 1)² + 1 - n)`.

* `card_le_sq_add_one_of_sections`: `|X| ≤ (|X| - 2 g - 1)² + 1`.
* `dvd_card_dual_of_sections_of_eq`: at `|X| = (|X| - 2 g - 1)² + 1` every sign sum lies in
  `{-m, m - 2, n}` and `(|X| - g) (2 g + 2)` divides `|W*|`.
* `fifteen_le_card_of_cap_of_two`, `thirty_eight_le_card_of_cap_of_three`: a cap meeting every
  common kernel of two, three functionals has at least `15`, `38` points; `37` would give
  `704 ∣ |W*|`, while the dual has no element of order `11`.
* `seventy_six_le_card_filter_of_saturated`, `seventy_six_mul_card_le_sq_of_saturated`: on the
  class every outer direction has `76 ≤ |T_d|`, and `76 |V| ≤ |S|² + 75 |S| + 76`.

No enumeration: moment identities over the dual, one polynomial certificate, one divisibility.
-/

namespace HadwigerAndPlane

open Finset

section BlockingQuarticMoments

/-- The quartic moment certificate: for `s : ι → ℤ` over `D` points with `∑ s = 0`,
`∑ s² = n D`, `∑ s³ = 0` and `∑ s⁴ ≥ (3 n² - 2 n) D`, the sum of
`(s + m) (n - s) (s - m + 2)²` is at most `D n (m - 1) ((m - 1)² + 1 - n)`. -/
theorem sum_quartic_le_of_moments {ι : Type} [Fintype ι] (s : ι → ℤ) (n m D : ℤ)
    (hcard : (Fintype.card ι : ℤ) = D) (h1 : ∑ i, s i = 0) (h2 : ∑ i, s i ^ 2 = n * D)
    (h3 : ∑ i, s i ^ 3 = 0) (h4 : (3 * n ^ 2 - 2 * n) * D ≤ ∑ i, s i ^ 4) :
    ∑ i, (s i + m) * (n - s i) * (s i - m + 2) ^ 2 ≤
      D * n * (m - 1) * ((m - 1) ^ 2 + 1 - n) := by
  have key : ∑ i, (s i + m) * (n - s i) * (s i - m + 2) ^ 2 =
      -(∑ i, s i ^ 4) + (n + m - 4) * ∑ i, s i ^ 3 +
        (m * n - (m - 2) ^ 2 - 2 * (m - 2) * (n - m)) * ∑ i, s i ^ 2 +
        ((m - 2) ^ 2 * (n - m) - 2 * (m - 2) * m * n) * ∑ i, s i +
        ∑ _i : ι, m * n * (m - 2) ^ 2 := by
    simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [key, h1, h2, h3, sum_const, card_univ, nsmul_eq_mul, hcard]
  nlinarith [h4]

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A sign squared is `1`. -/
theorem bitSign_mul_self (b : ZMod 2) : bitSign b * bitSign b = 1 := by
  unfold bitSign
  split_ifs <;> norm_num

variable [Fintype (Module.Dual (ZMod 2) W)]

/-- The correlation of one sign with a sign sum is nonnegative over the dual. -/
theorem sum_dual_bitSign_mul_sum_nonneg (v : W) (X : Finset W) :
    0 ≤ ∑ φ : Module.Dual (ZMod 2) W, bitSign (φ v) * ∑ x ∈ X, bitSign (φ x) := by
  classical
  have h : ∀ φ : Module.Dual (ZMod 2) W, bitSign (φ v) * ∑ x ∈ X, bitSign (φ x) =
      ∑ x ∈ X, bitSign (φ (v + x)) := by
    intro φ
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_add, bitSign_add]
  simp_rw [h]
  rw [sum_comm]
  refine sum_nonneg fun x _ => ?_
  rw [sum_bitSign_dual]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- The correlation of one sign with the cube of a sign sum is nonnegative over the dual. -/
theorem sum_dual_bitSign_mul_cube_nonneg (v : W) (X : Finset W) :
    0 ≤ ∑ φ : Module.Dual (ZMod 2) W, bitSign (φ v) * (∑ x ∈ X, bitSign (φ x)) ^ 3 := by
  classical
  have h : ∀ φ : Module.Dual (ZMod 2) W, bitSign (φ v) * (∑ x ∈ X, bitSign (φ x)) ^ 3 =
      ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, bitSign (φ (v + x + y + z)) := by
    intro φ
    have hc : (∑ x ∈ X, bitSign (φ x)) ^ 3 =
        ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, bitSign (φ x) * bitSign (φ y) * bitSign (φ z) := by
      rw [pow_succ, sq, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
    rw [hc, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [map_add, bitSign_add]
    ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_nonneg fun x _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun y _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun z _ => ?_
  rw [sum_bitSign_dual]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Fourth moment: the fourth powers of the sign sums add up to at least
`(3 |X|² - 2 |X|) |W*|`. -/
theorem sum_dual_pow_four_sum_bitSign_ge (X : Finset W) :
    (3 * (X.card : ℤ) ^ 2 - 2 * X.card) * (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) ≤
      ∑ φ : Module.Dual (ZMod 2) W, (∑ x ∈ X, bitSign (φ x)) ^ 4 := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X hx ih =>
    have hpt : ∀ φ : Module.Dual (ZMod 2) W, (∑ y ∈ insert x X, bitSign (φ y)) ^ 4 =
        1 + 4 * (bitSign (φ x) * ∑ y ∈ X, bitSign (φ y)) + 6 * (∑ y ∈ X, bitSign (φ y)) ^ 2 +
          4 * (bitSign (φ x) * (∑ y ∈ X, bitSign (φ y)) ^ 3) +
            (∑ y ∈ X, bitSign (φ y)) ^ 4 := by
      intro φ
      rw [sum_insert hx]
      linear_combination (bitSign (φ x) * bitSign (φ x) + 1 +
        4 * bitSign (φ x) * (∑ y ∈ X, bitSign (φ y)) +
          6 * (∑ y ∈ X, bitSign (φ y)) ^ 2) * bitSign_mul_self (φ x)
    have hsum : ∑ φ : Module.Dual (ZMod 2) W, (∑ y ∈ insert x X, bitSign (φ y)) ^ 4 =
        ∑ _φ : Module.Dual (ZMod 2) W, (1 : ℤ) +
          4 * ∑ φ : Module.Dual (ZMod 2) W, bitSign (φ x) * ∑ y ∈ X, bitSign (φ y) +
          6 * ∑ φ : Module.Dual (ZMod 2) W, (∑ y ∈ X, bitSign (φ y)) ^ 2 +
          4 * ∑ φ : Module.Dual (ZMod 2) W, bitSign (φ x) * (∑ y ∈ X, bitSign (φ y)) ^ 3 +
          ∑ φ : Module.Dual (ZMod 2) W, (∑ y ∈ X, bitSign (φ y)) ^ 4 := by
      rw [sum_congr rfl fun φ _ => hpt φ]
      simp only [sum_add_distrib, ← mul_sum]
    have hcard : ((insert x X).card : ℤ) = X.card + 1 := by
      rw [card_insert_of_notMem hx]
      push_cast
      ring
    have h1 := sum_dual_bitSign_mul_sum_nonneg (W := W) x X
    have h3 := sum_dual_bitSign_mul_cube_nonneg (W := W) x X
    have h2 := sum_dual_sq_sum_bitSign (W := W) X
    rw [hsum, h2, hcard, sum_const, card_univ, nsmul_eq_mul, mul_one]
    nlinarith [ih, h1, h3]

/-- Boundary of the quartic law: if every section `X ∩ ker φ` of a cap has at least `g` points and
`|X| = (|X| - 2 g - 1)² + 1`, then `(|X| - g) (2 g + 2)` divides `|W*|`. -/
theorem dvd_card_dual_of_sections_of_eq {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    {g : ℕ} (hsec : ∀ φ : Module.Dual (ZMod 2) W, g ≤ (X.filter fun x => φ x = 0).card)
    (hb : (X.card : ℤ) = ((X.card : ℤ) - 2 * g - 1) ^ 2 + 1) :
    ((X.card : ℤ) - g) * (2 * g + 2) ∣ (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) := by
  classical
  have hX0 : (0 : W) ∉ X := fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)
  have h1 := sum_dual_sum_bitSign (W := W) hX0
  have h2 := sum_dual_sq_sum_bitSign (W := W) X
  have h3 := sum_dual_cube_sum_bitSign (W := W) hcap
  have h4 := sum_dual_pow_four_sum_bitSign_ge (W := W) X
  have hq := sum_quartic_le_of_moments (fun φ : Module.Dual (ZMod 2) W => ∑ x ∈ X, bitSign (φ x))
    (X.card : ℤ) ((X.card : ℤ) - 2 * g) _ rfl h1 h2 h3 h4
  have hterm : ∀ φ : Module.Dual (ZMod 2) W,
      0 ≤ ((∑ x ∈ X, bitSign (φ x)) + ((X.card : ℤ) - 2 * g)) *
        ((X.card : ℤ) - ∑ x ∈ X, bitSign (φ x)) *
          ((∑ x ∈ X, bitSign (φ x)) - ((X.card : ℤ) - 2 * g) + 2) ^ 2 := by
    intro φ
    have hf : (g : ℤ) ≤ ((X.filter fun x => φ x = 0).card : ℤ) := by exact_mod_cast hsec φ
    have hfle : ((X.filter fun x => φ x = 0).card : ℤ) ≤ X.card := by
      exact_mod_cast card_filter_le _ _
    rw [sum_bitSign_eq]
    refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _) <;> linarith
  have hzero : ∑ φ : Module.Dual (ZMod 2) W,
      ((∑ x ∈ X, bitSign (φ x)) + ((X.card : ℤ) - 2 * g)) *
        ((X.card : ℤ) - ∑ x ∈ X, bitSign (φ x)) *
          ((∑ x ∈ X, bitSign (φ x)) - ((X.card : ℤ) - 2 * g) + 2) ^ 2 = 0 := by
    refine le_antisymm (hq.trans (le_of_eq ?_)) (sum_nonneg fun φ _ => hterm φ)
    have hb' : ((X.card : ℤ) - 2 * g - 1) ^ 2 + 1 - X.card = 0 := by linarith
    rw [hb', mul_zero]
  have hpt := (sum_eq_zero_iff_of_nonneg fun φ _ => hterm φ).1 hzero
  have hdiv : ∀ φ : Module.Dual (ZMod 2) W,
      ((X.card : ℤ) + ((X.card : ℤ) - 2 * g)) * ((X.card : ℤ) - ((X.card : ℤ) - 2 * g) + 2) ∣
        ((∑ x ∈ X, bitSign (φ x)) + ((X.card : ℤ) - 2 * g)) *
          ((∑ x ∈ X, bitSign (φ x)) - ((X.card : ℤ) - 2 * g) + 2) := by
    intro φ
    have h0 := hpt φ (mem_univ φ)
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · rw [h0, zero_mul]
        exact dvd_zero _
      · have hs : ∑ x ∈ X, bitSign (φ x) = X.card := by linarith
        rw [hs]
    · have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      rw [h0', mul_zero]
      exact dvd_zero _
  have hsumdiv := dvd_sum fun φ (_ : φ ∈ (univ : Finset (Module.Dual (ZMod 2) W))) => hdiv φ
  have hval : ∑ φ : Module.Dual (ZMod 2) W,
      ((∑ x ∈ X, bitSign (φ x)) + ((X.card : ℤ) - 2 * g)) *
        ((∑ x ∈ X, bitSign (φ x)) - ((X.card : ℤ) - 2 * g) + 2) =
      2 * (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) := by
    have hexp : ∀ φ : Module.Dual (ZMod 2) W,
        ((∑ x ∈ X, bitSign (φ x)) + ((X.card : ℤ) - 2 * g)) *
          ((∑ x ∈ X, bitSign (φ x)) - ((X.card : ℤ) - 2 * g) + 2) =
        (∑ x ∈ X, bitSign (φ x)) ^ 2 + 2 * ∑ x ∈ X, bitSign (φ x) +
          (2 * ((X.card : ℤ) - 2 * g) - ((X.card : ℤ) - 2 * g) ^ 2) := fun φ => by ring
    rw [sum_congr rfl fun φ _ => hexp φ, sum_add_distrib, sum_add_distrib, ← mul_sum, h1, h2,
      sum_const, card_univ, nsmul_eq_mul]
    have hc2 : (X.card : ℤ) + (2 * ((X.card : ℤ) - 2 * g) - ((X.card : ℤ) - 2 * g) ^ 2) = 2 := by
      linear_combination hb
    linear_combination (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) * hc2
  rw [hval] at hsumdiv
  have h2ne : (2 : ℤ) ≠ 0 := by norm_num
  have hfac : ((X.card : ℤ) + ((X.card : ℤ) - 2 * g)) *
      ((X.card : ℤ) - ((X.card : ℤ) - 2 * g) + 2) = 2 * (((X.card : ℤ) - g) * (2 * g + 2)) := by
    ring
  rw [hfac] at hsumdiv
  exact (mul_dvd_mul_iff_left h2ne).1 hsumdiv

end BlockingQuarticMoments

section BlockingQuarticLaw

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- Quartic law of sections: if `1 ≤ g` and every section `X ∩ ker φ` of a cap `X` has at least
`g` points, then `|X| ≤ (|X| - 2 g - 1)² + 1`. -/
theorem card_le_sq_add_one_of_sections {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    {g : ℕ} (hg : 1 ≤ g)
    (hsec : ∀ φ : Module.Dual (ZMod 2) W, g ≤ (X.filter fun x => φ x = 0).card) :
    X.card ≤ (X.card - 2 * g - 1) ^ 2 + 1 := by
  classical
  obtain ⟨h2g, hlt⟩ := card_lt_sq_of_sections hcap hg hsec
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  have hX0 : (0 : W) ∉ X := fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)
  have hDpos : (0 : ℤ) < (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) := by
    exact_mod_cast Fintype.card_pos
  have h1 := sum_dual_sum_bitSign (W := W) hX0
  have h2 := sum_dual_sq_sum_bitSign (W := W) X
  have h3 := sum_dual_cube_sum_bitSign (W := W) hcap
  have h4 := sum_dual_pow_four_sum_bitSign_ge (W := W) X
  have hq := sum_quartic_le_of_moments (fun φ : Module.Dual (ZMod 2) W => ∑ x ∈ X, bitSign (φ x))
    (X.card : ℤ) ((X.card : ℤ) - 2 * g) _ rfl h1 h2 h3 h4
  have hterm : ∀ φ : Module.Dual (ZMod 2) W,
      0 ≤ ((∑ x ∈ X, bitSign (φ x)) + ((X.card : ℤ) - 2 * g)) *
        ((X.card : ℤ) - ∑ x ∈ X, bitSign (φ x)) *
          ((∑ x ∈ X, bitSign (φ x)) - ((X.card : ℤ) - 2 * g) + 2) ^ 2 := by
    intro φ
    have hf : (g : ℤ) ≤ ((X.filter fun x => φ x = 0).card : ℤ) := by exact_mod_cast hsec φ
    have hfle : ((X.filter fun x => φ x = 0).card : ℤ) ≤ X.card := by
      exact_mod_cast card_filter_le _ _
    rw [sum_bitSign_eq]
    refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _) <;> linarith
  have hprod := (sum_nonneg fun φ _ => hterm φ).trans hq
  have hcast : ((X.card - 2 * g : ℕ) : ℤ) = (X.card : ℤ) - 2 * g := by
    rw [Nat.cast_sub h2g.le]
    push_cast
    ring
  have hlt' : (X.card : ℤ) < ((X.card : ℤ) - 2 * g) ^ 2 := by
    rw [← hcast]
    exact_mod_cast hlt
  have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have h2g' : (2 * g : ℤ) < X.card := by exact_mod_cast h2g
  have hm2 : (2 : ℤ) ≤ (X.card : ℤ) - 2 * g := by nlinarith
  have hA : 0 < (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) * X.card *
      ((X.card : ℤ) - 2 * g - 1) := by
    have hn : (0 : ℤ) < X.card := by linarith
    have hm1 : (0 : ℤ) < (X.card : ℤ) - 2 * g - 1 := by linarith
    exact mul_pos (mul_pos hDpos hn) hm1
  have hB : 0 ≤ ((X.card : ℤ) - 2 * g - 1) ^ 2 + 1 - X.card := by
    by_contra hB
    push Not at hB
    have := mul_neg_of_pos_of_neg hA hB
    linarith
  have hcast1 : ((X.card - 2 * g - 1 : ℕ) : ℤ) = (X.card : ℤ) - 2 * g - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub h2g.le]
    push_cast
    ring
  have key : (X.card : ℤ) ≤ ((X.card - 2 * g - 1 : ℕ) : ℤ) ^ 2 + 1 := by
    rw [hcast1]
    linarith
  exact_mod_cast key

/-- A cap meeting every common kernel of two functionals has at least `15` points: each section
`X ∩ ker φ` has at least `5` points, and `|X| ≤ (|X| - 11)² + 1`. -/
theorem fifteen_le_card_of_cap_of_two {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    (h2 : ∀ φ ψ : Module.Dual (ZMod 2) W, ∃ x ∈ X, φ x = 0 ∧ ψ x = 0) : 15 ≤ X.card := by
  have hsec : ∀ φ : Module.Dual (ZMod 2) W, 5 ≤ (X.filter fun x => φ x = 0).card := by
    intro φ
    refine five_le_card_of_cap_of_one (fun a ha b hb h =>
      hcap a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (mem_filter.1 h).1) fun ψ => ?_
    obtain ⟨x, hx, hφ, hψ⟩ := h2 φ ψ
    exact ⟨x, mem_filter.2 ⟨hx, hφ⟩, hψ⟩
  obtain ⟨h2', -⟩ := card_lt_sq_of_sections hcap (by norm_num) hsec
  have h4 := card_le_sq_add_one_of_sections hcap (by norm_num) hsec
  by_contra hlt
  have hj : X.card - 2 * 5 - 1 ≤ 3 := by omega
  have hsq : (X.card - 2 * 5 - 1) ^ 2 ≤ 3 * (X.card - 2 * 5 - 1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hj
  generalize (X.card - 2 * 5 - 1) ^ 2 = Q at h4 hsq
  omega

/-- A cap meeting every common kernel of three functionals has at least `38` points: each section
has at least `15` points, so `|X| ≥ 37`, and `|X| = 37` is the boundary, where `704` would
divide `|W*|`, while `2 • φ = 0` for every `φ` leaves no element of order `11`. -/
theorem thirty_eight_le_card_of_cap_of_three {X : Finset W}
    (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    (h3 : ∀ φ ψ χ : Module.Dual (ZMod 2) W, ∃ x ∈ X, φ x = 0 ∧ ψ x = 0 ∧ χ x = 0) :
    38 ≤ X.card := by
  classical
  have hsec : ∀ φ : Module.Dual (ZMod 2) W, 15 ≤ (X.filter fun x => φ x = 0).card := by
    intro φ
    refine fifteen_le_card_of_cap_of_two (fun a ha b hb h =>
      hcap a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (mem_filter.1 h).1) fun ψ χ => ?_
    obtain ⟨x, hx, hφ, hψ, hχ⟩ := h3 φ ψ χ
    exact ⟨x, mem_filter.2 ⟨hx, hφ⟩, hψ, hχ⟩
  obtain ⟨h2', -⟩ := card_lt_sq_of_sections hcap (by norm_num) hsec
  have h4 := card_le_sq_add_one_of_sections hcap (by norm_num) hsec
  have h37 : 37 ≤ X.card := by
    by_contra hlt
    have hj : X.card - 2 * 15 - 1 ≤ 5 := by omega
    have hsq : (X.card - 2 * 15 - 1) ^ 2 ≤ 5 * (X.card - 2 * 15 - 1) := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hj
    generalize (X.card - 2 * 15 - 1) ^ 2 = Q at h4 hsq
    omega
  rcases h37.lt_or_eq with h | h
  · omega
  · exfalso
    have : Finite (Module.Dual (ZMod 2) W) :=
      Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
        fun a b h => LinearMap.ext (congrFun h)
    let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
    have hb : (X.card : ℤ) = ((X.card : ℤ) - 2 * ((15 : ℕ) : ℤ) - 1) ^ 2 + 1 := by
      rw [← h]
      norm_num
    obtain ⟨c, hc⟩ := dvd_card_dual_of_sections_of_eq hcap hsec hb
    rw [← h] at hc
    have h11z : (11 : ℤ) ∣ (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) :=
      ⟨64 * c, by rw [hc]; push_cast; ring⟩
    have h11 : 11 ∣ Fintype.card (Module.Dual (ZMod 2) W) := by exact_mod_cast h11z
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    obtain ⟨φ, hφ⟩ := exists_prime_addOrderOf_dvd_card 11 h11
    have h2φ : 2 • φ = 0 := by
      rw [two_nsmul]
      exact add_self_zmod_two φ
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h2φ
    rw [hφ] at hdvd
    norm_num at hdvd

end BlockingQuarticLaw

section SaturatedBlockingQuartic

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Quartic blocking law of the class: for a cap `S` with `8 cm (capGraph S) < |V|`, saturated at
every subgroup of index `16`, every outer direction `d` has `76 ≤ |T_d|`. -/
theorem seventy_six_le_card_filter_of_saturated [Fintype V] [DecidableEq V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    76 ≤ (S.filter fun a => a + d ∈ S).card := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hXS : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0), a ∈ S :=
    fun a ha => (mem_filter.1 (mem_filter.1 ha).1).1
  have hXcap : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
      ∀ b ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        a + b ∉ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0) :=
    fun a ha b hb h => hcap a (hXS a ha) b (hXS b hb) (hXS _ h)
  have h3 : ∀ φ₁ φ₂ φ₃ : Module.Dual (ZMod 2) V,
      ∃ x ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        φ₁ x = 0 ∧ φ₂ x = 0 ∧ φ₃ x = 0 := by
    intro φ₁ φ₂ φ₃
    let f : Fin 4 → Module.Dual (ZMod 2) V := ![φ₁, φ₂, φ₃, ψ]
    have hK0 : (0 : V) ∈ univ.filter fun v : V => ∀ i, f i v = 0 :=
      mem_filter.2 ⟨mem_univ _, fun i => map_zero (f i)⟩
    have hKadd : ∀ x ∈ univ.filter (fun v : V => ∀ i, f i v = 0),
        ∀ y ∈ univ.filter (fun v : V => ∀ i, f i v = 0),
          x + y ∈ univ.filter fun v : V => ∀ i, f i v = 0 := fun x hx y hy =>
      mem_filter.2 ⟨mem_univ _, fun i => by
        rw [map_add, (mem_filter.1 hx).2 i, (mem_filter.1 hy).2 i, add_zero]⟩
    have hdK : d ∉ univ.filter fun v : V => ∀ i, f i v = 0 := fun h => by
      have h4 : ψ d = 0 := (mem_filter.1 h).2 3
      rw [hψ] at h4
      exact one_ne_zero h4
    by_contra hno
    have hTK : ∀ u ∈ univ.filter (fun v : V => ∀ i, f i v = 0), ¬ (u ∈ S ∧ u + d ∈ S) := by
      rintro u hu ⟨huS, hud⟩
      have hfu := (mem_filter.1 hu).2
      exact hno ⟨u, mem_filter.2 ⟨mem_filter.2 ⟨huS, hud⟩, hfu 3⟩, hfu 0, hfu 1, hfu 2⟩
    have h32 := thirty_two_mul_card_le_of_avoid hcm hsat hdS hK0 hKadd hdK hTK
    have hKpos : 0 < (univ.filter fun v : V => ∀ i, f i v = 0).card := card_pos.2 ⟨0, hK0⟩
    rcases card_eq_or_le_of_pi_dual f with h | h <;> omega
  have h38 := thirty_eight_le_card_of_cap_of_three hXcap h3
  have hswap : ((S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0)).card =
      ((S.filter fun a => a + d ∈ S).filter (fun a => ¬ ψ a = 0)).card := by
    refine card_nbij' (fun a => a + d) (fun a => a + d) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      refine ⟨⟨ha.1.2, ?_⟩, ?_⟩
      · rw [add_assoc, add_self_zmod_two, add_zero]
        exact ha.1.1
      · rw [map_add, ha.2, hψ, zero_add]
        exact one_ne_zero
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      refine ⟨⟨ha.1.2, ?_⟩, ?_⟩
      · rw [add_assoc, add_self_zmod_two, add_zero]
        exact ha.1.1
      · rw [map_add, hψ]
        rcases zmod_two_cases (ψ a) with h | h
        · exact absurd h ha.2
        · exact h
    · intro a _
      simp only [add_assoc, add_self_zmod_two, add_zero]
    · intro a _
      simp only [add_assoc, add_self_zmod_two, add_zero]
  have hsplit := card_filter_add_card_filter_not (s := S.filter fun a => a + d ∈ S)
    (fun a => ψ a = 0)
  omega

/-- On the class a cap has `76 |V| ≤ |S|² + 75 |S| + 76`. -/
theorem seventy_six_mul_card_le_sq_of_saturated [Fintype V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    76 * Fintype.card V ≤ S.card * S.card + 75 * S.card + 76 := by
  classical
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h : S.card * S.card + 75 * S.card < (75 + 1) * (Fintype.card V - 1) := by
    generalize S.card * S.card = Q at hlt ⊢
    omega
  obtain ⟨d, hd0, hdS, hd⟩ := exists_light_of_sq_lt hcap 75 h
  have h76 := seventy_six_le_card_filter_of_saturated hcap hcm hsat hd0 hdS
  omega

end SaturatedBlockingQuartic

end HadwigerAndPlane
