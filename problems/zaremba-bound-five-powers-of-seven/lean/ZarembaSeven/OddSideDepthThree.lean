import ZarembaSeven.OddSideDepthTwoOddEnds
import ZarembaSeven.OddSideDepthTwoEnds

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The depth-three rows of the gap half.

* `zero_demand_defect` (ZD, every name `V`, each `γ < 2`): the productions `γ` of the even halves
  `X 0 V`, `Y 0 V` carry the equal `κ`, the defect law of the demand link of `hprod` at `(0, γ)` and
  its cofactor laws; the twin of `odd_demand_defect`, `even_demand_defect` for the parent
  production `β = 0`.
* `tree_row_class_zero`, `tree_row_class_one` (class variables): the rows below the even
  production `(1, 3)` of a name of cofactor `2`: the even rows are `(1, 3, 1, 1)` or `(1, 3, 3, 3)`,
  the odd rows one of three forms (A), (B), (C).
* `tree_ends` (TR, the law by the level): at every name the ends of the word at the level
  `2 j' + γ` are affine in the lower left entries of its halves at the level `j'`, and
  `ε V = ε (X γ V) ε (Y γ V)`.
* `depth_three_even_tree` (ET): the end of `A' = X 1 P` at the level `2 (2 j' + γ)` composed with
  the tree recursion at `U = Y 0 A'`: a window on `a (X γ U (j')) / 7 ^ j'`.
* `depth_three_odd_tree` (ET-odd): the same composition at the odd level for `U = Y 1 A'`.
* `depth_three_sign` (T3): `3 ∣ s (X γ U) + ε (Y γ U) s (Y γ U)` at `U = Y 0 A'`.
* `depth_three_rows_forced`: at the gap half the rows at `(X 0 A', Y 0 A')` are of the forms above.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). The class laws split
only by laws (`3 ∣ d` or not; the divisor `t ∣ 9` of the link law prime to `3` or not) and close
each class by `nlinarith` on the height windows, constants. -/

/-- (ZD, the rows below an even production) At every name `V` and for each `γ < 2` the productions
`γ` of the even halves `X 0 V`, `Y 0 V` carry the equal `κ`, the defect law
`s (X 0 V) s (Y 0 V) ∣ s V · s (Y γ (X 0 V)) s (Y γ (Y 0 V))` (the demand link of `hprod` at
`(0, γ)`) and the cofactor laws of that link. The twin of `odd_demand_defect` and
`even_demand_defect` for the parent production `β = 0`. -/
theorem zero_demand_defect {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (V : ι) (γ : ℕ) (hγ : γ < 2)
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) :
    s (Y 0 V) * s (X γ (X 0 V)) * s (Y γ (Y 0 V)) =
        s (X 0 V) * s (X γ (Y 0 V)) * s (Y γ (X 0 V)) ∧
      s (X 0 V) * s (Y 0 V) ∣ s V * (s (Y γ (X 0 V)) * s (Y γ (Y 0 V))) ∧
      s (Y γ (X 0 V)) ∣ s (X 0 V) * s (Y 0 V) * s (Y γ (Y 0 V)) ∧
      s (Y γ (Y 0 V)) ∣ s (X 0 V) * s (Y 0 V) * s (Y γ (X 0 V)) := by
  set P := X 0 V with hP
  set Q := Y 0 V with hQ
  have hl : (Y γ P, Y γ Q, s V + s P * s Q * (-x 0 V), s P * s Q) ∈ Λ := by
    have := hprod 0 (by norm_num) γ hγ V
    have e : (7 : ℤ) ^ 0 * s V - x 0 V * s (X 0 V) * s (Y 0 V) =
        s V + s P * s Q * (-x 0 V) := by rw [hP, hQ]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have h1 : s P * s Q ∣ (s V + s P * s Q * (-x 0 V)) * s (Y γ P) * s (Y γ Q) * 7 ^ N₀ :=
    ⟨s (Y γ Q) * (W N₀ (Y γ P)).a - s (Y γ P) * (W N₀ (Y γ Q)).a, by linear_combination -hL⟩
  have h2 : s P * s Q ∣ (s V * (s (Y γ P) * s (Y γ Q))) * 7 ^ N₀ := by
    have e : (s V * (s (Y γ P) * s (Y γ Q))) * 7 ^ N₀ =
        (s V + s P * s Q * (-x 0 V)) * s (Y γ P) * s (Y γ Q) * 7 ^ N₀ +
          s P * s Q * (x 0 V * s (Y γ P) * s (Y γ Q) * 7 ^ N₀) := by ring
    rw [e]
    exact dvd_add h1 (dvd_mul_right _ _)
  have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
  have hden := h7PQ.pow_right.dvd_of_dvd_mul_right h2
  have hcA := isCoprime_a_cofactor (W N₀ (Y γ P)) (s (Y γ P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y γ Q)) (s (Y γ Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  have hk := hlam 0 (by norm_num) γ hγ V
  have hkap : s Q * s (X γ P) * s (Y γ Q) = s P * s (X γ Q) * s (Y γ P) := by
    refine eq_of_signed _ _ (ε (Y γ P)) (ε (Y γ Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  exact ⟨hkap, hden, hlA, hlB⟩

/-- A positive divisor of `9` prime to `3` is `1`. -/
theorem eq_one_of_dvd_nine {t : ℤ} (ht : 0 < t) (h9 : t ∣ 9) (h3 : ¬ (3 : ℤ) ∣ t) : t = 1 := by
  have hc : IsCoprime t 9 := by
    have := (isCoprime_three_of_not_dvd h3).symm.pow_right (n := 2)
    norm_num at this
    exact this
  rcases Int.isUnit_iff.1 (hc.isUnit_of_dvd' dvd_rfl h9) with h | h
  · exact h
  · omega

/-- A positive divisor of `3` prime to `3` is `1`. -/
theorem eq_one_of_dvd_three {t : ℤ} (ht : 0 < t) (h9 : t ∣ 3) (h3 : ¬ (3 : ℤ) ∣ t) : t = 1 :=
  eq_one_of_dvd_nine ht (h9.trans ⟨3, by norm_num⟩) h3

/-- (Z0, class law of the even rows below the even production of a name of the gap half) With
`3 a d = c b`, `3 ∣ b d`, `d ∣ 3 b`, the even height windows at the cofactors `1` and `3` and the
gcd-closed triple `(3, c, d)`: `(a, b, c, d) = (1, 3, 1, 1)` or `(1, 3, 3, 3)`. -/
theorem tree_row_class_zero {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : 3 * a * d = c * b) (hdef : (3 : ℤ) ∣ b * d) (hld : d ∣ 3 * b)
    (hw1 : 13 * (a * b) ≤ 42) (hw3 : 13 * (c * d) ≤ 126) (hg : GcdClosed 3 c d) :
    (a = 1 ∧ b = 3 ∧ c = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 3 ∧ d = 3) := by
  by_cases h3 : (3 : ℤ) ∣ d
  · right
    have h3c : (3 : ℤ) ∣ c := (hg 3).2.1 dvd_rfl h3
    obtain ⟨c', rfl⟩ := h3c
    obtain ⟨d', rfl⟩ := h3
    have hc' : 0 < c' := by omega
    have hd' : 0 < d' := by omega
    have hcd : c' * d' ≤ 1 := by nlinarith
    have hc1 : c' = 1 := by nlinarith
    have hd1 : d' = 1 := by nlinarith
    subst hc1 hd1
    have hb3 : b = 3 * a := by linarith
    subst hb3
    have ha1 : a = 1 := by nlinarith
    subst ha1
    norm_num
  · left
    have h3b : (3 : ℤ) ∣ b := (Int.prime_three.dvd_or_dvd hdef).resolve_right h3
    obtain ⟨b', rfl⟩ := h3b
    have hb' : 0 < b' := by omega
    have ha1 : a = 1 := by nlinarith
    have hb1 : b' = 1 := by nlinarith
    subst ha1 hb1
    have hd1 : d = 1 := eq_one_of_dvd_nine hd (by simpa using hld) h3
    subst hd1
    have hc1 : c = 1 := by linarith
    subst hc1
    norm_num

/-- (Z1, class law of the odd rows below the even production of a name of the gap half) With
`3 a d = c b`, `3 ∣ b d`, `b ∣ 3 d`, `d ∣ 3 b`, the odd height windows at the cofactors `1` and
`3` and the gcd-closed triples `(1, a, b)`, `(3, c, d)`, the row is of one of three forms:
(A) `b = 3 d`, `c = a`, `3` divides neither `a` nor `d`, `4 ≤ a d ≤ 7`;
(B) `d = 3 b`, `c = 9 a`, `a b = 2`;
(C) `b = d = 3 e`, `c = 3 a`, `3` does not divide `a`, `a e ≤ 7`. -/
theorem tree_row_class_one {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : 3 * a * d = c * b) (hdef : (3 : ℤ) ∣ b * d) (hlb : b ∣ 3 * d) (hld : d ∣ 3 * b)
    (hw1 : 13 * (a * b) ≤ 294) (hw1' : 294 ≤ 239 * (a * b))
    (hw3 : 13 * (c * d) ≤ 882) (hw3' : 882 ≤ 239 * (c * d))
    (hg1 : GcdClosed 1 a b) (hg : GcdClosed 3 c d) :
    (¬ (3 : ℤ) ∣ d ∧ b = 3 * d ∧ c = a ∧ ¬ (3 : ℤ) ∣ a ∧ 4 ≤ a * d ∧ a * d ≤ 7) ∨
      (d = 3 * b ∧ c = 9 * a ∧ a * b = 2) ∨
      (∃ e, b = 3 * e ∧ d = 3 * e ∧ c = 3 * a ∧ ¬ (3 : ℤ) ∣ a ∧ a * e ≤ 7) := by
  have no33 : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) := by
    rintro ⟨h1, h2⟩
    have := (hg1 3).2.2 h1 h2
    norm_num at this
  by_cases h3 : (3 : ℤ) ∣ d
  · right
    have h3c : (3 : ℤ) ∣ c := (hg 3).2.1 dvd_rfl h3
    obtain ⟨c', rfl⟩ := h3c
    obtain ⟨d', rfl⟩ := h3
    have hc' : 0 < c' := by omega
    have hd' : 0 < d' := by omega
    have hk' : 3 * a * d' = c' * b := by linarith
    have hdb : d' ∣ b := (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 hld
    obtain ⟨t, rfl⟩ := hdb
    have ht : 0 < t := pos_of_mul_pos_right hb hd'.le
    have ht9 : t ∣ 9 := by
      have h' : d' * t ∣ d' * 9 := by
        have e : 3 * (3 * d') = d' * 9 := by ring
        rw [← e]
        exact hlb
      exact (mul_dvd_mul_iff_left hd'.ne').1 h'
    have hat : 3 * a = c' * t := by
      have e : d' * (3 * a) = d' * (c' * t) := by linear_combination hk'
      exact mul_left_cancel₀ hd'.ne' e
    by_cases h3t : (3 : ℤ) ∣ t
    · right
      obtain ⟨t', rfl⟩ := h3t
      have ht' : 0 < t' := by omega
      have hac : a = c' * t' := by linarith
      have ht3 : t' ∣ 3 := (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1
        (by simpa [show (9 : ℤ) = 3 * 3 by norm_num] using ht9)
      by_cases h3t' : (3 : ℤ) ∣ t'
      · exfalso
        obtain ⟨u, rfl⟩ := h3t'
        exact no33 ⟨⟨c' * u, by rw [hac]; ring⟩, ⟨d' * u * 3, by ring⟩⟩
      · have ht1 : t' = 1 := eq_one_of_dvd_three ht' ht3 h3t'
        subst ht1
        have hac1 : a = c' := by linarith
        subst hac1
        have h3a : ¬ (3 : ℤ) ∣ a := fun h => no33 ⟨h, ⟨d', by ring⟩⟩
        refine ⟨d', by ring, rfl, rfl, h3a, ?_⟩
        nlinarith
    · left
      have ht1 : t = 1 := eq_one_of_dvd_nine ht ht9 h3t
      subst ht1
      have hc9 : c' = 3 * a := by linarith
      subst hc9
      refine ⟨by ring, by ring, ?_⟩
      have h1 : a * d' ≤ 2 := by nlinarith
      have h2 : 2 ≤ a * d' := by nlinarith
      nlinarith
  · left
    have h3b : (3 : ℤ) ∣ b := (Int.prime_three.dvd_or_dvd hdef).resolve_right h3
    obtain ⟨m, rfl⟩ := h3b
    have hm : 0 < m := by omega
    have hmd : m ∣ d := (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 hlb
    have hdm : d ∣ m := by
      have hc9 : IsCoprime d 9 := by
        have := (isCoprime_three_of_not_dvd h3).symm.pow_right (n := 2)
        norm_num at this
        exact this
      have e : 3 * (3 * m) = 9 * m := by ring
      rw [e] at hld
      exact hc9.dvd_of_dvd_mul_left hld
    have hmd' : m = d := Int.dvd_antisymm hm.le hd.le hmd hdm
    subst hmd'
    have hca : c = a := by
      have e : (3 * m) * c = (3 * m) * a := by linear_combination -hk
      exact mul_left_cancel₀ (by positivity) e
    subst hca
    have h3c : ¬ (3 : ℤ) ∣ c := fun h => h3 ((hg 3).1 dvd_rfl h)
    refine ⟨h3, rfl, rfl, h3c, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-- (TR, the tree recursion by the level) At every name `V`, every level `j' ≥ N₀` and `γ < 2`, the
ends of the word of `V` at the level `2 j' + γ` are fixed by the lower left entries of its halves
at the level `j'`: `s (X γ V) a (V) = 7 ^ γ s V 7 ^ j' a (X γ V) + ε (X γ V) s (Y γ V)`,
`s (Y γ V) b (V) = 7 ^ γ s V 7 ^ j' a (Y γ V) - ε (Y γ V) s (X γ V)`, and
`ε V = ε (X γ V) ε (Y γ V)`. -/
theorem tree_ends {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (V : ι) (j' γ : ℕ) (hγ : γ < 2) (hj : N₀ ≤ j') :
    s (X γ V) * (W (2 * j' + γ) V).a =
        7 ^ γ * s V * 7 ^ j' * (W j' (X γ V)).a + ε (X γ V) * s (Y γ V) ∧
      s (Y γ V) * (W (2 * j' + γ) V).b =
        7 ^ γ * s V * 7 ^ j' * (W j' (Y γ V)).a - ε (Y γ V) * s (X γ V) ∧
      ε V = ε (X γ V) * ε (Y γ V) := by
  have hR : (7 : ℤ) ^ j' ≠ 0 := pow_ne_zero _ (by norm_num)
  have hF := hq (2 * j' + γ) (by omega) V
  rw [hW j' hj γ hγ V, pow_seven_bits] at hF
  have ha := fold_a_gen (W j' (X γ V)) (W j' (Y γ V)) (x γ V) (7 ^ j') (7 ^ γ) (s V)
    (s (X γ V)) (s (Y γ V)) hR (hq j' hj _) (hq j' hj _) hF
  have hb := fold_b_gen (W j' (X γ V)) (W j' (Y γ V)) (x γ V) (7 ^ j') (7 ^ γ) (s V)
    (s (X γ V)) (s (Y γ V)) hR (hq j' hj _) (hq j' hj _) hF
  rw [hdet j' hj] at ha hb
  have hd := hdet (2 * j' + γ) (by omega) V
  rw [hW j' hj γ hγ V, det_junctionMat, hdet j' hj, hdet j' hj] at hd
  rw [hW j' hj γ hγ V]
  exact ⟨by linear_combination ha, by linear_combination hb, hd.symm⟩

/-- (ET, the composed even end) At a name `P` with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` of a
lettered binary carried system, with `A' = X 1 P` and `U = Y 0 A'` (cofactor `3`), at every level
`j = 2 j' + γ` with `j' ≥ N₀`: `3 s (X γ U) b (A' (2 j)) =
2 · 7 ^ j (3 · 7 ^ γ 7 ^ j' a (X γ U (j')) + ε (X γ U) s (Y γ U)) - ε U s (X γ U)`. The end window
of `A'` at the level `2 j` is a window on `a (X γ U (j')) / 7 ^ j'`, one step down the tree. -/
theorem depth_three_even_tree {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
        (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (j' γ : ℕ) (hγ : γ < 2)
    (hj : N₀ ≤ j') :
    3 * s (X γ (Y 0 (X 1 P))) * (W (2 * (2 * j' + γ)) (X 1 P)).b =
      2 * 7 ^ (2 * j' + γ) * (3 * 7 ^ γ * 7 ^ j' * (W j' (X γ (Y 0 (X 1 P)))).a +
        ε (X γ (Y 0 (X 1 P))) * s (Y γ (Y 0 (X 1 P)))) -
        ε (Y 0 (X 1 P)) * s (X γ (Y 0 (X 1 P))) := by
  obtain ⟨-, hl1, -⟩ :=
    depth_two_even_forced N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod
      hlink hP hA' hA
  have hE := (depth_two_even_ends N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod
    hlink hP hA' hA (2 * j' + γ) (by omega)).1
  obtain ⟨ha, -, -⟩ := tree_ends N₀ s ε x X Y W hW hq hdet (Y 0 (X 1 P)) j' γ hγ hj
  rw [hl1] at ha
  linear_combination s (X γ (Y 0 (X 1 P))) * hE + 2 * 7 ^ (2 * j' + γ) * ha

/-- (T3, the 3-adic law of the rows at `U = Y 0 A'`) At a name `P` with
`(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` of a lettered binary carried system, for each `γ < 2`:
`3 ∣ s (X γ U) + ε (Y γ U) s (Y γ U)`, where `U = Y 0 (X 1 P)`. From `period_residue_right` at
`(X 1 P, 0, γ)`, `7 ^ k ≡ 1 (mod 3)` and `ε U = ε (X γ U) ε (Y γ U)`. -/
theorem depth_three_sign {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
        (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (γ : ℕ) (hγ : γ < 2) :
    (3 : ℤ) ∣ s (X γ (Y 0 (X 1 P))) + ε (Y γ (Y 0 (X 1 P))) * s (Y γ (Y 0 (X 1 P))) := by
  obtain ⟨he1, hl1, -⟩ :=
    depth_two_even_forced N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod
      hlink hP hA' hA
  have hPR := period_residue_right N₀ s ε x X Y W hW hq hdet (X 1 P) 0 γ (by norm_num) hγ N₀
    le_rfl
  obtain ⟨-, -, hεU⟩ := tree_ends N₀ s ε x X Y W hW hq hdet (Y 0 (X 1 P)) N₀ γ hγ le_rfl
  set U := Y 0 (X 1 P) with hU
  rw [hl1, hA', he1, hεU] at hPR
  obtain ⟨r, hr⟩ := hPR
  obtain ⟨m, hm⟩ := sub_dvd_pow_sub_pow (7 : ℤ) 1 (2 * N₀ + γ)
  rw [one_pow] at hm
  have hX2 : ε (X γ U) ^ 2 = 1 := by rcases hε (X γ U) with h | h <;> rw [h] <;> norm_num
  have hY2 : ε (Y γ U) ^ 2 = 1 := by rcases hε (Y γ U) with h | h <;> rw [h] <;> norm_num
  refine ⟨ε (Y γ U) * s (Y γ U) + 4 * ε (Y γ U) * s (Y γ U) * m -
    ε (X γ U) * ε (Y γ U) * r, ?_⟩
  linear_combination (-(ε (X γ U) * ε (Y γ U))) * hr +
    (-(s (X γ U)) * ε (Y γ U) ^ 2 + 2 * ε (Y γ U) * s (Y γ U) * 7 ^ (2 * N₀ + γ)) * hX2 +
    (-(s (X γ U))) * hY2 + (2 * ε (Y γ U) * s (Y γ U)) * hm

/-- (Z, the rows at `U = Y 0 A'` forced) At a name `P` with
`(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` of a lettered binary carried system, with
`A' = X 1 P`, `V = X 0 A'` (cofactor `1`) and
`U = Y 0 A'` (cofactor `3`): the even rows `(s (X 0 V), s (Y 0 V), s (X 0 U), s (Y 0 U))` are
`(1, 3, 1, 1)` or `(1, 3, 3, 3)`, and the odd rows `(a, b, c, d) = (s (X 1 V), s (Y 1 V),
s (X 1 U), s (Y 1 U))` are of the forms (A), (B), (C) of `tree_row_class_one`. -/
theorem depth_three_rows_forced {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
        (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) :
    ((s (X 0 (X 0 (X 1 P))) = 1 ∧ s (Y 0 (X 0 (X 1 P))) = 3 ∧ s (X 0 (Y 0 (X 1 P))) = 1 ∧
        s (Y 0 (Y 0 (X 1 P))) = 1) ∨
      (s (X 0 (X 0 (X 1 P))) = 1 ∧ s (Y 0 (X 0 (X 1 P))) = 3 ∧ s (X 0 (Y 0 (X 1 P))) = 3 ∧
        s (Y 0 (Y 0 (X 1 P))) = 3)) ∧
    ((¬ (3 : ℤ) ∣ s (Y 1 (Y 0 (X 1 P))) ∧ s (Y 1 (X 0 (X 1 P))) = 3 * s (Y 1 (Y 0 (X 1 P))) ∧
        s (X 1 (Y 0 (X 1 P))) = s (X 1 (X 0 (X 1 P))) ∧ ¬ (3 : ℤ) ∣ s (X 1 (X 0 (X 1 P))) ∧
        4 ≤ s (X 1 (X 0 (X 1 P))) * s (Y 1 (Y 0 (X 1 P))) ∧
        s (X 1 (X 0 (X 1 P))) * s (Y 1 (Y 0 (X 1 P))) ≤ 7) ∨
      (s (Y 1 (Y 0 (X 1 P))) = 3 * s (Y 1 (X 0 (X 1 P))) ∧
        s (X 1 (Y 0 (X 1 P))) = 9 * s (X 1 (X 0 (X 1 P))) ∧
        s (X 1 (X 0 (X 1 P))) * s (Y 1 (X 0 (X 1 P))) = 2) ∨
      (∃ e, s (Y 1 (X 0 (X 1 P))) = 3 * e ∧ s (Y 1 (Y 0 (X 1 P))) = 3 * e ∧
        s (X 1 (Y 0 (X 1 P))) = 3 * s (X 1 (X 0 (X 1 P))) ∧ ¬ (3 : ℤ) ∣ s (X 1 (X 0 (X 1 P))) ∧
        s (X 1 (X 0 (X 1 P))) * e ≤ 7)) := by
  obtain ⟨he1, hl1, -⟩ :=
    depth_two_even_forced N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod
      hlink hP hA' hA
  set A' := X 1 P with hA'def
  have h32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have row : ∀ γ, γ < 2 →
      3 * s (X γ (X 0 A')) * s (Y γ (Y 0 A')) = s (X γ (Y 0 A')) * s (Y γ (X 0 A')) ∧
      (3 : ℤ) ∣ s (Y γ (X 0 A')) * s (Y γ (Y 0 A')) ∧
      s (Y γ (X 0 A')) ∣ 3 * s (Y γ (Y 0 A')) ∧ s (Y γ (Y 0 A')) ∣ 3 * s (Y γ (X 0 A')) := by
    intro γ hγ
    obtain ⟨hk, hden, hlA, hlB⟩ := zero_demand_defect N₀ s ε x X Y Λ W A' γ hγ hq hdet hs hε h7
      hlam hprod hlink
    rw [he1, hl1, hA'] at *
    refine ⟨by linear_combination hk, ?_, by simpa using hlA, by simpa using hlB⟩
    have h' : (3 : ℤ) ∣ 2 * (s (Y γ (X 0 A')) * s (Y γ (Y 0 A'))) := by simpa using hden
    exact h32.dvd_of_dvd_mul_left h'
  obtain ⟨k0, d0, -, l0⟩ := row 0 (by norm_num)
  obtain ⟨k1, d1, lb1, l1⟩ := row 1 (by norm_num)
  obtain ⟨loV, -, -⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (X 0 A')
  obtain ⟨loU, -, gU⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 0 A')
  obtain ⟨oV, oV', gV1⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (X 0 A')
  obtain ⟨oU, oU', gU1⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 0 A')
  rw [he1] at loV oV oV' gV1
  rw [hl1] at loU gU oU oU' gU1
  refine ⟨tree_row_class_zero (hs _) (hs _) (hs _) (hs _) k0 d0 l0 (by linarith) (by linarith) gU,
    tree_row_class_one (hs _) (hs _) (hs _) (hs _) k1 d1 lb1 l1 (by linarith) (by linarith)
      (by linarith) (by linarith) gV1 gU1⟩

/-- (ET-odd, the composed odd end) At a name `P` with `(s (X 1 P), s (Y 1 P)) = (2, 12)` of a binary
carried system, with `A' = X 1 P` and `U = Y 1 A'` (cofactor `L₁`), at every level
`j = 2 j' + γ` with `j' ≥ N₀`: `L₁ s (X γ U) b (A' (2 j + 1)) =
14 · 7 ^ j (7 ^ γ L₁ 7 ^ j' a (X γ U (j')) + ε (X γ U) s (Y γ U)) - ε U s (X 1 A') s (X γ U)`. -/
theorem depth_three_odd_tree {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12) (j' γ : ℕ) (hγ : γ < 2) (hj : N₀ ≤ j') :
    s (Y 1 (X 1 P)) * s (X γ (Y 1 (X 1 P))) * (W (2 * (2 * j' + γ) + 1) (X 1 P)).b =
      14 * 7 ^ (2 * j' + γ) *
        (7 ^ γ * s (Y 1 (X 1 P)) * 7 ^ j' * (W j' (X γ (Y 1 (X 1 P)))).a +
        ε (X γ (Y 1 (X 1 P))) * s (Y γ (Y 1 (X 1 P)))) -
        ε (Y 1 (X 1 P)) * s (X 1 (X 1 P)) * s (X γ (Y 1 (X 1 P))) := by
  have hE := (depth_two_odd_ends N₀ s ε x X Y W P hW hq hdet hA' hA (2 * j' + γ) (by omega)).1
  obtain ⟨ha, -, -⟩ := tree_ends N₀ s ε x X Y W hW hq hdet (Y 1 (X 1 P)) j' γ hγ hj
  linear_combination s (X γ (Y 1 (X 1 P))) * hE + 14 * 7 ^ (2 * j' + γ) * ha

end ZarembaSeven
