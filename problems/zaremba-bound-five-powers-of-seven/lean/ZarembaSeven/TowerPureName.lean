import ZarembaSeven.OddOrbitSysYShift
import ZarembaSeven.PureRowLaws
import ZarembaSeven.TranslateFolds

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! No tower system has a name of cofactor one.

Read at its level `k`, a tower system with the hypotheses of `oddOrb_sysY_shift` has the
level `R = 7 ^ (2 ^ k - 1)`, odd and one modulo three, and at every name `U` the denominator
equation `7 s U R = x U s (X U) s (Y U) R + b (X U) s (Y U) - s (X U) b (Y U)` together with
the window `5 |7 s U - x U s (X U) s (Y U)| < 3 s (X U) s (Y U)` of its production link; the
determinants are units, so the upper right entries are prime to the denominators.

* `tower_pure_halves_core`: a name of cofactor one has one child of cofactor one; the other
  child has cofactor two, three or four.
* `tower_pure_pair_core`: if `V` and its child `C` have cofactor one and `D` is the other
  child, then `X C` has cofactor one, and either `s D = s (X D) = s (Y D) = s (Y C) = 3` or
  `s D = s (X D) = 2`, `s (Y D) = s (Y C) = 4`; in both rows `x D = 2`.
* `tower_three_equal_core`: a name of cofactor three whose children have equal cofactors has
  children of cofactor three and connector two.
* `tower_three_residue_core`: if a name of that row has two children of that row, then modulo
  three the upper right entries of `Y (X U)` and `Y (Y U)` are one, their lower left entries
  are `-ε`, the production link of `U` makes these differ by `R`, and `hlam` at `U`
  makes the signs equal.
* `tower_level_empty`: along the children of cofactor one of `star` the pair law fixes the
  rows of `Y V₁` and `Y (X V₁)`; `hkap` on the production link of `V₁` and `hlam` at
  `Y V₁` give equal cofactors to the children of both children of `Y V₁`, and the residue
  law closes.
* `tower_system_empty`: the hypotheses of `oddOrb_sysY_shift` have no instance, for any type
  of names.

Decide sites: none (no `decide`, `interval_cases` or `fin_cases`). The
case splits on `p, u ∈ {2, 3, 4}` and on the cofactors left by the window are `omega`
disjunctions over bounds proved by `nlinarith`. -/

/-- The window of a production bounds the product of the cofactors of its children. -/
theorem tower_window_bounds (p x a c : ℤ) (hx2 : 2 ≤ x) (hx5 : x ≤ 5) (ha : 0 < a) (hc : 0 < c)
    (h : 5 * |7 * p - x * a * c| < 3 * (a * c)) : a * c < 5 * p ∧ 5 * p < 4 * (a * c) := by
  have hm : 0 < a * c := mul_pos ha hc
  have h1 := le_abs_self (7 * p - x * a * c)
  have h2 := neg_abs_le (7 * p - x * a * c)
  have h3 : 0 ≤ (x - 2) * (a * c) := mul_nonneg (by linarith) hm.le
  have h4 : 0 ≤ (5 - x) * (a * c) := mul_nonneg (by linarith) hm.le
  constructor <;> nlinarith

/-- A matrix of determinant one or minus one has no common divisor `d ≥ 2` of its upper
entries. -/
theorem tower_not_dvd_b (M : Mat) (d : ℤ) (hd : 2 ≤ d) (hunit : det M = 1 ∨ det M = -1)
    (hq : d ∣ M.q) (hb : d ∣ M.b) : False := by
  have h : d ∣ det M := by
    change d ∣ M.q * M.s - M.a * M.b
    exact dvd_sub (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_right hb _)
  rcases hunit with h1 | h1
  · rw [h1] at h
    have := Int.le_of_dvd one_pos h
    omega
  · rw [h1, dvd_neg] at h
    have := Int.le_of_dvd one_pos h
    omega

/-- Two positive numbers times signs one or minus one that agree are equal, with equal signs. -/
theorem tower_sign_cancel (P Q e₁ e₂ : ℤ) (hP : 0 < P) (hQ : 0 < Q) (h₁ : e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 1 ∨ e₂ = -1) (h : e₁ * P = e₂ * Q) : P = Q ∧ e₁ = e₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> constructor <;> linarith

/-- The powers of seven are odd and one modulo three. -/
theorem tower_seven_pow_mod (n : ℕ) : (7 : ℤ) ^ n % 2 = 1 ∧ (7 : ℤ) ^ n % 3 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize (7 : ℤ) ^ n = z at ih ⊢
    omega

/-- A name of cofactor one has one child of cofactor one; the other child has cofactor two,
three or four. -/
theorem tower_pure_halves_core (a c x R bX bY : ℤ) (ha : 0 < a) (hc : 0 < c) (hx2 : 2 ≤ x)
    (hx5 : x ≤ 5) (hR : R % 2 = 1) (hw : 5 * |7 * 1 - x * a * c| < 3 * (a * c))
    (hC : 7 * 1 * R = x * a * c * R + bX * c - a * bY) :
    (a = 1 ∧ 2 ≤ c ∧ c ≤ 4) ∨ (c = 1 ∧ 2 ≤ a ∧ a ≤ 4) := by
  obtain ⟨hm1, hm2⟩ := tower_window_bounds 1 x a c hx2 hx5 ha hc hw
  by_cases ha1 : a = 1
  · subst ha1
    left
    omega
  · by_cases hc1 : c = 1
    · subst hc1
      right
      omega
    · exfalso
      have ha2 : 2 ≤ a := by omega
      have hc2 : 2 ≤ c := by omega
      have hA : a ≤ 2 := by nlinarith
      have hB : c ≤ 2 := by nlinarith
      obtain rfl : a = 2 := by omega
      obtain rfl : c = 2 := by omega
      have e : 7 * R = 4 * (x * R) + 2 * bX - 2 * bY := by linear_combination hC
      omega

/-- The pair law: `p` is the cofactor of the other child `D` of a name of cofactor one whose
child `C` has cofactor one, `c₁ = s (X C)`, `u = s (Y C)`, `a = s (X D)`, `c = s (Y D)`,
`x = x D`; `hrel` is `hlam` at the name, `hw` and `hC` are the window and the denominator
equation at `D`, `hX` and `hY` the coprimality of the children of `D`. -/
theorem tower_pure_pair_core (p u c₁ a c x R bX bY : ℤ) (hp2 : 2 ≤ p) (hp4 : p ≤ 4)
    (hK : (c₁ = 1 ∧ 2 ≤ u ∧ u ≤ 4) ∨ (u = 1 ∧ 2 ≤ c₁ ∧ c₁ ≤ 4)) (ha : 0 < a) (hc : 0 < c)
    (hx2 : 2 ≤ x) (hx5 : x ≤ 5) (hrel : p * c₁ * c = a * u)
    (hw : 5 * |7 * p - x * a * c| < 3 * (a * c))
    (hC : 7 * p * R = x * a * c * R + bX * c - a * bY) (hR2 : R % 2 = 1) (hR3 : R % 3 = 1)
    (hX : ∀ d : ℤ, 2 ≤ d → d ∣ a * R → ¬ d ∣ bX)
    (hY : ∀ d : ℤ, 2 ≤ d → d ∣ c * R → ¬ d ∣ bY) :
    c₁ = 1 ∧ ((p = 3 ∧ u = 3 ∧ a = 3 ∧ c = 3 ∧ x = 2) ∨
      (p = 2 ∧ u = 4 ∧ a = 2 ∧ c = 4 ∧ x = 2)) := by
  obtain ⟨hm1, hm2⟩ := tower_window_bounds p x a c hx2 hx5 ha hc hw
  have hw1 : 5 * (7 * p - x * a * c) < 3 * (a * c) := by
    linarith [le_abs_self (7 * p - x * a * c)]
  have hw2 : 5 * (x * a * c - 7 * p) < 3 * (a * c) := by
    linarith [neg_abs_le (7 * p - x * a * c)]
  have hX' : ∀ d : ℤ, 2 ≤ d → d ∣ a → ¬ d ∣ bX := fun d hd h =>
    hX d hd (dvd_mul_of_dvd_left h R)
  have hY' : ∀ d : ℤ, 2 ≤ d → d ∣ c → ¬ d ∣ bY := fun d hd h =>
    hY d hd (dvd_mul_of_dvd_left h R)
  rcases hK with ⟨rfl, hu2, hu4⟩ | ⟨rfl, hc2, hc4⟩
  · refine ⟨rfl, ?_⟩
    have hrel' : p * c = a * u := by linarith
    have e : 7 * p * R = a * c * (x * R) + bX * c - a * bY := by linear_combination hC
    clear hrel hw hC hX hY
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl <;>
      rcases (show u = 2 ∨ u = 3 ∨ u = 4 by omega) with rfl | rfl | rfl
    · have h1 : a ≤ 3 := by nlinarith
      have h2 : 2 ≤ a := by nlinarith
      rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
      · obtain rfl : c = 2 := by omega
        have := hX' 2 le_rfl (by norm_num)
        have := hY' 2 le_rfl (by norm_num)
        omega
      · obtain rfl : c = 3 := by omega
        omega
    · have h1 : a ≤ 2 := by nlinarith
      obtain ⟨rfl, rfl⟩ : a = 2 ∧ c = 3 := by omega
      have := hX' 2 le_rfl (by norm_num)
      omega
    · have h1 : a ≤ 2 := by nlinarith
      have h2 : 2 ≤ a := by nlinarith
      obtain ⟨rfl, rfl⟩ : a = 2 ∧ c = 4 := by omega
      omega
    · have h1 : a ≤ 4 := by nlinarith
      obtain ⟨rfl, rfl⟩ : a = 3 ∧ c = 2 := by omega
      have := hX' 3 (by norm_num) (by norm_num)
      omega
    · have h1 : a ≤ 3 := by nlinarith
      have h2 : 2 ≤ a := by nlinarith
      rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
      · obtain rfl : c = 2 := by omega
        omega
      · obtain rfl : c = 3 := by omega
        omega
    · have h1 : a ≤ 3 := by nlinarith
      obtain ⟨rfl, rfl⟩ : a = 3 ∧ c = 4 := by omega
      have := hX' 3 (by norm_num) (by norm_num)
      omega
    · have h1 : c ≤ 3 := by nlinarith
      have h2 : 2 ≤ c := by nlinarith
      rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl
      · obtain rfl : a = 4 := by omega
        have := hX' 2 le_rfl (by norm_num)
        omega
      · obtain rfl : a = 6 := by omega
        have := hX' 2 le_rfl (by norm_num)
        omega
    · have h1 : a ≤ 5 := by nlinarith
      obtain ⟨rfl, rfl⟩ : a = 4 ∧ c = 3 := by omega
      have := hX' 2 le_rfl (by norm_num)
      omega
    · have h1 : a ≤ 4 := by nlinarith
      have h2 : 3 ≤ a := by nlinarith
      rcases (show a = 3 ∨ a = 4 by omega) with rfl | rfl
      · obtain rfl : c = 3 := by omega
        omega
      · obtain rfl : c = 4 := by omega
        have := hX' 2 le_rfl (by norm_num)
        have := hY' 2 le_rfl (by norm_num)
        omega
  · exfalso
    have hac : a = p * c₁ * c := by linarith
    subst hac
    have h5 : p * (c₁ * c * c) < p * 5 := by linarith
    have h6 : c₁ * c * c < 5 := lt_of_mul_lt_mul_left h5 (by linarith)
    have hc1 : c ≤ 1 := by
      by_contra hn
      have hcc : 4 ≤ c * c := by nlinarith
      nlinarith
    obtain rfl : c = 1 := by omega
    have hdvd : p ∣ bX := ⟨7 * R - x * c₁ * R + c₁ * bY, by linear_combination (-1 : ℤ) * hC⟩
    exact hX p hp2 ⟨c₁ * 1 * R, by ring⟩ hdvd

/-- A name of cofactor three whose children have equal cofactors `u` has `u = 3` and
connector two. -/
theorem tower_three_equal_core (u x R bX bY : ℤ) (hu : 0 < u) (hx2 : 2 ≤ x) (hx5 : x ≤ 5)
    (hw : 5 * |7 * 3 - x * u * u| < 3 * (u * u))
    (hC : 7 * 3 * R = x * u * u * R + bX * u - u * bY) (hR : R % 2 = 1) : u = 3 ∧ x = 2 := by
  obtain ⟨hm1, hm2⟩ := tower_window_bounds 3 x u u hx2 hx5 hu hu hw
  have hw1 : 5 * (7 * 3 - x * u * u) < 3 * (u * u) := by
    linarith [le_abs_self (7 * 3 - x * u * u)]
  have hw2 : 5 * (x * u * u - 7 * 3) < 3 * (u * u) := by
    linarith [neg_abs_le (7 * 3 - x * u * u)]
  have h1 : u ≤ 3 := by nlinarith
  have h2 : 2 ≤ u := by nlinarith
  rcases (show u = 2 ∨ u = 3 by omega) with rfl | rfl
  · have e : 21 * R = 4 * (x * R) + 2 * bX - 2 * bY := by linear_combination hC
    omega
  · omega

/-- The residue law modulo three: the denominator equations of the two children of a name of
row `(3; 3, 3)`, the coprimality of the grandchildren, their determinants, the production link
and `hlam` are contradictory. -/
theorem tower_three_residue_core (R bXX bA bXY bB aA aB zA zB eA eB : ℤ) (hR : R % 3 = 1)
    (hCX : bXX - bA = R) (hCY : bXY - bB = R) (h₁ : ¬ 3 ∣ bXX) (h₂ : ¬ 3 ∣ bA)
    (h₃ : ¬ 3 ∣ bXY) (h₄ : ¬ 3 ∣ bB) (hdA : 3 * zA - aA * bA = eA)
    (hdB : 3 * zB - aB * bB = eB) (hl : aA - aB = R) (he : eA = eB) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, bA = 3 * t + 1 := ⟨bA / 3, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', bB = 3 * t' + 1 := ⟨bB / 3, by omega⟩
  have eA' : 3 * zA - 3 * (aA * t) - aA = eA := by linear_combination hdA
  have eB' : 3 * zB - 3 * (aB * t') - aB = eB := by linear_combination hdB
  omega

/-- One level of a tower system: the level `r` (odd, one modulo three), the matrices `M` with
denominators `s U * r`, the denominator equations, unit determinants, the windows and links of
the productions, `hlam` and `hkap` on the production links admit no name of cofactor one. -/
theorem tower_level_empty {ι : Type*} (s ε x : ι → ℤ) (X Y : ι → ι) (r : ℤ) (M : ι → Mat)
    (hr2 : r % 2 = 1) (hr3 : r % 3 = 1) (hs : ∀ U, 0 < s U) (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5)
    (hq : ∀ U, (M U).q = s U * r)
    (hC : ∀ U, 7 * s U * r =
      x U * s (X U) * s (Y U) * r + (M (X U)).b * s (Y U) - s (X U) * (M (Y U)).b)
    (hdet : ∀ U, det (M U) = ε U) (hunit : ∀ U, ε U = 1 ∨ ε U = -1)
    (hwin : ∀ U, 5 * |7 * s U - x U * s (X U) * s (Y U)| < 3 * (s (X U) * s (Y U)))
    (hlink : ∀ U, s (X U) * s (Y U) *
      (s (Y (Y U)) * (M (Y (X U))).a - s (Y (X U)) * (M (Y (Y U))).a) =
      (7 * s U - x U * s (X U) * s (Y U)) * s (Y (X U)) * s (Y (Y U)) * r)
    (hlam : ∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hkap : ∀ U, s (X U) * s (Y U) *
      (s (Y (Y U)) * s (X (Y (Y U))) * ε (X (Y (X U))) * s (Y (Y (X U))) -
        s (Y (X U)) * s (X (Y (X U))) * ε (X (Y (Y U))) * s (Y (Y (Y U)))) = 0)
    (star : ι) (hstar : s star = 1) : False := by
  have cop : ∀ U (d : ℤ), 2 ≤ d → d ∣ s U * r → ¬ d ∣ (M U).b := by
    intro U d hd hdq hdb
    exact tower_not_dvd_b (M U) d hd (by rw [hdet U]; exact hunit U)
      (by rw [hq U]; exact hdq) hdb
  have K1 : ∀ V, s V = 1 → (s (X V) = 1 ∧ 2 ≤ s (Y V) ∧ s (Y V) ≤ 4) ∨
      (s (Y V) = 1 ∧ 2 ≤ s (X V) ∧ s (X V) ≤ 4) := by
    intro V hV
    have hw := hwin V
    have hc := hC V
    rw [hV] at hw hc
    exact tower_pure_halves_core (s (X V)) (s (Y V)) (x V) r (M (X V)).b (M (Y V)).b (hs _)
      (hs _) (hx V).1 (hx V).2 hr2 hw hc
  have pair : ∀ V C D, s V = 1 → s C = 1 → ((C = X V ∧ D = Y V) ∨ (C = Y V ∧ D = X V)) →
      2 ≤ s D → s D ≤ 4 →
      s (X C) = 1 ∧ ((s D = 3 ∧ s (Y C) = 3 ∧ s (X D) = 3 ∧ s (Y D) = 3 ∧ x D = 2) ∨
        (s D = 2 ∧ s (Y C) = 4 ∧ s (X D) = 2 ∧ s (Y D) = 4 ∧ x D = 2)) := by
    intro V C D hV hCs hCD hD2 hD4
    have hrel : s D * s (X C) * s (Y D) = s (X D) * s (Y C) := by
      have hl := hlam V
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (tower_sign_cancel (s (Y V) * s (X (X V)) * s (Y (Y V)))
          (s (X (Y V)) * s (Y (X V))) (ε (Y (X V))) (ε (Y (Y V)))
          (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (mul_pos (hs _) (hs _)) (hunit _) (hunit _)
          (by linear_combination hl + ε (Y (Y V)) * s (X (Y V)) * s (Y (X V)) * hCs)).1
      · have h : ε (Y (Y V)) * (s (X V) * s (X (Y V)) * s (Y (X V))) =
            ε (Y (X V)) * (s (X (X V)) * s (Y (Y V))) := by
          linear_combination (-1 : ℤ) * hl + ε (Y (X V)) * s (X (X V)) * s (Y (Y V)) * hCs
        exact (tower_sign_cancel _ _ _ _ (mul_pos (mul_pos (hs _) (hs _)) (hs _))
          (mul_pos (hs _) (hs _)) (hunit _) (hunit _) h).1
    exact tower_pure_pair_core (s D) (s (Y C)) (s (X C)) (s (X D)) (s (Y D)) (x D) r
      (M (X D)).b (M (Y D)).b hD2 hD4 (K1 C hCs) (hs _) (hs _) (hx D).1 (hx D).2 hrel
      (hwin D) (hC D) hr2 hr3 (cop (X D)) (cop (Y D))
  have three : ∀ U, s U = 3 → s (X U) = s (Y U) → s (X U) = 3 ∧ x U = 2 := by
    intro U hU he
    have hw := hwin U
    have hc := hC U
    rw [hU, ← he] at hw hc
    exact tower_three_equal_core (s (X U)) (x U) r (M (X U)).b (M (Y U)).b (hs _) (hx U).1
      (hx U).2 hw hc hr2
  have resid : ∀ U, s U = 3 → s (X U) = 3 → s (Y U) = 3 → x U = 2 → s (X (X U)) = 3 →
      s (Y (X U)) = 3 → x (X U) = 2 → s (X (Y U)) = 3 → s (Y (Y U)) = 3 → x (Y U) = 2 →
      False := by
    intro U hU hXU hYU hxU hXXU hYXU hxXU hXYU hYYU hxYU
    have hCX : (M (X (X U))).b - (M (Y (X U))).b = r := by
      have h := hC (X U)
      rw [hXU, hXXU, hYXU, hxXU] at h
      linarith
    have hCY : (M (X (Y U))).b - (M (Y (Y U))).b = r := by
      have h := hC (Y U)
      rw [hYU, hXYU, hYYU, hxYU] at h
      linarith
    have n₁ : ¬ 3 ∣ (M (X (X U))).b :=
      cop _ 3 (by norm_num) (by rw [hXXU]; exact dvd_mul_right 3 r)
    have n₂ : ¬ 3 ∣ (M (Y (X U))).b :=
      cop _ 3 (by norm_num) (by rw [hYXU]; exact dvd_mul_right 3 r)
    have n₃ : ¬ 3 ∣ (M (X (Y U))).b :=
      cop _ 3 (by norm_num) (by rw [hXYU]; exact dvd_mul_right 3 r)
    have n₄ : ¬ 3 ∣ (M (Y (Y U))).b :=
      cop _ 3 (by norm_num) (by rw [hYYU]; exact dvd_mul_right 3 r)
    have hdA : 3 * (r * (M (Y (X U))).s) - (M (Y (X U))).a * (M (Y (X U))).b =
        ε (Y (X U)) := by
      have h : (M (Y (X U))).q * (M (Y (X U))).s - (M (Y (X U))).a * (M (Y (X U))).b =
          ε (Y (X U)) := hdet (Y (X U))
      have hq' := hq (Y (X U))
      rw [hYXU] at hq'
      linear_combination h - (M (Y (X U))).s * hq'
    have hdB : 3 * (r * (M (Y (Y U))).s) - (M (Y (Y U))).a * (M (Y (Y U))).b =
        ε (Y (Y U)) := by
      have h : (M (Y (Y U))).q * (M (Y (Y U))).s - (M (Y (Y U))).a * (M (Y (Y U))).b =
          ε (Y (Y U)) := hdet (Y (Y U))
      have hq' := hq (Y (Y U))
      rw [hYYU] at hq'
      linear_combination h - (M (Y (Y U))).s * hq'
    have hl : (M (Y (X U))).a - (M (Y (Y U))).a = r := by
      have h := hlink U
      rw [hU, hXU, hYU, hxU, hYXU, hYYU] at h
      linarith
    have he : ε (Y (X U)) = ε (Y (Y U)) := by
      have h := hlam U
      rw [hXU, hYU, hXXU, hYYU, hXYU, hYXU] at h
      linarith
    exact tower_three_residue_core r _ _ _ _ _ _ _ _ _ _ hr3 hCX hCY n₁ n₂ n₃ n₄ hdA hdB hl he
  obtain ⟨V₁, D₀, hV₁, hor, hD₀2, hD₀4⟩ : ∃ C D, s C = 1 ∧
      ((C = X star ∧ D = Y star) ∨ (C = Y star ∧ D = X star)) ∧ 2 ≤ s D ∧ s D ≤ 4 := by
    rcases K1 star hstar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨X star, Y star, h1, Or.inl ⟨rfl, rfl⟩, h2, h3⟩
    · exact ⟨Y star, X star, h1, Or.inr ⟨rfl, rfl⟩, h2, h3⟩
  obtain ⟨hX₁, hrow₀⟩ := pair star V₁ D₀ hstar hV₁ hor hD₀2 hD₀4
  have hY₁ : s (Y V₁) = 3 ∨ s (Y V₁) = 4 := by
    rcases hrow₀ with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨hX₂, hrow₁⟩ := pair V₁ (X V₁) (Y V₁) hV₁ hX₁ (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
  obtain ⟨hD₁, hYX₁, hXD₁, hYD₁, hxD₁⟩ : s (Y V₁) = 3 ∧ s (Y (X V₁)) = 3 ∧
      s (X (Y V₁)) = 3 ∧ s (Y (Y V₁)) = 3 ∧ x (Y V₁) = 2 := by
    rcases hrow₁ with h | ⟨h, -⟩
    · exact h
    · omega
  obtain ⟨-, hrow₂⟩ := pair (X V₁) (X (X V₁)) (Y (X V₁)) hX₁ hX₂ (Or.inl ⟨rfl, rfl⟩)
    (by omega) (by omega)
  obtain ⟨-, -, hXD₂, hYD₂, -⟩ : s (Y (X V₁)) = 3 ∧ s (Y (X (X V₁))) = 3 ∧
      s (X (Y (X V₁))) = 3 ∧ s (Y (Y (X V₁))) = 3 ∧ x (Y (X V₁)) = 2 := by
    rcases hrow₂ with h | ⟨h, -⟩
    · exact h
    · omega
  have hk₄ : ε (X (Y (X V₁))) * s (X (Y (Y V₁))) = ε (X (Y (Y V₁))) * s (Y (Y (Y V₁))) := by
    have h := hkap V₁
    rw [hX₁, hD₁, hYD₁, hYD₂, hYX₁, hXD₂] at h
    linarith
  obtain ⟨hEq₁, -⟩ := tower_sign_cancel (s (X (Y (Y V₁)))) (s (Y (Y (Y V₁))))
    (ε (X (Y (X V₁)))) (ε (X (Y (Y V₁)))) (hs _) (hs _) (hunit _) (hunit _) hk₄
  have hl₅ : ε (Y (X (Y V₁))) * s (X (X (Y V₁))) = ε (Y (Y (Y V₁))) * s (Y (X (Y V₁))) := by
    have h := hlam (Y V₁)
    rw [hYD₁, hXD₁, hEq₁] at h
    have hw0 := hs (Y (Y (Y V₁)))
    have h' : (3 * s (Y (Y (Y V₁)))) * (ε (Y (X (Y V₁))) * s (X (X (Y V₁))) -
        ε (Y (Y (Y V₁))) * s (Y (X (Y V₁)))) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · linarith
    · linarith
  obtain ⟨hEq₂, -⟩ := tower_sign_cancel (s (X (X (Y V₁)))) (s (Y (X (Y V₁))))
    (ε (Y (X (Y V₁)))) (ε (Y (Y (Y V₁)))) (hs _) (hs _) (hunit _) (hunit _) hl₅
  obtain ⟨hXX, hxX⟩ := three (X (Y V₁)) hXD₁ hEq₂
  obtain ⟨hXY, hxY⟩ := three (Y (Y V₁)) hYD₁ hEq₁
  have hYX : s (Y (X (Y V₁))) = 3 := by rw [← hEq₂]; exact hXX
  have hYY : s (Y (Y (Y V₁))) = 3 := by rw [← hEq₁]; exact hXY
  exact resid (Y V₁) hD₁ hXD₁ hYD₁ hxD₁ hXX hYX hxX hXY hYY hxY

/-- The hypotheses of `oddOrb_sysY_shift` have no instance: a system with the hypotheses of
`carried_levels` at `R 0 = 1`, connectors from two to five and words that are matrices of
shaped lists at one level `k` has no name of cofactor one. -/
theorem tower_system_empty {ι : Type*} (s ε x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 1)
    (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = ε (X U) * ε (Y U))
    (hlam : ∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hprod : ∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hkap : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0q : ∀ U, (W 0 U).q = s U * R 0) (h1q : ∀ U, (W 1 U).q = s U * R 1)
    (h0det : ∀ U, det (W 0 U) = ε U)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0)
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (k : ℕ)
    (hk : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W k U)
    (star : ι) (hstar : s star = 1) : False := by
  obtain ⟨hq, hq1, hdet, hlink⟩ := carried_levels s ε x X Y Λ R W (by rw [hR0]; norm_num) hRs hW
    hs hε hlam hprod hkap hclosed h0q h1q h0det h0link k
  have hRk := oddOrb_sysY_levels_one R hR0 hRs k
  obtain ⟨hr2, hr3⟩ := tower_seven_pow_mod (2 ^ k - 1)
  rw [← hRk] at hr2 hr3
  have hr : 0 < R k := by rw [hRk]; positivity
  have win : ∀ V, (W k V).q < 5 * (W k V).a ∧ 5 * (W k V).a < 4 * (W k V).q := by
    intro V
    obtain ⟨w, hw, hwm⟩ := hk V
    obtain ⟨h1, h2⟩ := shaped_window hw
    rw [← hwm, (mat_den w).1, (mat_den w).2]
    constructor <;> exact_mod_cast (by omega)
  have hunit : ∀ U, ε U = 1 ∨ ε U = -1 := by
    intro U
    obtain ⟨w, -, hwm⟩ := hk U
    rw [← hdet U, ← hwm]
    exact det_mat_unit w
  have hwin : ∀ U, 5 * |7 * s U - x U * s (X U) * s (Y U)| < 3 * (s (X U) * s (Y U)) := by
    intro U
    exact link_window _ _ _ _ _ _ _ hr (hs _) (hs _) (hq _) (hq _) (win _) (win _)
      (mul_pos (hs _) (hs _)) (hlink _ _ _ _ (hprod U))
  have hC : ∀ U, 7 * s U * R k = x U * s (X U) * s (Y U) * R k + (W k (X U)).b * s (Y U) -
      s (X U) * (W k (Y U)).b := by
    intro U
    have h := hq1 U
    rw [hW k U, junctionMat_q, hq, hq, hRs k] at h
    have h2 : R k * (7 * s U * R k - (x U * s (X U) * s (Y U) * R k + (W k (X U)).b * s (Y U) -
        s (X U) * (W k (Y U)).b)) = 0 := by linear_combination (-1 : ℤ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hr.ne'
    · linarith
  exact tower_level_empty s ε x X Y (R k) (W k) hr2 hr3 hs hx hq hC hdet hunit hwin
    (fun U => hlink _ _ _ _ (hprod U)) hlam (fun U => hkap _ _ _ _ (hprod U)) star hstar

end ZarembaSeven
