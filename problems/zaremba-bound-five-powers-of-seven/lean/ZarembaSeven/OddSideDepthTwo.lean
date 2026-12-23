import ZarembaSeven.OddSideEvenPackage
import ZarembaSeven.OddSideDefect

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The depth-two package of the gap row, even half.

* `even_demand_defect` (class variables, every name): the even productions of the odd halves
  `A' = X 1 P`, `A = Y 1 P` of any name `P` carry the equal `κ`, the defect law
  `s A' s A ∣ s P · s (Y 0 A') s (Y 0 A)` in place of the link denominator (the demand link
  `(Y 0 A', Y 0 A)` of `hprod` at `(β, γ) = (1, 0)`), the cofactor laws of that link, the even
  height windows and the gcd-closed triples. The even twin of `odd_demand_defect`; no side
  condition at `P`.
* `depth_two_even_forced` (the law side, even half): at a name `P` with
  `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` (the gap half of the gap row
  `(1; 2, 3; 2, 12, 1, 4)`) the even grandchildren are forced:
  `(s (X 0 A'), s (Y 0 A'), s (X 0 A), s (Y 0 A)) = (1, 3, 8, 4)`, the connectors
  `x 0 A' = x 0 A = 1`, and `ε (Y 0 A') = ε (Y 0 A)`. From `even_demand_defect` at `P`, the
  two-adic law `two_adic_child` at `A'` and at `A`, and the end windows.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). The case analysis of
`depth_two_even_forced` is by laws: parity of `s (Y 0 A')` (the two-adic law at `A'`), and the
two-adic valuations of `s (X 0 A)`, `s (Y 0 A)` (the two-adic law at `A` and the gcd-closed triple
at `8`), bounded by the even height window, a constant. -/

/-- (ED, the even row with the gcd defect) At every name `P` the even productions of `X 1 P` and
`Y 1 P` satisfy the equal `κ`, the defect law of the link denominator, the cofactor laws of the
link, the even height windows and the gcd-closed triples. -/
theorem even_demand_defect {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (U : ι)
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
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) :
    s (Y 1 U) * s (X 0 (X 1 U)) * s (Y 0 (Y 1 U)) =
        s (X 1 U) * s (X 0 (Y 1 U)) * s (Y 0 (X 1 U)) ∧
      s (X 1 U) * s (Y 1 U) ∣ s U * (s (Y 0 (X 1 U)) * s (Y 0 (Y 1 U))) ∧
      s (Y 0 (X 1 U)) ∣ s (X 1 U) * s (Y 1 U) * s (Y 0 (Y 1 U)) ∧
      s (Y 0 (Y 1 U)) ∣ s (X 1 U) * s (Y 1 U) * s (Y 0 (X 1 U)) ∧
      13 * (s (X 0 (X 1 U)) * s (Y 0 (X 1 U))) ≤ 42 * s (X 1 U) ∧
      13 * (s (X 0 (Y 1 U)) * s (Y 0 (Y 1 U))) ≤ 42 * s (Y 1 U) ∧
      42 * s (X 1 U) ≤ 239 * (s (X 0 (X 1 U)) * s (Y 0 (X 1 U))) ∧
      42 * s (Y 1 U) ≤ 239 * (s (X 0 (Y 1 U)) * s (Y 0 (Y 1 U))) ∧
      GcdClosed (s (X 1 U)) (s (X 0 (X 1 U))) (s (Y 0 (X 1 U))) ∧
      GcdClosed (s (Y 1 U)) (s (X 0 (Y 1 U))) (s (Y 0 (Y 1 U))) := by
  set P := X 1 U with hP
  set Q := Y 1 U with hQ
  have hl : (Y 0 P, Y 0 Q, 7 * s U + s P * s Q * (-x 1 U), s P * s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 0 (by norm_num) U
    have e : (7 : ℤ) ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U) =
        7 * s U + s P * s Q * (-x 1 U) := by rw [hP, hQ]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have h1 : s P * s Q ∣ (7 * s U + s P * s Q * (-x 1 U)) * s (Y 0 P) * s (Y 0 Q) * 7 ^ N₀ :=
    ⟨s (Y 0 Q) * (W N₀ (Y 0 P)).a - s (Y 0 P) * (W N₀ (Y 0 Q)).a, by linear_combination -hL⟩
  have h2 : s P * s Q ∣ (s U * (s (Y 0 P) * s (Y 0 Q))) * (7 * 7 ^ N₀) := by
    have e : (s U * (s (Y 0 P) * s (Y 0 Q))) * (7 * 7 ^ N₀) =
        (7 * s U + s P * s Q * (-x 1 U)) * s (Y 0 P) * s (Y 0 Q) * 7 ^ N₀ +
          s P * s Q * (x 1 U * s (Y 0 P) * s (Y 0 Q) * 7 ^ N₀) := by ring
    rw [e]
    exact dvd_add h1 (dvd_mul_right _ _)
  have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
  have hden := (h7PQ.mul_right h7PQ.pow_right).dvd_of_dvd_mul_right h2
  have hcA := isCoprime_a_cofactor (W N₀ (Y 0 P)) (s (Y 0 P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y 0 Q)) (s (Y 0 Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  have hk := hlam 1 (by norm_num) 0 (by norm_num) U
  have hkap : s Q * s (X 0 P) * s (Y 0 Q) = s P * s (X 0 Q) * s (Y 0 P) := by
    refine eq_of_signed _ _ (ε (Y 0 P)) (ε (Y 0 Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  obtain ⟨loP, upP, gP⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends P
  obtain ⟨loQ, upQ, gQ⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends Q
  exact ⟨hkap, hden, hlA, hlB, loP, loQ, upP, upQ, gP, gQ⟩

/-- `2` is prime to every odd integer, as a divisibility statement. -/
theorem isCoprime_two_of_not_dvd {l : ℤ} (h : ¬ (2 : ℤ) ∣ l) : IsCoprime (2 : ℤ) l :=
  (Int.prime_two.coprime_iff_not_dvd).2 h

/-- (the law side, even half) At a name `P` with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)`
(the gap half of the gap row) of a lettered binary carried system the even grandchildren are
forced: `(s (X 0 A'), s (Y 0 A'), s (X 0 A), s (Y 0 A)) = (1, 3, 8, 4)` with `A' = X 1 P`,
`A = Y 1 P`; the connectors `x 0 A' = x 0 A = 1`; and `ε (Y 0 A') = ε (Y 0 A)`. -/
theorem depth_two_even_forced {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    s (X 0 (X 1 P)) = 1 ∧ s (Y 0 (X 1 P)) = 3 ∧ s (X 0 (Y 1 P)) = 8 ∧ s (Y 0 (Y 1 P)) = 4 ∧
      x 0 (X 1 P) = 1 ∧ x 0 (Y 1 P) = 1 ∧ ε (Y 0 (X 1 P)) = ε (Y 0 (Y 1 P)) := by
  obtain ⟨hk, hden, -, -, lo1, lo2, -, -, g1, g2⟩ :=
    even_demand_defect N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod hlink
  have hlm := hlam 1 (by norm_num) 0 (by norm_num) P
  set A' := X 1 P with hA'def
  set A := Y 1 P with hAdef
  rw [hA', hA] at hk hlm hden
  rw [hA'] at lo1 g1
  rw [hA] at lo2 g2
  rw [hP] at hden
  have pe1 := hs (X 0 A')
  have pl1 := hs (Y 0 A')
  have pe2 := hs (X 0 A)
  have pl2 := hs (Y 0 A)
  -- the even halves of `A'` are odd (two-adic law at `A'`)
  have hl1 : ¬ (2 : ℤ) ∣ s (Y 0 A') := by
    intro h2
    have he := (g1 2).2.1 dvd_rfl h2
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := h2
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    rw [ha, hb] at lo1
    have ha' : a ≤ 1 := by nlinarith
    have hb' : b ≤ 1 := by nlinarith
    have h := two_adic_child N₀ s ε x X Y W hW hq hdet hε A' 0 (by norm_num) 1 1 0 odd_one
      odd_one (by rw [ha]; norm_num; omega) (by rw [hb]; norm_num; omega)
    rw [hA'] at h
    norm_num at h
  -- `12` divides `s (Y 0 A') s (Y 0 A)`, so `4 ∣ s (Y 0 A)` and `4 ∣ s (X 0 A)`
  have h12 : (12 : ℤ) ∣ s (Y 0 A') * s (Y 0 A) := by
    have h' : (2 : ℤ) * 12 ∣ 2 * (s (Y 0 A') * s (Y 0 A)) := by
      have e2 : (2 : ℤ) * 12 = 2 * 12 := rfl
      simpa [e2] using hden
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h'
  have h4l : (4 : ℤ) ∣ s (Y 0 A) := by
    have h4 : (4 : ℤ) ∣ s (Y 0 A') * s (Y 0 A) := dvd_trans ⟨3, by norm_num⟩ h12
    have hc : IsCoprime ((2 : ℤ) ^ 2) (s (Y 0 A')) := (isCoprime_two_of_not_dvd hl1).pow_left
    norm_num at hc
    exact hc.dvd_of_dvd_mul_left h4
  have h4e : (4 : ℤ) ∣ s (X 0 A) := (g2 4).2.1 ⟨3, by norm_num⟩ h4l
  obtain ⟨a, ha⟩ := h4e
  obtain ⟨b, hb⟩ := h4l
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  rw [ha, hb] at lo2
  have ha2 : a ≤ 2 := by nlinarith
  have hb2 : b ≤ 2 := by nlinarith
  -- not both odd (two-adic law at `A`), not both even (gcd-closed at `8`)
  have hn11 : ¬ (a = 1 ∧ b = 1) := by
    rintro ⟨rfl, rfl⟩
    have h := two_adic_child N₀ s ε x X Y W hW hq hdet hε A 0 (by norm_num) 1 1 1 odd_one
      odd_one (by rw [ha]; norm_num) (by rw [hb]; norm_num)
    rw [hA] at h
    norm_num at h
  have hn22 : ¬ (a = 2 ∧ b = 2) := by
    rintro ⟨rfl, rfl⟩
    have h := (g2 8).2.2 ⟨1, by rw [ha]; norm_num⟩ ⟨1, by rw [hb]; norm_num⟩
    norm_num at h
  have hcase : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(s (X 0 A), s (Y 0 A)) = (4, 8)`: κ makes `s (Y 0 A')` even
    rw [ha, hb] at hk
    exact absurd ⟨6 * s (X 0 A'), by linarith⟩ hl1
  · rw [ha, hb] at hk
    have hl3 : s (Y 0 A') = 3 * s (X 0 A') := by linarith
    rw [hl3] at lo1
    have he1 : s (X 0 A') = 1 := by nlinarith
    have hl1' : s (Y 0 A') = 3 := by rw [hl3, he1]; norm_num
    have he2 : s (X 0 A) = 8 := by rw [ha]; norm_num
    have hl2' : s (Y 0 A) = 4 := by rw [hb]; norm_num
    -- the connector of `A'` at the even level
    have hR : (0 : ℤ) < 7 ^ N₀ := by positivity
    have hFA := hq (2 * N₀ + 0) (by omega) A'
    rw [hW N₀ le_rfl 0 (by norm_num) A', pow_seven_bits, pow_zero, hA'] at hFA
    have kA := junctionMat_q (W N₀ (X 0 A')) (W N₀ (Y 0 A')) (x 0 A') (-1)
    have qX := hq N₀ le_rfl (X 0 A')
    have qY := hq N₀ le_rfl (Y 0 A')
    rw [he1] at qX
    rw [hl1'] at qY
    rw [hFA, qX, qY] at kA
    have wX := hends N₀ le_rfl (X 0 A')
    have wY := hends N₀ le_rfl (Y 0 A')
    rw [qX] at wX
    rw [qY] at wY
    have hx0 := hx 0 A'
    have hxA' : x 0 A' = 1 := by
      by_contra hne
      have h2R : 2 * 7 ^ N₀ ≤ x 0 A' * 7 ^ N₀ := mul_le_mul_of_nonneg_right (by omega) hR.le
      nlinarith
    -- the connector of `A` at the even level
    have hFB := hq (2 * N₀ + 0) (by omega) A
    rw [hW N₀ le_rfl 0 (by norm_num) A, pow_seven_bits, pow_zero, hA] at hFB
    have kB := junctionMat_q (W N₀ (X 0 A)) (W N₀ (Y 0 A)) (x 0 A) (-1)
    have qX2 := hq N₀ le_rfl (X 0 A)
    have qY2 := hq N₀ le_rfl (Y 0 A)
    rw [he2] at qX2
    rw [hl2'] at qY2
    rw [hFB, qX2, qY2] at kB
    have wX2 := hends N₀ le_rfl (X 0 A)
    have wY2 := hends N₀ le_rfl (Y 0 A)
    rw [qX2] at wX2
    rw [qY2] at wY2
    have hx1 := hx 0 A
    have hxA : x 0 A = 1 := by
      by_contra hne
      have h2R : 2 * 7 ^ N₀ ≤ x 0 A * 7 ^ N₀ := mul_le_mul_of_nonneg_right (by omega) hR.le
      nlinarith
    -- the signs of the linked halves
    rw [he1, hl1', he2, hl2'] at hlm
    have hsg : ε (Y 0 A') = ε (Y 0 A) := by linarith
    exact ⟨he1, hl1', he2, hl2', hxA', hxA, hsg⟩

end ZarembaSeven
