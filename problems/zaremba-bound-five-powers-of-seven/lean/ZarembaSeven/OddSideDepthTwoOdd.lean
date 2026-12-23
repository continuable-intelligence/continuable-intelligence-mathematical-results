import ZarembaSeven.OddSideDepthTwo

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The depth-two package of the gap row, odd half.

* `depth_two_odd_class` (class variables): the odd row with the gcd defect at a name `P` with
  `(s P, s A', s A) = (2, 2, 12)` (the gap half of the gap row `(1; 2, 3; 2, 12, 1, 4)`), in the
  class `L₁ = s (Y 1 A')` odd, is `(f₁, L₁, f₂, L₂) = (w, 3 b, 8 w, 4 b)` with `w`, `b` odd and
  `w b ∈ {1, 5, 7}` (so `3 ∤ w b`). From the equal `κ`, the defect law `12 ∣ L₁ L₂`, the link
  laws `L₁ ∣ 24 L₂`, `L₂ ∣ 24 L₁`, the upper odd window `13 f₂ L₂ ≤ 3528` and the gcd-closed
  triples at `2`, `3` and `8`; no value of a variable is listed.
* `depth_two_odd_forced`: the same at every name `P` of a lettered binary carried system with
  `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` and `s (Y 1 (X 1 P))` odd, through
  `odd_demand_defect`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). The last step is
`omega` on the one integer `w b` with `1 ≤ w b ≤ 8`, odd and prime to `3` (a bound derived from
the odd window, a constant). -/

/-- `3` is prime to every integer it does not divide. -/
theorem isCoprime_three_of_not_dvd {l : ℤ} (h : ¬ (3 : ℤ) ∣ l) : IsCoprime (3 : ℤ) l :=
  (Int.prime_three.coprime_iff_not_dvd).2 h

/-- (the law side, odd half, class `L₁` odd) The odd row with the gcd defect at a name with
`(s P, s A', s A) = (2, 2, 12)` and `L₁` odd is `(w, 3 b, 8 w, 4 b)` with `w`, `b` odd and
`w b ∈ {1, 5, 7}`. Class variables. -/
theorem depth_two_odd_class {f₁ L₁ f₂ L₂ : ℤ} (hL₁ : 0 < L₁) (hf₂ : 0 < f₂)
    (hL₂ : 0 < L₂) (hk : 12 * f₁ * L₂ = 2 * f₂ * L₁) (hden : (2 : ℤ) * 12 ∣ 2 * (L₁ * L₂))
    (hl₁ : L₁ ∣ 2 * 12 * L₂) (hl₂ : L₂ ∣ 2 * 12 * L₁) (hwin : 13 * (f₂ * L₂) ≤ 294 * 12)
    (g₁ : GcdClosed 2 f₁ L₁) (g₂ : GcdClosed 12 f₂ L₂) (hodd : ¬ (2 : ℤ) ∣ L₁) :
    ∃ w b : ℤ, f₁ = w ∧ L₁ = 3 * b ∧ f₂ = 8 * w ∧ L₂ = 4 * b ∧ ¬ (2 : ℤ) ∣ w ∧
      ¬ (2 : ℤ) ∣ b ∧ (w * b = 1 ∨ w * b = 5 ∨ w * b = 7) := by
  -- `f₁` is odd (gcd-closed at `2`)
  have hf₁o : ¬ (2 : ℤ) ∣ f₁ := fun h => hodd ((g₁ 2).1 dvd_rfl h)
  -- `12 ∣ L₁ L₂`, so `4 ∣ L₂`
  have h12 : (12 : ℤ) ∣ L₁ * L₂ := by
    have h' : (2 : ℤ) * 12 ∣ 2 * (L₁ * L₂) := hden
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h'
  have hc2 : IsCoprime (2 : ℤ) L₁ := isCoprime_two_of_not_dvd hodd
  have h4 : (4 : ℤ) ∣ L₂ := by
    have h4' : (4 : ℤ) ∣ L₁ * L₂ := dvd_trans ⟨3, by norm_num⟩ h12
    have hc : IsCoprime ((2 : ℤ) ^ 2) L₁ := hc2.pow_left
    norm_num at hc
    exact hc.dvd_of_dvd_mul_left h4'
  obtain ⟨c, hc⟩ := h4
  have hcpos : 0 < c := by omega
  -- `f₂ L₁ = 24 f₁ c`, so `8 ∣ f₂`
  have hk' : f₂ * L₁ = 8 * (3 * f₁ * c) := by rw [hc] at hk; linarith
  have h8 : (8 : ℤ) ∣ f₂ := by
    have hc8 : IsCoprime ((2 : ℤ) ^ 3) L₁ := hc2.pow_left
    norm_num at hc8
    exact hc8.dvd_of_dvd_mul_right ⟨3 * f₁ * c, hk'⟩
  obtain ⟨d, hd⟩ := h8
  have hdpos : 0 < d := by omega
  have hdL : d * L₁ = 3 * f₁ * c := by rw [hd] at hk'; linarith
  -- `c` is odd (gcd-closed at `8`: `8 ∤ 12`)
  have hco : ¬ (2 : ℤ) ∣ c := by
    rintro ⟨c', hc'⟩
    have h := (g₂ 8).2.2 ⟨d, hd⟩ ⟨c', by rw [hc, hc']; ring⟩
    norm_num at h
  -- `d` is odd (`d L₁ = 3 f₁ c` with `L₁`, `f₁`, `c` odd)
  have hdo : ¬ (2 : ℤ) ∣ d := by
    intro h2
    have h2' : (2 : ℤ) ∣ 3 * f₁ * c := hdL ▸ dvd_mul_of_dvd_left h2 L₁
    rcases Int.prime_two.dvd_or_dvd h2' with h | h
    · rcases Int.prime_two.dvd_or_dvd h with h' | h'
      · norm_num at h'
      · exact hf₁o h'
    · exact hco h
  -- the window: `d c ≤ 8`
  have hdc : d * c ≤ 8 := by
    rw [hd, hc] at hwin
    nlinarith
  have hdc1 : 1 ≤ d * c := by nlinarith
  -- `3 ∤ c` and `3 ∤ d` (gcd-closed at `3`, and `9 > 8`)
  have h9 : ¬ ((3 : ℤ) ∣ c ∧ (3 : ℤ) ∣ d) := by
    rintro ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩
    have : d * c = 9 * (d' * c') := by rw [hc', hd']; ring
    have hpos : 0 < d' * c' := by nlinarith
    omega
  have h3c : ¬ (3 : ℤ) ∣ c := by
    intro h3
    have hf : (3 : ℤ) ∣ f₂ := (g₂ 3).2.1 ⟨4, by norm_num⟩ (hc ▸ dvd_mul_of_dvd_right h3 4)
    have hd3 : (3 : ℤ) ∣ d := by
      rw [hd] at hf
      exact (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 8)).dvd_of_dvd_mul_left hf
    exact h9 ⟨h3, hd3⟩
  have h3d : ¬ (3 : ℤ) ∣ d := by
    intro h3
    have hl : (3 : ℤ) ∣ L₂ := (g₂ 3).1 ⟨4, by norm_num⟩ (hd ▸ dvd_mul_of_dvd_right h3 8)
    have hc3 : (3 : ℤ) ∣ c := by
      rw [hc] at hl
      exact (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 4)).dvd_of_dvd_mul_left hl
    exact h9 ⟨hc3, h3⟩
  -- `3 ∣ L₁`
  have h3L : (3 : ℤ) ∣ L₁ :=
    (isCoprime_three_of_not_dvd h3d).dvd_of_dvd_mul_left ⟨f₁ * c, by rw [hdL]; ring⟩
  obtain ⟨e, he⟩ := h3L
  have hepos : 0 < e := by omega
  have hde : d * e = f₁ * c := by rw [he] at hdL; linarith
  have heo : ¬ (2 : ℤ) ∣ e := fun h => hodd (he ▸ dvd_mul_of_dvd_right h 3)
  -- the link laws give `c ∣ e` and `e ∣ c`
  have hce : c ∣ e := by
    have h1 : c ∣ 2 * 9 * e := by
      have : 4 * c ∣ 4 * (2 * 9 * e) := by
        have e1 : 2 * 12 * L₁ = 4 * (2 * 9 * e) := by rw [he]; ring
        rw [← hc, ← e1]
        exact hl₂
      exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 this
    have hc2' : IsCoprime c 2 := (isCoprime_two_of_not_dvd hco).symm
    have hc9 : IsCoprime c 9 := by
      have := ((isCoprime_three_of_not_dvd h3c).symm).pow_right (n := 2)
      norm_num at this
      exact this
    exact (hc2'.mul_right hc9).dvd_of_dvd_mul_left h1
  have hec : e ∣ c := by
    have h1 : e ∣ 32 * c := by
      have : 3 * e ∣ 3 * (32 * c) := by
        have e1 : 2 * 12 * L₂ = 3 * (32 * c) := by rw [hc]; ring
        rw [← he, ← e1]
        exact hl₁
      exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 this
    have he32 : IsCoprime e 32 := by
      have := ((isCoprime_two_of_not_dvd heo).symm).pow_right (n := 5)
      norm_num at this
      exact this
    exact he32.dvd_of_dvd_mul_left h1
  have hec' : e = c := Int.dvd_antisymm hepos.le hcpos.le hec hce
  have hdf : d = f₁ := by
    rw [hec'] at hde
    exact mul_right_cancel₀ hcpos.ne' hde
  refine ⟨f₁, c, rfl, by rw [he, hec'], by rw [hd, hdf], hc, hf₁o, hco, ?_⟩
  rw [← hdf]
  have hm2 : ¬ (2 : ℤ) ∣ d * c := by
    intro h
    rcases Int.prime_two.dvd_or_dvd h with h' | h'
    · exact hdo h'
    · exact hco h'
  have hm3 : ¬ (3 : ℤ) ∣ d * c := by
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h' | h'
    · exact h3d h'
    · exact h3c h'
  omega

/-- (the law side, odd half, class `s (Y 1 A')` odd) At a name `P` with
`(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` of a lettered binary carried system, if
`s (Y 1 (X 1 P))` is odd then the odd grandchildren are
`(s (X 1 A'), s (Y 1 A'), s (X 1 A), s (Y 1 A)) = (w, 3 b, 8 w, 4 b)` with `w`, `b` odd and
`w b ∈ {1, 5, 7}`, where `A' = X 1 P`, `A = Y 1 P`. -/
theorem depth_two_odd_forced {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12)
    (hodd : ¬ (2 : ℤ) ∣ s (Y 1 (X 1 P))) :
    ∃ w b : ℤ, s (X 1 (X 1 P)) = w ∧ s (Y 1 (X 1 P)) = 3 * b ∧ s (X 1 (Y 1 P)) = 8 * w ∧
      s (Y 1 (Y 1 P)) = 4 * b ∧ ¬ (2 : ℤ) ∣ w ∧ ¬ (2 : ℤ) ∣ b ∧
      (w * b = 1 ∨ w * b = 5 ∨ w * b = 7) := by
  obtain ⟨hk, hden, hl₁, hl₂, -, hw, -, -, g₁, g₂⟩ :=
    odd_demand_defect N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod hlink
  rw [hA'] at hk hden hl₁ hl₂ g₁
  rw [hA] at hk hden hl₁ hl₂ g₂ hw
  rw [hP] at hden
  exact depth_two_odd_class (hs _) (hs _) (hs _) hk hden hl₁ hl₂ hw g₁ g₂ hodd

end ZarembaSeven
