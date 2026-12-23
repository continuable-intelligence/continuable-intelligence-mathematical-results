import ZarembaSeven.PureHalf

set_option autoImplicit false

namespace ZarembaSeven

/-! The odd core set of a pure name.

* `two_three_pair`: two coprime naturals `p, q ≥ 2` whose product is at most `22` and has no
  prime factor other than `2` and `3`, with `2 ∣ p`, are `(2, 3)`, `(4, 3)` or `(2, 9)`. Law: by
  coprimality `p` is a power of two and `q` a power of three
  (`Nat.eq_prime_pow_of_unique_prime_dvd`); the exponents are bounded by monotonicity of powers
  (`3 ^ (b + 3) ≥ 27`, `2 ^ (a + 2) ≥ 4`, `2 ^ (a + 3) ≥ 8`), no table of pairs.
* `smooth_coprime_pair`: the same without `2 ∣ p`: the smallest prime factor of `p` is `2` or `3`;
  in the second case `q` is even and the law is applied to `(q, p)`.
* `smooth_coprime_pair_int`: the integer form with the hypothesis of `rough_free_odd_demand`
  (no prime `r ≥ 5` divides `p q`).
* `row_two_nine`, `row_nine_two`: no demand row `Row (2 * 9) 2 9 ...` or `Row (9 * 2) 9 2 ...`:
  `demand_table_zero` and the two lower heights `13 f L ≤ 42 p`, `13 f₂ L₂ ≤ 42 q`.
* `odd_core_set`: in the odd production `* = F(P, x, Q)` of a pure name with `s_P, s_Q ≥ 2`,
  `{s_P, s_Q}` is `{2, 3}` or `{3, 4}`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). The case splits are the
fixed disjunction `RowShape` (thirteen branches, independent of the level), each closed by `omega`
on the height bounds, and the split of an exponent into its first values and a tail bounded by
monotonicity. -/

/-- A positive natural all of whose prime factors equal `r` is a power of `r`. -/
theorem eq_pow_of_prime_factors {n r : ℕ} (hn : n ≠ 0) (h : ∀ d, Nat.Prime d → d ∣ n → d = r) :
    ∃ a : ℕ, n = r ^ a :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun hd hdn => h _ hd hdn)⟩

/-- (law (i), even case) Coprime `p, q ≥ 2` with `p q ≤ 22`, every prime factor of `p q` equal to
`2` or `3`, and `2 ∣ p`: `(p, q)` is `(2, 3)`, `(4, 3)` or `(2, 9)`. -/
theorem two_three_pair {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (h22 : p * q ≤ 22) (hsm : ∀ r, Nat.Prime r → r ∣ p * q → r = 2 ∨ r = 3) (h2 : 2 ∣ p) :
    (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 3) ∨ (p = 2 ∧ q = 9) := by
  -- `q` is odd, so its smallest prime factor is `3`
  have hq2 : ¬ 2 ∣ q := fun h => by
    have := Nat.dvd_gcd h2 h
    rw [Nat.Coprime.gcd_eq_one hpq] at this
    omega
  have hmq := Nat.minFac_prime (show q ≠ 1 by omega)
  have hq3 : 3 ∣ q := by
    rcases hsm _ hmq (dvd_mul_of_dvd_right (Nat.minFac_dvd q) p) with h | h
    · exact absurd (h ▸ Nat.minFac_dvd q) hq2
    · exact h ▸ Nat.minFac_dvd q
  have hp3 : ¬ 3 ∣ p := fun h => by
    have := Nat.dvd_gcd h hq3
    rw [Nat.Coprime.gcd_eq_one hpq] at this
    omega
  -- `p` is a power of two and `q` a power of three
  obtain ⟨a, ha⟩ := eq_pow_of_prime_factors (n := p) (r := 2) (by omega) fun d hd hdp => by
    rcases hsm d hd (dvd_mul_of_dvd_left hdp q) with h | h
    · exact h
    · exact absurd (h ▸ hdp) hp3
  obtain ⟨b, hb⟩ := eq_pow_of_prime_factors (n := q) (r := 3) (by omega) fun d hd hdq => by
    rcases hsm d hd (dvd_mul_of_dvd_right hdq p) with h | h
    · exact absurd (h ▸ hdq) hq2
    · exact h
  subst ha hb
  -- exponents: `b ≥ 3` gives `3 ^ b ≥ 27`; `a ≥ 2` with `b = 2` and `a ≥ 3` with `b = 1`
  -- exceed `22`
  rcases b with _ | _ | _ | b
  · simp at hq
  · rcases a with _ | _ | _ | a
    · simp at hp
    · left; simp
    · right; left; simp
    · have h8 : 2 ^ 3 ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_right (3 ^ (0 + 1)) h8
      norm_num at this h22
      omega
  · rcases a with _ | _ | a
    · simp at hp
    · right; right; simp
    · have h4 : 2 ^ 2 ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_right (3 ^ (0 + 1 + 1)) h4
      norm_num at this h22
      omega
  · have h27 : 27 ≤ 3 ^ (b + 1 + 1 + 1) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ b + 1 + 1 + 1))
    have := Nat.mul_le_mul hp h27
    omega

/-- (law (i)) Coprime `p, q ≥ 2` with `p q ≤ 22` and every prime factor of `p q` equal to `2` or
`3`: `{p, q}` is `{2, 3}`, `{3, 4}` or `{2, 9}`. -/
theorem smooth_coprime_pair {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (h22 : p * q ≤ 22) (hsm : ∀ r, Nat.Prime r → r ∣ p * q → r = 2 ∨ r = 3) :
    (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨
      (p = 2 ∧ q = 9) ∨ (p = 9 ∧ q = 2) := by
  by_cases h2 : 2 ∣ p
  · rcases two_three_pair hp hq hpq h22 hsm h2 with h | h | h <;> simp [h]
  · -- the smallest prime factor of `p` is `3`, so `q` is prime to `3` and even
    have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
    have hp3 : 3 ∣ p := by
      rcases hsm _ hmp (dvd_mul_of_dvd_left (Nat.minFac_dvd p) q) with h | h
      · exact absurd (h ▸ Nat.minFac_dvd p) h2
      · exact h ▸ Nat.minFac_dvd p
    have hq3 : ¬ 3 ∣ q := fun h => by
      have := Nat.dvd_gcd hp3 h
      rw [Nat.Coprime.gcd_eq_one hpq] at this
      omega
    have hmq := Nat.minFac_prime (show q ≠ 1 by omega)
    have hq2 : 2 ∣ q := by
      rcases hsm _ hmq (dvd_mul_of_dvd_right (Nat.minFac_dvd q) p) with h | h
      · exact h ▸ Nat.minFac_dvd q
      · exact absurd (h ▸ Nat.minFac_dvd q) hq3
    have hsm' : ∀ r, Nat.Prime r → r ∣ q * p → r = 2 ∨ r = 3 := fun r hr h =>
      hsm r hr (by rwa [mul_comm])
    rcases two_three_pair hq hp hpq.symm (by rwa [mul_comm]) hsm' hq2 with h | h | h <;> simp [h]

/-- (law (i), integer form) Coprime integers `p, q ≥ 2` with `p q ≤ 22` and no prime `r ≥ 5`
dividing `p q`: `{p, q}` is `{2, 3}`, `{3, 4}` or `{2, 9}`. -/
theorem smooth_coprime_pair_int {p q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : IsCoprime p q)
    (h22 : p * q ≤ 22) (hr : ∀ r : ℤ, Prime r → 5 ≤ r → ¬ r ∣ p * q) :
    (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨
      (p = 2 ∧ q = 9) ∨ (p = 9 ∧ q = 2) := by
  lift p to ℕ using (by omega)
  lift q to ℕ using (by omega)
  have hc : Nat.Coprime p q := Nat.isCoprime_iff_coprime.1 hpq
  have hsm : ∀ r, Nat.Prime r → r ∣ p * q → r = 2 ∨ r = 3 := by
    intro r hrp hrd
    by_contra hne
    have h4 : r ≠ 4 := by
      rintro rfl
      norm_num at hrp
    have h5 : 5 ≤ r := by
      have := hrp.two_le
      omega
    exact hr r (Nat.prime_iff_prime_int.1 hrp) (by exact_mod_cast h5)
      (by exact_mod_cast Int.natCast_dvd_natCast.2 hrd)
  have h := smooth_coprime_pair (by exact_mod_cast hp) (by exact_mod_cast hq) hc
    (by exact_mod_cast h22) hsm
  omega

/-- (law (ii)) No demand row with cofactors `(2, 9)`. -/
theorem row_two_nine {f₁ L₁ f₂ L₂ : ℤ} (h : Row (2 * 9) 2 9 f₁ L₁ f₂ L₂) : False := by
  have hs := demand_table_zero (by norm_num : IsCoprime (2 : ℤ) 9) h
  have hl := h.height_left
  have hr := h.height_right
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨k, hk, hs⟩
  · omega
  · rcases hk with rfl | rfl <;>
    rcases hs with ⟨rfl, rfl, rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, rfl, rfl, h5⟩ |
      ⟨rfl, rfl, rfl, rfl, h5⟩ | ⟨rfl, rfl, rfl, h4, h5⟩ | ⟨rfl, h2, rfl, rfl, h5⟩ |
      ⟨rfl, rfl, rfl, rfl, h5, h6⟩ <;>
    (try norm_num at hl hr) <;> omega

/-- (law (ii), mirror) No demand row with cofactors `(9, 2)`. -/
theorem row_nine_two {f₁ L₁ f₂ L₂ : ℤ} (h : Row (9 * 2) 9 2 f₁ L₁ f₂ L₂) : False := by
  have hs := demand_table_zero (by norm_num : IsCoprime (9 : ℤ) 2) h
  have hl := h.height_left
  have hr := h.height_right
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨k, hk, hs⟩
  · omega
  · rcases hk with rfl | rfl <;>
    rcases hs with ⟨rfl, rfl, rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, rfl, rfl, h5⟩ |
      ⟨rfl, rfl, rfl, rfl, h5⟩ | ⟨rfl, rfl, rfl, h4, h5⟩ | ⟨rfl, h2, rfl, rfl, h5⟩ |
      ⟨rfl, rfl, rfl, rfl, h5, h6⟩ <;>
    (try norm_num at hl hr) <;> omega

/-- (`odd_core_set`) The odd production `* = F(P, x, Q)` of a pure name with both cofactors at
least two: `{s_P, s_Q}` is `{2, 3}` or `{3, 4}`. -/
theorem odd_core_set {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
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
    (h1 : s star = 1) (hP : 2 ≤ s (X 1 star)) (hQ : 2 ≤ s (Y 1 star)) :
    (s (X 1 star) = 2 ∧ s (Y 1 star) = 3) ∨ (s (X 1 star) = 3 ∧ s (Y 1 star) = 2) ∨
      (s (X 1 star) = 4 ∧ s (Y 1 star) = 3) ∨ (s (X 1 star) = 3 ∧ s (Y 1 star) = 4) := by
  obtain ⟨-, h22, hcop, hrow⟩ :=
    pure_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h1
  have hrough := rough_free_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam
    hprod hlink h1
  rcases smooth_coprime_pair_int hP hQ hcop h22 hrough with h | h | h | h | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · rw [e1, e2] at hrow
    exact (row_two_nine hrow).elim
  · rw [e1, e2] at hrow
    exact (row_nine_two hrow).elim

end ZarembaSeven
