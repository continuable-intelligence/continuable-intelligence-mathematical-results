import ZarembaSeven.PureDemand

set_option autoImplicit false

namespace ZarembaSeven

/-! The square law of demand rows.

A `Row (p q) p q f₁ L₁ f₂ L₂` (two even productions with coprime cofactors `p`, `q`, a link of
the denominator `p q` on the halves `L₁`, `L₂` and the equal `κ` on the halves `f₁`, `f₂`) is
the swap row `(1, q, 1, p)` up to one prime `k ∈ {2, 3}`; no table and no case split over the
box of the heights is used.

* `row_square_law`: with `L₁ L₂ = t p q`, the number `t f₁ f₂` is a square `k ^ 2` with
  `1 ≤ k ≤ 3`, and `L₁ f₂ = k q`, `L₂ f₁ = k p` (from `row_closed_form`:
  `(L₁ f₂) ^ 2 = t f₁ f₂ q ^ 2`, and the height product `f₁ f₂ t ≤ 10` of `row_product_bound`).
* `row_swap_of_square_one`: `k = 1` gives the swap row `f₁ = f₂ = 1`, `L₁ = q`, `L₂ = p`.
* `eq_one_of_dvd_prime_sq`, `eq_or_eq_sq_of_dvd_prime_sq`: the positive divisors of the square of
  a prime `k` that are prime to `k` (resp. divisible by `k`).
* `row_shape_prime`: for a prime `k`, the data `t f₁ f₂ = k ^ 2`, `L₁ f₂ = k q`, `L₂ f₁ = k p`,
  the gcd-closed triples and `IsCoprime p q` leave exactly six shapes, each with its condition on
  the `k`-part of `p` and `q`.
* `RowShape`: the explicit set `R(p, q)`: the swap row, or one of the six shapes at `k = 2` or
  `k = 3`.
* `demand_table_zero`: every `Row (p q) p q f₁ L₁ f₂ L₂` with `IsCoprime p q` lies in
  `RowShape p q`. The hypotheses `IsCoprime (p q) 7` and `2 ≤ p q ≤ 22` are not
  needed: the law holds for every pair of coprime cofactors.
* `link_closure_zero`: the X0-parents of a link `(A, B, n, s_A s_B)` with coprime `s_A`, `s_B`
  lie in `RowShape (s A) (s B)` (`link_parent_row` composed with `demand_table_zero`).

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- The square law of a `Row` with `m = p q`: `t f₁ f₂ = k ^ 2` with `1 ≤ k ≤ 3`, and the linked
halves satisfy `L₁ f₂ = k q`, `L₂ f₁ = k p`. -/
theorem row_square_law {p q f₁ L₁ f₂ L₂ : ℤ} (h : Row (p * q) p q f₁ L₁ f₂ L₂) :
    ∃ k t : ℤ, L₁ * L₂ = t * (p * q) ∧ 1 ≤ t ∧ t * f₁ * f₂ = k ^ 2 ∧ L₁ * f₂ = k * q ∧
      L₂ * f₁ = k * p ∧ 1 ≤ k ∧ k ≤ 3 := by
  obtain ⟨t, ht, ht1, hb⟩ := row_product_bound h
  obtain ⟨c1, c2⟩ := row_closed_form h ht
  obtain ⟨-, hp, hq, hf₁, hL₁, hf₂, hL₂⟩ := h.pos
  have e1 : (L₁ * f₂) ^ 2 = (t * f₁ * f₂) * q ^ 2 := by linear_combination f₂ * c1
  have hq2 : q ^ 2 ∣ (L₁ * f₂) ^ 2 := ⟨t * f₁ * f₂, by rw [e1]; ring⟩
  obtain ⟨k, hk⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hq2
  have hkk : t * f₁ * f₂ = k ^ 2 := by
    have e : (t * f₁ * f₂) * q ^ 2 = k ^ 2 * q ^ 2 := by rw [← e1, hk]; ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hq.ne') e
  have hk0 : 0 < k := by
    by_contra hneg
    have h0 : q * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.mp hneg)
    have h1 : 0 < L₁ * f₂ := mul_pos hL₁ hf₂
    linarith
  have e2 : (L₂ * f₁ - k * p) * (L₂ * f₁ + k * p) = 0 := by
    linear_combination f₁ * c2 + p ^ 2 * hkk
  have hpos : 0 < L₂ * f₁ + k * p := by
    have := mul_pos hL₂ hf₁
    have := mul_pos hk0 hp
    linarith
  have h2 : L₂ * f₁ = k * p := by
    rcases mul_eq_zero.1 e2 with h0 | h0
    · linear_combination h0
    · exact absurd h0 hpos.ne'
  have hk3 : k ≤ 3 := by
    have hb' : k ^ 2 ≤ 10 := by rw [← hkk]; linarith [mul_comm (f₁ * f₂) t]
    nlinarith
  exact ⟨k, t, ht, ht1, hkk, by rw [hk]; ring, h2, hk0, hk3⟩

/-- Three positive integers with product one are one. -/
theorem eq_one_of_mul_three {t a b : ℤ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : t * a * b = 1) : t = 1 ∧ a = 1 ∧ b = 1 := by
  have h1 : 0 ≤ (t - 1) * (a - 1) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (t * a) * (b - 1) := mul_nonneg (mul_pos ht ha).le (by omega)
  have ht1 : t = 1 := by nlinarith
  have ha1 : a = 1 := by nlinarith
  subst ht1 ha1
  exact ⟨rfl, rfl, by simpa using h⟩

/-- The square one is the swap row: `t f₁ f₂ = 1` gives `f₁ = f₂ = 1`, `L₁ = q`, `L₂ = p`. -/
theorem row_swap_of_square_one {p q f₁ L₁ f₂ L₂ t : ℤ} (ht : 1 ≤ t) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hkk : t * f₁ * f₂ = 1) (h1 : L₁ * f₂ = q) (h2 : L₂ * f₁ = p) :
    f₁ = 1 ∧ L₁ = q ∧ f₂ = 1 ∧ L₂ = p := by
  obtain ⟨-, e1, e2⟩ := eq_one_of_mul_three (by omega) hf₁ hf₂ hkk
  subst e1 e2
  exact ⟨rfl, by simpa using h1, rfl, by simpa using h2⟩

/-- A positive divisor of the square of a prime `k` that `k` does not divide is one. -/
theorem eq_one_of_dvd_prime_sq {k f : ℤ} (hk : Prime k) (hf : 0 < f) (hd : f ∣ k ^ 2)
    (hn : ¬ k ∣ f) : f = 1 := by
  have hc : IsCoprime k f := (Prime.coprime_iff_not_dvd hk).2 hn
  have hu : IsUnit f := (hc.pow_left (m := 2)).isUnit_of_dvd' hd dvd_rfl
  rcases Int.isUnit_iff.1 hu with h | h
  · exact h
  · omega

/-- A positive divisor of the square of a positive prime `k` that `k` divides is `k` or `k ^ 2`. -/
theorem eq_or_eq_sq_of_dvd_prime_sq {k f : ℤ} (hk : Prime k) (hk0 : 0 < k) (hf : 0 < f)
    (hd : f ∣ k ^ 2) (hkf : k ∣ f) : f = k ∨ f = k ^ 2 := by
  obtain ⟨u, rfl⟩ := hkf
  have hu0 : 0 < u := by
    by_contra hneg
    have : k * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (not_lt.mp hneg)
    linarith
  have hu : u ∣ k := by
    rw [sq] at hd
    exact (mul_dvd_mul_iff_left hk0.ne').1 hd
  obtain ⟨v, hv⟩ := hu
  rcases hk.irreducible.isUnit_or_isUnit hv with h | h
  · rcases Int.isUnit_iff.1 h with h1 | h1
    · left; rw [h1, mul_one]
    · omega
  · rcases Int.isUnit_iff.1 h with h1 | h1
    · right; rw [h1, mul_one] at hv; rw [← hv, sq]
    · rw [h1] at hv
      nlinarith

/-- The six shapes of a demand row at a prime `k`. -/
theorem row_shape_prime {k t p q f₁ L₁ f₂ L₂ : ℤ} (hk : Prime k) (hk0 : 0 < k) (ht0 : 0 < t)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hkk : t * f₁ * f₂ = k ^ 2) (h1 : L₁ * f₂ = k * q)
    (h2 : L₂ * f₁ = k * p) (g1 : GcdClosed p f₁ L₁) (g2 : GcdClosed q f₂ L₂)
    (hpq : IsCoprime p q) :
    (f₁ = 1 ∧ L₁ = k * q ∧ f₂ = 1 ∧ L₂ = k * p ∧ ¬ k ∣ p ∧ ¬ k ∣ q) ∨
      (f₁ = k ∧ L₁ = k * q ∧ f₂ = 1 ∧ L₂ = p ∧ k ∣ p) ∨
      (f₁ = 1 ∧ L₁ = q ∧ f₂ = k ∧ L₂ = k * p ∧ k ∣ q) ∨
      (f₁ = k ^ 2 ∧ L₁ = k * q ∧ f₂ = 1 ∧ p = k * L₂ ∧ ¬ k ∣ L₂) ∨
      (f₁ = 1 ∧ q = k * L₁ ∧ f₂ = k ^ 2 ∧ L₂ = k * p ∧ ¬ k ∣ L₁) ∨
      (f₁ = k ∧ L₁ = q ∧ f₂ = k ∧ L₂ = p ∧ ¬ k ∣ p ∧ ¬ k ∣ q) := by
  have hd₁ : f₁ ∣ k ^ 2 := ⟨t * f₂, by rw [← hkk]; ring⟩
  have hd₂ : f₂ ∣ k ^ 2 := ⟨t * f₁, by rw [← hkk]; ring⟩
  have hk1 : k ≠ 0 := hk0.ne'
  have hnu : ¬ (k ∣ p ∧ k ∣ q) := fun ⟨a, b⟩ => hk.not_isUnit (hpq.isUnit_of_dvd' a b)
  by_cases a : k ∣ f₁ <;> by_cases b : k ∣ f₂
  · -- both halves carry k: the sixth shape
    obtain ⟨u, rfl⟩ := a
    obtain ⟨v, rfl⟩ := b
    have hu0 : 0 < u := by
      by_contra hneg
      have : k * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (not_lt.mp hneg)
      linarith
    have hv0 : 0 < v := by
      by_contra hneg
      have : k * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (not_lt.mp hneg)
      linarith
    have e : t * u * v * k ^ 2 = 1 * k ^ 2 := by linear_combination hkk
    have e' := mul_right_cancel₀ (pow_ne_zero 2 hk1) e
    obtain ⟨-, hu1, hv1⟩ := eq_one_of_mul_three ht0 hu0 hv0 e'
    subst hu1 hv1
    have hL₁ : L₁ = q := mul_right_cancel₀ hk1 (by linear_combination h1)
    have hL₂ : L₂ = p := mul_right_cancel₀ hk1 (by linear_combination h2)
    subst hL₁ hL₂
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by ring, rfl, by ring, rfl, ?_, ?_⟩))))
    · intro hp
      exact hnu ⟨hp, (g1 k).1 hp (dvd_mul_right k 1)⟩
    · intro hq
      exact hnu ⟨(g2 k).1 hq (dvd_mul_right k 1), hq⟩
  · -- only the left half carries k
    have hf₂1 := eq_one_of_dvd_prime_sq hk hf₂ hd₂ b
    subst hf₂1
    have hL₁ : L₁ = k * q := by linear_combination h1
    subst hL₁
    rcases eq_or_eq_sq_of_dvd_prime_sq hk hk0 hf₁ hd₁ a with hf | hf
    · subst f₁
      have hL₂ : L₂ = p := mul_right_cancel₀ hk1 (by linear_combination h2)
      subst hL₂
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, (g1 k).2.2 dvd_rfl (dvd_mul_right k q)⟩)
    · subst f₁
      have hp : p = k * L₂ := mul_left_cancel₀ hk1 (by linear_combination -h2)
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hp, ?_⟩)))
      intro hL
      obtain ⟨c, hc⟩ := hL
      have hp2 : k ^ 2 ∣ p := ⟨c, by rw [hp, hc]; ring⟩
      have hkq : k ^ 2 ∣ k * q := (g1 (k ^ 2)).1 hp2 dvd_rfl
      have hq : k ∣ q := by
        rw [sq] at hkq
        exact (mul_dvd_mul_iff_left hk1).1 hkq
      exact hnu ⟨⟨L₂, hp⟩, hq⟩
  · -- only the right half carries k
    have hf₁1 := eq_one_of_dvd_prime_sq hk hf₁ hd₁ a
    subst hf₁1
    have hL₂ : L₂ = k * p := by linear_combination h2
    subst hL₂
    rcases eq_or_eq_sq_of_dvd_prime_sq hk hk0 hf₂ hd₂ b with hf | hf
    · subst f₂
      have hL₁ : L₁ = q := mul_right_cancel₀ hk1 (by linear_combination h1)
      subst hL₁
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, (g2 k).2.2 dvd_rfl (dvd_mul_right k p)⟩))
    · subst f₂
      have hq : q = k * L₁ := mul_left_cancel₀ hk1 (by linear_combination -h1)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hq, rfl, rfl, ?_⟩))))
      intro hL
      obtain ⟨c, hc⟩ := hL
      have hq2 : k ^ 2 ∣ q := ⟨c, by rw [hq, hc]; ring⟩
      have hkp : k ^ 2 ∣ k * p := (g2 (k ^ 2)).1 hq2 dvd_rfl
      have hp : k ∣ p := by
        rw [sq] at hkp
        exact (mul_dvd_mul_iff_left hk1).1 hkp
      exact hnu ⟨hp, ⟨L₁, hq⟩⟩
  · -- neither half carries k: the scaled swap
    have hf₁1 := eq_one_of_dvd_prime_sq hk hf₁ hd₁ a
    have hf₂1 := eq_one_of_dvd_prime_sq hk hf₂ hd₂ b
    subst hf₁1 hf₂1
    have hL₁ : L₁ = k * q := by linear_combination h1
    have hL₂ : L₂ = k * p := by linear_combination h2
    subst hL₁ hL₂
    exact Or.inl ⟨rfl, rfl, rfl, rfl, fun hp => a ((g1 k).2.1 hp (dvd_mul_right k q)),
      fun hq => b ((g2 k).2.1 hq (dvd_mul_right k p))⟩

/-- The explicit set `R(p, q)` of demand rows: the swap row `(1, q, 1, p)`, or one of six shapes
at a prime `k ∈ {2, 3}` with its condition on the `k`-part of `p` and `q`. -/
def RowShape (p q f₁ L₁ f₂ L₂ : ℤ) : Prop :=
  (f₁ = 1 ∧ L₁ = q ∧ f₂ = 1 ∧ L₂ = p) ∨
    ∃ k : ℤ, (k = 2 ∨ k = 3) ∧
      ((f₁ = 1 ∧ L₁ = k * q ∧ f₂ = 1 ∧ L₂ = k * p ∧ ¬ k ∣ p ∧ ¬ k ∣ q) ∨
        (f₁ = k ∧ L₁ = k * q ∧ f₂ = 1 ∧ L₂ = p ∧ k ∣ p) ∨
        (f₁ = 1 ∧ L₁ = q ∧ f₂ = k ∧ L₂ = k * p ∧ k ∣ q) ∨
        (f₁ = k ^ 2 ∧ L₁ = k * q ∧ f₂ = 1 ∧ p = k * L₂ ∧ ¬ k ∣ L₂) ∨
        (f₁ = 1 ∧ q = k * L₁ ∧ f₂ = k ^ 2 ∧ L₂ = k * p ∧ ¬ k ∣ L₁) ∨
        (f₁ = k ∧ L₁ = q ∧ f₂ = k ∧ L₂ = p ∧ ¬ k ∣ p ∧ ¬ k ∣ q))

/-- Every demand row with coprime cofactors lies in the explicit set `RowShape p q`. -/
theorem demand_table_zero {p q f₁ L₁ f₂ L₂ : ℤ} (hpq : IsCoprime p q)
    (h : Row (p * q) p q f₁ L₁ f₂ L₂) : RowShape p q f₁ L₁ f₂ L₂ := by
  obtain ⟨k, t, -, ht1, hkk, h1, h2, hk1, hk3⟩ := row_square_law h
  obtain ⟨-, -, -, hf₁, -, hf₂, -⟩ := h.pos
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · left
    exact row_swap_of_square_one ht1 hf₁ hf₂ (by simpa using hkk) (by simpa using h1)
      (by simpa using h2)
  · exact Or.inr ⟨2, Or.inl rfl, row_shape_prime Int.prime_two (by norm_num) (by omega) hf₁ hf₂
      hkk h1 h2 h.gcd_left h.gcd_right hpq⟩
  · exact Or.inr ⟨3, Or.inr rfl, row_shape_prime Int.prime_three (by norm_num) (by omega) hf₁
      hf₂ hkk h1 h2 h.gcd_left h.gcd_right hpq⟩

/-- The X0-parents of a link `(A, B, n, m)` with `m = s_A s_B` and coprime `s_A`, `s_B` (as the
demand link carries after a swap row) lie in the explicit set: `link_parent_row` gives a `Row`
on the even productions of `A` and `B`, and `demand_table_zero` classifies it; in the swap row
the parents alternate `(s(X 0 A), s(X 0 B)) = (s_B, s_A)` with pure Y0-halves. -/
theorem link_closure_zero {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (A B : ι) (n : ℤ) (hl : (A, B, n, s A * s B) ∈ Λ) (hAB : IsCoprime (s A) (s B))
    (hmn : IsCoprime (s A * s B) n) :
    RowShape (s A) (s B) (s (Y 0 A)) (s (X 0 A)) (s (Y 0 B)) (s (X 0 B)) :=
  demand_table_zero hAB (link_parent_row N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hkap hclosed
    hlink A B n (s A * s B) hl (mul_pos (hs A) (hs B)) ((h7 A).mul_left (h7 B)) hmn)

end ZarembaSeven
