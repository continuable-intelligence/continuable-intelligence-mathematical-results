import ZarembaSeven.OddRowStep

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The side condition of the odd layer step.

`odd_demand_at_shape` reads the odd row of the halves `P = X 1 U`, `Q = Y 1 U` of a name `U`
whose cofactor triple `(s U, s P, s Q)` is pairwise coprime (the side condition). To apply it
again at `P` (and at `Q`) the triple `(s P, s (X 1 P), s (Y 1 P))` must be pairwise coprime.

* `isCoprime_of_nat_prime`: two integers, not both zero, with no common natural prime are coprime.
* `side_of_gcdClosed`: a gcd-closed triple `(p, f, L)` of positive integers whose `f` has only
  prime factors of `k` is pairwise coprime unless a prime of `k` divides all three.
* `odd_row_prime_dvd_k`: in an odd row of coprime cofactors every prime of `f₁` or of `f₂`
  divides the `k` of the square law (`odd_row_local_shape_of_not_dvd`).
* `odd_row_side` (both children): the side condition holds at both halves of the row unless a
  prime of `k` divides all three cofactors of one child triple.
* `odd_side_step` (step): in a lettered binary carried system, at a name with the side
  condition, the side condition passes to `X 1 U` and `Y 1 U` up to the primes of the `k` of the
  square law (`2 ≤ k ≤ 22`, so a prime in `{2, 3, 5, 11, 13, 17, 19}`).
* `odd_row_side_gap` (obstruction at the level of the row law): the fixed odd row
  `OddRow (2 * 3) 2 3 2 2 9 6` (cofactors `(2, 3)`, the odd core pair of a pure name, square
  law with `k = 6`, `t = 2`) satisfies every field of `OddRow` and `IsCoprime 2 3`, while its
  left child triple `(2, 2, 2)` is not coprime: the side condition at a child does not follow
  from the odd row of the parent; the prime `2` of `k = 6` is the residue that
  `odd_side_step` leaves.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the fixed row of
`odd_row_side_gap` is checked by `norm_num` on its numerals. -/

/-- Two integers, not both zero, with no common natural prime factor are coprime. -/
theorem isCoprime_of_nat_prime {a b : ℤ} (hab : ¬ (a = 0 ∧ b = 0))
    (H : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ a → (r : ℤ) ∣ b → False) : IsCoprime a b := by
  refine isCoprime_of_prime_dvd hab fun z hz hza hzb => ?_
  exact H z.natAbs (Int.prime_iff_natAbs_prime.1 hz) (Int.natAbs_dvd.2 hza)
    (Int.natAbs_dvd.2 hzb)

/-- A gcd-closed triple `(p, f, L)` of positive integers, in which every prime of `f` divides
`k` and no prime of `k` divides all three, is pairwise coprime: `IsCoprime f L` and
`IsCoprime (f L) p`. -/
theorem side_of_gcdClosed {k p f L : ℤ} (hf : 0 < f) (hL : 0 < L)
    (hg : GcdClosed p f L) (hfk : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ f → (r : ℤ) ∣ k)
    (hside : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ k → ¬ ((r : ℤ) ∣ p ∧ (r : ℤ) ∣ f ∧ (r : ℤ) ∣ L)) :
    IsCoprime f L ∧ IsCoprime (f * L) p := by
  have three : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ p → (r : ℤ) ∣ f → (r : ℤ) ∣ L → False :=
    fun r hr a b c => hside r hr (hfk r hr b) ⟨a, b, c⟩
  have hfL : IsCoprime f L := isCoprime_of_nat_prime (fun h => hf.ne' h.1)
    fun r hr b c => three r hr ((hg r).2.2 b c) b c
  have hfp : IsCoprime f p := isCoprime_of_nat_prime (fun h => hf.ne' h.1)
    fun r hr b a => three r hr a b ((hg r).1 a b)
  have hLp : IsCoprime L p := isCoprime_of_nat_prime (fun h => hL.ne' h.1)
    fun r hr c a => three r hr a ((hg r).2.1 a c) c
  exact ⟨hfL, hfp.mul_left hLp⟩

/-- In an odd row of coprime cofactors every prime of `f₁` or of `f₂` divides the `k` of the
square law. -/
theorem odd_row_prime_dvd_k {p q f₁ L₁ f₂ L₂ k t : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂)
    (hpq : IsCoprime p q) (ht : 1 ≤ t) (hkk : t * f₁ * f₂ = k ^ 2) (h1 : L₁ * f₂ = k * q)
    (h2 : L₂ * f₁ = k * p) (hk : 2 ≤ k) (r : ℕ) (hr : r.Prime) :
    ((r : ℤ) ∣ f₁ → (r : ℤ) ∣ k) ∧ ((r : ℤ) ∣ f₂ → (r : ℤ) ∣ k) := by
  have := Fact.mk hr
  obtain ⟨-, -, -, hf₁, -, hf₂, -⟩ := h.pos
  constructor
  all_goals
    intro hd
    by_contra hrk
    obtain ⟨-, e1, e2, -, -⟩ := odd_row_local_shape_of_not_dvd h hpq ht hkk h1 h2 hk r hrk
  · rcases (padicValInt_dvd_iff 1 f₁).1 (by simpa using hd) with h0 | h0
    · exact hf₁.ne' h0
    · omega
  · rcases (padicValInt_dvd_iff 1 f₂).1 (by simpa using hd) with h0 | h0
    · exact hf₂.ne' h0
    · omega

/-- (one row) The side condition holds at both children of an odd row of coprime
cofactors unless a prime of the `k` of the square law divides all three cofactors of the child
triple: left child `(p, f₁, L₁)`, right child `(q, f₂, L₂)`. -/
theorem odd_row_side {p q f₁ L₁ f₂ L₂ k t : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂)
    (hpq : IsCoprime p q) (ht : 1 ≤ t) (hkk : t * f₁ * f₂ = k ^ 2) (h1 : L₁ * f₂ = k * q)
    (h2 : L₂ * f₁ = k * p) (hk : 2 ≤ k) :
    ((∀ r : ℕ, r.Prime → (r : ℤ) ∣ k → ¬ ((r : ℤ) ∣ p ∧ (r : ℤ) ∣ f₁ ∧ (r : ℤ) ∣ L₁)) →
      IsCoprime f₁ L₁ ∧ IsCoprime (f₁ * L₁) p) ∧
    ((∀ r : ℕ, r.Prime → (r : ℤ) ∣ k → ¬ ((r : ℤ) ∣ q ∧ (r : ℤ) ∣ f₂ ∧ (r : ℤ) ∣ L₂)) →
      IsCoprime f₂ L₂ ∧ IsCoprime (f₂ * L₂) q) := by
  obtain ⟨-, -, -, hf₁, hL₁, hf₂, hL₂⟩ := h.pos
  exact ⟨side_of_gcdClosed hf₁ hL₁ h.gcd_left
      (fun r hr => (odd_row_prime_dvd_k h hpq ht hkk h1 h2 hk r hr).1),
    side_of_gcdClosed hf₂ hL₂ h.gcd_right
      (fun r hr => (odd_row_prime_dvd_k h hpq ht hkk h1 h2 hk r hr).2)⟩

/-- (step) In a lettered binary carried system, at a name `U` with the side condition
(`IsCoprime (s P * s Q) (s U)`, `IsCoprime (s P) (s Q)`, `P = X 1 U`, `Q = Y 1 U`), there is the
`k` of the square law, `2 ≤ k ≤ 22`, such that every prime of `s (X 1 P)` or of `s (X 1 Q)`
divides `k`, and the side condition holds at `P` (resp. `Q`) unless a prime of `k` divides all
three of `s P, s (X 1 P), s (Y 1 P)` (resp. `s Q, s (X 1 Q), s (Y 1 Q)`). -/
theorem odd_side_step {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U))
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U))) :
    ∃ k : ℤ, 2 ≤ k ∧ k ≤ 22 ∧
      (∀ r : ℕ, r.Prime →
        ((r : ℤ) ∣ s (X 1 (X 1 U)) → (r : ℤ) ∣ k) ∧ ((r : ℤ) ∣ s (X 1 (Y 1 U)) → (r : ℤ) ∣ k)) ∧
      ((∀ r : ℕ, r.Prime → (r : ℤ) ∣ k →
          ¬ ((r : ℤ) ∣ s (X 1 U) ∧ (r : ℤ) ∣ s (X 1 (X 1 U)) ∧ (r : ℤ) ∣ s (Y 1 (X 1 U)))) →
        IsCoprime (s (X 1 (X 1 U)) * s (Y 1 (X 1 U))) (s (X 1 U)) ∧
          IsCoprime (s (X 1 (X 1 U))) (s (Y 1 (X 1 U)))) ∧
      ((∀ r : ℕ, r.Prime → (r : ℤ) ∣ k →
          ¬ ((r : ℤ) ∣ s (Y 1 U) ∧ (r : ℤ) ∣ s (X 1 (Y 1 U)) ∧ (r : ℤ) ∣ s (Y 1 (Y 1 U)))) →
        IsCoprime (s (X 1 (Y 1 U)) * s (Y 1 (Y 1 U))) (s (Y 1 U)) ∧
          IsCoprime (s (X 1 (Y 1 U))) (s (Y 1 (Y 1 U)))) := by
  have hrow := odd_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU
  obtain ⟨k, t, -, ht, hkk, h1, h2, hk2, hk22⟩ := odd_row_square_law hrow
  obtain ⟨hl, hr⟩ := odd_row_side hrow hPQ ht hkk h1 h2 hk2
  refine ⟨k, hk2, hk22, fun r hr' => odd_row_prime_dvd_k hrow hPQ ht hkk h1 h2 hk2 r hr',
    fun H => ?_, fun H => ?_⟩
  · obtain ⟨a, b⟩ := hl H
    exact ⟨b, a⟩
  · obtain ⟨a, b⟩ := hr H
    exact ⟨b, a⟩

/-- (Obstruction of the side condition at the level of the row law) The fixed odd row
`OddRow (2 * 3) 2 3 2 2 9 6` with coprime cofactors `(2, 3)` satisfies every field of `OddRow`
(square law `k = 6`, `t = 2`: `2 · 9 = 6 · 3`, `6 · 2 = 6 · 2`, `2 · 2 · 9 = 6 ^ 2`), and its left
child triple `(2, 2, 2)` is not coprime. Fixed certificate, checked by `norm_num`. -/
theorem odd_row_side_gap :
    OddRow (2 * 3) 2 3 2 2 9 6 ∧ IsCoprime (2 : ℤ) 3 ∧
      (2 : ℤ) * 2 * 9 = 6 ^ 2 ∧ (2 : ℤ) * 9 = 6 * 3 ∧ (6 : ℤ) * 2 = 6 * 2 ∧
      ¬ IsCoprime (2 : ℤ) 2 := by
  refine ⟨⟨by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨18, by norm_num⟩, ⟨2, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, fun d => ⟨fun h _ => h, fun h _ => h,
    fun h _ => h⟩, fun d => ⟨fun h _ => h.trans ⟨2, by norm_num⟩,
    fun h _ => h.trans ⟨3, by norm_num⟩, fun h9 h6 => ?_⟩⟩, ?_, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · have := dvd_sub h9 h6
    norm_num at this
    exact this
  · exact ⟨-1, 1, by norm_num⟩
  · intro h
    have hu := h.isUnit_of_dvd' (dvd_refl 2) (dvd_refl 2)
    norm_num [Int.isUnit_iff] at hu

end ZarembaSeven
