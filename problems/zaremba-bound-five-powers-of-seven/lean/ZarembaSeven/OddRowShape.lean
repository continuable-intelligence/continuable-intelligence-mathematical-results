import ZarembaSeven.OddRow

set_option autoImplicit false

namespace ZarembaSeven

/-! The local shape of an odd row at a prime.

For an `OddRow (p q) p q f₁ L₁ f₂ L₂` with `IsCoprime p q` and the `k`, `t` of
`odd_row_square_law`, at every prime `r` the `r`-adic valuations `a_i = v_r(f_i)`,
`l_i = v_r(L_i)`, `u = v_r(p)`, `w = v_r(q)`, `c = v_r(t)`, `e = v_r(k)` satisfy

* `c + a₁ + a₂ = 2 e`, `l₁ + a₂ = e + w`, `l₂ + a₁ = e + u` (valuations of the three
  identities of the square law),
* `min u w = 0` (coprimality),
* gcd-closure at `r`: of `u, a₁, l₁` the minimum of any two is at most the third (so the two
  smallest are equal), and likewise of `w, a₂, l₂`.

At a prime not dividing `k` this gives `a₁ = a₂ = c = 0`, `l₁ = w`, `l₂ = u`
(`odd_row_local_shape_of_not_dvd`). The layer law (`odd_row_child_dvd`): the children
of an odd row divide `k` times the cofactor of the partner production, `2 ≤ k ≤ 22`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- A gcd-closed triple at a prime `r`: the minimum of the valuations of two entries is at most the
valuation of the third. -/
theorem GcdClosed.min_val_le {a b c : ℤ} (h : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c) (hc : c ≠ 0)
    (r : ℕ) [Fact r.Prime] :
    min (padicValInt r a) (padicValInt r b) ≤ padicValInt r c := by
  have ha : (r : ℤ) ^ min (padicValInt r a) (padicValInt r b) ∣ a :=
    (pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd a)
  have hb : (r : ℤ) ^ min (padicValInt r a) (padicValInt r b) ∣ b :=
    (pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd b)
  rcases (padicValInt_dvd_iff _ c).1 (h _ ha hb) with h0 | h0
  · exact absurd h0 hc
  · exact h0

/-- The three gcd-closure inequalities of a gcd-closed triple of nonzero integers at a prime. -/
theorem GcdClosed.val {s u v : ℤ} (h : GcdClosed s u v) (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (r : ℕ) [Fact r.Prime] :
    min (padicValInt r s) (padicValInt r u) ≤ padicValInt r v ∧
      min (padicValInt r s) (padicValInt r v) ≤ padicValInt r u ∧
      min (padicValInt r u) (padicValInt r v) ≤ padicValInt r s :=
  ⟨GcdClosed.min_val_le (fun d => (h d).1) hv r, GcdClosed.min_val_le (fun d => (h d).2.1) hu r,
    GcdClosed.min_val_le (fun d => (h d).2.2) hs r⟩

/-- Coprime integers have no common prime: one of the two valuations at `r` is zero. -/
theorem isCoprime_min_val {p q : ℤ} (h : IsCoprime p q) (r : ℕ) [hr : Fact r.Prime] :
    min (padicValInt r p) (padicValInt r q) = 0 := by
  by_contra hne
  have h1 : 1 ≤ min (padicValInt r p) (padicValInt r q) := Nat.one_le_iff_ne_zero.2 hne
  have hp : (r : ℤ) ∣ p := by
    have := (pow_dvd_pow (r : ℤ) (h1.trans (min_le_left _ _))).trans (padicValInt_dvd p)
    simpa using this
  have hq : (r : ℤ) ∣ q := by
    have := (pow_dvd_pow (r : ℤ) (h1.trans (min_le_right _ _))).trans (padicValInt_dvd q)
    simpa using this
  exact (Nat.prime_iff_prime_int.mp hr.out).not_isUnit (h.isUnit_of_dvd' hp hq)

/-- (shape) The local law of an odd row at a prime `r`, from the square law. -/
theorem odd_row_local_shape {p q f₁ L₁ f₂ L₂ k t : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂)
    (hpq : IsCoprime p q) (ht : 1 ≤ t) (hkk : t * f₁ * f₂ = k ^ 2) (h1 : L₁ * f₂ = k * q)
    (h2 : L₂ * f₁ = k * p) (hk : 2 ≤ k) (r : ℕ) [Fact r.Prime] :
    padicValInt r t + padicValInt r f₁ + padicValInt r f₂ = 2 * padicValInt r k ∧
      padicValInt r L₁ + padicValInt r f₂ = padicValInt r k + padicValInt r q ∧
      padicValInt r L₂ + padicValInt r f₁ = padicValInt r k + padicValInt r p ∧
      min (padicValInt r p) (padicValInt r q) = 0 ∧
      (min (padicValInt r p) (padicValInt r f₁) ≤ padicValInt r L₁ ∧
        min (padicValInt r p) (padicValInt r L₁) ≤ padicValInt r f₁ ∧
        min (padicValInt r f₁) (padicValInt r L₁) ≤ padicValInt r p) ∧
      (min (padicValInt r q) (padicValInt r f₂) ≤ padicValInt r L₂ ∧
        min (padicValInt r q) (padicValInt r L₂) ≤ padicValInt r f₂ ∧
        min (padicValInt r f₂) (padicValInt r L₂) ≤ padicValInt r q) := by
  obtain ⟨⟨-, hp, hq, hf₁, hL₁, hf₂, hL₂⟩, -, -, -, -, -, -, -, -, g1, g2⟩ := h
  have ht0 : t ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, isCoprime_min_val hpq r, g1.val hp.ne' hf₁.ne' hL₁.ne' r,
    g2.val hq.ne' hf₂.ne' hL₂.ne' r⟩
  · have e := congrArg (padicValInt r) hkk
    rw [pow_two, padicValInt.mul hk0 hk0, padicValInt.mul (mul_ne_zero ht0 hf₁.ne') hf₂.ne',
      padicValInt.mul ht0 hf₁.ne'] at e
    omega
  · have e := congrArg (padicValInt r) h1
    rwa [padicValInt.mul hL₁.ne' hf₂.ne', padicValInt.mul hk0 hq.ne'] at e
  · have e := congrArg (padicValInt r) h2
    rwa [padicValInt.mul hL₂.ne' hf₁.ne', padicValInt.mul hk0 hp.ne'] at e

/-- (shape at a prime prime to `k`) The `r`-parts of an odd row at a prime `r ∤ k`:
`a₁ = a₂ = c = 0`, `l₁ = w`, `l₂ = u`. -/
theorem odd_row_local_shape_of_not_dvd {p q f₁ L₁ f₂ L₂ k t : ℤ}
    (h : OddRow (p * q) p q f₁ L₁ f₂ L₂) (hpq : IsCoprime p q) (ht : 1 ≤ t)
    (hkk : t * f₁ * f₂ = k ^ 2) (h1 : L₁ * f₂ = k * q) (h2 : L₂ * f₁ = k * p) (hk : 2 ≤ k)
    (r : ℕ) [Fact r.Prime] (hr : ¬ (r : ℤ) ∣ k) :
    padicValInt r t = 0 ∧ padicValInt r f₁ = 0 ∧ padicValInt r f₂ = 0 ∧
      padicValInt r L₁ = padicValInt r q ∧ padicValInt r L₂ = padicValInt r p := by
  obtain ⟨e0, e1, e2, -⟩ := odd_row_local_shape h hpq ht hkk h1 h2 hk r
  have hv : padicValInt r k = 0 := padicValInt.eq_zero_of_not_dvd hr
  omega

/-- (shape, closed form) Every odd row of coprime cofactors carries the square law and, at every
prime `r`, the local law of `odd_row_local_shape`. -/
theorem odd_row_shape {p q f₁ L₁ f₂ L₂ : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂)
    (hpq : IsCoprime p q) :
    ∃ k t : ℤ, L₁ * L₂ = t * (p * q) ∧ 1 ≤ t ∧ t * f₁ * f₂ = k ^ 2 ∧ L₁ * f₂ = k * q ∧
      L₂ * f₁ = k * p ∧ 2 ≤ k ∧ k ≤ 22 ∧ ∀ (r : ℕ) [Fact r.Prime],
      padicValInt r t + padicValInt r f₁ + padicValInt r f₂ = 2 * padicValInt r k ∧
      padicValInt r L₁ + padicValInt r f₂ = padicValInt r k + padicValInt r q ∧
      padicValInt r L₂ + padicValInt r f₁ = padicValInt r k + padicValInt r p ∧
      min (padicValInt r p) (padicValInt r q) = 0 ∧
      (min (padicValInt r p) (padicValInt r f₁) ≤ padicValInt r L₁ ∧
        min (padicValInt r p) (padicValInt r L₁) ≤ padicValInt r f₁ ∧
        min (padicValInt r f₁) (padicValInt r L₁) ≤ padicValInt r p) ∧
      (min (padicValInt r q) (padicValInt r f₂) ≤ padicValInt r L₂ ∧
        min (padicValInt r q) (padicValInt r L₂) ≤ padicValInt r f₂ ∧
        min (padicValInt r f₂) (padicValInt r L₂) ≤ padicValInt r q) := by
  obtain ⟨k, t, hL, ht, hkk, h1, h2, hk2, hk22⟩ := odd_row_square_law h
  exact ⟨k, t, hL, ht, hkk, h1, h2, hk2, hk22, fun r _ =>
    odd_row_local_shape h hpq ht hkk h1 h2 hk2 r⟩

/-- The children of an odd row divide `k` times the cofactor of the partner
production: `f₁ ∣ k p`, `L₂ ∣ k p`, `f₂ ∣ k q`, `L₁ ∣ k q`, with `2 ≤ k ≤ 22`. -/
theorem odd_row_child_dvd {p q f₁ L₁ f₂ L₂ : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂) :
    ∃ k : ℤ, 2 ≤ k ∧ k ≤ 22 ∧ f₁ ∣ k * p ∧ L₂ ∣ k * p ∧ f₂ ∣ k * q ∧ L₁ ∣ k * q := by
  obtain ⟨k, -, -, -, -, h1, h2, hk2, hk22⟩ := odd_row_square_law h
  exact ⟨k, hk2, hk22, ⟨L₂, by rw [← h2]; ring⟩, ⟨f₁, by rw [← h2]⟩, ⟨L₁, by rw [← h1]; ring⟩,
    ⟨f₂, by rw [← h1]⟩⟩

end ZarembaSeven
