import ZarembaSeven.OddSideDepthNo

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The three-adic law of numerators.

* `fold_prime_adic_identity` (TA3-id, the convolution identity): a fold `F(X, x, Y)` of two
  matrices of the level `R` with cofactors `r ^ (e + 1) u`, `r ^ (e + 1) w` and denominator
  `s g R ^ 2` has `s g R = r ^ (2 e + 2) x u w R + r ^ (e + 1) (X.b w - u Y.b)`.
* `fold_three_adic` (TA3 for one fold): if `3` is prime to `g R` and `g R = 1 (mod 3)`, then
  `s = 3 ^ (e + 1) t` with `t = X.b w - u Y.b (mod 3)`; `fold_three_adic_iff`: `3 ^ (e + 2) ∣ s`
  iff `3 ∣ X.b w - u Y.b`. At `r = 2` the right side is always even (`fold_two_adic`); at
  `r = 3` the units are `± 1` and the law leaves a residue of the numerators.
* `three_adic_child`, `three_adic_child_iff`: the same at every production and every level
  `n ≥ N₀` of a lettered binary carried system.
* `numerator_residue`: at a name whose cofactor is divisible by `3`, `3 ∣ a b + ε` for the
  lower left and upper right entries of its matrix at every level (the determinant).

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (TA3-id, the convolution identity) The denominator of a fold of two matrices of the level
`R` whose cofactors share the factor `r ^ (e + 1)`. -/
theorem fold_prime_adic_identity (X Y : Mat) (x R g s u w r : ℤ) (e : ℕ) (hR : R ≠ 0)
    (hX : X.q = r ^ (e + 1) * u * R) (hY : Y.q = r ^ (e + 1) * w * R)
    (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2)) :
    s * g * R = r ^ (2 * e + 2) * x * u * w * R + r ^ (e + 1) * (X.b * w - u * Y.b) := by
  have hq := junctionMat_q X Y x (-1)
  rw [hF, hX, hY] at hq
  have key : R * (s * g * R) =
      R * (r ^ (2 * e + 2) * x * u * w * R + r ^ (e + 1) * (X.b * w - u * Y.b)) := by
    linear_combination hq
  exact mul_left_cancel₀ hR key

/-- (TA3 for one fold) With `g R` prime to `3` and `g R = 1 (mod 3)`, the cofactor of the fold is
`3 ^ (e + 1) t` with `t = X.b w - u Y.b (mod 3)`. -/
theorem fold_three_adic (X Y : Mat) (x R g s u w : ℤ) (e : ℕ) (hR : R ≠ 0)
    (hX : X.q = 3 ^ (e + 1) * u * R) (hY : Y.q = 3 ^ (e + 1) * w * R)
    (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hcop : IsCoprime 3 (g * R)) (hmod : (3 : ℤ) ∣ g * R - 1) :
    ∃ t : ℤ, s = 3 ^ (e + 1) * t ∧ (3 : ℤ) ∣ t - (X.b * w - u * Y.b) := by
  have hid := fold_prime_adic_identity X Y x R g s u w 3 e hR hX hY hF
  have h1 : (3 : ℤ) ^ (e + 1) ∣ s * (g * R) :=
    ⟨3 ^ (e + 1) * x * u * w * R + (X.b * w - u * Y.b), by linear_combination hid⟩
  obtain ⟨t, ht⟩ := (hcop.pow_left).dvd_of_dvd_mul_right h1
  refine ⟨t, ht, ?_⟩
  have h3 : (3 : ℤ) ^ (e + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (3 : ℤ) ^ (e + 1) * (t * g * R) =
      3 ^ (e + 1) * (3 ^ (e + 1) * x * u * w * R + (X.b * w - u * Y.b)) := by
    rw [ht] at hid
    linear_combination hid
  have h4 := mul_left_cancel₀ h3 h2
  obtain ⟨m, hm⟩ := hmod
  refine ⟨-(t * m) + 3 ^ e * x * u * w * R, ?_⟩
  linear_combination h4 - t * hm

/-- (TA3, the deeper valuation) `3 ^ (e + 2) ∣ s` iff `3 ∣ X.b w - u Y.b`. -/
theorem fold_three_adic_iff (X Y : Mat) (x R g s u w : ℤ) (e : ℕ) (hR : R ≠ 0)
    (hX : X.q = 3 ^ (e + 1) * u * R) (hY : Y.q = 3 ^ (e + 1) * w * R)
    (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hcop : IsCoprime 3 (g * R)) (hmod : (3 : ℤ) ∣ g * R - 1) :
    (3 : ℤ) ^ (e + 2) ∣ s ↔ (3 : ℤ) ∣ X.b * w - u * Y.b := by
  obtain ⟨t, ht, hd⟩ := fold_three_adic X Y x R g s u w e hR hX hY hF hcop hmod
  have h3 : (3 : ℤ) ^ (e + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have e1 : (3 : ℤ) ^ (e + 2) = 3 ^ (e + 1) * 3 := by ring
  rw [ht, e1, mul_dvd_mul_iff_left h3]
  constructor
  · intro h
    have := dvd_sub h hd
    rwa [sub_sub_cancel] at this
  · intro h
    have := dvd_add hd h
    rwa [sub_add_cancel] at this

/-- `3` is prime to every product of powers of seven, and such a product is `1` modulo `3`. -/
theorem three_pow_seven (a b : ℕ) :
    IsCoprime (3 : ℤ) (7 ^ a * 7 ^ b) ∧ (3 : ℤ) ∣ 7 ^ a * 7 ^ b - 1 := by
  have h : IsCoprime (3 : ℤ) 7 := ⟨-2, 1, by norm_num⟩
  refine ⟨h.pow_right.mul_right h.pow_right, ?_⟩
  have h6 := sub_dvd_pow_sub_pow (7 : ℤ) 1 (a + b)
  rw [one_pow, pow_add] at h6
  exact dvd_trans ⟨2, by norm_num⟩ h6

/-- (TA3 at a production) In a binary carried system, if the halves of the production `β` of
`P` have cofactors `3 ^ (e + 1) u`, `3 ^ (e + 1) w`, then at every level `n ≥ N₀`
`s P = 3 ^ (e + 1) t` with `t = b_X w - u b_Y (mod 3)`, `b_X`, `b_Y` the upper right entries of
the halves at the level `n`. -/
theorem three_adic_child {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (P : ι) (β : ℕ) (hβ : β < 2) (u w : ℤ) (e n : ℕ) (hn : N₀ ≤ n)
    (hXP : s (X β P) = 3 ^ (e + 1) * u) (hYP : s (Y β P) = 3 ^ (e + 1) * w) :
    ∃ t : ℤ, s P = 3 ^ (e + 1) * t ∧
      (3 : ℤ) ∣ t - ((W n (X β P)).b * w - u * (W n (Y β P)).b) := by
  have hF := hq (2 * n + β) (by omega) P
  rw [hW n hn β hβ P, pow_seven_bits] at hF
  have hX := hq n hn (X β P)
  have hY := hq n hn (Y β P)
  rw [hXP] at hX
  rw [hYP] at hY
  obtain ⟨hc, hm⟩ := three_pow_seven β n
  exact fold_three_adic _ _ (x β P) (7 ^ n) (7 ^ β) (s P) u w e (pow_ne_zero _ (by norm_num))
    hX hY hF hc hm

/-- (TA3 at a production, the deeper valuation) `3 ^ (e + 2) ∣ s P` iff
`3 ∣ b_X w - u b_Y` at any level `n ≥ N₀`. -/
theorem three_adic_child_iff {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (P : ι) (β : ℕ) (hβ : β < 2) (u w : ℤ) (e n : ℕ) (hn : N₀ ≤ n)
    (hXP : s (X β P) = 3 ^ (e + 1) * u) (hYP : s (Y β P) = 3 ^ (e + 1) * w) :
    (3 : ℤ) ^ (e + 2) ∣ s P ↔ (3 : ℤ) ∣ (W n (X β P)).b * w - u * (W n (Y β P)).b := by
  have hF := hq (2 * n + β) (by omega) P
  rw [hW n hn β hβ P, pow_seven_bits] at hF
  have hX := hq n hn (X β P)
  have hY := hq n hn (Y β P)
  rw [hXP] at hX
  rw [hYP] at hY
  obtain ⟨hc, hm⟩ := three_pow_seven β n
  exact fold_three_adic_iff _ _ (x β P) (7 ^ n) (7 ^ β) (s P) u w e (pow_ne_zero _ (by norm_num))
    hX hY hF hc hm

/-- (Numerator residue) At a name whose cofactor is divisible by `3`, the lower left and upper
right entries of its matrix at every level `n ≥ N₀` satisfy `3 ∣ a b + ε`. -/
theorem numerator_residue {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (W : ℕ → ι → Mat)
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (V : ι) (n : ℕ) (hn : N₀ ≤ n)
    (h3 : (3 : ℤ) ∣ s V) : (3 : ℤ) ∣ (W n V).a * (W n V).b + ε V := by
  have hd := hdet n hn V
  rw [det, hq n hn V] at hd
  obtain ⟨c, hc⟩ := h3
  exact ⟨c * 7 ^ n * (W n V).s, by rw [hc] at hd; linear_combination (-1 : ℤ) * hd⟩

end ZarembaSeven
