import ZarembaSeven.OddSideCrossRows

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The gap class at a side name as one valuation law.

* `side_link_depth` (CL): at a side name `U` the member `(Y γ P, Y γ Q)` of the link set carries
  `c₁ = s P s Q`, prime to `c₂ 7 ^ N₀`; so along every common `X`-path each of the two cofactors
  divides `s P s Q` times the other and `s P s Q` divides their product, at every depth
  (`gap_link_depth` is its instance `(s U, s P, s Q) = (1, 2, 3)`).
* `gcd_height_even`, `gcd_height_odd` (GH): at every name a common divisor `d` of the cofactor
  and of the `X`-half divides the `Y`-half, and `13 d ^ 2 ≤ 42 s V` (even), `≤ 294 s V` (odd).
* `row_valuation_law` (VL, arithmetic): in a row `L₁ f₂ = k q`, `L₂ f₁ = k p` with
  `GcdClosed q f₂ L₂` and a prime `r` not dividing `q`, `v L₂ = v p + v L₁ - v f₁`,
  `v f₂ = v f₁ - (v p + v L₁)`
  (truncated subtraction) and `v k = max (v L₁) (v f₁ - v p)`; one law, uniform in `r`.
* `two_adic_val`: the two-adic law in valuations: equal positive `2`-adic valuations of the halves
  of a production are strictly below that of the parent.
* `gap_valuation_class` (VL at a side name): the class law of the gap set; with
  `(a, b, c) = (v p, v f₁, v L₁)` the two smallest of `(a, b, c)` are equal (three classes by the
  position of the equal pair, the same law for `r = 2` and `r = 3`), and `v L₂`, `v f₂`, `v k` are
  the functions of `(a, b, c)` above.
* `cross_kappa_depth` (K×): at every name the linked pair `(Y γ P, Y γ Q)` has, along every common
  `X`-path, children with equal `κ` in absolute value (no side condition).

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (CL) At a side name `U` (`s P s Q` prime to `s U`, `P = X 1 U`, `Q = Y 1 U`) the pair
`(Y γ P, Y γ Q)` is linked with `c₁ = s P s Q` prime to `c₂ 7 ^ N₀`: along every common
`X`-path `π` each cofactor divides `s P s Q` times the other, and `s P s Q` divides their
product. -/
theorem side_link_depth {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (U : ι) (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U)) (γ : ℕ) (hγ : γ < 2)
    (π : List ℕ) (hπ : ∀ g ∈ π, g < 2) :
    s (xDesc X π (Y γ (X 1 U))) ∣ s (X 1 U) * s (Y 1 U) * s (xDesc X π (Y γ (Y 1 U))) ∧
      s (xDesc X π (Y γ (Y 1 U))) ∣ s (X 1 U) * s (Y 1 U) * s (xDesc X π (Y γ (X 1 U))) ∧
      s (X 1 U) * s (Y 1 U) ∣
        s (xDesc X π (Y γ (X 1 U))) * s (xDesc X π (Y γ (Y 1 U))) := by
  have hl := fun n (hn : N₀ ≤ n) => hlink n hn _ _ _ _ (hprod 1 (by norm_num) γ hγ U)
  have h7PQ : IsCoprime (s (X 1 U) * s (Y 1 U)) 7 := (h7 _).mul_left (h7 _)
  have hc : IsCoprime (s (X 1 U) * s (Y 1 U))
      ((7 ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) * 7 ^ N₀) := by
    have e : (7 : ℤ) ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U) =
        7 * s U + s (X 1 U) * s (Y 1 U) * (-x 1 U) := by ring
    rw [e]
    exact ((h7PQ.mul_right hU).add_mul_left_right _).mul_right h7PQ.pow_right
  obtain ⟨d1, d2, d3⟩ := link_path_cofactor N₀ s ε x X Y W hW hq hdet hs hε _ _ π hπ _ _ hl
  exact ⟨d1, d2, d3 hc⟩

/-- (GH, even) At every name `V` a common divisor `d` of `s V` and `s (X 0 V)` divides
`s (Y 0 V)` and `13 d ^ 2 ≤ 42 s V`. -/
theorem gcd_height_even {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (V : ι) (d : ℤ) (hd : d ∣ s V) (he : d ∣ s (X 0 V)) :
    d ∣ s (Y 0 V) ∧ 13 * d ^ 2 ≤ 42 * s V := by
  obtain ⟨lo, -, g⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends V
  have hl := (g d).1 hd he
  refine ⟨hl, ?_⟩
  have a1 : |d| ≤ s (X 0 V) := Int.le_of_dvd (hs _) ((abs_dvd d _).2 he)
  have a2 : |d| ≤ s (Y 0 V) := Int.le_of_dvd (hs _) ((abs_dvd d _).2 hl)
  have h2 : d ^ 2 ≤ s (X 0 V) * s (Y 0 V) := by
    rw [← sq_abs]
    nlinarith [abs_nonneg d]
  linarith

/-- (GH, odd) At every name `V` a common divisor `d` of `s V` and `s (X 1 V)` divides
`s (Y 1 V)` and `13 d ^ 2 ≤ 294 s V`. -/
theorem gcd_height_odd {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (V : ι) (d : ℤ) (hd : d ∣ s V) (he : d ∣ s (X 1 V)) :
    d ∣ s (Y 1 V) ∧ 13 * d ^ 2 ≤ 294 * s V := by
  obtain ⟨lo, -, g⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends V
  have hl := (g d).1 hd he
  refine ⟨hl, ?_⟩
  have a1 : |d| ≤ s (X 1 V) := Int.le_of_dvd (hs _) ((abs_dvd d _).2 he)
  have a2 : |d| ≤ s (Y 1 V) := Int.le_of_dvd (hs _) ((abs_dvd d _).2 hl)
  have h2 : d ^ 2 ≤ s (X 1 V) * s (Y 1 V) := by
    rw [← sq_abs]
    nlinarith [abs_nonneg d]
  linarith

/-- A prime not dividing a nonzero integer has valuation zero there. -/
theorem padicValInt_eq_zero_of_not_dvd' {r : ℕ} [Fact r.Prime] {z : ℤ} (h : ¬ (r : ℤ) ∣ z) :
    padicValInt r z = 0 := by
  by_contra hne
  apply h
  have h1 := (padicValInt_dvd_iff (p := r) 1 z).2 (Or.inr (Nat.one_le_iff_ne_zero.2 hne))
  simpa using h1

/-- (VL, arithmetic) In a row with `L₁ f₂ = k q`, `L₂ f₁ = k p`, `GcdClosed q f₂ L₂` and a prime
`r` not dividing `q`, the valuations of `L₂`, `f₂`, `k` are functions of
`(a, b, c) = (v p, v f₁, v L₁)`: `v L₂ = a + c - b`, `v f₂ = b - (a + c)` (truncated) and
`v k = max c (b - a)`. -/
theorem row_valuation_law {p q f₁ L₁ f₂ L₂ k : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hf₁ : f₁ ≠ 0)
    (hL₁ : L₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hL₂ : L₂ ≠ 0) (h1 : L₁ * f₂ = k * q) (h2 : L₂ * f₁ = k * p)
    (g : GcdClosed q f₂ L₂) (r : ℕ) [Fact r.Prime] (hr : ¬ (r : ℤ) ∣ q) :
    padicValInt r L₂ = padicValInt r p + padicValInt r L₁ - padicValInt r f₁ ∧
      padicValInt r f₂ = padicValInt r f₁ - (padicValInt r p + padicValInt r L₁) ∧
      padicValInt r k = max (padicValInt r L₁) (padicValInt r f₁ - padicValInt r p) := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at h1
    exact (mul_ne_zero hL₁ hf₂) h1
  have v1 := congrArg (padicValInt r) h1
  have v2 := congrArg (padicValInt r) h2
  rw [padicValInt.mul hL₁ hf₂, padicValInt.mul hk hq] at v1
  rw [padicValInt.mul hL₂ hf₁, padicValInt.mul hk hp] at v2
  have vq := padicValInt_eq_zero_of_not_dvd' hr
  have m := (g.val hq hf₂ hL₂ r).2.2
  rw [vq] at v1 m
  omega

/-- (Two-adic law in valuations) If the halves of the production `β` of `P` have equal positive
`2`-adic valuations, that of `s P` is strictly larger. -/
theorem two_adic_val {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hs : ∀ U, 0 < s U) (P : ι) (β : ℕ) (hβ : β < 2)
    (he : padicValInt 2 (s (X β P)) = padicValInt 2 (s (Y β P)))
    (h1 : 1 ≤ padicValInt 2 (s (X β P))) :
    padicValInt 2 (s (X β P)) < padicValInt 2 (s P) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e, he1⟩ : ∃ e, padicValInt 2 (s (X β P)) = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
  have split : ∀ z : ℤ, z ≠ 0 → padicValInt 2 z = e + 1 →
      ∃ u : ℤ, Odd u ∧ z = 2 ^ (e + 1) * u := by
    intro z hz hv
    obtain ⟨u, hu⟩ := padicValInt_dvd (p := 2) z
    rw [hv] at hu
    refine ⟨u, ?_, by simpa using hu⟩
    refine Int.not_even_iff_odd.mp fun hev => ?_
    obtain ⟨w, rfl⟩ := even_iff_two_dvd.mp hev
    have h2 : ((2 : ℕ) : ℤ) ^ (e + 2) ∣ z := ⟨w, by rw [hu]; ring⟩
    rcases (padicValInt_dvd_iff (p := 2) (e + 2) z).1 h2 with h0 | h0
    · exact hz h0
    · omega
  obtain ⟨u, hu, hX⟩ := split _ (hs _).ne' he1
  obtain ⟨w, hw, hY⟩ := split _ (hs _).ne' (he ▸ he1)
  have hd := two_adic_child N₀ s ε x X Y W hW hq hdet hε P β hβ u w e hu hw hX hY
  have hd' : ((2 : ℕ) : ℤ) ^ (e + 2) ∣ s P := by simpa using hd
  rcases (padicValInt_dvd_iff (p := 2) (e + 2) (s P)).1 hd' with h0 | h0
  · exact absurd h0 (hs P).ne'
  · omega

/-- (VL at a side name: the class law of the gap set) At a side name `U`, for a prime `r` not
dividing `s Q`, with `(a, b, c) = (v s P, v s (X 1 P), v s (Y 1 P))`: the two smallest of
`(a, b, c)` are equal, `v s (Y 1 Q) = a + c - b`, `v s (X 1 Q) = b - (a + c)` (truncated), and the
odd square-law `k` (`2 ≤ k ≤ 22`) has `v k = max c (b - a)`; at `r = 2`, `b = c ≥ 1` forces
`b < a`. The same law holds for `r = 2` and `r = 3`. -/
theorem gap_valuation_class {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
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
    (U : ι) (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U)) (r : ℕ) [Fact r.Prime]
    (hr : ¬ (r : ℤ) ∣ s (Y 1 U)) :
    ∃ k : ℤ, 2 ≤ k ∧ k ≤ 22 ∧
      min (padicValInt r (s (X 1 U))) (padicValInt r (s (X 1 (X 1 U)))) ≤
          padicValInt r (s (Y 1 (X 1 U))) ∧
        min (padicValInt r (s (X 1 U))) (padicValInt r (s (Y 1 (X 1 U)))) ≤
          padicValInt r (s (X 1 (X 1 U))) ∧
        min (padicValInt r (s (X 1 (X 1 U)))) (padicValInt r (s (Y 1 (X 1 U)))) ≤
          padicValInt r (s (X 1 U)) ∧
      padicValInt r (s (Y 1 (Y 1 U))) = padicValInt r (s (X 1 U)) +
          padicValInt r (s (Y 1 (X 1 U))) - padicValInt r (s (X 1 (X 1 U))) ∧
      padicValInt r (s (X 1 (Y 1 U))) = padicValInt r (s (X 1 (X 1 U))) -
          (padicValInt r (s (X 1 U)) + padicValInt r (s (Y 1 (X 1 U)))) ∧
      padicValInt r k = max (padicValInt r (s (Y 1 (X 1 U))))
          (padicValInt r (s (X 1 (X 1 U))) - padicValInt r (s (X 1 U))) ∧
      (r = 2 → padicValInt r (s (X 1 (X 1 U))) = padicValInt r (s (Y 1 (X 1 U))) →
        1 ≤ padicValInt r (s (X 1 (X 1 U))) →
        padicValInt r (s (X 1 (X 1 U))) < padicValInt r (s (X 1 U))) := by
  have hrow := odd_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU
  obtain ⟨k, t, -, -, -, h1, h2, hk2, hk22⟩ := odd_row_square_law hrow
  have gP := (hrow.gcd_left.val (hs _).ne' (hs _).ne' (hs _).ne' r)
  obtain ⟨e1, e2, e3⟩ := row_valuation_law (hs (X 1 U)).ne' (hs (Y 1 U)).ne' (hs _).ne'
    (hs _).ne' (hs _).ne' (hs _).ne' h1 h2 hrow.gcd_right r hr
  refine ⟨k, hk2, hk22, gP.1, gP.2.1, gP.2.2, e1, e2, e3, ?_⟩
  rintro rfl hbc hb
  exact two_adic_val N₀ s ε x X Y W hW hq hdet hε hs (X 1 U) 1 (by norm_num) hbc hb

/-- (K×, the cross `κ` at every depth) At every name `U` the linked pair `(Y γ P, Y γ Q)`
(`P = X 1 U`, `Q = Y 1 U`, `c₁ = s P s Q ≠ 0`) has, along every common `X`-path `π`, children with
equal `κ` in absolute value: `s B s (X δ B) s (Y δ A) = s A s (X δ A) s (Y δ B)` for
`A = D_π (Y γ P)`, `B = D_π (Y γ Q)`, `δ < 2`. No side condition is needed. -/
theorem cross_kappa_depth {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (Λ : Set (ι × ι × ℤ × ℤ))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (U : ι) (γ : ℕ) (hγ : γ < 2) (π : List ℕ) (hπ : ∀ g ∈ π, g < 2) (δ : ℕ) (hδ : δ < 2) :
    s (xDesc X π (Y γ (Y 1 U))) * s (X δ (xDesc X π (Y γ (Y 1 U)))) *
        s (Y δ (xDesc X π (Y γ (X 1 U)))) =
      s (xDesc X π (Y γ (X 1 U))) * s (X δ (xDesc X π (Y γ (X 1 U)))) *
        s (Y δ (xDesc X π (Y γ (Y 1 U)))) := by
  have hl := fun n (hn : N₀ ≤ n) => hlink n hn _ _ _ _ (hprod 1 (by norm_num) γ hγ U)
  have hk := kappa_path N₀ s ε x X Y W hW hq hdet hs _ _ π hπ _ _ hl δ hδ
  have hc : s (X 1 U) * s (Y 1 U) ≠ 0 := (mul_pos (hs _) (hs _)).ne'
  have h0 := (mul_eq_zero.1 hk).resolve_left hc
  refine eq_of_signed _ _ (ε (X δ (xDesc X π (Y γ (X 1 U)))))
    (ε (X δ (xDesc X π (Y γ (Y 1 U))))) (mul_pos (mul_pos (hs _) (hs _)) (hs _))
    (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (hε _) (hε _) ?_
  linear_combination h0

end ZarembaSeven
