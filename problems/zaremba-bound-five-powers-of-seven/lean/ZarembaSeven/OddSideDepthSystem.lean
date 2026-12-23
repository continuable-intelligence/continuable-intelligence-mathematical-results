import ZarembaSeven.OddSideGapValuation

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The depth-one system of a side name.

* `even_x_product` (SL-x, the size law): at every name `V`,
  `169 s (X 0 (X 1 V)) s (X 0 (Y 1 V)) ≤ 1764 s V` (the two even heights at the odd halves and the
  defect law of `even_demand_defect`).
* `TwoAdic`, `twoAdic_at`: the two-adic law of a production as arithmetic of its cofactor triple.
* `DepthOne`, `depth_one_sys`: at every side name the eighteen cofactors of depth one (odd row
  at `U`, even rows at `P` and `Q`, (CL) at the paths `[0]`, `[1]`, (K×) at `δ = 0, 1`, odd rows at
  `A`, `B`, two-adic laws) satisfy one arithmetic system; the classes `C_A`, `C_B`, `C_C` of
  `gap_valuation_class` are values of its valuations, not cases.
* `DSFree`, `sideK_of_dsFree`, `depth_of_reach_ds`: the condition `SideK` as arithmetic: if no
  solution of `DepthOne` has a gap at `r ∈ {2, 3}`, SideK holds at every side name and every
  odd-reachable name has `s U ≤ 144`.
* `OddRow.swap`, `DepthOne.swap`, `dsFree_of_left`: `DepthOne` is symmetric under `P ↔ Q`, so `DSFree`
  follows from its left half (no gap `r ∣ p`, `r ∣ L₁`).
* `DepthOne.x_product_left`, `DepthOne.x_pair`: `169 e₁ e₂ ≤ 1764 p` and `e₁ g₁ ≤ 108`.
* `DepthOne.part_dvd_k` (SL-k): `L₁ f₂ = k q`, `L₂ f₁ = k p` (`2 ≤ k ≤ 22`), and every divisor of
  `L₁` prime to `q` (of `L₂` prime to `p`) divides `k`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (SL-x, the even `X`-product law) At every name `V` the `X 0`-children of the two odd halves
`X 1 V`, `Y 1 V` satisfy `169 s (X 0 (X 1 V)) s (X 0 (Y 1 V)) ≤ 1764 s V`: the product of the two
even heights is at most `1764 s (X 1 V) s (Y 1 V) / 169`, and the defect law makes
`s (X 1 V) s (Y 1 V)` divide `s V s (Y 0 (X 1 V)) s (Y 0 (Y 1 V))`. -/
theorem even_x_product {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (V : ι) :
    169 * (s (X 0 (X 1 V)) * s (X 0 (Y 1 V))) ≤ 1764 * s V := by
  obtain ⟨-, hdef, -, -, h1, h2, -, -, -, -⟩ :=
    even_demand_defect N₀ s ε x X Y Λ W V hW hq hdet hs hε h7 hx hends hlam hprod hlink
  have pE := hs (X 0 (X 1 V))
  have pE' := hs (X 0 (Y 1 V))
  have pM := hs (Y 0 (X 1 V))
  have pM' := hs (Y 0 (Y 1 V))
  have pF := hs (X 1 V)
  have pG := hs (Y 1 V)
  have pV := hs V
  have hMM : 0 < s (Y 0 (X 1 V)) * s (Y 0 (Y 1 V)) := mul_pos pM pM'
  have hle : s (X 1 V) * s (Y 1 V) ≤ s V * (s (Y 0 (X 1 V)) * s (Y 0 (Y 1 V))) :=
    Int.le_of_dvd (mul_pos pV hMM) hdef
  have hprod2 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have key : 169 * (s (X 0 (X 1 V)) * s (X 0 (Y 1 V))) *
      (s (Y 0 (X 1 V)) * s (Y 0 (Y 1 V))) ≤
      1764 * s V * (s (Y 0 (X 1 V)) * s (Y 0 (Y 1 V))) := by
    nlinarith
  exact le_of_mul_le_mul_right key hMM

/-- The two-adic law of a production as arithmetic of its cofactor triple: equal positive `2`-adic
valuations of the halves force a strictly larger one at the parent. -/
def TwoAdic (s u v : ℤ) : Prop :=
  ∀ (j : ℕ) (a b : ℤ), Odd a → Odd b → u = 2 ^ (j + 1) * a → v = 2 ^ (j + 1) * b → 2 ^ (j + 2) ∣ s

/-- The depth-one system of a side name `U` as arithmetic of eighteen cofactors, one law for
the three classes of `gap_valuation_class`: `p = s P`, `q = s Q` (`P = X 1 U`, `Q = Y 1 U`);
`f₁, L₁` the odd halves of `P` (`A' = X 1 P`, `A = Y 1 P`), `f₂, L₂` those of `Q`
(`B' = X 1 Q`, `B = Y 1 Q`); `(e₁, l₁)`, `(e₂, l₂)`, `(g₁, m₁)`, `(e₃, l₃)` the even halves of
`A'`, `A`, `B'`, `B`; `(h₂, n₂)`, `(h₃, n₃)` the odd halves of `A`, `B`. -/
structure DepthOne (p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ) : Prop where
  /-- the odd row at `U` -/
  odd : OddRow (p * q) p q f₁ L₁ f₂ L₂
  /-- the side condition between the halves -/
  side : IsCoprime p q
  /-- the period law with the even square law: `p, q ∣ 48 k'`, `1 ≤ k' ≤ 3` -/
  period : ∃ k' : ℤ, 1 ≤ k' ∧ k' ≤ 3 ∧ p ∣ 48 * k' ∧ q ∣ 48 * k'
  /-- positivity of the twelve cofactors below the odd halves -/
  pos : 0 < e₁ ∧ 0 < l₁ ∧ 0 < e₂ ∧ 0 < l₂ ∧ 0 < g₁ ∧ 0 < m₁ ∧ 0 < e₃ ∧ 0 < l₃ ∧ 0 < h₂ ∧ 0 < n₂ ∧
    0 < h₃ ∧ 0 < n₃
  /-- the equal `κ` of the even productions of `A'`, `A` -/
  kappaP : L₁ * e₁ * l₂ = f₁ * e₂ * l₁
  /-- the defect law at `P` -/
  defP : f₁ * L₁ ∣ p * (l₁ * l₂)
  /-- the cofactor laws of the even link at `P` -/
  linkP : l₁ ∣ f₁ * L₁ * l₂ ∧ l₂ ∣ f₁ * L₁ * l₁
  /-- the even height windows at `A'`, `A` -/
  heightP : 13 * (e₁ * l₁) ≤ 42 * f₁ ∧ 13 * (e₂ * l₂) ≤ 42 * L₁ ∧ 42 * f₁ ≤ 239 * (e₁ * l₁) ∧
    42 * L₁ ≤ 239 * (e₂ * l₂)
  /-- the gcd-closed even triples at `A'`, `A` -/
  gcdP : GcdClosed f₁ e₁ l₁ ∧ GcdClosed L₁ e₂ l₂
  /-- the equal `κ` of the even productions of `B'`, `B` -/
  kappaQ : L₂ * g₁ * l₃ = f₂ * e₃ * m₁
  /-- the defect law at `Q` -/
  defQ : f₂ * L₂ ∣ q * (m₁ * l₃)
  /-- the cofactor laws of the even link at `Q` -/
  linkQ : m₁ ∣ f₂ * L₂ * l₃ ∧ l₃ ∣ f₂ * L₂ * m₁
  /-- the even height windows at `B'`, `B` -/
  heightQ : 13 * (g₁ * m₁) ≤ 42 * f₂ ∧ 13 * (e₃ * l₃) ≤ 42 * L₂ ∧ 42 * f₂ ≤ 239 * (g₁ * m₁) ∧
    42 * L₂ ≤ 239 * (e₃ * l₃)
  /-- the gcd-closed even triples at `B'`, `B` -/
  gcdQ : GcdClosed f₂ g₁ m₁ ∧ GcdClosed L₂ e₃ l₃
  /-- (CL) at the path `[0]` -/
  cl0 : e₂ ∣ p * q * e₃ ∧ e₃ ∣ p * q * e₂ ∧ p * q ∣ e₂ * e₃
  /-- (CL) at the path `[1]` -/
  cl1 : h₂ ∣ p * q * h₃ ∧ h₃ ∣ p * q * h₂ ∧ p * q ∣ h₂ * h₃
  /-- (K×) at `δ = 0` -/
  kx0 : L₂ * e₃ * l₂ = L₁ * e₂ * l₃
  /-- (K×) at `δ = 1` -/
  kx1 : L₂ * h₃ * n₂ = L₁ * h₂ * n₃
  /-- the odd height windows at `A`, `B` -/
  heightAB : 13 * (h₂ * n₂) ≤ 294 * L₁ ∧ 13 * (h₃ * n₃) ≤ 294 * L₂ ∧
    294 * L₁ ≤ 239 * (h₂ * n₂) ∧ 294 * L₂ ≤ 239 * (h₃ * n₃)
  /-- the gcd-closed odd triples at `A`, `B` -/
  gcdAB : GcdClosed L₁ h₂ n₂ ∧ GcdClosed L₂ h₃ n₃
  /-- the two-adic law at `P`, `Q` (odd) and at `A'`, `A`, `B'`, `B` (even), `A`, `B` (odd) -/
  two : TwoAdic p f₁ L₁ ∧ TwoAdic q f₂ L₂ ∧ TwoAdic f₁ e₁ l₁ ∧ TwoAdic L₁ e₂ l₂ ∧
    TwoAdic f₂ g₁ m₁ ∧ TwoAdic L₂ e₃ l₃ ∧ TwoAdic L₁ h₂ n₂ ∧ TwoAdic L₂ h₃ n₃

/-- The two-adic law at a production of a lettered binary carried system, as `TwoAdic`. -/
theorem twoAdic_at {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (V : ι) (β : ℕ) (hβ : β < 2) : TwoAdic (s V) (s (X β V)) (s (Y β V)) :=
  fun j a b ha hb hX hY => two_adic_child N₀ s ε x X Y W hW hq hdet hε V β hβ a b j ha hb hX hY

/-- At every side name of a lettered binary carried system the eighteen
cofactors of the depth-one system satisfy `DepthOne`. -/
theorem depth_one_sys {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (U : ι) (hU : Side s X Y U) :
    DepthOne (s (X 1 U)) (s (Y 1 U)) (s (X 1 (X 1 U))) (s (Y 1 (X 1 U))) (s (X 1 (Y 1 U)))
      (s (Y 1 (Y 1 U))) (s (X 0 (X 1 (X 1 U)))) (s (Y 0 (X 1 (X 1 U))))
      (s (X 0 (Y 1 (X 1 U)))) (s (Y 0 (Y 1 (X 1 U)))) (s (X 0 (X 1 (Y 1 U))))
      (s (Y 0 (X 1 (Y 1 U)))) (s (X 0 (Y 1 (Y 1 U)))) (s (Y 0 (Y 1 (Y 1 U))))
      (s (X 1 (Y 1 (X 1 U)))) (s (Y 1 (Y 1 (X 1 U)))) (s (X 1 (Y 1 (Y 1 U))))
      (s (Y 1 (Y 1 (Y 1 U)))) := by
  obtain ⟨hU1, hU2⟩ := hU
  have hrow := odd_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU1
  have hper := side_child_dvd N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU1
    hU2
  obtain ⟨kP, dP, lP1, lP2, hP1, hP2, hP3, hP4, gP1, gP2⟩ :=
    even_demand_defect N₀ s ε x X Y Λ W (X 1 U) hW hq hdet hs hε h7 hx hends hlam hprod hlink
  obtain ⟨kQ, dQ, lQ1, lQ2, hQ1, hQ2, hQ3, hQ4, gQ1, gQ2⟩ :=
    even_demand_defect N₀ s ε x X Y Λ W (Y 1 U) hW hq hdet hs hε h7 hx hends hlam hprod hlink
  have c0 := side_link_depth N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hprod hlink U hU1 1
    (by norm_num) [0] (by simp)
  have c1 := side_link_depth N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hprod hlink U hU1 1
    (by norm_num) [1] (by simp)
  simp only [xDesc] at c0 c1
  have k0 := cross_kappa_depth N₀ s ε x X Y W hW hq hdet hs hε Λ hprod hlink U 1 (by norm_num) []
    (by simp) 0 (by norm_num)
  have k1 := cross_kappa_depth N₀ s ε x X Y W hW hq hdet hs hε Λ hprod hlink U 1 (by norm_num) []
    (by simp) 1 (by norm_num)
  simp only [xDesc] at k0 k1
  obtain ⟨oA1, oA2, gA⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 1 (X 1 U))
  obtain ⟨oB1, oB2, gB⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 1 (Y 1 U))
  have t := fun V β (hβ : β < 2) => twoAdic_at N₀ s ε x X Y W hW hq hdet hε V β hβ
  exact
    { odd := hrow
      side := hU2
      period := hper
      pos := ⟨hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _, hs _⟩
      kappaP := kP
      defP := dP
      linkP := ⟨lP1, lP2⟩
      heightP := ⟨hP1, hP2, hP3, hP4⟩
      gcdP := ⟨gP1, gP2⟩
      kappaQ := kQ
      defQ := dQ
      linkQ := ⟨lQ1, lQ2⟩
      heightQ := ⟨hQ1, hQ2, hQ3, hQ4⟩
      gcdQ := ⟨gQ1, gQ2⟩
      cl0 := c0
      cl1 := c1
      kx0 := k0
      kx1 := k1
      heightAB := ⟨oA1, oB1, oA2, oB2⟩
      gcdAB := ⟨gA, gB⟩
      two := ⟨t _ 1 (by norm_num), t _ 1 (by norm_num), t _ 0 (by norm_num), t _ 0 (by norm_num),
        t _ 0 (by norm_num), t _ 0 (by norm_num), t _ 1 (by norm_num), t _ 1 (by norm_num)⟩ }

/-- The condition `SideK` as arithmetic: no integer solution of the depth-one system has a gap at
`r ∈ {2, 3}` (`r` dividing `p` and `L₁`, or `q` and `L₂`). -/
def DSFree : Prop :=
  ∀ p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ,
    DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ →
      ∀ r : ℕ, (r = 2 ∨ r = 3) → ¬ ((r : ℤ) ∣ p ∧ (r : ℤ) ∣ L₁) ∧ ¬ ((r : ℤ) ∣ q ∧ (r : ℤ) ∣ L₂)

/-- If the depth-one system has no gap solution, SideK holds at every side name. -/
theorem sideK_of_dsFree (hDS : DSFree) {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (U : ι) (hU : Side s X Y U) : SideK s X Y U :=
  hDS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (depth_one_sys N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink U hU)

/-- (the cofactor bound from `DepthOne`, `B = 144`) If the depth-one system has no gap solution, every name reached from
`star` by odd moves in a lettered binary carried system with `s star = 1` has `s U ≤ 144`. -/
theorem depth_of_reach_ds (hDS : DSFree) {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
(star : ι)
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
    (h1 : s star = 1) : ∀ U, OddReach X Y star U → s U ≤ 144 :=
  depth_of_reach N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h1
    fun U _ hU => sideK_of_dsFree hDS N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod
      hlink U hU

/-- The odd row read with the two productions exchanged. -/
theorem OddRow.swap {p q f₁ L₁ f₂ L₂ : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂) :
    OddRow (q * p) q p f₂ L₂ f₁ L₁ := by
  obtain ⟨⟨hm, hp, hq, hf₁, hL₁, hf₂, hL₂⟩, hk, hd, hl, hr, lo1, lo2, up1, up2, g1, g2⟩ := h
  refine ⟨⟨by rw [mul_comm]; exact hm, hq, hp, hf₂, hL₂, hf₁, hL₁⟩, hk.symm, ?_, ?_, ?_, lo2, lo1,
    up2, up1, g2, g1⟩
  · rw [mul_comm q p, mul_comm L₂ L₁]; exact hd
  · rw [mul_comm q p]; exact hr
  · rw [mul_comm q p]; exact hl

/-- The depth-one system read with `P` and `Q` exchanged (`A ↔ B`,
`A' ↔ B'`). So a gap on the right is a gap on the left of the exchanged solution. -/
theorem DepthOne.swap {p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ}
    (h : DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃) :
    DepthOne q p f₂ L₂ f₁ L₁ g₁ m₁ e₃ l₃ e₁ l₁ e₂ l₂ h₃ n₃ h₂ n₂ := by
  obtain ⟨k', k1, k3, dp, dq⟩ := h.period
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h.pos
  obtain ⟨c1, c2, c3⟩ := h.cl0
  obtain ⟨d1, d2, d3⟩ := h.cl1
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h.two
  exact
    { odd := h.odd.swap
      side := h.side.symm
      period := ⟨k', k1, k3, dq, dp⟩
      pos := ⟨a5, a6, a7, a8, a1, a2, a3, a4, a11, a12, a9, a10⟩
      kappaP := h.kappaQ
      defP := h.defQ
      linkP := h.linkQ
      heightP := h.heightQ
      gcdP := h.gcdQ
      kappaQ := h.kappaP
      defQ := h.defP
      linkQ := h.linkP
      heightQ := h.heightP
      gcdQ := h.gcdP
      cl0 := ⟨by rw [mul_comm q p]; exact c2, by rw [mul_comm q p]; exact c1,
        by rw [mul_comm q p, mul_comm e₃ e₂]; exact c3⟩
      cl1 := ⟨by rw [mul_comm q p]; exact d2, by rw [mul_comm q p]; exact d1,
        by rw [mul_comm q p, mul_comm h₃ h₂]; exact d3⟩
      kx0 := h.kx0.symm
      kx1 := h.kx1.symm
      heightAB := ⟨h.heightAB.2.1, h.heightAB.1, h.heightAB.2.2.2, h.heightAB.2.2.1⟩
      gcdAB := ⟨h.gcdAB.2, h.gcdAB.1⟩
      two := ⟨t2, t1, t5, t6, t3, t4, t8, t7⟩ }

/-- The left half of `DSFree` implies `DSFree` (by `DepthOne.swap`). -/
theorem dsFree_of_left
    (hL : ∀ p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ,
      DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ →
        ∀ r : ℕ, (r = 2 ∨ r = 3) → ¬ ((r : ℤ) ∣ p ∧ (r : ℤ) ∣ L₁)) : DSFree :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h r hr => ⟨hL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h r hr,
    hL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.swap r hr⟩

/-- The even `X`-product law at `P`: `169 e₁ e₂ ≤ 1764 p`. -/
theorem DepthOne.x_product_left {p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ}
    (h : DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃) :
    169 * (e₁ * e₂) ≤ 1764 * p := by
  obtain ⟨⟨-, hp, -, hf₁, hL₁, -, -⟩, -⟩ := h.odd
  obtain ⟨-, pl₁, -, pl₂, -⟩ := h.pos
  obtain ⟨pe₁, -, pe₂, -⟩ := h.pos
  obtain ⟨h1, h2, -, -⟩ := h.heightP
  have hMM : 0 < l₁ * l₂ := mul_pos pl₁ pl₂
  have hle : f₁ * L₁ ≤ p * (l₁ * l₂) := Int.le_of_dvd (mul_pos hp hMM) h.defP
  have hprod2 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have key : 169 * (e₁ * e₂) * (l₁ * l₂) ≤ 1764 * p * (l₁ * l₂) := by nlinarith
  exact le_of_mul_le_mul_right key hMM

/-- (SL-x at a side name) The `X 0`-children of `A'` and `B'` satisfy `e₁ g₁ ≤ 108`: the
X-product laws at `P` and `Q` and `p q ∣ e₂ e₃` of (CL) at `[0]`. -/
theorem DepthOne.x_pair {p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ}
    (h : DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃) : e₁ * g₁ ≤ 108 := by
  have hP := h.x_product_left
  have hQ := h.swap.x_product_left
  obtain ⟨⟨-, hp, hq, -⟩, -⟩ := h.odd
  obtain ⟨pe₁, -, pe₂, -, pg₁, -, pe₃, -⟩ := h.pos
  have hpq : p * q ≤ e₂ * e₃ := Int.le_of_dvd (mul_pos pe₂ pe₃) h.cl0.2.2
  have k2 := mul_le_mul hP hQ (by positivity) (by positivity)
  have k3 : 169 * 169 * (e₁ * g₁) * (e₂ * e₃) ≤ 1764 * 1764 * (e₂ * e₃) := by nlinarith
  have k4 := le_of_mul_le_mul_right k3 (mul_pos pe₂ pe₃)
  nlinarith

/-- (SL-k, the size law of the linked halves) With the odd square-law `k` (`2 ≤ k ≤ 22`):
`L₁ f₂ = k q`, `L₂ f₁ = k p`, and every divisor of `L₁` prime to `q` divides `k` (so the `r`-part
of `L₁` is at most `22` and the `r`-free part of `L₁` divides `(k / r ^ c) q`); mirror for `L₂`. -/
theorem DepthOne.part_dvd_k {p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ}
    (h : DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃) :
    ∃ k : ℤ, 2 ≤ k ∧ k ≤ 22 ∧ L₁ * f₂ = k * q ∧ L₂ * f₁ = k * p ∧
      (∀ d : ℤ, d ∣ L₁ → IsCoprime d q → d ∣ k) ∧ (∀ d : ℤ, d ∣ L₂ → IsCoprime d p → d ∣ k) := by
  obtain ⟨k, t, -, -, -, h1, h2, hk2, hk22⟩ := odd_row_square_law h.odd
  refine ⟨k, hk2, hk22, h1, h2, fun d hd hc => ?_, fun d hd hc => ?_⟩
  · have : d ∣ k * q := h1 ▸ dvd_mul_of_dvd_left hd f₂
    exact hc.dvd_of_dvd_mul_right this
  · have : d ∣ k * p := h2 ▸ dvd_mul_of_dvd_left hd f₁
    exact hc.dvd_of_dvd_mul_right this

end ZarembaSeven
