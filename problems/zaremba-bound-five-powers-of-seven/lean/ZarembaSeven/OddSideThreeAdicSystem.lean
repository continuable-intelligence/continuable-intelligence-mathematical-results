import ZarembaSeven.OddSideThreeAdic

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The depth-one system with the three-adic law of numerators.

* `ThreeAdicNum p f L b c R`: the numerators `b`, `c` of the two odd halves of a name with
  cofactor `p` at the level `R` lie in the end windows (`f R ≤ 6 b`, `7 b ≤ 6 f R`, the same for
  `c` with `L`), and the law (TA3) of `three_adic_child` holds for every common factor
  `3 ^ (e + 1)` of the half cofactors `f`, `L`.
* `DSThree`: the system `DepthOne` together with `ThreeAdicNum` at `P` and at `Q` at one level
  `R = 7 ^ N` (the numerators of the depth-two names `A'`, `A`, `B'`, `B`).
* `depth_one_three_sys`: at every side name of a lettered binary carried system the cofactors and
  the numerators at the level `7 ^ N₀` satisfy `DSThree`.
* `DSThreeFree`, `sideK_of_dsThreeFree`: if no solution of `DSThree` has a gap at
  `r ∈ {2, 3}`, SideK holds at every side name.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- The end windows and the three-adic law (TA3) of the numerators `b`, `c` of the two odd halves
(cofactors `f`, `L`) of a name with cofactor `p`, at the level `R`. -/
def ThreeAdicNum (p f L b c R : ℤ) : Prop :=
  f * R ≤ 6 * b ∧ 7 * b ≤ 6 * (f * R) ∧ L * R ≤ 6 * c ∧ 7 * c ≤ 6 * (L * R) ∧
    ∀ (e : ℕ) (u w : ℤ), f = 3 ^ (e + 1) * u → L = 3 ^ (e + 1) * w →
      ∃ t : ℤ, p = 3 ^ (e + 1) * t ∧ (3 : ℤ) ∣ t - (b * w - u * c)

/-- The depth-one system and the three-adic law of the numerators of the depth-two
names `A' = X 1 P`, `A = Y 1 P`, `B' = X 1 Q`, `B = Y 1 Q` at one level `R = 7 ^ N`. -/
def DSThree (p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ) : Prop :=
  DepthOne p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ ∧
    ∃ (N : ℕ) (bA' bA bB' bB : ℤ),
      ThreeAdicNum p f₁ L₁ bA' bA (7 ^ N) ∧ ThreeAdicNum q f₂ L₂ bB' bB (7 ^ N)

/-- (TA3 at a name, in the system) The numerators of the odd halves of every name at the level
`7 ^ N₀` satisfy `ThreeAdicNum`. -/
theorem threeAdicNum_at {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (P : ι) :
    ThreeAdicNum (s P) (s (X 1 P)) (s (Y 1 P)) (W N₀ (X 1 P)).b (W N₀ (Y 1 P)).b (7 ^ N₀) := by
  obtain ⟨a1, a2⟩ := hends N₀ le_rfl (X 1 P)
  obtain ⟨c1, c2⟩ := hends N₀ le_rfl (Y 1 P)
  rw [hq N₀ le_rfl] at a1 a2 c1 c2
  exact ⟨a1, a2, c1, c2, fun e u w hu hw =>
    three_adic_child N₀ s x X Y W hW hq P 1 (by norm_num) u w e N₀ le_rfl hu hw⟩

/-- At every side name the cofactors of depth one and the numerators of
depth two at the level `7 ^ N₀` satisfy `DSThree`. -/
theorem depth_one_three_sys {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    DSThree (s (X 1 U)) (s (Y 1 U)) (s (X 1 (X 1 U))) (s (Y 1 (X 1 U))) (s (X 1 (Y 1 U)))
      (s (Y 1 (Y 1 U))) (s (X 0 (X 1 (X 1 U)))) (s (Y 0 (X 1 (X 1 U))))
      (s (X 0 (Y 1 (X 1 U)))) (s (Y 0 (Y 1 (X 1 U)))) (s (X 0 (X 1 (Y 1 U))))
      (s (Y 0 (X 1 (Y 1 U)))) (s (X 0 (Y 1 (Y 1 U)))) (s (Y 0 (Y 1 (Y 1 U))))
      (s (X 1 (Y 1 (X 1 U)))) (s (Y 1 (Y 1 (X 1 U)))) (s (X 1 (Y 1 (Y 1 U))))
      (s (Y 1 (Y 1 (Y 1 U)))) :=
  ⟨depth_one_sys N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink U hU,
    N₀, _, _, _, _, threeAdicNum_at N₀ s x X Y W hW hq hends (X 1 U),
    threeAdicNum_at N₀ s x X Y W hW hq hends (Y 1 U)⟩

/-- SideK as arithmetic with the three-adic law: no solution of `DSThree` has a gap at
`r ∈ {2, 3}`. -/
def DSThreeFree : Prop :=
  ∀ p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ : ℤ,
    DSThree p q f₁ L₁ f₂ L₂ e₁ l₁ e₂ l₂ g₁ m₁ e₃ l₃ h₂ n₂ h₃ n₃ →
      ∀ r : ℕ, (r = 2 ∨ r = 3) → ¬ ((r : ℤ) ∣ p ∧ (r : ℤ) ∣ L₁) ∧ ¬ ((r : ℤ) ∣ q ∧ (r : ℤ) ∣ L₂)

/-- `DSFree` implies `DSThreeFree` (the system `DSThree` is stronger). -/
theorem dsThreeFree_of_dsFree (h : DSFree) : DSThreeFree :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD => h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD.1

/-- If `DSThree` has no gap solution, SideK holds at every side name. -/
theorem sideK_of_dsThreeFree (hDS : DSThreeFree) {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (depth_one_three_sys N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hlink U hU)

end ZarembaSeven
