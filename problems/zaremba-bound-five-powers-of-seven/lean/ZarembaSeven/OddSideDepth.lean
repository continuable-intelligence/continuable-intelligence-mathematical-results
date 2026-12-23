import ZarembaSeven.OddSideSmooth

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The side condition along the odd tree and the depth law it gives.

* `side_child_le`, `side_child_prime`: at a name with the side condition the cofactors of the odd
  halves are at most `144` and have no prime other than `2` and `3` (from `side_child_dvd`).
* `side_step_left`, `side_step_right`: the side condition passes from `U` to `X 1 U` (resp.
  `Y 1 U`) unless `2` or `3` divides both `s (X 1 U)` and `s (Y 1 (X 1 U))` (resp. the `Y` pair);
  the primes `≥ 5` of `odd_side_step` no longer occur.
* `OddReach`, `Side`, `SideK`: the names reached from `star` by odd moves, the side condition,
  and the condition `SideK` at one name.
* `side_of_reach` (the side condition from `SideK`): if `s star = 1` and `SideK` holds at every
  reachable name with the side condition, every reachable name has the side condition.
* `depth_of_reach` (the cofactor bound from `SideK`, `B = 144`): under the same hypothesis every reachable
  name has `s U ≤ 144`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the case split
`k = 1 ∨ k = 2 ∨ k = 3` in `side_child_prime` is on the fixed range of the even square law. -/

/-- (the cofactor bound from the side condition, bound) At a name with the side condition both odd halves have cofactors at
most `144`. -/
theorem side_child_le {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    s (X 1 U) ≤ 144 ∧ s (Y 1 U) ≤ 144 := by
  obtain ⟨k, hk1, hk3, h1, h2⟩ :=
    side_child_dvd N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU hPQ
  have hpos : (0 : ℤ) < 48 * k := by omega
  exact ⟨(Int.le_of_dvd hpos h1).trans (by omega), (Int.le_of_dvd hpos h2).trans (by omega)⟩

/-- At a name with the side condition every prime of the cofactor of an odd half is `2` or
`3`. -/
theorem side_child_prime {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U))) (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ s (X 1 U) ∨ (r : ℤ) ∣ s (Y 1 U)) : r = 2 ∨ r = 3 := by
  obtain ⟨k, hk1, hk3, h1, h2⟩ :=
    side_child_dvd N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU hPQ
  have hk : 48 * k ∣ (288 : ℤ) := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> norm_num
  have h288 : (r : ℤ) ∣ ((288 : ℕ) : ℤ) := by
    rcases hd with hd | hd
    · exact_mod_cast (hd.trans h1).trans hk
    · exact_mod_cast (hd.trans h2).trans hk
  have h' := Int.natCast_dvd_natCast.mp h288
  rw [show (288 : ℕ) = 2 ^ 5 * 3 ^ 2 by norm_num] at h'
  rcases (Nat.Prime.dvd_mul hr).1 h' with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h))

/-- A gcd-closed positive triple `(p, f, L)` whose common primes of `p` and `L` are excluded is
side-coprime: `IsCoprime (f L) p` and `IsCoprime f L`. -/
theorem side_of_no_common_prime {p f L : ℤ} (hp : 0 < p) (hf : 0 < f) (hg : GcdClosed p f L)
    (H : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ p → (r : ℤ) ∣ L → False) :
    IsCoprime (f * L) p ∧ IsCoprime f L := by
  constructor
  · refine isCoprime_of_nat_prime (fun h => by omega) fun r hr ha hb => ?_
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_or_dvd ha with h | h
    · exact H r hr hb ((hg r).1 hb h)
    · exact H r hr hb h
  · refine isCoprime_of_nat_prime (fun h => by omega) fun r hr ha hb => ?_
    exact H r hr ((hg r).2.2 ha hb) hb

/-- (step, primes `2`, `3` only) The side condition passes from `U` to `X 1 U` unless
`2` or `3` divides both `s (X 1 U)` and `s (Y 1 (X 1 U))`. -/
theorem side_step_left {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U)))
    (hK : ∀ r : ℕ, (r = 2 ∨ r = 3) → ¬ ((r : ℤ) ∣ s (X 1 U) ∧ (r : ℤ) ∣ s (Y 1 (X 1 U)))) :
    IsCoprime (s (X 1 (X 1 U)) * s (Y 1 (X 1 U))) (s (X 1 U)) ∧
      IsCoprime (s (X 1 (X 1 U))) (s (Y 1 (X 1 U))) := by
  obtain ⟨-, -, gP⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (X 1 U)
  refine side_of_no_common_prime (hs _) (hs _) gP fun r hr h1 h2 => ?_
  exact hK r (side_child_prime N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink
    hU hPQ r hr (Or.inl h1)) ⟨h1, h2⟩

/-- (step, mirror) The side condition passes from `U` to `Y 1 U` unless `2` or `3`
divides both `s (Y 1 U)` and `s (Y 1 (Y 1 U))`. -/
theorem side_step_right {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U)))
    (hK : ∀ r : ℕ, (r = 2 ∨ r = 3) → ¬ ((r : ℤ) ∣ s (Y 1 U) ∧ (r : ℤ) ∣ s (Y 1 (Y 1 U)))) :
    IsCoprime (s (X 1 (Y 1 U)) * s (Y 1 (Y 1 U))) (s (Y 1 U)) ∧
      IsCoprime (s (X 1 (Y 1 U))) (s (Y 1 (Y 1 U))) := by
  obtain ⟨-, -, gQ⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 1 U)
  refine side_of_no_common_prime (hs _) (hs _) gQ fun r hr h1 h2 => ?_
  exact hK r (side_child_prime N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink
    hU hPQ r hr (Or.inr h1)) ⟨h1, h2⟩

/-- The names reached from `star` by odd moves `U ↦ X 1 U`, `U ↦ Y 1 U`. -/
inductive OddReach {ι : Type*} (X Y : ℕ → ι → ι) (star : ι) : ι → Prop
  | base : OddReach X Y star star
  | left {U : ι} : OddReach X Y star U → OddReach X Y star (X 1 U)
  | right {U : ι} : OddReach X Y star U → OddReach X Y star (Y 1 U)

/-- The side condition at a name. -/
def Side {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) : Prop :=
  IsCoprime (s (X 1 U) * s (Y 1 U)) (s U) ∧ IsCoprime (s (X 1 U)) (s (Y 1 U))

/-- The condition `SideK` at one name: neither `2` nor `3` divides both cofactors of
the pair `(X 1 U, Y 1 (X 1 U))`, nor of the pair `(Y 1 U, Y 1 (Y 1 U))`. -/
def SideK {ι : Type*} (s : ι → ℤ) (X Y : ℕ → ι → ι) (U : ι) : Prop :=
  ∀ r : ℕ, (r = 2 ∨ r = 3) →
    ¬ ((r : ℤ) ∣ s (X 1 U) ∧ (r : ℤ) ∣ s (Y 1 (X 1 U))) ∧
      ¬ ((r : ℤ) ∣ s (Y 1 U) ∧ (r : ℤ) ∣ s (Y 1 (Y 1 U)))

/-- (the side condition from `SideK`) In a lettered binary carried system with `s star = 1`, if
`SideK` holds at every reachable name with the side condition, every reachable name has the
side condition (induction over the odd word; base `pure_odd_demand`, step `side_step_left`,
`side_step_right`). -/
theorem side_of_reach {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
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
    (h1 : s star = 1)
    (hK : ∀ U, OddReach X Y star U → Side s X Y U → SideK s X Y U) :
    ∀ U, OddReach X Y star U → Side s X Y U := by
  intro U hR
  induction hR with
  | base =>
    obtain ⟨-, -, hcop, -⟩ :=
      pure_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h1
    exact ⟨by rw [h1]; exact isCoprime_one_right, hcop⟩
  | @left V hV ih =>
    exact side_step_left N₀ s ε x X Y Λ W V hW hq hdet hs hε h7 hx hends hlam hprod hlink ih.1
      ih.2 fun r hr => (hK V hV ih r hr).1
  | @right V hV ih =>
    exact side_step_right N₀ s ε x X Y Λ W V hW hq hdet hs hε h7 hx hends hlam hprod hlink ih.1
      ih.2 fun r hr => (hK V hV ih r hr).2

/-- (the cofactor bound from `SideK`, `B = 144`) Under the hypothesis of `side_of_reach` every name reached
from `star` by odd moves has `s U ≤ 144`. -/
theorem depth_of_reach {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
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
    (h1 : s star = 1)
    (hK : ∀ U, OddReach X Y star U → Side s X Y U → SideK s X Y U) :
    ∀ U, OddReach X Y star U → s U ≤ 144 := by
  have hS := side_of_reach N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink
    h1 hK
  intro U hR
  cases hR with
  | base => omega
  | @left V hV =>
    exact (side_child_le N₀ s ε x X Y Λ W V hW hq hdet hs hε h7 hx hends hlam hprod hlink
      (hS V hV).1 (hS V hV).2).1
  | @right V hV =>
    exact (side_child_le N₀ s ε x X Y Λ W V hW hq hdet hs hε h7 hx hends hlam hprod hlink
      (hS V hV).1 (hS V hV).2).2

end ZarembaSeven
