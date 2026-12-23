import ZarembaSeven.CarriedBitsFrom
import ZarembaSeven.HalfLinkTwoAdic
import ZarembaSeven.OddRowHalf

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The local two-sheet law.

`OddHalf s x X Y V` says that the odd production of `V` has the link value `± 1/2`.

* `two_sheet_step`: in a binary carried system (the hypotheses of `carried_levels_bits_from` at
  `N₀`) with cofactors prime to seven, odd connectors in `1..5` and signs `± 1`, if `OddHalf`
  holds at `U`, `X 1 U` and `Y 1 U`, then `v₂ (s (X 1 (X 1 U))) + 1 ≤ v₂ (s (X 1 U))`
  (`odd_row_half` at both halves, `hlam` read `2`-adically, `half_link_two_adic` on the link of
  `hprod` at the level `N₀`).
* `iterate_descent`: a step law of this shape bounds every chain: within `v (f U) + 1` steps of
  the `f`-chain of `U` the predicate fails at a name, at its `f`-image or at its `g`-image.
* `two_sheet_loc`: the step and the chain for every such system.
* `two_sheet_no`: with every odd link value in `{0, ± 1/2}` and a
  nonempty name type, no such system exists. -/

/-- The odd production of `V` has the link value `± 1/2`. -/
def OddHalf {ι : Type*} (s : ι → ℤ) (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι) (V : ι) : Prop :=
  2 * |7 * s V - x 1 V * s (X 1 V) * s (Y 1 V)| = s (X 1 V) * s (Y 1 V)

/-- The step of the local two-sheet law: three half links at `U`, `X 1 U`, `Y 1 U` make the
`2`-adic valuation fall from `X 1 U` to `X 1 (X 1 U)`. -/
theorem two_sheet_step {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hbq : ∀ n, N₀ ≤ n → n < 4 * N₀ → ∀ U, (W n U).q = s U * 7 ^ n)
    (hbdet : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ U, det (W n U) = ε U)
    (hblink : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h7 : ∀ U, IsCoprime (s U) 7) (hx : ∀ U, 1 ≤ x 1 U ∧ x 1 U ≤ 5)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (U : ι) (hU : OddHalf s x X Y U)
    (hA : OddHalf s x X Y (X 1 U)) (hB : OddHalf s x X Y (Y 1 U)) :
    padicValInt 2 (s (X 1 (X 1 U))) + 1 ≤ padicValInt 2 (s (X 1 U)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have vmul : ∀ a b : ℤ, 0 < a → 0 < b →
      padicValInt 2 (a * b) = padicValInt 2 a + padicValInt 2 b :=
    fun a b ha hb => padicValInt.mul ha.ne' hb.ne'
  have v2 : padicValInt 2 2 = 1 := padicValInt.self (by norm_num)
  -- the odd rows at A = X 1 U and B = Y 1 U
  obtain ⟨eA, -⟩ := odd_row_half s x X Y (X 1 U) (hs _) (hs _) (h7 _) (h7 _) (hx _).1 (hx _).2 hA
  obtain ⟨eB, -⟩ := odd_row_half s x X Y (Y 1 U) (hs _) (hs _) (h7 _) (h7 _) (hx _).1 (hx _).2 hB
  have vA := congrArg (padicValInt 2) eA
  rw [vmul _ _ (hs _) (hs _), vmul 2 _ (by norm_num) (hs _), v2] at vA
  have vB := congrArg (padicValInt 2) eB
  rw [vmul _ _ (hs _) (hs _), vmul 2 _ (by norm_num) (hs _), v2] at vB
  -- hlam at beta = gamma = 1, read without the signs
  have hl := hlam 1 (by norm_num) 1 (by norm_num) U
  have heq : s (Y 1 U) * s (X 1 (X 1 U)) * s (Y 1 (Y 1 U)) =
      s (X 1 U) * s (X 1 (Y 1 U)) * s (Y 1 (X 1 U)) :=
    eq_of_signed _ _ (ε (Y 1 (X 1 U))) (ε (Y 1 (Y 1 U)))
      (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (mul_pos (mul_pos (hs _) (hs _)) (hs _))
      (hε _) (hε _) (by linear_combination hl)
  have vl := congrArg (padicValInt 2) heq
  rw [vmul _ _ (mul_pos (hs _) (hs _)) (hs _), vmul _ _ (hs _) (hs _),
    vmul _ _ (mul_pos (hs _) (hs _)) (hs _), vmul _ _ (hs _) (hs _)] at vl
  -- the link of hprod at beta = gamma = 1 has the value ± 1/2
  have hpr := hprod 1 (by norm_num) 1 (by norm_num) U
  have hli := hblink N₀ le_rfl (by omega) _ _ _ _ hpr
  have hc : s (X 1 U) * s (Y 1 U) = 2 * (7 ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) ∨
      s (X 1 U) * s (Y 1 U) = -2 * (7 ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) := by
    unfold OddHalf at hU
    rcases abs_choice (7 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) with h | h <;> rw [h] at hU
    · left
      linear_combination -1 * hU
    · right
      linear_combination -1 * hU
  have hh := half_link_two_adic N₀ (W N₀ (Y 1 (X 1 U))) (W N₀ (Y 1 (Y 1 U)))
    (s (Y 1 (X 1 U))) (s (Y 1 (Y 1 U))) _ _ (hs _) (hs _)
    (hbq N₀ le_rfl (by omega) _) (hbq N₀ le_rfl (by omega) _)
    (by rw [hbdet N₀ le_rfl (by omega)]; exact hε _)
    (by rw [hbdet N₀ le_rfl (by omega)]; exact hε _) hli hc (mul_pos (hs _) (hs _)).ne'
  rcases hh with hne | ⟨h4, -⟩
  · exfalso
    apply hne
    omega
  · have h4' : ((2 : ℕ) : ℤ) ^ 2 ∣ s (Y 1 (X 1 U)) := by simpa using h4
    rcases (padicValInt_dvd_iff (p := 2) 2 _).1 h4' with h0 | h0
    · exact absurd h0 (hs _).ne'
    · omega

/-- A step law `P U → P (f U) → P (g U) → v (f (f U)) + 1 ≤ v (f U)` bounds every `f`-chain: some
`k ≤ v (f U)` has `¬ P` at `f^[k] U`, at `f^[k+1] U` or at `g (f^[k] U)`. -/
theorem iterate_descent {ι : Type*} (P : ι → Prop) (f g : ι → ι) (v : ι → ℕ)
    (hstep : ∀ U, P U → P (f U) → P (g U) → v (f (f U)) + 1 ≤ v (f U)) (U : ι) :
    ∃ k ≤ v (f U), ¬ P (f^[k] U) ∨ ¬ P (f^[k + 1] U) ∨ ¬ P (g (f^[k] U)) := by
  have hit : ∀ k, f^[k + 1] U = f (f^[k] U) := fun k => Function.iterate_succ_apply' f k U
  by_contra hcon
  have hall : ∀ k, k ≤ v (f U) → P (f^[k] U) ∧ P (f^[k + 1] U) ∧ P (g (f^[k] U)) := by
    intro k hk
    by_contra h
    exact hcon ⟨k, hk, by tauto⟩
  have key : ∀ k, k ≤ v (f U) + 1 → v (f^[k + 1] U) + k ≤ v (f U) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨p0, p1, p2⟩ := hall k (by omega)
      rw [hit k] at p1
      have st := hstep _ p0 p1 p2
      have ih' := ih (by omega)
      rw [hit k] at ih'
      rw [hit (k + 1), hit k]
      omega
  have := key (v (f U) + 1) le_rfl
  omega

/-- (`two_sheet_loc`) The local two-sheet law of every binary carried system with cofactors prime
to seven, odd connectors in `1..5` and signs `± 1`: the step, and on every `X 1`-chain a name
within `v₂ (s (X 1 U)) + 1` steps (or the `Y 1`-sibling of one) whose odd link value is not
`± 1/2`. -/
theorem two_sheet_loc {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (_hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hs : ∀ U, 0 < s U) (_hεp : ∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U))
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (_hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (_hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hbq : ∀ n, N₀ ≤ n → n < 4 * N₀ → ∀ U, (W n U).q = s U * 7 ^ n)
    (hbdet : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ U, det (W n U) = ε U)
    (hblink : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h7 : ∀ U, IsCoprime (s U) 7) (hx : ∀ U, 1 ≤ x 1 U ∧ x 1 U ≤ 5)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) :
    (∀ U, OddHalf s x X Y U → OddHalf s x X Y (X 1 U) → OddHalf s x X Y (Y 1 U) →
      padicValInt 2 (s (X 1 (X 1 U))) + 1 ≤ padicValInt 2 (s (X 1 U))) ∧
    (∀ U, ∃ k ≤ padicValInt 2 (s (X 1 U)), ¬ OddHalf s x X Y ((X 1)^[k] U) ∨
      ¬ OddHalf s x X Y ((X 1)^[k + 1] U) ∨ ¬ OddHalf s x X Y (Y 1 ((X 1)^[k] U))) := by
  have step := fun U =>
    two_sheet_step N₀ hN₀ s ε x X Y Λ W hs hlam hprod hbq hbdet hblink h7 hx hε U
  exact ⟨step, iterate_descent (OddHalf s x X Y) (X 1) (Y 1) (fun V => padicValInt 2 (s V)) step⟩

/-- (`two_sheet_no`) With every odd link value in `{0, ± 1/2}` and a
nonempty name type, no binary carried system with cofactors prime to seven, odd connectors in
`1..5` and signs `± 1` exists. -/
theorem two_sheet_no {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hs : ∀ U, 0 < s U) (hεp : ∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U))
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hbq : ∀ n, N₀ ≤ n → n < 4 * N₀ → ∀ U, (W n U).q = s U * 7 ^ n)
    (hbdet : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ U, det (W n U) = ε U)
    (hblink : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h7 : ∀ U, IsCoprime (s U) 7) (hx : ∀ U, 1 ≤ x 1 U ∧ x 1 U ≤ 5)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hsheet : ∀ U, 2 * (7 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) = 0 ∨
      2 * (7 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) = s (X 1 U) * s (Y 1 U) ∨
      2 * (7 * s U - x 1 U * s (X 1 U) * s (Y 1 U)) = -(s (X 1 U) * s (Y 1 U)))
    (hne : Nonempty ι) : False := by
  have hP : ∀ U, OddHalf s x X Y U := by
    intro U
    have hm := mul_pos (hs (X 1 U)) (hs (Y 1 U))
    unfold OddHalf
    rcases hsheet U with h | h | h
    · exfalso
      have h' : 7 * s U - x 1 U * s (X 1 U) * s (Y 1 U) = 0 := by linarith
      have hd : (7 : ℤ) ∣ x 1 U * (s (X 1 U) * s (Y 1 U)) := ⟨s U, by linear_combination -1 * h'⟩
      obtain ⟨k, hk⟩ := ((h7 (X 1 U)).mul_left (h7 (Y 1 U))).symm.dvd_of_dvd_mul_right hd
      have := hx U
      omega
    · rw [abs_of_nonneg (by linarith)]
      exact h
    · rw [abs_of_nonpos (by linarith)]
      linarith
  obtain ⟨U₀⟩ := hne
  obtain ⟨k, -, hk⟩ := (two_sheet_loc N₀ hN₀ s ε x X Y Λ W hW hs hεp hlam hprod hkap hclosed hbq
    hbdet hblink h7 hx hε).2 U₀
  rcases hk with h | h | h <;> exact h (hP _)

end ZarembaSeven
