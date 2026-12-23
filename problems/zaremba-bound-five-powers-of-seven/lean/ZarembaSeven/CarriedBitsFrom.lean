import ZarembaSeven.CarriedBits

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The level assembly of a binary carried fold system from a base block of levels.

`carried_levels_bits_from` is `carried_levels_bits` with the productions used only from the level
`N₀ ≥ 1` on: the words of the levels `N₀ ≤ n < 2 N₀` are a base block (free words with the
denominators, determinants and links), the levels `2 N₀ ≤ n < 4 N₀` are folds of base words whose
denominators are checked once, and every level `n ≥ N₀` follows by strong induction over the binary
digits of `n`. For `N₀ = 1` the hypotheses are those of `carried_levels_bits`.
`carried_levels_bits_from_witness` shows that the hypotheses are satisfiable for every `N₀ ≥ 1`. -/

/-- The level assembly of a binary carried fold system from the base block `N₀ ≤ n < 2 N₀`. -/
theorem carried_levels_bits_from {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ)
    (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U))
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
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) :
    ∀ n, N₀ ≤ n → (∀ U, (W n U).q = s U * 7 ^ n) ∧ (∀ U, det (W n U) = ε U) ∧
      (∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
        c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (2 * N₀) with hn2 | hn2
    · exact ⟨hbq n hn (by omega), hbdet n hn hn2, hblink n hn hn2⟩
    obtain ⟨k, β, hβ, rfl⟩ : ∃ k β, β < 2 ∧ n = 2 * k + β :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 2).symm⟩
    have hk : N₀ ≤ k := by omega
    obtain ⟨kq, kdet, klink⟩ := ih k (by omega) hk
    have h7k : (7 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    -- denominators at the level `2 k + β`
    have nq : ∀ U, (W (2 * k + β) U).q = s U * 7 ^ (2 * k + β) := by
      intro U
      rcases Nat.lt_or_ge (2 * k + β) (4 * N₀) with hk4 | hk4
      · exact hbq _ hn hk4 U
      obtain ⟨j, γ, hγ, rfl⟩ : ∃ j γ, γ < 2 ∧ k = 2 * j + γ :=
        ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
      have hj : N₀ ≤ j := by omega
      obtain ⟨jq, jdet, jlink⟩ := ih j (by omega) hj
      have h7j : (7 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hW _ hk β hβ U, hW j hj γ hγ (X β U), hW j hj γ hγ (Y β U)]
      have e₁ := kq (X β U)
      have e₂ := kq (Y β U)
      rw [hW j hj γ hγ, pow_seven_bits j γ] at e₁ e₂
      rw [pow_seven_bits (2 * j + γ) β, pow_seven_bits j γ]
      refine fold_rel_lift_gen _ _ _ _ (x γ (X β U)) (x γ (Y β U)) (x β U) (7 ^ j) (7 ^ γ) (7 ^ β)
        (s (X β U)) (s (Y β U)) (s U) (s (X γ (X β U))) (s (Y γ (X β U))) (s (X γ (Y β U)))
        (s (Y γ (Y β U))) h7j (jq _) (jq _) (jq _) (jq _) e₁ e₂
        (mul_ne_zero (hs _).ne' (hs _).ne') ?_ ?_
      · rw [jdet, jdet]
        linear_combination hlam β hβ γ hγ U
      · have hl := jlink _ _ _ _ (hprod β hβ γ hγ U)
        linear_combination hl
    refine ⟨nq, fun U => ?_, fun A B c₁ c₂ hl => ?_⟩
    · rw [hW k hk β hβ U, det_junctionMat, kdet, kdet]
      exact (hε β hβ U).symm
    · have hA := nq A
      have hB := nq B
      rw [hW k hk β hβ, pow_seven_bits k β] at hA hB
      have hXl := klink _ _ _ _ (hclosed β hβ A B c₂ c₁ hl)
      have hκ := hkap β hβ A B c₂ c₁ hl
      rw [hW k hk β hβ A, hW k hk β hβ B, pow_seven_bits k β]
      refine link_lift_gen _ _ _ _ (x β A) (x β B) (7 ^ k) (7 ^ β) (s A) (s B) (s (X β A))
        (s (Y β A)) (s (X β B)) (s (Y β B)) c₁ (c₂ * s A * s B) h7k (kq _) (kq _) (kq _) (kq _)
        hA hB (mul_ne_zero (hs _).ne' (hs _).ne') ?_ ?_
      · rw [kdet, kdet]
        linear_combination hκ
      · linear_combination s A * s B * hXl

/-- The hypotheses of `carried_levels_bits_from` are satisfiable for every `N₀ ≥ 1` (the
degenerate one-name system of `carried_levels_bits_witness`, determinant zero). -/
theorem carried_levels_bits_from_witness (N₀ : ℕ) :
    ∃ (s ε : Unit → ℤ) (x : ℕ → Unit → ℤ) (X Y : ℕ → Unit → Unit)
      (Λ : Set (Unit × Unit × ℤ × ℤ)) (W : ℕ → Unit → Mat),
      (∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
        W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U))) ∧
      (∀ U, 0 < s U) ∧ (∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U)) ∧
      (∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
        s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
          s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U))) ∧
      (∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
        (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
          s (X β U) * s (Y β U)) ∈ Λ) ∧
      (∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
        m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) -
          s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0) ∧
      (∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ) ∧
      (∀ n, N₀ ≤ n → n < 4 * N₀ → ∀ U, (W n U).q = s U * 7 ^ n) ∧
      (∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ U, det (W n U) = ε U) ∧
      (∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
        c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) := by
  refine ⟨fun _ => 1, fun _ => 0, fun β _ => 7 ^ β, fun _ => id, fun _ => id, {((), (), 0, 1)},
    fun n _ => ⟨7 ^ n, 0, 0, 0⟩, ?_, fun _ => one_pos, fun _ _ _ => by norm_num,
    fun _ _ _ _ _ => rfl, ?_, ?_, ?_, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [det], ?_⟩
  · intro n _ β _ U
    simp only [junctionMat, junction, mul, tr]
    congr 1 <;> ring
  · intro β _ γ _ U
    simp
  · intro γ _ A B n m h
    simp
  · intro γ _ A B n m h
    simpa using h
  · intro n _ _ A B c₁ c₂ h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl⟩ := h
    simp

end ZarembaSeven
