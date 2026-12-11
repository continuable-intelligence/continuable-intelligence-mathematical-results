import BasesDim.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace BasesDim

open scoped InnerProductSpace

/-- The hypotheses of the statement are satisfiable. -/
theorem main_witness : ∃ (d : ℕ) (_ : 2 ≤ d), (∃ (m : ℕ) (_ : 0 < m), True) ∧
    ∃ (n : ℕ) (μ : ℝ) (_ : Attains n d μ), True := by
  obtain ⟨n₀, h⟩ := (main 3 (by norm_num)).1 1 one_pos
  exact ⟨3, by norm_num, ⟨1, one_pos, trivial⟩, n₀, _, h n₀ le_rfl, trivial⟩

/-- Equality does not occur in dimension zero. -/
theorem not_attains_zero {d : ℕ} (hd : 2 ≤ d) (μ : ℝ) : ¬ Attains 0 d μ := fun h => by
  obtain ⟨m, hm, -, h0⟩ := (main d hd).2 0 μ h
  have h1 : 0 < (d - 1) * m := Nat.mul_pos (by omega) hm
  have h2 := pow_pos h1 2
  omega

/-- For three bases equality occurs in all sufficiently large dimensions, and in no dimension below
four. -/
theorem three_bases : (∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Attains n 3 (1 / 2)) ∧
    ∀ (n : ℕ) (μ : ℝ), Attains n 3 μ → 4 ≤ n := by
  constructor
  · obtain ⟨n₀, h⟩ := (main 3 (by norm_num)).1 1 one_pos
    refine ⟨n₀, fun n hn => ?_⟩
    have := h n hn
    norm_num at this ⊢
    exact this
  · intro n μ h
    obtain ⟨m, hm, -, h0⟩ := (main 3 (by norm_num)).2 n μ h
    nlinarith

/-- The same basis taken twice: for `d = 2` equality occurs in all dimensions `n ≥ 1`. -/
theorem attains_two {n : ℕ} (hn : 0 < n) : Attains n 2 1 := by
  classical
  let B : Fin 2 → OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := fun _ =>
    EuclideanSpace.basisFun (Fin n) ℝ
  have hcoh : IsCoherence ℝ (union B) 1 := by
    refine ⟨⟨(0, ⟨0, hn⟩), (1, ⟨0, hn⟩), by simp, ?_⟩, ?_⟩
    · have h1 : ⟪union B (0, ⟨0, hn⟩), union B (1, ⟨0, hn⟩)⟫_ℝ = 1 :=
        inner_self_eq_one_of_norm_eq_one ((B 0).orthonormal.1 ⟨0, hn⟩)
      rw [h1, norm_one]
    · rintro r ⟨c, c', -, rfl⟩
      refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      have h1 : ‖union B c‖ = 1 := (B c.1).orthonormal.1 c.2
      have h2 : ‖union B c'‖ = 1 := (B c'.1).orthonormal.1 c'.2
      rw [h1, h2, one_mul]
  refine ⟨B, 2, ⟨⟨{(0, ⟨0, hn⟩), (1, ⟨0, hn⟩)}, Finset.card_pair (by simp), fun hli => ?_⟩, ?_⟩,
    hcoh, by norm_num⟩
  · have h1 := hli.injective (a₁ := ⟨(0, ⟨0, hn⟩), by simp⟩) (a₂ := ⟨(1, ⟨0, hn⟩), by simp⟩) rfl
    have h2 := congrArg (fun c => (Subtype.val c).1) h1
    simp at h2
  · rintro k ⟨s, rfl, hdep⟩
    have h := le_coherence_mul_card le_rfl B hcoh hdep
    norm_num at h
    exact_mod_cast h

end BasesDim
