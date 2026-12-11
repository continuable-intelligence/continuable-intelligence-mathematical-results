import TreePathCovers.Lower

/-!
# The statement for one fixed `k`

The question of the source is asked for every fixed `k ≥ 3`, with constants that may depend on `k`.
-/

set_option autoImplicit false

namespace TreePathCovers

open Finset SimpleGraph

/-- For this `k`: every reachable pair of `k`-PVCs of every tree on `n` vertices is joined by at
most `C * n ^ d` slides. -/
def FixedBound (k C d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ X Y : Finset V, Reachable G k X Y → ∃ m, m ≤ C * Fintype.card V ^ d ∧ Route G k m X Y

theorem treeBound_iff {C d : ℕ} : TreeBound C d ↔ ∀ k, 2 ≤ k → FixedBound k C d := Iff.rfl

/-- At most `6 * n ^ 4` slides for one fixed `k ≥ 2`. -/
theorem fixedBound {k : ℕ} (hk : 2 ≤ k) : FixedBound k 6 4 := treeBound k hk

/-- For every fixed `k ≥ 3` a polynomial number of slides suffices. -/
theorem every_fixed_k : ∀ k : ℕ, 3 ≤ k → ∃ C d : ℕ, FixedBound k C d :=
  fun _ hk => ⟨6, 4, fixedBound (by omega)⟩

/-- For a fixed `k ≥ 2` the exponent of a bound on all trees is at least two. -/
theorem two_le_of_fixedBound {k C d : ℕ} (hk : 2 ≤ k) (h : FixedBound k C d) : 2 ≤ d := by
  by_contra hd
  have hd1 : ((d : ℕ) : ℝ) < 2 := by exact_mod_cast not_le.mp hd
  refine exponent k hk C d hd1 fun m hm X Y hXY => ?_
  obtain ⟨l, hl, hR⟩ := h _ _ (path_lower_order k m hk hm).1 X Y hXY
  refine ⟨l, ?_, hR⟩
  rw [Fintype.card_fin] at hl
  rw [Real.rpow_natCast]
  exact_mod_cast hl

theorem two_le_of_treeBound {C d : ℕ} (h : TreeBound C d) : 2 ≤ d :=
  two_le_of_fixedBound le_rfl (h 2 le_rfl)

/-- For every fixed `k ≥ 2` the least exponent of a polynomial bound on all trees is 2, 3 or 4. -/
theorem least_exponent {k : ℕ} (hk : 2 ≤ k) : ∃ d : ℕ, 2 ≤ d ∧ d ≤ 4 ∧ (∃ C, FixedBound k C d) ∧
    ∀ C e : ℕ, FixedBound k C e → d ≤ e := by
  classical
  have hex : ∃ d : ℕ, ∃ C, FixedBound k C d := ⟨4, 6, fixedBound hk⟩
  obtain ⟨C, hC⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, two_le_of_fixedBound hk hC, Nat.find_min' hex ⟨6, fixedBound hk⟩, ⟨C, hC⟩,
    fun C e h => Nat.find_min' hex ⟨C, h⟩⟩

end TreePathCovers
