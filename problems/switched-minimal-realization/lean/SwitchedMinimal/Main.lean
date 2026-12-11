import SwitchedMinimal.Upper
import SwitchedMinimal.Uniform

/-!
# The main theorems
-/

set_option autoImplicit false

namespace SwitchedMinimal

theorem main : Statement := by
  intro p q m n S s hs
  have hlow : ∀ (n' : ℕ → ℕ) (S' : System n' p q), SameIO m s S S' →
      ∀ k ≤ m, S.minDim (dwell s) m k ≤ n' k := fun n' S' h k hk => by
    simpa using S.minDim_le S' hs h hk
  obtain ⟨S₀, h₀⟩ := S.exists_realization m s
  refine ⟨hlow, ⟨_, S₀, h₀, fun k _ => rfl⟩, fun n' S' h hmin k hk => ?_⟩
  have hle := hlow n' S' h
  have hsum := hmin _ S₀ h₀
  refine le_antisymm ?_ (hle k hk)
  have heq := (Finset.sum_eq_sum_iff_of_le fun i hi =>
    hle i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).1
    (le_antisymm (Finset.sum_le_sum fun i hi =>
      hle i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hsum)
  exact (heq k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).ge

theorem uniform_main : UniformStatement := by
  intro p q m n S
  refine ⟨fun t₀ α β hbox n' S' h k hk => ?_, ?_⟩
  · simpa using S.uniformDim_le S' hbox h hk
  · obtain ⟨S', h⟩ := S.exists_uniform_realization m
    exact ⟨_, S', fun s _ => h s, fun k _ => rfl⟩

end SwitchedMinimal
