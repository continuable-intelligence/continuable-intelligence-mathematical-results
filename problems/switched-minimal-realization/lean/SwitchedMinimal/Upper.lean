import SwitchedMinimal.Block
import SwitchedMinimal.Dynamics

/-!
# A realization of the minimal dimensions for a fixed signal
-/

set_option autoImplicit false

namespace SwitchedMinimal

open MeasureTheory Set NormedSpace

namespace Switched

variable {X : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y)

omit [∀ k, FiniteDimensional ℝ (X k)] in
theorem unobservable_le (τ : ℕ → ℝ) (i k : ℕ) : S.unobservable τ i k ≤ S.localUnobs k := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact inf_le_left

theorem flow_mem_reachable {s : ℕ → ℝ} {u : ℝ → V} (hu : LocallyIntegrable u) :
    ∀ k, S.entry s u k ∈ S.entrySpace (dwell s) k ∧
      S.flow k (s k) (s (k + 1)) (S.entry s u k) u ∈ S.reachable (dwell s) k
  | 0 => by
    have hi := integral_mem (a := S.A 0) (b := S.B 0) (L := S.localReach 0)
      (fun x hx => reach_invariant hx) (fun w => le_reach _ _ ⟨w, rfl⟩) hu (s 0) (s 1) (s 1)
    refine ⟨Submodule.zero_mem _, ?_⟩
    simpa [entry, flow, reachable] using hi
  | k + 1 => by
    have hi := integral_mem (a := S.A (k + 1)) (b := S.B (k + 1)) (L := S.localReach (k + 1))
      (fun x hx => reach_invariant hx) (fun w => le_reach _ _ ⟨w, rfl⟩) hu
      (s (k + 1)) (s (k + 1 + 1)) (s (k + 1 + 1))
    have hz : S.entry s u (k + 1) ∈ S.entrySpace (dwell s) (k + 1) :=
      ⟨_, (flow_mem_reachable hu k).2, rfl⟩
    refine ⟨hz, ?_⟩
    have he : exp (dwell s (k + 1) • S.A (k + 1)) (S.entry s u (k + 1)) ∈
        (S.entrySpace (dwell s) (k + 1)).map
          (exp (dwell s (k + 1) • S.A (k + 1))).toLinearMap := ⟨_, hz, rfl⟩
    exact add_mem (Submodule.mem_sup_right he) (Submodule.mem_sup_left hi)

theorem exists_realization (m : ℕ) (s : ℕ → ℝ) :
    ∃ S' : Switched (fun k => Fin (S.minDim (dwell s) m k) → ℝ) V Y, SameIO m s S S' := by
  have hblock := fun k => exists_block (S.A k) (S.B k) (S.C k) (dwell s k)
    (S.entrySpace (dwell s) k) (S.exitSpace (dwell s) m k) (S.localReach k) (S.localUnobs k)
    (S.silent (dwell s) m k) (S.extReach (dwell s) k) rfl rfl rfl rfl
    (S.minDim (dwell s) m k) rfl
  choose a' b' c' Zh Th Γ₁ Γ₂ h1 h2 h3 h4 h5 h6 h7 using hblock
  choose σ hσ hσ' using fun k => exists_split (S.reachable (dwell s) k) (S.exitSpace (dwell s) m k)
  let S' : Switched (fun k => Fin (S.minDim (dwell s) m k) → ℝ) V Y :=
    { A := a'
      B := b'
      C := c'
      J := fun k => (Zh (k + 1)).comp ((S.J k).comp
        ((LinearMap.toContinuousLinearMap (σ k)).comp (Th k))) }
  refine ⟨S', fun u hu => ?_⟩
  -- the entry state of the new system is the image of an equivalent entry state
  have hentry : ∀ k ≤ m, ∃ z ∈ S.entrySpace (dwell s) k, S'.entry s u k = Zh k z ∧
      z - S.entry s u k ∈ S.unobservable (dwell s) (m - k) k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, Submodule.zero_mem _, (map_zero (Zh 0)).symm, by simp [entry]⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz, he, hd⟩ := ih (by omega)
      -- the two end states of mode `k` agree modulo the exit space
      have hend : Th k (S'.flow k (s k) (s (k + 1)) (S'.entry s u k) u) -
          S.flow k (s k) (s (k + 1)) (S.entry s u k) u ∈ S.exitSpace (dwell s) m k := by
        have e1 := (h3 k _ _ (integral_mem_rel (h1 k) (h2 k) hu (s k) (s (k + 1))
          (s (k + 1)))).2
        have e2 := h7 k z hz
        have e3 := ((mem_unobservable S _ (by omega : k ≤ m) _).1 hd).2
        have := add_mem (add_mem e1 e2) e3
        rw [he, flow, flow, map_add]
        rw [map_sub] at this
        convert this using 1
        simp only [S', dwell]
        abel
      have hx := (S.flow_mem_reachable hu (s := s) k).2
      set x := S.flow k (s k) (s (k + 1)) (S.entry s u k) u with hxdef
      set y := Th k (S'.flow k (s k) (s (k + 1)) (S'.entry s u k) u) with hydef
      have hy : y ∈ S.reachable (dwell s) k ⊔ S.exitSpace (dwell s) m k := by
        have : y = x + (y - x) := by abel
        rw [this]
        exact Submodule.add_mem_sup hx hend
      refine ⟨S.J k (σ k y), ⟨_, hσ k y, rfl⟩, rfl, ?_⟩
      have hdiff : σ k y - x ∈ S.exitSpace (dwell s) m k := by
        have := sub_mem hend (hσ' k y hy)
        convert this using 1
        abel
      rw [exitSpace_of_lt S _ (by omega)] at hdiff
      have : S.J k (σ k y - x) ∈ S.unobservable (dwell s) (m - (k + 1)) (k + 1) := hdiff
      rw [map_sub] at this
      exact this
  intro k hk t _
  obtain ⟨z, hz, he, hd⟩ := hentry k hk
  have e1 := (h3 k _ _ (integral_mem_rel (h1 k) (h2 k) hu (s k) t t)).1
  have e2 := h6 k _ _ (exp_mem_rel (h4 k) (t - s k) (h5 k z hz))
  have e3 : S.C k (exp ((t - s k) • S.A k) (z - S.entry s u k)) = 0 :=
    unobs_le _ _ (exp_mem (fun x hx => unobs_invariant hx) _ (S.unobservable_le _ _ _ hd))
  rw [map_sub, map_sub, sub_eq_zero] at e3
  rw [output, output, flow, flow, map_add, map_add, e1, ← e3, e2, he]

end Switched

end SwitchedMinimal
