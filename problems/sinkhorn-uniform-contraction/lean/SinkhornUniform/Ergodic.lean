import SinkhornUniform.Odds
import SinkhornUniform.Osc

set_option autoImplicit false

/-!
# The ergodic coefficient of a kernel
-/

namespace SinkhornUniform

variable {n : ℕ}

/-- Aggregation of the columns. -/
theorem Kernel.odds {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P)
    (S : Finset (Fin n)) (i j : Fin n) : (∑ k ∈ S, P i k) * (1 - ∑ k ∈ S, P j k) ≤
      κ * ((∑ k ∈ S, P j k) * (1 - ∑ k ∈ S, P i k)) := by
  classical
  have hc : ∀ r, 1 - ∑ k ∈ S, P r k = ∑ k ∈ Sᶜ, P r k := fun r => by
    rw [← hP.row r, ← Finset.sum_add_sum_compl S, add_sub_cancel_left]
  rw [hc, hc, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have := hP.cross i j k l
  linarith

theorem Kernel.agg_pos {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P)
    {S : Finset (Fin n)} (hS : S.Nonempty) (r : Fin n) : 0 < ∑ k ∈ S, P r k :=
  Finset.sum_pos (fun k _ => hP.pos r k) hS

theorem Kernel.agg_lt_one {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P)
    {S : Finset (Fin n)} (hS : Sᶜ.Nonempty) (r : Fin n) : ∑ k ∈ S, P r k < 1 := by
  classical
  have h1 : 0 < ∑ k ∈ Sᶜ, P r k := Finset.sum_pos (fun k _ => hP.pos r k) hS
  have h2 := Finset.sum_add_sum_compl S (P r)
  rw [hP.row r] at h2
  linarith

theorem Kernel.sum_agg {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P)
    (S : Finset (Fin n)) : ∑ r, ∑ k ∈ S, P r k = (S.card : ℝ) := by
  have h1 : ∀ k, ∑ r, P r k = 1 := hP.col
  calc ∑ r, ∑ k ∈ S, P r k = ∑ k ∈ S, ∑ r, P r k := Finset.sum_comm' (fun _ _ => Iff.rfl)
    _ = S.card := by simp [h1]

theorem Kernel.contr {κ t : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ)
    (ht : IsFactor n κ t) (ht0 : 0 ≤ t) (hP : Kernel n κ P) : Contr P t := by
  intro i j S
  classical
  rw [Finset.sum_sub_distrib]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using ht0
  rcases Sᶜ.eq_empty_or_nonempty with hS' | hS'
  · have h1 : ∀ r, ∑ k ∈ S, P r k = 1 := fun r => by
      have h2 := Finset.sum_add_sum_compl S (P r)
      rw [hS', Finset.sum_empty, add_zero, hP.row r] at h2
      exact h2
    rw [h1, h1, sub_self]
    exact ht0
  · exact sub_le_factor hn hκ ht (g := fun r => ∑ k ∈ S, P r k) (hP.agg_pos hS)
      (hP.agg_lt_one hS') (hP.odds S) (q := S.card) (hP.sum_agg S) i j

end SinkhornUniform
