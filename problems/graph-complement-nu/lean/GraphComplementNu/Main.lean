import GraphComplementNu.Complement
import GraphComplementNu.Sanity

/-!
# The theorems
-/

set_option autoImplicit false

namespace GraphComplementNu

open GraphNullity

variable {V : Type*} [Fintype V]

/-- The degeneracy of a graph is at most `ν(G)`. -/
theorem degeneracy_le_nu (G : SimpleGraph V) : degeneracy G ≤ nu G := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [degeneracy_of_subsingleton]
    exact Nat.zero_le _
  · obtain ⟨S, hS, hk⟩ := (degeneracy_isGreatest G).1
    obtain ⟨A, h1, h2, h3, h4⟩ := exists_strongArnold G S hS (degeneracy G) fun v hv => by
      have h3 := hk v hv
      have h5 : (G.neighborSet v ∩ S : Set V) = (S.filter (G.Adj v) : Finset V) := by
        ext w
        simp [and_comm]
      rwa [h5, Set.ncard_coe_finset] at h3
    exact h4.trans (le_nu h1 h2 h3)

/-- `ν(G) ≥ n - 2 l(Gᶜ) - 1` for every graph on `n` vertices. -/
theorem card_le_nu_add (G : SimpleGraph V) :
    Fintype.card V ≤ nu G + 2 * degeneracy Gᶜ + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  · obtain ⟨A, h1, h2, h3, h4⟩ := exists_strongArnold_compl G (D := degeneracy Gᶜ) fun S hS => by
      by_contra hc
      push Not at hc
      refine absurd ((degeneracy_isGreatest Gᶜ).2 ⟨S, hS, fun v hv => ?_⟩)
        (Nat.not_succ_le_self _)
      have h5 : (Gᶜ.neighborSet v ∩ S : Set V) =
          (S.filter fun w => w ≠ v ∧ ¬ G.Adj w v : Finset V) := by
        ext w
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj,
          Finset.mem_coe, Finset.mem_filter, G.adj_comm w v, ne_comm (a := w)]
        tauto
      rw [h5, Set.ncard_coe_finset]
      exact hc v hv
    have h5 := le_nu h1 h2 h3
    omega

/-- `GCC_ν` for the graphs with `l(G) + l(Gᶜ) ≥ n - 2`. -/
theorem main_class : StatementClass := fun V _ G h => by
  have h1 := degeneracy_le_nu G
  have h2 := degeneracy_le_nu Gᶜ
  omega

/-- `ν(G) + ν(Gᶜ) ≥ n - 1 - min (l(G), l(Gᶜ))`. -/
theorem main_two : StatementTwo := fun V _ G => by
  have h1 := degeneracy_le_nu G
  have h2 := degeneracy_le_nu Gᶜ
  have h3 := card_le_nu_add G
  have h4 := card_le_nu_add Gᶜ
  rw [compl_compl] at h4
  omega

/-- `ν(G) + ν(Gᶜ) ≥ (2/3) (n - 1)`. -/
theorem main_weak : StatementWeak := fun V _ G => by
  have h1 := degeneracy_le_nu G
  have h2 := degeneracy_le_nu Gᶜ
  have h3 := main_two V G
  omega

end GraphComplementNu
