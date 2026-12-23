import HadwigerAndPlane.CliqueMatching

set_option autoImplicit false

/-!
# Greedy cliques and the size of the locus at independence number two

* `exists_isClique_card_le_mul` (greedy clique): if every vertex has at most `D` non-neighbours,
  every vertex set `W` contains a clique `K` with `#W ≤ (D + 1) #K` (take a vertex `v ∈ W`,
  keep its neighbours in `W`, which lose at most `D + 1` vertices, and recurse).
* `card_le_cm_mul_cm_succ`: `α(G) ≤ 2` and `4 cm(G) + 3 ≤ m` give `m ≤ cm(G) (cm(G) + 1)`: the
  non-neighbours of a vertex form a clique, so there are at most `cm(G)` of them
  (`card_le_cm_of_isClique`), and the greedy clique has at most `cm(G)` vertices.
* `le_card_and_le_cm_of_lt` (locus law): `α(G) ≤ 2` and `8 cm(G) + 4 < m` force `69 ≤ m` and
  `8 ≤ cm(G)`.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type}

/-- Greedy clique: if every vertex has at most `D` non-neighbours, every `W` contains a clique
`K` with `#W ≤ (D + 1) #K`. -/
theorem exists_isClique_card_le_mul {G : SimpleGraph V} {D : ℕ}
    (hD : ∀ x : V, ∀ A : Finset V, (∀ w ∈ A, w ≠ x ∧ ¬ G.Adj x w) → A.card ≤ D)
    (W : Finset V) : ∃ K ⊆ W, G.IsClique (K : Set V) ∧ W.card ≤ (D + 1) * K.card := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    · have hsub : W.filter (fun w => G.Adj v w) ⊂ W := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun h => ?_⟩
        have hv' : v ∈ W.filter (fun w => G.Adj v w) := by rw [h]; exact hv
        exact G.irrefl (mem_filter.1 hv').2
      obtain ⟨K', hK'W, hK', hcard⟩ := ih _ hsub
      have hvK' : v ∉ K' := fun h => G.irrefl (mem_filter.1 (hK'W h)).2
      refine ⟨insert v K', insert_subset hv (hK'W.trans (filter_subset _ _)), ?_, ?_⟩
      · rw [coe_insert]
        exact hK'.insert fun w hw _ => (mem_filter.1 (hK'W (mem_coe.1 hw))).2
      · rw [card_insert_of_notMem hvK', mul_add, mul_one]
        have h1 := card_filter_add_card_filter_not (s := W) (fun w => G.Adj v w)
        have h2 := hD v ((W.filter fun w => ¬ G.Adj v w).erase v) fun w hw =>
          ⟨(mem_erase.1 hw).1, (mem_filter.1 (mem_erase.1 hw).2).2⟩
        have h3 := pred_card_le_card_erase (s := W.filter fun w => ¬ G.Adj v w) (a := v)
        omega

/-- At `α(G) ≤ 2` with `4 cm(G) + 3 ≤ m`: `m ≤ cm(G) (cm(G) + 1)`. -/
theorem card_le_cm_mul_cm_succ [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hroom : 4 * connectedMatchingNumber G + 3 ≤ Fintype.card V) :
    Fintype.card V ≤ connectedMatchingNumber G * (connectedMatchingNumber G + 1) := by
  obtain ⟨K, -, hK, hcard⟩ := exists_isClique_card_le_mul (G := G)
    (D := connectedMatchingNumber G)
    (fun _ A hA => card_le_cm_of_isClique hα hroom (isClique_of_nonAdj hα hA)) univ
  have hKc := card_le_cm_of_isClique hα hroom hK
  rw [card_univ] at hcard
  calc Fintype.card V ≤ (connectedMatchingNumber G + 1) * K.card := hcard
    _ ≤ (connectedMatchingNumber G + 1) * connectedMatchingNumber G :=
      Nat.mul_le_mul_left _ hKc
    _ = connectedMatchingNumber G * (connectedMatchingNumber G + 1) := Nat.mul_comm _ _

/-- Locus law: `α(G) ≤ 2` and `8 cm(G) + 4 < m` force `69 ≤ m` and `8 ≤ cm(G)`. -/
theorem le_card_and_le_cm_of_lt [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hlt : 8 * connectedMatchingNumber G + 4 < Fintype.card V) :
    69 ≤ Fintype.card V ∧ 8 ≤ connectedMatchingNumber G := by
  have h := card_le_cm_mul_cm_succ hα (by omega)
  have h8 : 8 ≤ connectedMatchingNumber G := by
    by_contra hc
    have hsq : connectedMatchingNumber G * connectedMatchingNumber G ≤
        7 * connectedMatchingNumber G := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ] at h
    omega
  exact ⟨by omega, h8⟩

end HadwigerAndPlane
