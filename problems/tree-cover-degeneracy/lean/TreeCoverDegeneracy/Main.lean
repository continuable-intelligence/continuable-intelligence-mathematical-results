import TreeCoverDegeneracy.Cover
import TreeCoverDegeneracy.Order
import TreeCoverDegeneracy.Sanity

/-!
# The theorem
-/

set_option autoImplicit false

namespace TreeCoverDegeneracy

open GraphNullity

/-- `T(G) ≤ ⌈n/2⌉` for every connected graph on `n` vertices. -/
theorem treeCoverNumber_le_half {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    treeCoverNumber G ≤ (Fintype.card V + 1) / 2 := by
  classical
  have hconn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).connected_iff.2 hG
  obtain ⟨C, h1, h2, -, h4, h5⟩ := exists_cover _ Finset.univ rfl hconn
  have hle : treeCoverNumber G ≤ C.card :=
    Nat.sInf_le ⟨C, ⟨h1, h2, fun v => h4 v (Finset.mem_univ v)⟩, rfl⟩
  rw [Finset.card_univ] at h5
  omega

/-- The degeneracy of a graph is at most `M₊(G)`. -/
theorem le_maxPsdNullity_of_degeneracy {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : DegeneracyAtLeast G k) : k ≤ maxPsdNullity G := by
  classical
  obtain ⟨S, hS, hk⟩ := h
  obtain ⟨A, h1, h2, -, h4⟩ := exists_strongArnold G S hS k fun v hv => by
    have h3 := hk v hv
    have h5 : (G.neighborSet v ∩ S : Set V) = (S.filter (G.Adj v) : Finset V) := by
      ext w
      simp [and_comm]
    rwa [h5, Set.ncard_coe_finset] at h3
  exact h4.trans (le_maxPsdNullity h1 h2)

/-- If `G` is connected and its degeneracy is at least `⌈n/2⌉`, then `T(G) ≤ M₊(G)`. -/
theorem main : Statement := fun _ _ _ hG h =>
  (treeCoverNumber_le_half hG).trans (le_maxPsdNullity_of_degeneracy h)

end TreeCoverDegeneracy
