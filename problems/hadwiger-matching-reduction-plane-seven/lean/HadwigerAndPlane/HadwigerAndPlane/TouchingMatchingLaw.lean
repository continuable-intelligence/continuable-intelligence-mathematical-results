import HadwigerAndPlane.TouchingDomination

set_option autoImplicit false

/-!
# The matching certificate against the inequality `8 cm(G) + 4 < m`

The domination count of `card_le_of_fibre_bound` runs inside any one matching, with no hypothesis on
`α(G)`:

* `card_le_cm_mul_of_matching`: a matching `M₀` all of whose "missing" families (members with no
  edge to a fixed member `f`) have at most `B` members has `|M₀| ≤ cm(G) (B + 1)`.
* `card_le_cm_mul_of_matching_commonNonNbr`: the same with `B = D` when every member of `M₀` has at
  most `2 D + 1` common non-neighbours.
* `card_le_eight_mul_cm_add_two_of_matching`: one matching covering all but at most two vertices
  whose members have at most `7` common non-neighbours each gives `m ≤ 8 cm(G) + 2`, so the
  graph is outside the locus `8 cm(G) + 4 < m`.

For a Cayley graph `Cay(Γ, S)ᶜ` over `Γ = (ZMod 2)ⁿ` with `S` sum-free the pairs `{x, x + d}`
(`d ∉ S ∪ {0}`) form a perfect matching whose members have `|S ∩ (S + d)|` common non-neighbours
each, so a single difference `d` with `|S ∩ (S + d)| ≤ 7` excludes the graph.
-/

namespace HadwigerAndPlane

open Finset

/-- Domination inside one matching: `|M₀| ≤ cm(G) (B + 1)` when every family of members of `M₀`
with no edge to a fixed member has at most `B` members. -/
theorem card_le_cm_mul_of_matching {V : Type} [Finite V] {G : SimpleGraph V} (B : ℕ)
    {M0 : Finset (Finset V)} (hM1 : ∀ e ∈ M0, e.card = 2 ∧ G.IsClique (e : Set V))
    (hM2 : ∀ e ∈ M0, ∀ f ∈ M0, e ≠ f → Disjoint e f)
    (hB : ∀ f ∈ M0, ∀ S ⊆ M0, (∀ e ∈ S, e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w) →
      S.card ≤ B) :
    M0.card ≤ connectedMatchingNumber G * (B + 1) := by
  classical
  set Q := M0.powerset.filter (fun A : Finset (Finset V) =>
    ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∃ v ∈ e, ∃ w ∈ f, G.Adj v w) with hQ
  obtain ⟨A, hAQ, hAmax⟩ := Q.exists_max_image card ⟨∅, by simp [hQ]⟩
  have hAsub : A ⊆ M0 := mem_powerset.1 (mem_filter.1 hAQ).1
  have hAt := (mem_filter.1 hAQ).2
  have hAcm : A.card ≤ connectedMatchingNumber G :=
    card_le_connectedMatchingNumber ⟨fun e he => hM1 e (hAsub he),
      fun e he f hf => hM2 e (hAsub he) f (hAsub hf), hAt⟩
  have hdom : M0 \ A ⊆ A.biUnion (fun f =>
      M0.filter fun e => e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w) := by
    intro e he
    obtain ⟨heM, heA⟩ := mem_sdiff.1 he
    by_contra hcon
    have hall : ∀ f ∈ A, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w := by
      intro f hf
      by_contra hno
      push Not at hno
      exact hcon (mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨heM, fun h => heA (h ▸ hf), hno⟩⟩)
    have hmem : insert e A ∈ Q := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset heM hAsub), ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.1 hx with hxe | hxA <;> rcases mem_insert.1 hy with hye | hyA
      · exact absurd (hxe.trans hye.symm) hxy
      · subst hxe
        exact hall y hyA
      · subst hye
        obtain ⟨v, hv, w, hw, h⟩ := hall x hxA
        exact ⟨w, hw, v, hv, h.symm⟩
      · exact hAt x hxA y hyA hxy
    have := hAmax _ hmem
    rw [card_insert_of_notMem heA] at this
    omega
  have hrest : (M0 \ A).card ≤ A.card * B := by
    calc (M0 \ A).card
        ≤ (A.biUnion (fun f =>
            M0.filter fun e => e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w)).card := card_le_card hdom
      _ ≤ ∑ f ∈ A, (M0.filter fun e => e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w).card :=
          card_biUnion_le
      _ ≤ ∑ _f ∈ A, B := sum_le_sum fun f hf => hB f (hAsub hf) _
          (filter_subset _ _) fun e he => (mem_filter.1 he).2
      _ = A.card * B := by rw [sum_const, smul_eq_mul]
  have hM0 : M0.card = A.card + (M0 \ A).card := by
    rw [card_sdiff_of_subset hAsub]
    have := card_le_card hAsub
    omega
  have hmul : A.card * (B + 1) ≤ connectedMatchingNumber G * (B + 1) :=
    Nat.mul_le_mul_right _ hAcm
  have hexp : A.card * (B + 1) = A.card * B + A.card := by ring
  generalize connectedMatchingNumber G * (B + 1) = X at hmul ⊢
  generalize A.card * B = Y at hexp hrest
  omega

/-- Domination inside one matching whose members have at most `2 D + 1` common non-neighbours
each: `|M₀| ≤ cm(G) (D + 1)`. -/
theorem card_le_cm_mul_of_matching_commonNonNbr {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : ℕ) {M0 : Finset (Finset V)}
    (hM1 : ∀ e ∈ M0, e.card = 2 ∧ G.IsClique (e : Set V))
    (hM2 : ∀ e ∈ M0, ∀ f ∈ M0, e ≠ f → Disjoint e f)
    (hD : ∀ a b, ({a, b} : Finset V) ∈ M0 →
      ((univ : Finset V).filter fun v => ¬ G.Adj a v ∧ ¬ G.Adj b v).card ≤ 2 * D + 1) :
    M0.card ≤ connectedMatchingNumber G * (D + 1) := by
  classical
  refine card_le_cm_mul_of_matching D hM1 hM2 fun f hf S hSM hS => ?_
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hM1 f hf).1
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint id := fun e he e' he' hee' =>
    hM2 e (hSM he) e' (hSM he') hee'
  have htwo : ∀ e ∈ S, (id e).card = 2 := fun e he => (hM1 e (hSM he)).1
  have hcardU : (S.biUnion id).card = 2 * S.card := by
    rw [card_biUnion hdisj, sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]
  have hle : (S.biUnion id).card ≤ 2 * D + 1 := by
    refine le_trans (card_le_card ?_) (hD a b hf)
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
    have hno := (hS e he).2
    exact mem_filter.2 ⟨mem_univ _, fun h => hno v hve a (by simp) h.symm,
      fun h => hno v hve b (by simp) h.symm⟩
  omega

/-- Matching certificate: a matching covering all but at most two vertices whose members have at
most `7` common non-neighbours each gives `m ≤ 8 cm(G) + 2`. -/
theorem card_le_eight_mul_cm_add_two_of_matching {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M0 : Finset (Finset V)}
    (hM1 : ∀ e ∈ M0, e.card = 2 ∧ G.IsClique (e : Set V))
    (hM2 : ∀ e ∈ M0, ∀ f ∈ M0, e ≠ f → Disjoint e f)
    (hcov : Fintype.card V ≤ 2 * M0.card + 2)
    (h7 : ∀ a b, ({a, b} : Finset V) ∈ M0 →
      ((univ : Finset V).filter fun v => ¬ G.Adj a v ∧ ¬ G.Adj b v).card ≤ 7) :
    Fintype.card V ≤ 8 * connectedMatchingNumber G + 2 := by
  have := card_le_cm_mul_of_matching_commonNonNbr 3 hM1 hM2 h7
  omega

end HadwigerAndPlane
