import HadwigerAndPlane.CapGraph

set_option autoImplicit false

/-!
# Class covers of the edges of a graph of independence number two

A class of edges of a graph `G` is a set of edges any two distinct members of which share a vertex
or have no edge of `G` between them. A touching matching takes at most one edge from each class,
so a cover of the edges by `m` classes bounds the connected matching number by `m`.

* `card_le_four_mul_of_edge_class`: if `G` has no three pairwise non-adjacent vertices and all
  degrees are at most `D`, every class has at most `4 D` edges: all its edges meet the four ends
  of two disjoint edges of the class, or the two ends of one edge.
* `card_le_eight_mul_of_edge_cover`: for such a `D`-regular `G` with `0 < D`, a cover of the
  edges by the classes of `F` has `|V| ≤ 8 |F|` (`|V| D = 2 |E| ≤ 8 D |F|`).
* `degree_capGraph`: for `0 ∉ S` every vertex of `capGraph S` has degree `|V| - (|S| + 1)`.
* `card_le_eight_mul_of_cover_capGraph`: for a cap `S` with `|S| + 2 ≤ |V|` every cover of the
  edges of `capGraph S` by classes has `|V| ≤ 8 |F|`; such a cover never gives `8 cm + 4 < |V|`.
-/

namespace HadwigerAndPlane

open Finset

section EdgeClass

variable {V : Type}

/-- A class of edges: any two distinct members share a vertex or have no edge of `G` between
them. -/
def IsEdgeClass (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) ∨ ∀ u ∈ e, ∀ w ∈ f, ¬ G.Adj u w

/-- With no three pairwise non-adjacent vertices and degrees at most `D`, a class of edges has at
most `4 D` members. -/
theorem card_le_four_mul_of_edge_class [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hα : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z)
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {C : Finset (Sym2 V)}
    (hCE : ∀ e ∈ C, e ∈ G.edgeSet) (hC : IsEdgeClass G C) :
    C.card ≤ 4 * D := by
  classical
  have hinc : ∀ v, (G.incidenceFinset v).card ≤ D := fun v => by
    rw [G.card_incidenceFinset_eq_degree]
    exact hD v
  have hmem : ∀ g ∈ C, ∀ v, v ∈ g → g ∈ G.incidenceFinset v := fun g hg v hv => by
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨hCE g hg, hv⟩
  rcases C.eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  obtain ⟨a, b, he⟩ : ∃ a b, s(a, b) ∈ C := (Sym2.exists (f := fun e => e ∈ C)).1 ⟨e, he⟩
  by_cases hf : ∃ c d, s(c, d) ∈ C ∧ ∀ v, v ∈ s(a, b) → v ∉ s(c, d)
  · obtain ⟨c, d, hf, hfd⟩ := hf
    have hsep : ∀ u ∈ s(a, b), ∀ w ∈ s(c, d), ¬ G.Adj u w := by
      have hne : s(a, b) ≠ s(c, d) := fun h =>
        hfd a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left a b)
      rcases hC _ he _ hf hne with ⟨v, hv1, hv2⟩ | h
      · exact absurd hv2 (hfd v hv1)
      · exact h
    have hac : a ≠ c := fun h => hfd a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left c d)
    have hsub : C ⊆ (G.incidenceFinset a ∪ G.incidenceFinset b) ∪
        (G.incidenceFinset c ∪ G.incidenceFinset d) := by
      intro g hg
      by_contra hno
      simp only [mem_union, not_or] at hno
      have hna : a ∉ g := fun h => hno.1.1 (hmem g hg a h)
      have hnb : b ∉ g := fun h => hno.1.2 (hmem g hg b h)
      have hnc : c ∉ g := fun h => hno.2.1 (hmem g hg c h)
      have hnd : d ∉ g := fun h => hno.2.2 (hmem g hg d h)
      obtain ⟨x, hx⟩ : ∃ x, x ∈ g :=
        Sym2.ind (f := fun g => ∃ x, x ∈ g) (fun x y => ⟨x, Sym2.mem_mk_left x y⟩) g
      have hsepe : ∀ u ∈ s(a, b), ∀ w ∈ g, ¬ G.Adj u w := by
        have hne : s(a, b) ≠ g := fun h => hna (h ▸ Sym2.mem_mk_left a b)
        rcases hC _ he _ hg hne with ⟨v, hv1, hv2⟩ | h
        · rcases Sym2.mem_iff.1 hv1 with h | h
          · exact absurd (h ▸ hv2) hna
          · exact absurd (h ▸ hv2) hnb
        · exact h
      have hsepf : ∀ u ∈ s(c, d), ∀ w ∈ g, ¬ G.Adj u w := by
        have hne : s(c, d) ≠ g := fun h => hnc (h ▸ Sym2.mem_mk_left c d)
        rcases hC _ hf _ hg hne with ⟨v, hv1, hv2⟩ | h
        · rcases Sym2.mem_iff.1 hv1 with h | h
          · exact absurd (h ▸ hv2) hnc
          · exact absurd (h ▸ hv2) hnd
        · exact h
      have hax : a ≠ x := fun h => hna (h ▸ hx)
      have hcx : c ≠ x := fun h => hnc (h ▸ hx)
      rcases hα a c x hac hax hcx with h | h | h
      · exact hsep a (Sym2.mem_mk_left a b) c (Sym2.mem_mk_left c d) h
      · exact hsepe a (Sym2.mem_mk_left a b) x hx h
      · exact hsepf c (Sym2.mem_mk_left c d) x hx h
    calc C.card ≤ ((G.incidenceFinset a ∪ G.incidenceFinset b) ∪
          (G.incidenceFinset c ∪ G.incidenceFinset d)).card := card_le_card hsub
      _ ≤ (G.incidenceFinset a).card + (G.incidenceFinset b).card +
          ((G.incidenceFinset c).card + (G.incidenceFinset d).card) :=
        (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
      _ ≤ 4 * D := by
        have h1 := hinc a
        have h2 := hinc b
        have h3 := hinc c
        have h4 := hinc d
        omega
  · push Not at hf
    have hsub : C ⊆ G.incidenceFinset a ∪ G.incidenceFinset b := by
      intro g hg
      induction g using Sym2.ind with
      | h c d =>
        obtain ⟨v, hv1, hv2⟩ := hf c d hg
        rcases Sym2.mem_iff.1 hv1 with h | h
        · exact mem_union_left _ (hmem _ hg a (h ▸ hv2))
        · exact mem_union_right _ (hmem _ hg b (h ▸ hv2))
    calc C.card ≤ (G.incidenceFinset a ∪ G.incidenceFinset b).card := card_le_card hsub
      _ ≤ (G.incidenceFinset a).card + (G.incidenceFinset b).card := card_union_le _ _
      _ ≤ 4 * D := by
        have h1 := hinc a
        have h2 := hinc b
        omega

/-- A cover of the edges of a `D`-regular graph (`0 < D`) with no three pairwise non-adjacent
vertices by the classes of `F` has `|V| ≤ 8 |F|`. -/
theorem card_le_eight_mul_of_edge_cover [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hα : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z)
    {D : ℕ} (hD0 : 0 < D) (hreg : ∀ v, G.degree v = D) (F : Finset (Finset (Sym2 V)))
    (hF : ∀ C ∈ F, (∀ e ∈ C, e ∈ G.edgeSet) ∧ IsEdgeClass G C)
    (hcov : ∀ x y, G.Adj x y → ∃ C ∈ F, s(x, y) ∈ C) :
    Fintype.card V ≤ 8 * F.card := by
  classical
  have hE : G.edgeFinset ⊆ F.biUnion id := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨C, hC, hxy⟩ := hcov x y he
      exact mem_biUnion.2 ⟨C, hC, hxy⟩
  have h1 := (card_le_card hE).trans card_biUnion_le
  have h2 : ∑ C ∈ F, (id C).card ≤ ∑ _C ∈ F, 4 * D := sum_le_sum fun C hC =>
    card_le_four_mul_of_edge_class G hα (fun v => (hreg v).le) (hF C hC).1 (hF C hC).2
  rw [sum_const, smul_eq_mul] at h2
  have h3 := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, sum_const, card_univ, smul_eq_mul] at h3
  have h4 : Fintype.card V * D ≤ 8 * F.card * D := by
    rw [h3]
    calc 2 * G.edgeFinset.card ≤ 2 * (F.card * (4 * D)) := Nat.mul_le_mul_left 2 (h1.trans h2)
      _ = 8 * F.card * D := by ring
  exact Nat.le_of_mul_le_mul_right h4 hD0

end EdgeClass

section CapCover

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- For `0 ∉ S` every vertex of `capGraph S` has degree `|V| - (|S| + 1)`: its non-neighbours are
`x` and the points `x + s`, `s ∈ S`. -/
theorem degree_capGraph [Fintype V] {S : Finset V} [DecidableRel (capGraph S).Adj]
    (hS0 : (0 : V) ∉ S) (x : V) :
    (capGraph S).degree x = Fintype.card V - (S.card + 1) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hcompl : (univ.filter fun y => ¬ (capGraph S).Adj x y) =
      insert x (S.image fun s => x + s) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, capGraph_adj, not_and, not_not, mem_insert,
      mem_image]
    constructor
    · intro h
      by_cases hxy : x = y
      · exact Or.inl hxy.symm
      · exact Or.inr ⟨x + y, h hxy, add_add_self_left x y⟩
    · rintro (rfl | ⟨s, hs, rfl⟩) hne
      · exact absurd rfl hne
      · rw [add_add_self_left]
        exact hs
  have hxim : x ∉ S.image fun s => x + s := by
    rw [mem_image]
    rintro ⟨s, hs, hxs⟩
    have h1 : s = x + (x + s) := (add_add_self_left x s).symm
    rw [hxs, add_self_zmod_two] at h1
    exact hS0 (by rw [← h1]; exact hs)
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset V)) ((capGraph S).Adj x)
  rw [hcompl, card_insert_of_notMem hxim, card_image_of_injective _ (add_right_injective x),
    card_univ] at hcard
  have hcard' : (univ.filter fun w => (capGraph S).Adj x w).card + (S.card + 1) =
      Fintype.card V := hcard
  omega

/-- For a cap `S` with `|S| + 2 ≤ |V|`, every cover of the edges of `capGraph S` by the classes
of `F` has `|V| ≤ 8 |F|`. -/
theorem card_le_eight_mul_of_cover_capGraph [Fintype V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S) (hS : S.card + 2 ≤ Fintype.card V)
    (F : Finset (Finset (Sym2 V)))
    (hF : ∀ C ∈ F, (∀ e ∈ C, e ∈ (capGraph S).edgeSet) ∧ IsEdgeClass (capGraph S) C)
    (hcov : ∀ x y, (capGraph S).Adj x y → ∃ C ∈ F, s(x, y) ∈ C) :
    Fintype.card V ≤ 8 * F.card := by
  classical
  have hS0 : (0 : V) ∉ S := fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)
  have hα : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      (capGraph S).Adj x y ∨ (capGraph S).Adj x z ∨ (capGraph S).Adj y z := by
    intro x y z hxy hxz hyz
    by_contra h
    simp only [not_or, capGraph_adj, not_and, not_not] at h
    have hsum : (x + y) + (y + z) = x + z := by
      calc (x + y) + (y + z) = x + (y + y) + z := by abel
        _ = x + z := by rw [add_self_zmod_two, add_zero]
    exact hcap _ (h.1 hxy) _ (h.2.2 hyz) (by rw [hsum]; exact h.2.1 hxz)
  exact card_le_eight_mul_of_edge_cover (capGraph S) hα (by omega) (degree_capGraph hS0) F hF hcov

end CapCover

end HadwigerAndPlane
