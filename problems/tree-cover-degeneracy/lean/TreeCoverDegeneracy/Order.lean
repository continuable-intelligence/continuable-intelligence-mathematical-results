import TreeCoverDegeneracy.Assembly

/-!
# Degeneracy is at most `nu`

A greedy order exists for every graph, and the representation of a greedily ordered induced
subgraph extends to the whole graph.
-/

set_option autoImplicit false

namespace GraphNullity

open Finset

/-- A maximum cardinality search: each new vertex has as few earlier non-neighbours as possible. -/
theorem exists_search {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ p ≤ Fintype.card V, ∃ f : ℕ → V, Set.InjOn f (Set.Iio p) ∧
      ∀ i < p, ∀ v, (∀ h < i, f h ≠ v) →
        ((range i).filter fun h => ¬ G.Adj (f h) (f i)).card ≤
          ((range i).filter fun h => ¬ G.Adj (f h) v).card := by
  classical
  intro p
  induction p with
  | zero =>
    intro _
    exact ⟨fun _ => Classical.arbitrary V, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ p ih =>
    intro hp
    obtain ⟨f, hf, hmin⟩ := ih (by omega)
    let R : Finset V := univ \ (range p).image f
    have hR : R.Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_image_le (s := range p) (f := f)
      rw [card_range] at this
      omega
    obtain ⟨v, hv, hvmin⟩ := exists_min_image R
      (fun v => ((range p).filter fun h => ¬ G.Adj (f h) v).card) hR
    have hvf : ∀ h < p, f h ≠ v := fun h hh he =>
      (mem_sdiff.1 hv).2 (mem_image.2 ⟨h, mem_range.2 hh, he⟩)
    have hold : ∀ i, i ≠ p → Function.update f p v i = f i := fun i hi =>
      Function.update_of_ne hi _ _
    refine ⟨Function.update f p v, ?_, ?_⟩
    · intro a ha b hb hab
      have ha' : a ≤ p := Nat.lt_succ_iff.1 ha
      have hb' : b ≤ p := Nat.lt_succ_iff.1 hb
      rcases ha'.eq_or_lt with rfl | ha'' <;> rcases hb'.eq_or_lt with rfl | hb''
      · rfl
      · rw [Function.update_self, hold b hb''.ne] at hab
        exact absurd hab.symm (hvf b hb'')
      · rw [Function.update_self, hold a ha''.ne] at hab
        exact absurd hab (hvf a ha'')
      · rw [hold a ha''.ne, hold b hb''.ne] at hab
        exact hf ha'' hb'' hab
    · intro i hi u hu
      have hip : i ≤ p := Nat.lt_succ_iff.1 hi
      have hcongr : ∀ x, ((range i).filter fun h => ¬ G.Adj (Function.update f p v h) x) =
          (range i).filter fun h => ¬ G.Adj (f h) x := fun x =>
        filter_congr fun h hh => by
          rw [hold h ((mem_range.1 hh).trans_le hip).ne]
      rw [hcongr, hcongr]
      rcases hip.eq_or_lt with rfl | hlt
      · rw [Function.update_self]
        refine hvmin u (mem_sdiff.2 ⟨mem_univ _, fun him => ?_⟩)
        obtain ⟨h, hh, he⟩ := mem_image.1 him
        refine hu h (mem_range.1 hh) ?_
        rw [hold h (mem_range.1 hh).ne]
        exact he
      · rw [hold i hlt.ne]
        refine hmin i hlt u fun h hh => ?_
        have := hu h hh
        rwa [hold h (hh.trans hlt).ne] at this

/-- Every finite graph has a greedy order. -/
theorem exists_greedy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hn : Fintype.card V = n) : ∃ e : Fin n ≃ V, Greedy (G.comap e) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨(Fintype.equivFinOfCardEq hn).symm, fun i => ?_⟩
    exact hV.elim ((Fintype.equivFinOfCardEq hn).symm i)
  obtain ⟨f, hf, hmin⟩ := exists_search G n hn.ge
  have hinj : Function.Injective fun i : Fin n => f i := fun a b hab =>
    Fin.ext (hf a.2 b.2 hab)
  have hbij : Function.Bijective fun i : Fin n => f i :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hn]⟩
  refine ⟨Equiv.ofBijective _ hbij, fun i j hij => ?_⟩
  have key : ∀ i j : Fin n, i ≤ j →
      ((W (G.comap (Equiv.ofBijective _ hbij)) j).filter (· < i)).card =
        ((range i).filter fun h => ¬ G.Adj (f h) (f j)).card := by
    intro i j hij
    rw [← card_image_of_injective _ Fin.val_injective]
    congr 1
    ext a
    simp only [W, mem_image, mem_filter, mem_univ, true_and, mem_range, SimpleGraph.comap_adj,
      Equiv.ofBijective_apply]
    constructor
    · rintro ⟨x, ⟨⟨_, h2⟩, h3⟩, rfl⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨a, h1.trans i.2⟩, ⟨⟨lt_of_lt_of_le (b := i) h1 hij, h2⟩, h1⟩, rfl⟩
  have hself : kap (G.comap (Equiv.ofBijective _ hbij)) i =
      ((W (G.comap (Equiv.ofBijective _ hbij)) i).filter (· < i)).card := by
    rw [kap, filter_true_of_mem]
    exact fun x hx => (mem_filter.1 hx).2.1
  rw [hself, key i i le_rfl, key i j hij]
  refine hmin i i.2 (f j) fun h hh he => ?_
  have h1 : h = (j : ℕ) := hf (hh.trans i.2) j.2 he
  have h2 : (i : ℕ) ≤ j := hij
  omega

/-- The degeneracy of a graph is at most `nu`: a set in which every vertex has `k` neighbours gives
a positive semidefinite matrix of nullity at least `k`, described by the graph, with the Strong
Arnold Property. -/
theorem exists_strongArnold {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (hS : S.Nonempty) (k : ℕ)
    (h : ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card) :
    ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧ k ≤ nullity A := by
  classical
  let n := S.card
  obtain ⟨e, he⟩ := exists_greedy (G.comap (Subtype.val : S → V)) (n := n) (by simp [n])
  let σ : {v // v ∉ S} ⊕ Fin n ≃ V :=
    ((Equiv.refl _).sumCongr e).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S)))
  have hσ : ∀ u, σ (Sum.inr u) = (e u : V) := fun u => rfl
  refine transport σ G ?_
  have hgreedy : Greedy ((G.comap σ).comap Sum.inr) := he
  obtain ⟨v₀, hv₀⟩ := hS
  have hkn : k < n := by
    refine (h v₀ hv₀).trans_lt (card_lt_card ?_)
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    exact G.loopless.irrefl _ (mem_filter.1 (hsub hv₀)).2
  have hd : ∀ u, kap ((G.comap σ).comap Sum.inr) u < n - k := by
    intro u
    have h1 := h (e u) (e u).2
    have h2 : (W ((G.comap σ).comap Sum.inr) u).card + (S.filter (G.Adj (e u))).card + 1 ≤ n := by
      have hmap : ((W ((G.comap σ).comap Sum.inr) u).image fun w => (e w : V)).card =
          (W ((G.comap σ).comap Sum.inr) u).card :=
        card_image_of_injective _ fun a b hab => e.injective (Subtype.ext hab)
      rw [← hmap, ← card_union_of_disjoint, ← card_insert_of_notMem (a := (e u : V))]
      · refine card_le_card fun v hv => ?_
        rcases mem_insert.1 hv with rfl | hv
        · exact (e u).2
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨w, _, rfl⟩ := mem_image.1 hv
          exact (e w).2
        · exact (mem_filter.1 hv).1
      · rw [mem_union, not_or]
        constructor
        · intro hv
          obtain ⟨w, hw, hwu⟩ := mem_image.1 hv
          have : w = u := e.injective (Subtype.ext hwu)
          exact absurd (mem_filter.1 hw).2.1 (by simp [this])
        · exact fun hv => G.loopless.irrefl _ (mem_filter.1 hv).2
      · rw [disjoint_left]
        rintro v hv hv'
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        exact (mem_filter.1 hw).2.2 (mem_filter.1 hv').2.symm
    have h3 : kap ((G.comap σ).comap Sum.inr) u = (W ((G.comap σ).comap Sum.inr) u).card := rfl
    omega
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_strongArnold_sum (G.comap σ) hgreedy hd
  exact ⟨A, h1, h2, h3, by omega⟩

end GraphNullity
