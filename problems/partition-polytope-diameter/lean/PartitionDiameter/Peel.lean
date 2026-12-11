import PartitionDiameter.Definitions

/-!
# One layer of a clustering difference graph

Hall's theorem on the clusters, with dummy loops that make the graph regular, gives a balanced
permutation whose removal lowers the bound of the out-degrees by one (Lemma 2.2 of the source).
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq β] [Fintype β] {p p' : α → β}

omit [Fintype β] in
theorem inDegree_eq (hs : shape p = shape p') (v : β) :
    #{j | p' j = v ∧ p j ≠ v} = outDegree p p' v := by
  have h1 : #{j | p j = v} = #{j | p j = v ∧ p' j = v} + #{j | p j = v ∧ p' j ≠ v} := by
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have h2 : #{j | p' j = v} = #{j | p' j = v ∧ p j = v} + #{j | p' j = v ∧ p j ≠ v} := by
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have h3 : #{j | p' j = v ∧ p j = v} = #{j | p j = v ∧ p' j = v} := by
    congr 1
    ext j
    simp [and_comm]
  have h4 : #{j | p j = v} = #{j | p' j = v} := congrFun hs v
  unfold outDegree
  omega

/-- A permutation of the clusters that follows arcs, except at fixed clusters, which have
out-degree below the bound. -/
theorem exists_cluster_perm {K : ℕ} (hs : shape p = shape p') (hK : ∀ v, outDegree p p' v ≤ K)
    (hK0 : 0 < K) :
    ∃ f : β → β, Function.Injective f ∧ ∀ v, (∃ j, p j = v ∧ p' j = f v ∧ f v ≠ v) ∨
      (f v = v ∧ outDegree p p' v < K) := by
  classical
  let w : β → β → ℕ := fun v u =>
    #{j | p j = v ∧ p' j = u ∧ u ≠ v} + if v = u then K - outDegree p p' v else 0
  let N : β → Finset β := fun v => univ.filter fun u => w v u ≠ 0
  have hrow : ∀ v, ∑ u, w v u = K := by
    intro v
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ v)]
    have h1 : ∑ u, #{j | p j = v ∧ p' j = u ∧ u ≠ v} = outDegree p p' v := by
      unfold outDegree
      rw [Finset.card_eq_sum_card_fiberwise (f := p') (t := univ) fun _ _ => by simp]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, rfl, h3⟩
        exact ⟨⟨h1, h3⟩, rfl⟩
      · rintro ⟨⟨h1, h3⟩, rfl⟩
        exact ⟨h1, rfl, h3⟩
    rw [h1]
    have := hK v
    omega
  have hcol : ∀ u, ∑ v, w v u = K := by
    intro u
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ u)]
    have h1 : ∑ v, #{j | p j = v ∧ p' j = u ∧ u ≠ v} = outDegree p p' u := by
      rw [← inDegree_eq hs]
      rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := univ) fun _ _ => by simp]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, h2, h3⟩
        exact ⟨⟨h2, h3.symm⟩, rfl⟩
      · rintro ⟨⟨h2, h3⟩, rfl⟩
        exact ⟨rfl, h2, h3.symm⟩
    rw [h1]
    have := hK u
    omega
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 (by
    intro S
    refine Nat.le_of_mul_le_mul_right ?_ hK0
    calc #S * K = ∑ v ∈ S, ∑ u, w v u := by
          rw [Finset.sum_congr rfl fun v _ => hrow v, Finset.sum_const, smul_eq_mul]
      _ = ∑ v ∈ S, ∑ u ∈ S.biUnion N, w v u := by
          refine Finset.sum_congr rfl fun v hv => ?_
          refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
          by_contra hne
          exact hu (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩)
      _ ≤ ∑ v, ∑ u ∈ S.biUnion N, w v u :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ u ∈ S.biUnion N, ∑ v, w v u := Finset.sum_comm
      _ = #(S.biUnion N) * K := by
          rw [Finset.sum_congr rfl fun u _ => hcol u, Finset.sum_const, smul_eq_mul])
  refine ⟨f, hf, fun v => ?_⟩
  have hne : w v (f v) ≠ 0 := (Finset.mem_filter.1 (hfN v)).2
  by_cases hfv : f v = v
  · right
    refine ⟨hfv, ?_⟩
    rw [hfv] at hne
    by_contra hcon
    apply hne
    have h0 : K - outDegree p p' v = 0 := by omega
    simp [w, h0]
  · left
    have h1 : #{j | p j = v ∧ p' j = f v ∧ f v ≠ v} ≠ 0 := by
      intro h0
      apply hne
      simp only [w]
      rw [h0, if_neg (Ne.symm hfv)]
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h1)
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩

/-- One layer. -/
theorem exists_layer {κ : ℕ} (hs : shape p = shape p') (hκ : ∀ v, outDegree p p' v ≤ κ + 1) :
    ∃ π : Equiv.Perm α, Balanced p π ∧ (∀ j, π j ≠ j → p j ≠ p' j) ∧
      (∀ j, π j ≠ j → p (π j) = p' j) ∧ ∀ v, outDegree (p ∘ π) p' v ≤ κ := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨1, fun j => isEmptyElim j, fun j => isEmptyElim j, fun j => isEmptyElim j,
      fun v => by simp [outDegree]⟩
  obtain ⟨f, hf, hfv⟩ := exists_cluster_perm hs hκ (Nat.succ_pos κ)
  have hex : ∀ v, ∃ j, f v ≠ v → p j = v ∧ p' j = f v := by
    intro v
    rcases hfv v with ⟨j, h1, h2, -⟩ | ⟨h, -⟩
    · exact ⟨j, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨Classical.arbitrary α, fun hc => absurd h hc⟩
  choose g hg using hex
  let In : α → Prop := fun j => f (p j) ≠ p j ∧ g (p j) = j
  have hff : ∀ v, f v ≠ v → f (f v) ≠ f v := fun v hv h => hv (hf h)
  let φ : α → α := fun j => if In j then g (f (p j)) else j
  have hφin : ∀ j, In j → φ j = g (f (p j)) := fun j hj => if_pos hj
  have hφout : ∀ j, ¬ In j → φ j = j := fun j hj => if_neg hj
  have hpφ : ∀ j, In j → p (φ j) = f (p j) := fun j hj => by
    rw [hφin j hj]
    exact (hg _ (hff _ hj.1)).1
  have hp' : ∀ j, In j → p' j = f (p j) := fun j hj => by
    have h := (hg _ hj.1).2
    rwa [hj.2] at h
  have hmix : ∀ j k, In j → ¬ In k → φ j ≠ φ k := by
    intro j k hj hk h
    rw [hφout k hk] at h
    have hpk : p k = f (p j) := by rw [← h, hpφ j hj]
    refine hk ⟨?_, ?_⟩
    · rw [hpk]
      exact hff _ hj.1
    · rw [hpk, ← hφin j hj, h]
  have hφinj : Function.Injective φ := by
    intro j k h
    by_cases hj : In j
    · by_cases hk : In k
      · have h1 : p j = p k := hf (by rw [← hpφ j hj, ← hpφ k hk, h])
        rw [← hj.2, ← hk.2, h1]
      · exact absurd h (hmix j k hj hk)
    · by_cases hk : In k
      · exact absurd h.symm (hmix k j hk hj)
      · rwa [hφout j hj, hφout k hk] at h
  let π : Equiv.Perm α := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφinj)
  have hπ : ∀ j, π j = φ j := fun _ => rfl
  have hin : ∀ j, π j ≠ j → In j := fun j hj => by
    by_contra hc
    exact hj (hφout j hc)
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro j hj k hk h
    rw [← (hin j hj).2, ← (hin k hk).2, h]
  · intro j hj h
    exact (hin j hj).1 (by rw [← hp' j (hin j hj), h])
  · intro j hj
    rw [hπ, hpφ j (hin j hj), hp' j (hin j hj)]
  · intro v
    have hsub : ({j | (p ∘ π) j = v ∧ p' j ≠ v} : Finset α) ⊆
        ({j | p j = v ∧ p' j ≠ v} : Finset α).filter fun j => ¬ In j := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨-, h1, h2⟩ := hj
      have hj' : ¬ In j := fun hc => h2 (by rw [hp' j hc, ← hpφ j hc, ← h1]; rfl)
      rw [Function.comp_apply, hπ, hφout j hj'] at h1
      simp [h1, h2, hj']
    refine (Finset.card_le_card hsub).trans ?_
    have hκv := hκ v
    unfold outDegree at hκv
    rcases eq_or_ne (f v) v with hv | hv
    · rcases hfv v with ⟨j, -, -, h⟩ | ⟨-, h⟩
      · exact absurd hv h
      · unfold outDegree at h
        have := Finset.card_filter_le ({j | p j = v ∧ p' j ≠ v} : Finset α) fun j => ¬ In j
        omega
    · have h1 : g v ∈ ({j | p j = v ∧ p' j ≠ v} : Finset α) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hg v hv).1, by rw [(hg v hv).2]; exact hv⟩
      have h2 : In (g v) := by
        refine ⟨?_, ?_⟩ <;> rw [(hg v hv).1]
        exact hv
      have h3 : ({j | p j = v ∧ p' j ≠ v} : Finset α).filter (fun j => ¬ In j) ⊂
          ({j | p j = v ∧ p' j ≠ v} : Finset α) :=
        Finset.filter_ssubset.2 ⟨g v, h1, fun h => h h2⟩
      have := Finset.card_lt_card h3
      omega

/-- Removing a layer keeps the class. -/
theorem exists_layer' {κ : ℕ} (hs : shape p = shape p') (hn : NoOppositeArcs p p')
    (hκ : ∀ v, outDegree p p' v ≤ κ + 1) :
    ∃ π : Equiv.Perm α, Balanced p π ∧ (∀ j, π j ≠ j → p j ≠ p' j) ∧
      (∀ j, π j ≠ j → p (π j) = p' j) ∧ (∀ j, π j ≠ j → π (π j) ≠ j) ∧
      shape (p ∘ π) = shape p' ∧ NoOppositeArcs (p ∘ π) p' ∧
      ∀ v, outDegree (p ∘ π) p' v ≤ κ := by
  obtain ⟨π, hb, h1, h2, h3⟩ := exists_layer hs hκ
  refine ⟨π, hb, h1, h2, ?_, ?_, ?_, h3⟩
  · intro j hj hjj
    have hj' : π (π j) ≠ π j := fun h => hj (π.injective h)
    have h4 := h2 _ hj'
    rw [hjj] at h4
    exact hn ⟨j, π j, h4, (h2 j hj).symm, h1 j hj⟩
  · rw [← hs]
    funext v
    refine Finset.card_equiv π fun j => ?_
    simp
  · rintro ⟨j, j', e1, e2, e3⟩
    have hj : π j = j := by
      by_contra hc
      exact e3 (h2 j hc)
    have hj' : π j' = j' := by
      by_contra hc
      exact e3 (e1.trans ((h2 j' hc).symm.trans e2.symm))
    simp only [Function.comp_apply, hj, hj'] at e1 e2 e3
    exact hn ⟨j, j', e1, e2, e3⟩

end PartitionPolytope
