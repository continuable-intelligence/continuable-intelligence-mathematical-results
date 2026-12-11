import PartitionPolytope.Main

/-!
# Pairs with opposite arcs

`exists_walk_threeHalves`: the bound `⌈3κ/2⌉` for all pairs, where `κ` bounds the out-degrees of the
clustering difference graph. `main_twoCycles`: if a largest pairing of opposite arcs has at most
`h` pairs at every cluster, then `⌈4R/3⌉ + ⌈3h/2⌉` exchanges suffice, where `R` is the largest
out-degree of the rest.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

variable {α β : Type*} [Fintype α] [DecidableEq β]

theorem shape_comp_perm (p : α → β) (σ : Perm α) : shape (p ∘ σ) = shape p := by
  funext v
  exact Finset.card_equiv σ fun j => by simp

/-- The number of arcs from `a` to `b` in the clustering difference graph. -/
def arcCount (p p' : α → β) (a b : β) : ℕ := #{j | p j = a ∧ p' j = b}

/-- The number of 2-cycles at a cluster in a largest pairing of opposite arcs. -/
def twoCycles [Fintype β] (p p' : α → β) (v : β) : ℕ :=
  ∑ b ∈ univ.erase v, min (arcCount p p' v b) (arcCount p p' b v)

/-- The largest number of 2-cycles at a cluster. -/
def maxTwoCycles [Fintype β] (p p' : α → β) : ℕ := univ.sup (twoCycles p p')

/-- The largest out-degree of the rest, after a largest pairing of opposite arcs is removed. -/
def maxRest [Fintype β] (p p' : α → β) : ℕ :=
  univ.sup fun v => outDegree p p' v - twoCycles p p' v

variable [Fintype β]

/-- The bound `⌈3κ/2⌉` for all pairs. With the out-degree in the place of the size of a largest
cluster it follows from Lemmas 2.2, 2.5 and 3.1 of the source, as its Theorem 1.1 does. -/
theorem exists_walk_threeHalves : ∀ (κ : ℕ) (p p' : α → β), shape p = shape p' →
    (∀ v, outDegree p p' v ≤ κ) →
    ∃ w : (exchangeGraph α β).Walk p p', 2 * w.length ≤ 3 * κ + 1
  | 0, p, p', _, hκ => by
    obtain rfl := eq_of_outDegree_le_zero hκ
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | 1, p, p', hs, hκ => by
    obtain ⟨π, hb, -, -, h0⟩ := exists_layer hs hκ
    obtain rfl := eq_of_outDegree_le_zero h0
    obtain ⟨w, hw⟩ := reach_one_layer hb
    exact ⟨w, by omega⟩
  | κ + 2, p, p', hs, hκ => by
    classical
    obtain ⟨π₀, hb₀, -, hp₀, hκ₁⟩ := exists_layer hs hκ
    obtain ⟨π₁, hb₁, hm₁, -, hκ₂⟩ := exists_layer ((shape_comp_perm p π₀).trans hs) hκ₁
    have hfix : ∀ j, π₁ j ≠ j → π₀ j = j := fun j hj => by
      by_contra hc
      exact hm₁ j hj (hp₀ j hc)
    have hd : π₀.Disjoint π₁ := fun j => by
      by_cases h : π₁ j = j
      exacts [Or.inr h, Or.inl (hfix j h)]
    have hb₁' : Balanced p π₁ := fun j hj k hk h =>
      hb₁ hj hk (by simpa [hfix j hj, hfix k hk] using h)
    have hr := reach_two_layers (p := p) (π := ![π₀, π₁])
      (by intro l; fin_cases l; exacts [hb₀, hb₁']) hd
    have he : p ∘ ((![π₀, π₁] 1 * ![π₀, π₁] 0 : Perm α)) = (p ∘ π₀) ∘ π₁ := by
      change p ∘ ((π₁ * π₀ : Perm α)) = _
      rw [← hd.commute.eq]
      rfl
    unfold Reach at hr
    rw [he] at hr
    obtain ⟨w, hw⟩ := hr
    obtain ⟨w', hw'⟩ := exists_walk_threeHalves κ ((p ∘ π₀) ∘ π₁) p'
      (by rw [shape_comp_perm, shape_comp_perm, hs]) hκ₂
    refine ⟨w.append w', ?_⟩
    rw [SimpleGraph.Walk.length_append]
    omega

omit [DecidableEq β] [Fintype β] in
private theorem card_split (P M : α → Prop) [DecidablePred P]
    [DecidablePred M] :
    #{j | P j} = #{j | M j ∧ P j} + #{j | ¬ M j ∧ P j} := by
  have h := Finset.card_filter_add_card_filter_not (s := ({j | P j} : Finset α)) M
  rw [Finset.filter_filter, Finset.filter_filter] at h
  rw [← h]
  congr 2 <;> ext j <;> simp [and_comm]

/-- A largest pairing of opposite arcs splits the pair: the first part has no opposite arcs, the
second part consists of the paired arcs. -/
theorem exists_split (p p' : α → β) (hs : shape p = shape p') :
    ∃ q : α → β, shape p = shape q ∧ shape q = shape p' ∧ NoOppositeArcs p q ∧
      (∀ v, outDegree p q v = outDegree p p' v - twoCycles p p' v) ∧
      ∀ v, outDegree q p' v = twoCycles p p' v := by
  classical
  have hS : ∀ a b, ∃ S ⊆ ({j | p j = a ∧ p' j = b} : Finset α),
      #S = min (arcCount p p' a b) (arcCount p p' b a) := fun a b =>
    Finset.exists_subset_card_eq (min_le_left _ _)
  choose S hSsub hScard using hS
  let M : α → Prop := fun j => p j ≠ p' j ∧ j ∈ S (p j) (p' j)
  have hMS : ∀ a b, a ≠ b → ∀ j, (M j ∧ p j = a ∧ p' j = b) ↔ j ∈ S a b := by
    intro a b hab j
    constructor
    · rintro ⟨⟨-, h⟩, rfl, rfl⟩
      exact h
    · intro h
      obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 (hSsub a b h)
      exact ⟨⟨hab, h⟩, rfl, rfl⟩
  have hout : ∀ v, #{j | M j ∧ p j = v} = twoCycles p p' v := by
    intro v
    rw [Finset.card_eq_sum_card_fiberwise (f := p') (t := univ.erase v) ?_]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [← hScard v b]
      congr 1
      ext j
      rw [← hMS v b (Finset.ne_of_mem_erase hb).symm j]
      simp [and_assoc]
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => hj.1.1 (hj.2.trans h.symm), Finset.mem_univ _⟩
  have hin : ∀ v, #{j | M j ∧ p' j = v} = twoCycles p p' v := by
    intro v
    rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := univ.erase v) ?_]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [min_comm, ← hScard b v]
      congr 1
      ext j
      rw [← hMS b v (Finset.ne_of_mem_erase hb) j]
      simp [and_assoc, and_comm]
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => hj.1.1 (h.trans hj.2.symm), Finset.mem_univ _⟩
  let q : α → β := fun j => if M j then p j else p' j
  have hqM : ∀ j, M j → q j = p j := fun j hj => if_pos hj
  have hqN : ∀ j, ¬ M j → q j = p' j := fun j hj => if_neg hj
  have hshape : shape q = shape p' := by
    funext v
    have h1 := card_split (fun j => q j = v) M
    have h2 := card_split (fun j => p' j = v) M
    have h3 : #{j | M j ∧ q j = v} = #{j | M j ∧ p j = v} := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hj => by rw [hqM j hj]
    have h4 : #{j | ¬ M j ∧ q j = v} = #{j | ¬ M j ∧ p' j = v} := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hj => by rw [hqN j hj]
    have h5 := hout v
    have h6 := hin v
    unfold shape
    omega
  refine ⟨q, hs.trans hshape.symm, hshape, ?_, ?_, ?_⟩
  · rintro ⟨j, j', e1, e2, e3⟩
    have hj : ¬ M j := fun h => e3 (hqM j h).symm
    have hj' : ¬ M j' := fun h => e3 (by rw [e1, e2, hqM j' h])
    rw [hqN j hj] at e2 e3
    rw [hqN j' hj'] at e1
    have hjS : j ∉ S (p j) (p' j) := fun h => hj ⟨e3, h⟩
    have hjS' : j' ∉ S (p' j) (p j) := fun h =>
      hj' ((hMS _ _ (Ne.symm e3) j').2 h).1
    have c1 : #(S (p j) (p' j)) < arcCount p p' (p j) (p' j) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSsub _ _, fun h => hjS (by
        rw [h]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩)⟩)
    have c2 : #(S (p' j) (p j)) < arcCount p p' (p' j) (p j) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSsub _ _, fun h => hjS' (by
        rw [h]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e2.symm, e1.symm⟩)⟩)
    rw [hScard] at c1 c2
    omega
  · intro v
    have h1 := card_split (fun j => p j = v ∧ p' j ≠ v) M
    have h2 : #{j | M j ∧ p j = v ∧ p' j ≠ v} = #{j | M j ∧ p j = v} := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => h.1.1 (h.2.trans h'.symm)⟩⟩
    have h3 : #{j | ¬ M j ∧ p j = v ∧ p' j ≠ v} = #{j | p j = v ∧ q j ≠ v} := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : M j
      · simp only [hj, not_true_eq_false, false_and, false_iff, hqM j hj]
        exact fun h => h.2 h.1
      · simp only [hj, not_false_eq_true, true_and, hqN j hj]
    have h4 := hout v
    unfold outDegree
    omega
  · intro v
    rw [← hout v]
    unfold outDegree
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : M j
    · simp only [hj, true_and, hqM j hj]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hj.1 (h.trans h'.symm)⟩⟩
    · simp only [hj, false_and, iff_false, hqN j hj]
      exact fun h => h.2 h.1

/-- All pairs of the same shape: `⌈4R/3⌉ + ⌈3h/2⌉` exchanges, where `h` is the largest number of
2-cycles at a cluster and `R` the largest out-degree of the rest. -/
theorem main_rest (p p' : α → β) (hs : shape p = shape p') :
    ∃ w : (exchangeGraph α β).Walk p p',
      w.length ≤ (4 * maxRest p p' + 2) / 3 + (3 * maxTwoCycles p p' + 1) / 2 := by
  classical
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := exists_split p p' hs
  obtain ⟨w, hw⟩ := exists_walk (maxRest p p') p q h1 h3 fun v => by
    rw [h4]
    exact Finset.le_sup (f := fun v => outDegree p p' v - twoCycles p p' v) (Finset.mem_univ v)
  obtain ⟨w', hw'⟩ := exists_walk_threeHalves (maxTwoCycles p p') q p' h2 fun v => by
    rw [h5]
    exact Finset.le_sup (f := twoCycles p p') (Finset.mem_univ v)
  refine ⟨w.append w', ?_⟩
  rw [SimpleGraph.Walk.length_append]
  exact Nat.add_le_add ((Nat.le_div_iff_mul_le (by decide)).2 (by omega))
    ((Nat.le_div_iff_mul_le (by decide)).2 (by omega))

theorem maxRest_le_maxSize (p p' : α → β) : maxRest p p' ≤ maxSize p :=
  le_trans (Finset.sup_mono_fun fun _ _ => Nat.sub_le _ _) (maxOutDegree_le_maxSize p p')

/-- The bound with the size `κ₁` of a largest cluster. -/
theorem main_twoCycles (p p' : α → β) (hs : shape p = shape p') :
    ∃ w : (exchangeGraph α β).Walk p p',
      w.length ≤ (4 * maxSize p + 2) / 3 + (3 * maxTwoCycles p p' + 1) / 2 := by
  obtain ⟨w, hw⟩ := main_rest p p' hs
  have := maxRest_le_maxSize p p'
  exact ⟨w, by omega⟩

/-- `⌈3κ₁/2⌉` exchanges suffice for all pairs (a consequence of Theorem 1.1 of the source). -/
theorem main_threeHalves (p p' : α → β) (hs : shape p = shape p') :
    ∃ w : (exchangeGraph α β).Walk p p', 2 * w.length ≤ 3 * maxSize p + 1 := by
  refine exists_walk_threeHalves _ p p' hs fun v => le_trans ?_ (maxOutDegree_le_maxSize p p')
  exact Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)

/-- A pair has no opposite arcs if and only if it has no 2-cycles. -/
theorem noOppositeArcs_iff (p p' : α → β) : NoOppositeArcs p p' ↔ maxTwoCycles p p' = 0 := by
  have h0 : maxTwoCycles p p' = 0 ↔ ∀ v b, b ≠ v →
      arcCount p p' v b = 0 ∨ arcCount p p' b v = 0 := by
    unfold maxTwoCycles twoCycles
    rw [← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
    simp [Finset.sum_eq_zero_iff]
  rw [h0]
  constructor
  · intro h v b hbv
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hcon.1)
    obtain ⟨j', hj'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hcon.2)
    obtain ⟨-, e1, e2⟩ := Finset.mem_filter.1 hj
    obtain ⟨-, e3, e4⟩ := Finset.mem_filter.1 hj'
    exact h ⟨j, j', e1.trans e4.symm, e2.trans e3.symm, by rw [e1, e2]; exact hbv.symm⟩
  · rintro h ⟨j, j', e1, e2, e3⟩
    rcases h (p j) (p' j) (Ne.symm e3) with h | h
    · exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h) j
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩)
    · exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h) j'
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, e2.symm, e1.symm⟩)

/-- One exchange of two items between two clusters is one 2-cycle, and nothing remains. -/
theorem swap_twoCycles : maxTwoCycles (id : Fin 2 → Fin 2) (fun j => j + 1) = 1 ∧
    maxRest (id : Fin 2 → Fin 2) (fun j => j + 1) = 0 := by decide

end PartitionPolytope
