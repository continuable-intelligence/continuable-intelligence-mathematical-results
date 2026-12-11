import GraphComplementNu.Main

/-!
# Bipartite graphs

The complement of a bipartite graph has a greedy order: one part first, then the other part by
increasing degree. Hence `ν(Gᶜ) ≥ n - D - 1` when the degrees in one part are at most `D`.
-/

set_option autoImplicit false

namespace GraphComplementNu

open GraphNullity Finset

variable {V : Type*} [Fintype V]

/-- The bound given by a greedy order (H. T. Hall, arXiv:2601.01211v1, Theorem 3.20). -/
theorem card_le_nu_of_greedy {G : SimpleGraph V} [DecidableRel G.Adj] {n D : ℕ} (e : Fin n ≃ V)
    (hG : Greedy (G.comap e)) (hD : ∀ u, kap (G.comap e) u ≤ D) : n ≤ nu G + D + 1 := by
  classical
  let σ : Empty ⊕ Fin n ≃ V := (Equiv.emptySum Empty (Fin n)).trans e
  have hG' : Greedy ((G.comap σ).comap Sum.inr) := hG
  have hD' : ∀ u, kap ((G.comap σ).comap Sum.inr) u < D + 1 := fun u =>
    Nat.lt_succ_of_le (hD u)
  obtain ⟨A, h1, h2, h3, h4⟩ := transport σ G (k := n - (D + 1))
    (exists_strongArnold_sum (G.comap σ) (d := D + 1) hG' hD')
  have h5 := le_nu h1 h2 h3
  omega

/-- If `G` is bipartite and the degrees in the part outside `A` are at most `D`, then
`ν(Gᶜ) ≥ n - D - 1`. -/
theorem card_le_nu_compl_of_bipartite (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hA : ∀ v w, G.Adj v w → (v ∈ A ↔ w ∉ A)) (D : ℕ) (hD : ∀ v, v ∉ A → G.degree v ≤ D) :
    Fintype.card V ≤ nu Gᶜ + D + 1 := by
  classical
  let key : V → ℕ := fun v => if v ∈ A then 0 else G.degree v + 1
  let g : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let e : Fin (Fintype.card V) ≃ V := (Tuple.sort (key ∘ g)).trans g
  have hmono : ∀ i j, i ≤ j → key (e i) ≤ key (e j) := fun i j hij =>
    Tuple.monotone_sort (key ∘ g) hij
  have hlt : ∀ i j, key (e i) < key (e j) → i < j := fun i j h => by
    by_contra hc
    exact absurd (hmono j i (not_lt.1 hc)) (not_le.2 h)
  have hW : ∀ u w, w ∈ W (Gᶜ.comap e) u ↔ w < u ∧ G.Adj (e w) (e u) := fun u w => by
    simp only [W, mem_filter, mem_univ, true_and, SimpleGraph.comap_adj, SimpleGraph.compl_adj,
      not_and, not_not]
    refine and_congr_right fun hwu => ⟨fun h => h fun he => ?_, fun h _ => h⟩
    exact absurd (e.injective he) hwu.ne
  have hzero : ∀ u, e u ∈ A → W (Gᶜ.comap e) u = ∅ := fun u hu => by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨hwu, hadj⟩ := (hW u w).1 hw
    have hwA : e w ∉ A := fun h => ((hA _ _ hadj).1 h) hu
    have := hmono w u hwu.le
    simp [key, hu, hwA] at this
  have hcard : ∀ u, e u ∉ A → ∀ i ≤ u, e i ∉ A →
      ((W (Gᶜ.comap e) u).filter (· < i)).card = G.degree (e u) := by
    intro u hu i _ hi
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact ((hW u w).1 (mem_filter.1 hw).1).2.symm
    · exact fun a _ b _ h => e.injective h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      have hvA : v ∈ A := by
        by_contra hc
        exact hu ((hA _ _ hv).2 hc)
      have hkey : ∀ x, e x ∉ A → key (e (e.symm v)) < key (e x) := fun x hx => by
        simp [key, hvA, hx]
      refine ⟨e.symm v, mem_filter.2 ⟨(hW u _).2 ⟨hlt _ _ (hkey u hu), ?_⟩,
        hlt _ _ (hkey i hi)⟩, e.apply_symm_apply v⟩
      rw [e.apply_symm_apply]
      exact hv.symm
  have hself : ∀ u, kap (Gᶜ.comap e) u = ((W (Gᶜ.comap e) u).filter (· < u)).card := fun u => by
    rw [kap, filter_true_of_mem]
    exact fun w hw => ((hW u w).1 hw).1
  refine card_le_nu_of_greedy e (fun i j hij => ?_) fun u => ?_
  · by_cases hi : e i ∈ A
    · rw [kap, hzero i hi, card_empty]
      exact Nat.zero_le _
    · have hj : e j ∉ A := fun hj => by
        have := hmono i j hij
        simp [key, hi, hj] at this
      rw [hself, hcard i hi i le_rfl hi, hcard j hj i hij hi]
      have := hmono i j hij
      simpa [key, hi, hj] using this
  · by_cases hu : e u ∈ A
    · rw [kap, hzero u hu, card_empty]
      exact Nat.zero_le _
    · rw [hself, hcard u hu u le_rfl hu]
      exact hD _ hu

/-- `GCC_ν` for the bipartite graphs in which the degrees in one part are at most `l(G) + 1`. -/
theorem bipartite_class (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hA : ∀ v w, G.Adj v w → (v ∈ A ↔ w ∉ A)) (hD : ∀ v, v ∉ A → G.degree v ≤ degeneracy G + 1) :
    Fintype.card V ≤ nu G + nu Gᶜ + 2 := by
  have h1 := card_le_nu_compl_of_bipartite G A hA _ hD
  have h2 := degeneracy_le_nu G
  omega

/-- `GCC_ν` for the bipartite graphs whose degrees are constant on each part. -/
theorem biregular_class (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hA : ∀ v w, G.Adj v w → (v ∈ A ↔ w ∉ A)) (a b : ℕ) (ha : ∀ v ∈ A, G.degree v = a)
    (hb : ∀ v, v ∉ A → G.degree v = b) : Fintype.card V ≤ nu G + nu Gᶜ + 2 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  have hmin : min a b ≤ degeneracy G := le_degeneracy_of_degree G fun v => by
    by_cases hv : v ∈ A
    · exact (min_le_left a b).trans (ha v hv).ge
    · exact (min_le_right a b).trans (hb v hv).ge
  rcases le_total a b with h | h
  · rw [min_eq_left h] at hmin
    refine bipartite_class G Aᶜ (fun v w hvw => ?_) fun v hv => ?_
    · have := hA v w hvw
      simp only [mem_compl]
      tauto
    · rw [ha v (by simpa using hv)]
      omega
  · rw [min_eq_right h] at hmin
    refine bipartite_class G A hA fun v hv => ?_
    rw [hb v hv]
    omega

end GraphComplementNu
