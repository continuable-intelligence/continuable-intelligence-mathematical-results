import HadwigerAndPlane.CliqueMatching
import HadwigerAndPlane.CapGreedy

set_option autoImplicit false

/-!
# Touching matchings of cap graphs under subsets and quotients

For a
ZMod 2-module `V` and `S : Finset V`, `capGraph S` joins distinct `x, y` with `x + y ∉ S`.

* `cm_le_cm_of_le`: a subgraph has at most the connected matching number of the graph.
* `cm_capGraph_le_of_subset`: `S ⊆ S'` gives `cm (capGraph S') ≤ cm (capGraph S)`.
* `card_ker_mul_cm_le` (lift law): for a surjective additive map `π : V → W` with
  `π '' S ⊆ S₁` and `0 ∉ S₁`, every touching matching `M` of `capGraph S₁` lifts to the
  family `{σ a + k, σ b + k}` (`{a, b} ∈ M`, `π k = 0`, `σ` a section of `π`), so
  `|ker π| * cm (capGraph S₁) ≤ cm (capGraph S)`.
* `card_eq_card_ker_mul`: `|V| = |ker π| * |W|` (each fibre is a translate of the kernel).
* `card_le_eight_mul_cm_of_lift`: `|W| ≤ 8 cm (capGraph S₁)` gives `|V| ≤ 8 cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_le_ten`: every cap in a space of `2 ^ n` elements with
  `3 ≤ n ≤ 10` has `2 ^ n ≤ 8 cm` (the clique law above `2 ^ (n - 3)` elements, the greedy
  energy law below it).
-/

namespace HadwigerAndPlane

open Finset

/-- A touching matching of `G` with `cm G` members. -/
theorem exists_touchingMatching_card_eq {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = connectedMatchingNumber G := by
  have := Fintype.ofFinite V
  have hne : {n : ℕ | ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = n}.Nonempty :=
    ⟨0, ∅, ⟨fun e he => absurd he (notMem_empty e), fun e he => absurd he (notMem_empty e),
      fun e he => absurd he (notMem_empty e)⟩, card_empty⟩
  have hbdd : BddAbove {n : ℕ | ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = n} :=
    ⟨Fintype.card (Finset V), fun _ ⟨M', _, hn⟩ => hn ▸ Finset.card_le_univ M'⟩
  exact Nat.sSup_mem hne hbdd

/-- The connected matching number is monotone in the graph. -/
theorem cm_le_cm_of_le {V : Type} [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') :
    connectedMatchingNumber G ≤ connectedMatchingNumber G' := by
  obtain ⟨M, hM, hc⟩ := exists_touchingMatching_card_eq G
  rw [← hc]
  refine card_le_connectedMatchingNumber ⟨fun e he => ⟨(hM.1 e he).1, ?_⟩, hM.2.1, ?_⟩
  · exact SimpleGraph.IsClique.mono h (hM.1 e he).2
  · intro e he f hf hef
    obtain ⟨v, hv, w, hw, hvw⟩ := hM.2.2 e he f hf hef
    exact ⟨v, hv, w, hw, h hvw⟩

section Cap

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- A larger set has fewer edges: `S ⊆ S'` gives `capGraph S' ≤ capGraph S`. -/
theorem capGraph_le_of_subset {S S' : Finset V} (h : S ⊆ S') : capGraph S' ≤ capGraph S :=
  fun _ _ hxy => capGraph_adj.2 ⟨(capGraph_adj.1 hxy).1, fun hs => (capGraph_adj.1 hxy).2 (h hs)⟩

omit [Module (ZMod 2) V] in
/-- `S ⊆ S'` gives `cm (capGraph S') ≤ cm (capGraph S)`. -/
theorem cm_capGraph_le_of_subset [Finite V] {S S' : Finset V} (h : S ⊆ S') :
    connectedMatchingNumber (capGraph S') ≤ connectedMatchingNumber (capGraph S) :=
  cm_le_cm_of_le (capGraph_le_of_subset h)

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

omit [Module (ZMod 2) V] [Module (ZMod 2) W] in
/-- An edge of `capGraph S₁` between images lifts to an edge of `capGraph S`. -/
theorem capGraph_adj_of_map (π : V →+ W) {S : Finset V} {S1 : Finset W}
    (hS : ∀ s ∈ S, π s ∈ S1) {u v : V} (h : (capGraph S1).Adj (π u) (π v)) :
    (capGraph S).Adj u v := by
  refine capGraph_adj.2 ⟨fun huv => (capGraph_adj.1 h).1 (huv ▸ rfl), fun huv => ?_⟩
  have := hS _ huv
  rw [map_add] at this
  exact (capGraph_adj.1 h).2 this

omit [Module (ZMod 2) V] in
/-- Lift law: `|ker π| * cm (capGraph S₁) ≤ cm (capGraph S)` for a surjective additive
`π` with `π '' S ⊆ S₁` and `0 ∉ S₁`. -/
theorem card_ker_mul_cm_le [Fintype V] [Finite W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W} (h0 : (0 : W) ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) :
    ((univ : Finset V).filter fun x => π x = 0).card * connectedMatchingNumber (capGraph S1) ≤
      connectedMatchingNumber (capGraph S) := by
  classical
  set K := (univ : Finset V).filter fun x => π x = 0 with hK
  obtain ⟨M, hM, hc⟩ := exists_touchingMatching_card_eq (capGraph S1)
  have hpair : ∀ e ∈ M, ∃ a b : W, a ≠ b ∧ e = {a, b} := fun e he =>
    Finset.card_eq_two.1 (hM.1 e he).1
  choose! a b hab hab' using hpair
  set σ := Function.surjInv hπ with hσ
  have hσπ : ∀ w, π (σ w) = w := Function.surjInv_eq hπ
  have hK0 : ∀ k ∈ K, π k = 0 := fun k hk => (mem_filter.1 hk).2
  have hπl : ∀ w, ∀ k ∈ K, π (σ w + k) = w := fun w k hk => by
    rw [map_add, hσπ, hK0 k hk, add_zero]
  set F : Finset W × V → Finset V := fun p => {σ (a p.1) + p.2, σ (b p.1) + p.2} with hF
  have hmemF : ∀ e ∈ M, ∀ k : V, ∀ v ∈ e, σ v + k ∈ F (e, k) := by
    intro e he k v hv
    rw [hab' e he] at hv
    simp only [hF, mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hπF : ∀ e ∈ M, ∀ k ∈ K, ∀ z ∈ F (e, k), π z ∈ e := by
    intro e he k hk z hz
    rw [hab' e he]
    simp only [hF, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl (hπl _ k hk)
    · exact Or.inr (hπl _ k hk)
  have hadjM : ∀ e ∈ M, (capGraph S1).Adj (a e) (b e) := by
    intro e he
    have hcl := (hM.1 e he).2
    rw [hab' e he, coe_pair] at hcl
    exact SimpleGraph.isClique_pair.1 hcl (hab e he)
  have key := card_le_connectedMatchingNumber_of_family (G := capGraph S) (M ×ˢ K) F
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp q hq hpq => ?_) (fun p hp q hq hpq => ?_)
  · rw [card_product, hc, mul_comm] at key
    exact key
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    refine card_pair fun h => hab p.1 he ?_
    have := congrArg π h
    rwa [hπl _ _ hk, hπl _ _ hk] at this
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    rw [hF, coe_pair]
    refine SimpleGraph.isClique_pair.2 fun _ => capGraph_adj_of_map π hS ?_
    rw [hπl _ _ hk, hπl _ _ hk]
    exact hadjM p.1 he
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    obtain ⟨hf, hk'⟩ := mem_product.1 hq
    refine disjoint_left.2 fun z hzp hzq => ?_
    by_cases hef : p.1 = q.1
    · have hkk : p.2 ≠ q.2 := fun h => hpq (Prod.ext hef h)
      simp only [hF, mem_insert, mem_singleton] at hzp hzq
      rw [← hef] at hzq
      rcases hzp with rfl | rfl <;> rcases hzq with h | h
      · exact hkk (add_left_cancel h)
      · have := congrArg π h
        rw [hπl _ _ hk, hπl _ _ hk'] at this
        exact hab p.1 he this
      · have := congrArg π h
        rw [hπl _ _ hk, hπl _ _ hk'] at this
        exact hab p.1 he this.symm
      · exact hkk (add_left_cancel h)
    · exact disjoint_left.1 (hM.2.1 p.1 he q.1 hf hef) (hπF p.1 he p.2 hk z hzp)
        (hπF q.1 hf q.2 hk' z hzq)
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    obtain ⟨hf, hk'⟩ := mem_product.1 hq
    by_cases hef : p.1 = q.1
    · have hkk : p.2 ≠ q.2 := fun h => hpq (Prod.ext hef h)
      refine ⟨σ (a p.1) + p.2, mem_insert_self _ _, σ (a p.1) + q.2, ?_, ?_⟩
      · change σ (a p.1) + q.2 ∈ ({σ (a q.1) + q.2, σ (b q.1) + q.2} : Finset V)
        rw [← hef]
        exact mem_insert_self _ _
      · refine capGraph_adj.2 ⟨fun h => hkk (add_left_cancel h), fun h => h0 ?_⟩
        have := hS _ h
        rwa [map_add, hπl _ _ hk, hπl _ _ hk', add_self_zmod_two] at this
    · obtain ⟨v, hv, w, hw, hvw⟩ := hM.2.2 p.1 he q.1 hf hef
      refine ⟨σ v + p.2, hmemF p.1 he p.2 v hv, σ w + q.2, hmemF q.1 hf q.2 w hw, ?_⟩
      refine capGraph_adj_of_map π hS ?_
      rwa [hπl _ _ hk, hπl _ _ hk']

omit [Module (ZMod 2) V] [Module (ZMod 2) W] in
/-- Fibre count: `|V| = |ker π| * |W|` for a surjective additive `π`. -/
theorem card_eq_card_ker_mul [Fintype V] [Fintype W] [DecidableEq W]
    (π : V →+ W) (hπ : Function.Surjective π) :
    Fintype.card V = ((univ : Finset V).filter fun x => π x = 0).card * Fintype.card W := by
  have hfib : ∀ w : W, ((univ : Finset V).filter fun x => π x = w).card =
      ((univ : Finset V).filter fun x => π x = 0).card := by
    intro w
    obtain ⟨v, rfl⟩ := hπ w
    refine card_bij (fun x _ => x - v) (fun x hx => ?_) (fun x _ y _ h => sub_left_inj.1 h)
      (fun k hk => ⟨k + v, ?_, add_sub_cancel_right k v⟩)
    · rw [mem_filter] at hx ⊢
      rw [map_sub, hx.2, sub_self]
      exact ⟨mem_univ _, rfl⟩
    · rw [mem_filter] at hk ⊢
      rw [map_add, hk.2, zero_add]
      exact ⟨mem_univ _, rfl⟩
  rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) (fun x _ => mem_univ _)]
  rw [sum_congr rfl fun w _ => hfib w, sum_const, card_univ, smul_eq_mul, mul_comm]

omit [Module (ZMod 2) V] in
/-- Lift form of the bound: `|W| ≤ 8 cm (capGraph S₁)` gives `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_lift [Fintype V] [Fintype W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W} (h0 : (0 : W) ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) (h1 : Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph S1)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hc := card_eq_card_ker_mul π hπ
  have hl := card_ker_mul_cm_le π hπ h0 hS
  rw [hc]
  calc ((univ : Finset V).filter fun x => π x = 0).card * Fintype.card W
      ≤ ((univ : Finset V).filter fun x => π x = 0).card *
          (8 * connectedMatchingNumber (capGraph S1)) := Nat.mul_le_mul_left _ h1
    _ = 8 * (((univ : Finset V).filter fun x => π x = 0).card *
          connectedMatchingNumber (capGraph S1)) := by ring
    _ ≤ 8 * connectedMatchingNumber (capGraph S) := Nat.mul_le_mul_left _ hl

/-- Small dimension: a cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 10`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_ten [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 10)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_cases hS : 2 ^ (n - 3) ≤ S.card
  · exact two_pow_le_eight_mul_cm_of_card hV hn3 hcap hS
  · have hS' : S.card + 1 ≤ 2 ^ (n - 3) := not_le.1 hS
    refine two_pow_le_eight_mul_cm_of_sq_le hV hn3 ?_ ?_
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 - 3 = k by omega] at hS'
      have hp : (2 : ℕ) ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
      omega
    · calc S.card * S.card ≤ 2 ^ (n - 3) * 2 ^ (n - 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ ((n - 3) + (n - 3)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (n / 2 + (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (n / 2) * 2 ^ (n - 1) := pow_add _ _ _

end Cap

end HadwigerAndPlane
