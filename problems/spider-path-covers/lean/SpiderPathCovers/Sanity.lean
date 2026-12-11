import SpiderPathCovers.Statement

/-!
# Instances of the definitions

The star with three leaves, `k = 3`: a set that is not a `k`-PVC, and two slides through the center.
Degenerate orders: no path on `k` vertices.
-/

set_option autoImplicit false

namespace SpiderPathCovers.Sanity

open SpiderPathCovers Finset

/-- If `k` exceeds the order, every set is a `k`-PVC. -/
theorem pvc_of_card_lt {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) (S : Finset V) : IsPVC G k S := by
  intro u v p hp hlen
  have := hp.length_lt
  omega

/-- The whole vertex set is a `k`-PVC for `k ≥ 1`. -/
theorem pvc_univ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : IsPVC G k univ :=
  fun u _ p _ _ => ⟨u, p.start_mem_support, mem_univ u⟩

theorem pvc_three {V : Type} {G : SimpleGraph V} {S : Finset V}
    (h : ∀ u w v, G.Adj u w → G.Adj w v → u ≠ v → u ∈ S ∨ w ∈ S ∨ v ∈ S) : IsPVC G 3 S := by
  intro u v p hp hlen
  match p, hp, hlen with
  | .cons (v := w) huw (.cons hwx .nil), hp, _ =>
    have hne : u ≠ v := by
      rintro rfl
      have := hp.support_nodup
      simp at this
    rcases h u w v huw hwx hne with hS | hS | hS
    · exact ⟨u, by simp, hS⟩
    · exact ⟨w, by simp, hS⟩
    · exact ⟨v, by simp, hS⟩

/-- The star with center `0` and leaves `1, 2, 3`. -/
abbrev star : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0

theorem star_spider : IsSpider star := by
  refine ⟨SimpleGraph.isTree_starGraph 0, ?_⟩
  decide

theorem star_not_pvc : ¬ IsPVC star 3 {1} := by
  intro h
  have h1 : star.Adj 2 0 := by decide
  have h2 : star.Adj 0 3 := by decide
  obtain ⟨x, hx, hS⟩ := h 2 3 (.cons h1 (.cons h2 .nil)) (by simp) rfl
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rw [mem_singleton] at hS
  subst hS
  revert hx
  decide

/-- Two slides through the center. -/
theorem star_route : Route star 3 2 {1, 2} {3, 2} := by
  have a : IsPVC star 3 {1, 2} := pvc_three (by decide)
  have b : IsPVC star 3 {0, 2} := pvc_three (by decide)
  have c : IsPVC star 3 {3, 2} := pvc_three (by decide)
  exact Route.cons ⟨a, b, 1, 0, by decide, by decide, by decide, by decide⟩
    (Route.cons ⟨b, c, 0, 3, by decide, by decide, by decide, by decide⟩ (Route.nil c))

/-- The hypotheses of the explicit statement hold for a pair that needs the center. -/
theorem mainExplicit_witness : ∃ k : ℕ, ∃ _ : 2 ≤ k, ∃ V : Type, ∃ _ : Fintype V,
    ∃ _ : DecidableEq V, ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ _ : IsSpider G,
      ∃ X Y : Finset V, ∃ _ : Reachable G k X Y, True :=
  ⟨3, by norm_num, Fin 4, inferInstance, inferInstance, star, inferInstance, star_spider,
    {1, 2}, {3, 2}, ⟨2, star_route⟩, trivial⟩

/-- The first statement has no hypothesis before its existential quantifier. -/
theorem main_witness : True := trivial

theorem mainLower_witness : ∃ k m : ℕ, ∃ _ : 2 ≤ k, ∃ _ : 1 ≤ m, True :=
  ⟨2, 1, le_rfl, le_rfl, trivial⟩

end SpiderPathCovers.Sanity
