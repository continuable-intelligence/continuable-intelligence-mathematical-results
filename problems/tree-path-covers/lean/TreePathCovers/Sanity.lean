import TreePathCovers.Statement

/-!
# Instances of the definitions

The definitions agree with those of the source. The double star: two adjacent vertices with two
leaves each, `k = 4`, three slides through both vertices of degree three. Degenerate orders and
degenerate values of `k`. Two `2`-PVCs of the same size that are not joined by slides.
-/

set_option autoImplicit false

namespace TreePathCovers.Sanity

open TreePathCovers Finset SimpleGraph

/-! ### Agreement with the source -/

/-- A path on `k` vertices: a list of `k` distinct vertices, consecutive ones adjacent. -/
def ListPath {V : Type} (G : SimpleGraph V) (k : ℕ) (l : List V) : Prop :=
  l.length = k ∧ l.Nodup ∧ l.IsChain G.Adj

theorem pvc_iff_list {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (S : Finset V) :
    IsPVC G k S ↔ ∀ l, ListPath G k l → ∃ x ∈ l, x ∈ S := by
  constructor
  · intro h l ⟨hl, hn, hc⟩
    have hne : l ≠ [] := by
      rintro rfl
      simp at hl
      omega
    let p := Walk.ofSupport l hne hc
    have hs : p.support = l := Walk.support_ofSupport hne hc
    have hp : p.IsPath := by rw [Walk.isPath_def, hs]; exact hn
    have hlen : p.length + 1 = k := by rw [← Walk.length_support, hs, hl]
    simpa [hs] using h _ _ p hp hlen
  · intro h u v p hp hlen
    exact h p.support
      ⟨by rw [Walk.length_support, hlen], hp.support_nodup, p.isChain_adj_support⟩

/-- A route of `m` slides is a sequence of `m + 1` `k`-PVCs, consecutive ones joined by a slide. -/
theorem route_iff_seq {V : Type} [DecidableEq V] {G : SimpleGraph V} {k m : ℕ} {S T : Finset V} :
    Route G k m S T ↔ ∃ f : ℕ → Finset V, f 0 = S ∧ f m = T ∧ (∀ i, i ≤ m → IsPVC G k (f i)) ∧
      ∀ i, i < m → ∃ u v, G.Adj u v ∧ u ∈ f i ∧ v ∉ f i ∧ f (i + 1) = insert v (f i \ {u}) := by
  constructor
  · intro h
    induction h with
    | @nil S h => exact ⟨fun _ => S, rfl, rfl, fun _ _ => h, fun _ h => by omega⟩
    | @cons m S T U hs _ ih =>
      obtain ⟨f, h0, hm, hp, hstep⟩ := ih
      refine ⟨fun i => if i = 0 then S else f (i - 1), by simp, by simpa using hm, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · simpa using hs.1
        · simpa using hp i (by omega)
      · intro i hi
        rcases i with _ | i
        · obtain ⟨-, -, u, v, a, b, c, d⟩ := hs
          exact ⟨u, v, a, by simpa using b, by simpa using c, by simp [h0, d, Finset.erase_eq]⟩
        · simpa using hstep i (by omega)
  · rintro ⟨f, rfl, rfl, hp, hstep⟩
    induction m generalizing f with
    | zero => exact Route.nil (hp 0 le_rfl)
    | succ m ih =>
      refine Route.cons (T := f 1) ⟨hp 0 (by omega), hp 1 (by omega), ?_⟩ ?_
      · obtain ⟨u, v, a, b, c, d⟩ := hstep 0 (by omega)
        exact ⟨u, v, a, b, c, by simpa [Finset.erase_eq] using d⟩
      · exact ih (fun i => f (i + 1)) (fun i hi => hp _ (by omega)) (fun i hi => hstep _ (by omega))

theorem route_ends {V : Type} [DecidableEq V] {G : SimpleGraph V} {k m : ℕ} {S T : Finset V}
    (h : Route G k m S T) : IsPVC G k S ∧ IsPVC G k T := by
  induction h with
  | nil h => exact ⟨h, h⟩
  | cons hs _ ih => exact ⟨hs.1, ih.2⟩

/-- The order of the quantifiers matters: for one graph some constant exists trivially. -/
theorem weak_trivial (k : ℕ) (V : Type) [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ C : ℕ, ∀ X Y : Finset V, Reachable G k X Y → ∃ m, m ≤ C ∧ Route G k m X Y := by
  classical
  have := Fintype.ofFinite V
  refine ⟨∑ p : Finset V × Finset V, if h : Reachable G k p.1 p.2 then h.choose else 0, ?_⟩
  intro X Y h
  refine ⟨h.choose, ?_, h.choose_spec⟩
  have := Finset.single_le_sum (f := fun p : Finset V × Finset V =>
    if h : Reachable G k p.1 p.2 then h.choose else 0) (fun _ _ => Nat.zero_le _)
    (mem_univ (X, Y))
  simpa [h] using this

/-! ### Degenerate cases -/

/-- If `k` exceeds the order, every set is a `k`-PVC. -/
theorem pvc_of_card_lt {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) (S : Finset V) : IsPVC G k S := by
  intro u v p hp hlen
  have := hp.length_lt
  omega

/-- The whole vertex set is a `k`-PVC. -/
theorem pvc_univ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : IsPVC G k univ :=
  fun u _ p _ _ => ⟨u, p.start_mem_support, mem_univ u⟩

/-- `k = 1`, excluded by `2 ≤ k`: every vertex is occupied, so there is no slide. -/
theorem no_slide_one {V : Type} [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) :
    ¬ Slide G 1 S T := by
  rintro ⟨hS, -, u, v, -, -, hv, -⟩
  obtain ⟨x, hx, hxS⟩ := hS v v .nil (by simp) rfl
  rw [Walk.support_nil, List.mem_singleton] at hx
  subst hx
  exact hv hxS

/-- `k = 2`: vertex covers. -/
theorem pvc_two {V : Type} (G : SimpleGraph V) (S : Finset V) :
    IsPVC G 2 S ↔ ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S := by
  constructor
  · intro h u v huv
    obtain ⟨x, hx, hS⟩ := h u v huv.toWalk (by simp [Walk.isPath_def, huv.ne]) (by simp)
    simp only [SimpleGraph.Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [hS]
  · intro h u v p hp hl
    cases p with
    | nil => simp at hl
    | cons hw q =>
      rcases h _ _ hw with hS | hS
      · exact ⟨_, by simp, hS⟩
      · exact ⟨_, by simp, hS⟩

/-- A tree is not empty. -/
theorem not_tree_empty {V : Type} [IsEmpty V] (G : SimpleGraph V) : ¬ G.IsTree := fun h =>
  (not_isEmpty_of_nonempty V (h := h.1.nonempty)) inferInstance

/-- One vertex: a tree without slides, so a reachable pair is an equal pair. -/
theorem one_vertex_tree : (⊥ : SimpleGraph (Fin 1)).IsTree := IsTree.of_subsingleton

theorem one_vertex_route {k m : ℕ} {S T : Finset (Fin 1)}
    (h : Route (⊥ : SimpleGraph (Fin 1)) k m S T) : m = 0 ∧ S = T := by
  cases h with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hs _ =>
    obtain ⟨-, -, u, v, h, -⟩ := hs
    simp at h

/-! ### The double star -/

/-- The vertices `0` and `1` are adjacent; `2`, `3` are leaves at `0` and `4`, `5` leaves at `1`. -/
def double : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]

instance : DecidableRel double.Adj := fun u v =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ u v).symm

theorem double_tree : double.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have h1 : double.Reachable 1 0 := Adj.reachable (by decide)
    have h0 : ∀ v, double.Reachable v 0 := by
      intro v
      have : v = 0 ∨ double.Adj v 0 ∨ double.Adj v 1 := by
        revert v
        decide
      rcases this with rfl | h | h
      · exact Reachable.refl _
      · exact h.reachable
      · exact h.reachable.trans h1
    exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    decide

/-- Two vertices have degree three, so the double star is not a subdivided star. -/
theorem double_degrees : double.degree 0 = 3 ∧ double.degree 1 = 3 := by decide

theorem pvc_four {V : Type} {G : SimpleGraph V} {S : Finset V}
    (h : ∀ a b, G.Adj a b → ∀ c, G.Adj b c → a ≠ c → ∀ d, G.Adj c d → b ≠ d →
      a ∈ S ∨ b ∈ S ∨ c ∈ S ∨ d ∈ S) : IsPVC G 4 S := by
  intro u v p hp hlen
  match p, hp, hlen with
  | .cons (v := b) hub (.cons (v := c) hbc (.cons hcv .nil)), hp, _ =>
    have hn := hp.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hn
    rcases h u b hub c hbc hn.1.2.1 v hcv hn.2.1.2 with hS | hS | hS | hS
    · exact ⟨u, by simp, hS⟩
    · exact ⟨b, by simp, hS⟩
    · exact ⟨c, by simp, hS⟩
    · exact ⟨v, by simp, hS⟩

/-- `{2, 4}` misses the path `3, 0, 1, 5`. -/
theorem double_not_pvc : ¬ IsPVC double 4 {2, 4} := by
  intro h
  have h1 : double.Adj 3 0 := by decide
  have h2 : double.Adj 0 1 := by decide
  have h3 : double.Adj 1 5 := by decide
  obtain ⟨x, hx, hS⟩ := h 3 5 (.cons h1 (.cons h2 (.cons h3 .nil))) (by simp) rfl
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [mem_insert, mem_singleton] at hS
  revert x
  decide

/-- A token goes from a leaf at `0` to a leaf at `1` through both vertices of degree three. -/
theorem double_route : Route double 4 3 {2, 3, 4} {2, 5, 4} := by
  have a : IsPVC double 4 {2, 3, 4} := pvc_four (by decide)
  have b : IsPVC double 4 {2, 0, 4} := pvc_four (by decide)
  have c : IsPVC double 4 {2, 1, 4} := pvc_four (by decide)
  have d : IsPVC double 4 {2, 5, 4} := pvc_four (by decide)
  exact Route.cons ⟨a, b, 3, 0, by decide, by decide, by decide, by decide⟩
    (Route.cons ⟨b, c, 0, 1, by decide, by decide, by decide, by decide⟩
      (Route.cons ⟨c, d, 1, 5, by decide, by decide, by decide, by decide⟩ (Route.nil d)))

/-! ### Reachability is not automatic -/

/-- The star with center `0` and leaves `1, 2, 3`: `{0, 1}` and `{0, 2}` are `2`-PVCs of the same
size, and no sequence of slides joins them. -/
theorem not_reachable : IsPVC (SimpleGraph.starGraph (0 : Fin 4)) 2 {0, 1} ∧
    IsPVC (SimpleGraph.starGraph (0 : Fin 4)) 2 {0, 2} ∧
      ¬ Reachable (SimpleGraph.starGraph (0 : Fin 4)) 2 {0, 1} {0, 2} := by
  refine ⟨(pvc_two _ _).mpr (by decide), (pvc_two _ _).mpr (by decide), ?_⟩
  have hs : ∀ T, ¬ Slide (SimpleGraph.starGraph (0 : Fin 4)) 2 {0, 1} T := by
    rintro T ⟨-, hT, u, v, huv, hu, hv, rfl⟩
    rw [pvc_two] at hT
    revert u v
    decide
  rintro ⟨m, h⟩
  generalize hX : ({0, 1} : Finset (Fin 4)) = X at h
  generalize hY : ({0, 2} : Finset (Fin 4)) = Y at h
  cases h with
  | nil _ =>
    have : ({0, 1} : Finset (Fin 4)) = {0, 2} := hX.trans hY.symm
    revert this
    decide
  | cons h _ => exact hs _ (hX ▸ h)

/-! ### Models of the hypotheses -/

/-- The hypotheses of the explicit statement hold for a pair on the double star. -/
theorem mainExplicit_witness : ∃ k : ℕ, ∃ _ : 2 ≤ k, ∃ V : Type, ∃ _ : Fintype V,
    ∃ _ : DecidableEq V, ∃ G : SimpleGraph V, ∃ _ : G.IsTree,
      ∃ X Y : Finset V, ∃ _ : Reachable G k X Y, True :=
  ⟨4, by norm_num, Fin 6, inferInstance, inferInstance, double, double_tree,
    {2, 3, 4}, {2, 5, 4}, ⟨3, double_route⟩, trivial⟩

/-- The first statement has no hypothesis before its existential quantifiers. -/
theorem main_witness : True := trivial

end TreePathCovers.Sanity
