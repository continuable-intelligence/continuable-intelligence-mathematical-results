import RouteSearch.Main

/-!
# Instances of the definitions

The definitions agree with those of the source. `RouteList` is a list of slides, and it is a route.
-/

set_option autoImplicit false

namespace RouteSearch.Sanity

open RouteSearch Finset SimpleGraph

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

/-- A list of slides is a route of the same length. -/
theorem routeList_route {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {l : List (V × V)} {S T : Finset V} (h : RouteList G k l S T) : Route G k l.length S T :=
  h.route

/-- The answer of the program is a route, and its length is at most `18 * n ^ 3`. -/
theorem answer_route {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {adj : Fin n → Fin n → Bool}
    (hadj : ∀ a b, adj a b = true ↔ G.Adj a b) {k : ℕ} (hk : 2 ≤ k) {X Y : List (Fin n)}
    (hX : X.Nodup) (hY : Y.Nodup) {l : List (Fin n × Fin n)}
    (hl : (cfind n adj k X Y).val = some l) :
    ∃ m, m ≤ 18 * n ^ 3 ∧ Route G k m X.toFinset Y.toFinset :=
  ⟨l.length, ((main n G hG adj hadj k hk X Y hX hY).2.2 l hl).2,
    routeList_route ((main n G hG adj hadj k hk X Y hX hY).2.2 l hl).1⟩

/-- If there is a route, the program returns one. -/
theorem exists_answer {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {adj : Fin n → Fin n → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b) {k : ℕ} (hk : 2 ≤ k)
    {X Y : List (Fin n)} (hX : X.Nodup) (hY : Y.Nodup)
    (h : Reachable G k X.toFinset Y.toFinset) : ∃ l, (cfind n adj k X Y).val = some l :=
  Option.isSome_iff_exists.1 ((main n G hG adj hadj k hk X Y hX hY).2.1.2 h)

/-- Satisfiable instance of the hypotheses: the tree with one vertex. -/
theorem main_witness : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), ∃ _ : G.IsTree,
    ∃ adj : Fin n → Fin n → Bool, ∃ _ : ∀ a b, adj a b = true ↔ G.Adj a b, ∃ k : ℕ, ∃ _ : 2 ≤ k,
      ∃ X Y : List (Fin n), ∃ _ : X.Nodup, ∃ _ : Y.Nodup, ∃ l : List (Fin n × Fin n),
        ∃ _ : (cfind n adj k X Y).val = some l, True := by
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := IsTree.of_subsingleton
  have hadj : ∀ a b : Fin 1, (fun _ _ => false : Fin 1 → Fin 1 → Bool) a b = true ↔
      (⊥ : SimpleGraph (Fin 1)).Adj a b := fun a b => by simp
  have hX : ([0] : List (Fin 1)).Nodup := List.nodup_singleton 0
  have hr : Reachable (⊥ : SimpleGraph (Fin 1)) 2 ([0] : List (Fin 1)).toFinset
      ([0] : List (Fin 1)).toFinset :=
    ⟨0, Route.nil (pvc_of_card_lt _ (by simp) _)⟩
  obtain ⟨l, hl⟩ := exists_answer hT hadj le_rfl hX hX hr
  exact ⟨1, ⊥, hT, fun _ _ => false, hadj, 2, le_rfl, [0], [0], hX, hX, l, hl, trivial⟩

/-! ### An instance with two different sets -/

/-- The graph with two adjacent vertices is a tree. -/
theorem top_two_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  simp

/-- On two adjacent vertices every one-element set is a `2`-path vertex cover. -/
theorem pvc_two (x : Fin 2) : IsPVC (⊤ : SimpleGraph (Fin 2)) 2 {x} := by
  rw [pvc_iff_list _ (by norm_num)]
  rintro l ⟨hl, hn, -⟩
  match l, hl, hn with
  | [a, b], _, hn =>
    have hab : a ≠ b := by simpa using hn
    have key : ∀ a b x : Fin 2, a ≠ b → a = x ∨ b = x := by decide
    rcases key a b x hab with h | h
    · exact ⟨a, by simp, by simp [h]⟩
    · exact ⟨b, by simp, by simp [h]⟩

/-- An instance with `X ≠ Y`: the tree with two vertices, `k = 2`, the token on `0` is to be moved
to `1`. The program returns an answer, and every answer is a nonempty route of at most
`18 * 2 ^ 3` slides; so the third clause of `Statement` is not void. -/
theorem two_vertex_witness : ∃ l : List (Fin 2 × Fin 2),
    (cfind 2 (fun a b => decide (a ≠ b)) 2 [0] [1]).val = some l ∧ 1 ≤ l.length ∧
      l.length ≤ 18 * 2 ^ 3 ∧ Route (⊤ : SimpleGraph (Fin 2)) 2 l.length {0} {1} := by
  have hadj : ∀ a b : Fin 2, (fun a b => decide (a ≠ b) : Fin 2 → Fin 2 → Bool) a b = true ↔
      (⊤ : SimpleGraph (Fin 2)).Adj a b := fun a b => by simp
  have hX : ([0] : List (Fin 2)).Nodup := List.nodup_singleton 0
  have hY : ([1] : List (Fin 2)).Nodup := List.nodup_singleton 1
  have hs : Slide (⊤ : SimpleGraph (Fin 2)) 2 {0} {1} :=
    ⟨pvc_two 0, pvc_two 1, 0, 1, by simp, by simp, by simp, by decide⟩
  have hr : Reachable (⊤ : SimpleGraph (Fin 2)) 2 ([0] : List (Fin 2)).toFinset
      ([1] : List (Fin 2)).toFinset := ⟨1, by simpa using Route.cons hs (Route.nil (pvc_two 1))⟩
  obtain ⟨l, hl⟩ := exists_answer top_two_isTree hadj le_rfl hX hY hr
  obtain ⟨h1, h2⟩ := (main 2 ⊤ top_two_isTree _ hadj 2 le_rfl [0] [1] hX hY).2.2 l hl
  refine ⟨l, hl, ?_, h2, by simpa using routeList_route h1⟩
  rcases l with _ | ⟨p, l⟩
  · obtain ⟨-, h⟩ := h1
    simp at h
  · simp

end RouteSearch.Sanity
