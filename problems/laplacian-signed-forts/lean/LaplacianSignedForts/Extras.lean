import LaplacianSignedForts.Sanity

set_option autoImplicit false

/-!
# Companions of the criterion

The symmetric matrices with negative entries on the edges and a free diagonal are controlled by the
same leader sets as the weighted Laplacians. In a forest the leader sets that control for all
positive weights are exactly the zero forcing sets. Two examples: a path with four vertices and a
leader at its second vertex, and four leaders joined to four followers by a complete bipartite graph
minus a perfect matching.
-/

namespace LaplacianSignedForts

section

variable {V : Type*}

/-- Leaders control the Laplacians of all positive weights exactly when they control all symmetric
matrices with negative entries on the edges, zero entries off the edges and an arbitrary
diagonal. -/
theorem controlsAllWeights_iff_oneSign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} :
    ControlsAllWeights G S ↔ ∀ A : Matrix V V ℝ, IsOneSign G A → Controllable A (leaderInput S) :=
  ⟨fun h _ hA => controllable_of_forall_signedFort ((main V G S).1 h) hA,
    fun h _ hw => h _ (weightedLaplacian_isOneSign hw)⟩

/-- The zero forcing sets are the sets that meet every fort. -/
theorem isZeroForcing_iff {G : SimpleGraph V} {Z : Finset V} :
    IsZeroForcing G Z ↔ ∀ F : Set V, F.Nonempty →
      (∀ v ∉ F, ∀ u ∈ F, G.Adj v u → ∃ u' ∈ F, u' ≠ u ∧ G.Adj v u') → ∃ z ∈ Z, z ∈ F := by
  refine ⟨fun hZ F hne hF => hZ.exists_mem hne hF, fun h => ?_⟩
  by_contra hcon
  obtain ⟨x, hx⟩ := not_forall.1 hcon
  obtain ⟨z, hz, hzF⟩ := h {v | ¬ Forced G Z v} ⟨x, hx⟩ fun v hv u hu hadj => by
    by_contra hnone
    push Not at hnone
    refine hu (Forced.force (not_not.1 hv) hadj fun u' hadj' hne => ?_)
    by_contra hu'
    exact hnone u' hu' hne hadj'
  exact hzF (Forced.start hz)

/-- In a forest every antisymmetric edge function is the difference of a vertex function. -/
theorem exists_potential {G : SimpleGraph V} (hG : G.IsAcyclic) {A : Type*} [AddCommGroup A]
    (δ : V → V → A) (hδ : ∀ u v, δ u v = -δ v u) :
    ∃ h : V → A, ∀ u v, G.Adj u v → h v = h u + δ u v := by
  classical
  let total : ∀ {u v : V}, G.Walk u v → A := fun p => (p.darts.map fun d => δ d.fst d.snd).sum
  have hconcat : ∀ {u v w : V} (p : G.Walk u v) (hvw : G.Adj v w),
      total (p.concat hvw) = total p + δ v w := fun p hvw => by
    simp [total, SimpleGraph.Walk.darts_concat]
  let root : V → V := fun v => (G.connectedComponentMk v).out
  have hroot : ∀ v, G.Reachable (root v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq
  have hpath : ∀ v, ∃ p : G.Walk (root v) v, p.IsPath := fun v =>
    (hroot v).elim_path fun p => ⟨p.1, p.2⟩
  choose P hP using hpath
  refine ⟨fun v => total (P v), fun u v huv => ?_⟩
  have hr : root u = root v := by
    simp only [root]
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
  have hmove : ∀ a, a = root v → ∃ q : G.Walk a v, q.IsPath ∧ total q = total (P v) := by
    rintro a rfl
    exact ⟨P v, hP v, rfl⟩
  obtain ⟨q, hq, hqP⟩ := hmove _ hr
  change total (P v) = total (P u) + δ u v
  rw [← hqP]
  by_cases hv : v ∈ (P u).support
  · have hu : u ∉ q.support :=
      hG.ne_mem_support_of_support_of_adj_of_isPath (hP u) hq huv hv
    have huniq := congrArg Subtype.val
      ((hG.subsingleton_path _ _).elim ⟨P u, hP u⟩ ⟨q.concat huv.symm, hq.concat hu huv.symm⟩)
    simp only at huniq
    rw [huniq, hconcat, hδ v u, neg_add_cancel_right]
  · have huniq := congrArg Subtype.val
      ((hG.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨(P u).concat huv, (hP u).concat hv huv⟩)
    simp only at huniq
    rw [huniq, hconcat]

/-- In a forest the leader sets that control the weighted Laplacian for all positive weights are
exactly the zero forcing sets. -/
theorem controlsAllWeights_iff_isZeroForcing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {S : Finset V} : ControlsAllWeights G S ↔ IsZeroForcing G S := by
  classical
  refine ⟨fun hS => isZeroForcing_iff.2 fun F hne hF => ?_, fun h => h.controlsAllWeights⟩
  -- two neighbours in `F` of every vertex outside `F` that has one
  have htwo : ∀ z, ∃ a b, z ∉ F → (∃ u ∈ F, G.Adj z u) →
      a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ G.Adj z a ∧ G.Adj z b := fun z => by
    by_cases h : z ∉ F ∧ ∃ u ∈ F, G.Adj z u
    · obtain ⟨hz, u, hu, hadj⟩ := h
      obtain ⟨u', hu', hne', hadj'⟩ := hF z hz u hu hadj
      exact ⟨u', u, fun _ _ => ⟨hu', hu, hne', hadj', hadj⟩⟩
    · exact ⟨z, z, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose a b hab using htwo
  let ε : V → V → ZMod 4 := fun z v => if v = b z then 1 else -1
  let δ : V → V → ZMod 4 := fun u v =>
    if u ∉ F ∧ v ∈ F then ε u v else if v ∉ F ∧ u ∈ F then -ε v u else 0
  have hδ : ∀ u v, δ u v = -δ v u := fun u v => by
    by_cases hu : u ∈ F <;> by_cases hv : v ∈ F <;> simp [δ, hu, hv]
  obtain ⟨h, hh⟩ := exists_potential hG δ hδ
  have hsign : ∃ g : ZMod 4 → SignType, (∀ t, g t ≠ 0) ∧
      ∀ t, (g (t + 1) = 1 ∧ g (t + -1) = -1) ∨ (g (t + 1) = -1 ∧ g (t + -1) = 1) :=
    ⟨fun t => if t = 0 ∨ t = 1 then 1 else -1, by decide, by decide⟩
  obtain ⟨g, hg0, hg⟩ := hsign
  let σ : V → SignType := fun v => if v ∈ F then g (h v) else 0
  have hval : ∀ v ∈ F, σ v = g (h v) := fun v hv => if_pos hv
  have hσ : IsSignedFort G σ := by
    refine ⟨fun h0 => ?_, fun z hz => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      have := congrFun h0 x
      rw [hval x hx] at this
      exact hg0 _ this
    · have hzF : z ∉ F := fun hzF => by
        rw [hval z hzF] at hz
        exact hg0 _ hz
      by_cases hnb : ∃ u ∈ F, G.Adj z u
      · obtain ⟨haF, hbF, hne', hza, hzb⟩ := hab z hzF hnb
        have ha : h (a z) = h z + -1 := by
          rw [hh z _ hza]
          simp [δ, ε, hzF, haF, hne']
        have hb : h (b z) = h z + 1 := by
          rw [hh z _ hzb]
          simp [δ, ε, hzF, hbF]
        right
        rcases hg (h z) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨b z, hzb, by rw [hval _ hbF, hb, h1]⟩, a z, hza, by rw [hval _ haF, ha, h2]⟩
        · exact ⟨⟨a z, hza, by rw [hval _ haF, ha, h2]⟩, b z, hzb, by rw [hval _ hbF, hb, h1]⟩
      · exact Or.inl fun u hu => if_neg fun huF => hnb ⟨u, huF, hu⟩
  obtain ⟨s, hs, hne'⟩ := (main V G S).1 hS _ hσ
  exact ⟨s, hs, by
    by_contra hsF
    exact hne' (if_neg hsF)⟩

end

/-- A path with four vertices and the leader at its second vertex: some positive weights give an
uncontrollable Laplacian. -/
theorem path_four_not_controlsAllWeights :
    ¬ ControlsAllWeights (SimpleGraph.pathGraph 4) {1} := by
  intro h
  have hσ : IsSignedFort (SimpleGraph.pathGraph 4) ![1, 0, -1, -1] := by
    refine ⟨fun h0 => ?_, fun v hv => Or.inr ?_⟩
    · have := congrFun h0 0
      exact absurd this (by decide)
    · have hv1 : v = 1 := by
        revert v
        decide
      subst hv1
      exact ⟨⟨0, by simp [SimpleGraph.pathGraph_adj], rfl⟩, 2, by simp [SimpleGraph.pathGraph_adj],
        rfl⟩
  obtain ⟨s, hs, hne⟩ := (main _ _ _).1 h _ hσ
  rw [Finset.mem_singleton.1 hs] at hne
  exact hne rfl

/-- Four leaders joined to four followers by a complete bipartite graph minus a perfect matching,
with any edges among the leaders and any edges among the followers: some positive weights give an
uncontrollable Laplacian. -/
theorem crown_not_controlsAllWeights {G : SimpleGraph (Bool × Fin 4)}
    (hG : ∀ c d, G.Adj (true, c) (false, d) ↔ c ≠ d) :
    ¬ ControlsAllWeights G ({true} ×ˢ Finset.univ) := by
  intro h
  let σ : Bool × Fin 4 → SignType := fun p => if p.1 = true then 0 else ![1, 1, -1, -1] p.2
  have hne : ∀ d : Fin 4, (![1, 1, -1, -1] : Fin 4 → SignType) d ≠ 0 := by decide
  have hboth : ∀ c : Fin 4, (∃ d, c ≠ d ∧ (![1, 1, -1, -1] : Fin 4 → SignType) d = 1) ∧
      ∃ d, c ≠ d ∧ (![1, 1, -1, -1] : Fin 4 → SignType) d = -1 := by decide
  have hσ : IsSignedFort G σ := by
    refine ⟨fun h0 => ?_, fun v hv => Or.inr ?_⟩
    · exact hne 0 (congrFun h0 (false, 0))
    · have hv1 : v.1 = true := by
        by_contra hcon
        simp only [σ, if_neg hcon] at hv
        exact hne _ hv
      obtain ⟨⟨d, hd, hd1⟩, e, he, he1⟩ := hboth v.2
      have hadj : ∀ d, v.2 ≠ d → G.Adj v (false, d) := fun d hd => by
        have := (hG v.2 d).2 hd
        rwa [← hv1] at this
      exact ⟨⟨(false, d), hadj d hd, hd1⟩, (false, e), hadj e he, he1⟩
  obtain ⟨s, hs, hne'⟩ := (main _ _ _).1 h σ hσ
  exact hne' (if_pos (Finset.mem_singleton.1 (Finset.mem_product.1 hs).1))

end LaplacianSignedForts
