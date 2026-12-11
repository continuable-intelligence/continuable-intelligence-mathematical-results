import LaplacianSignedForts.Layers

set_option autoImplicit false

/-!
# Sanity checks for the definitions

The weighted Laplacian with unit weights is the Laplacian of mathlib; the degenerate leader sets;
leaders must meet every connected component; the usual form of zero forcing; the form of the
criterion for connected graphs and nonempty leader sets; the octahedron;
witnesses that the hypotheses of the statements are satisfiable.
-/

namespace LaplacianSignedForts

open Matrix

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- With unit weights the weighted Laplacian is the Laplacian of mathlib. -/
theorem weightedLaplacian_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLaplacian G (fun _ => 1) = G.lapMatrix ℝ := by
  classical
  rw [weightedLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  congr 1
  · congr 1
    ext v
    rw [SimpleGraph.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj v u <;> simp [h]
  · ext v u
    by_cases h : G.Adj v u <;> simp [h]

omit [Fintype V] [DecidableEq V] in
/-- A sign vector without zeros is a signed fort when there is a vertex. -/
theorem isSignedFort_of_forall_ne_zero [Nonempty V] {σ : V → SignType} (hσ : ∀ v, σ v ≠ 0) :
    IsSignedFort G σ :=
  ⟨fun h => (inferInstance : Nonempty V).elim fun v => hσ v (congrFun h v),
    fun v hv => absurd hv (hσ v)⟩

/-- All vertices together control. -/
theorem controlsAllWeights_univ (G : SimpleGraph V) : ControlsAllWeights G Finset.univ :=
  (main V G _).2 fun σ hσ => by
    by_contra hcon
    push Not at hcon
    exact hσ.1 (funext fun v => hcon v (Finset.mem_univ v))

/-- The empty set of leaders controls only the graph without vertices. -/
theorem controlsAllWeights_empty_iff (G : SimpleGraph V) :
    ControlsAllWeights G ∅ ↔ IsEmpty V := by
  constructor
  · intro h
    by_contra hV
    rw [not_isEmpty_iff] at hV
    obtain ⟨s, hs, -⟩ := (main V G ∅).1 h (fun _ => 1)
      (isSignedFort_of_forall_ne_zero fun _ => by decide)
    simp at hs
  · intro hV
    exact (main V G ∅).2 fun σ hσ => absurd (Subsingleton.elim σ 0) hσ.1

/-- Leaders that control for all positive weights meet every connected component; the criterion
needs no connectedness. -/
theorem ControlsAllWeights.exists_reachable {S : Finset V} (hS : ControlsAllWeights G S) (v : V) :
    ∃ s ∈ S, G.Reachable v s := by
  classical
  obtain ⟨s, hs, hne⟩ := (main V G S).1 hS (fun u => if G.Reachable v u then 1 else 0)
    ⟨fun h => by simpa using congrFun h v, fun u hu => Or.inl fun u' hadj => by
      simp only [ite_eq_right_iff, one_ne_zero, imp_false] at hu ⊢
      exact fun h => hu (h.trans hadj.symm.reachable)⟩
  refine ⟨s, hs, ?_⟩
  by_contra h
  simp [h] at hne

/-- A graph with one vertex is controlled by that vertex. -/
theorem controlsAllWeights_singleton [Unique V] (G : SimpleGraph V) :
    ControlsAllWeights G {default} := by
  have h : ({default} : Finset V) = Finset.univ := by
    ext v
    simp [Subsingleton.elim v default]
  rw [h]
  exact controlsAllWeights_univ G

end

section Forcing

variable {V : Type*} {G : SimpleGraph V}

/-- One force: a black vertex `v` with exactly one white neighbour `u` colours `u` black. -/
def ForceStep [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∃ v ∈ S, ∃ u ∉ S, G.Adj v u ∧ (∀ u', G.Adj v u' → u' ∉ S → u' = u) ∧ T = insert u S

theorem IsZeroForcing.mono {S T : Finset V} (hS : IsZeroForcing G S) (hST : S ⊆ T) :
    IsZeroForcing G T := fun v => by
  induction hS v with
  | start h => exact Forced.start (hST h)
  | force _ hadj _ ihv ihu => exact Forced.force ihv hadj ihu

/-- The inductive definition agrees with the usual one: a set is zero forcing exactly when some
sequence of forces, one at a time, makes every vertex black. -/
theorem isZeroForcing_iff_sequence [Fintype V] [DecidableEq V] {Z : Finset V} :
    IsZeroForcing G Z ↔ Relation.ReflTransGen (ForceStep G) Z Finset.univ := by
  constructor
  · have key : ∀ (n : ℕ) (S : Finset V), IsZeroForcing G S → Sᶜ.card = n →
        Relation.ReflTransGen (ForceStep G) S Finset.univ := by
      intro n
      induction n with
      | zero =>
        intro S _ hcard
        have : S = Finset.univ := by simpa using hcard
        rw [this]
      | succ n ih =>
        intro S hS hcard
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (hcard.symm ▸ n.succ_pos : 0 < Sᶜ.card)
        obtain ⟨v, hv, u, hu, hadj, hrest⟩ := hS.exists_first_force (Finset.mem_compl.1 hx)
        refine Relation.ReflTransGen.head ⟨v, hv, u, hu, hadj, fun u' h1 h2 => ?_, rfl⟩
          (ih (insert u S) (hS.mono (Finset.subset_insert u S)) ?_)
        · by_contra hne
          exact h2 (hrest u' h1 hne)
        · rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hu), hcard,
            Nat.add_sub_cancel]
    exact fun h => key _ Z h rfl
  · intro h v
    have key : ∀ T, Relation.ReflTransGen (ForceStep G) Z T → ∀ t ∈ T, Forced G Z t := by
      intro T hT
      induction hT with
      | refl => exact fun t ht => Forced.start ht
      | tail _ hstep ih =>
        obtain ⟨v, hv, u, hu, hadj, hrest, rfl⟩ := hstep
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · refine Forced.force (ih v hv) hadj fun u' h1 hne => ?_
          by_contra hcon
          exact hne (hrest u' h1 fun hmem => hcon (ih u' hmem))
        · exact ih t ht
    exact key _ h v (Finset.mem_univ v)

end Forcing

/-- The form of the criterion for connected graphs and nonempty leader sets. -/
theorem Statement.connected (h : Statement.{0}) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (_ : G.Connected) (S : Finset V) (_ : S.Nonempty) :
    (∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < w e) →
      Controllable (weightedLaplacian G w) (leaderInput S)) ↔
    ∀ σ : V → SignType, IsSignedFort G σ → ∃ s ∈ S, σ s ≠ 0 := h V G S

/-- The octahedron is the layer graph with two layers: two vertices are adjacent exactly when they
do not form one of the three pairs `{(0, c), (1, c)}`. -/
theorem layerGraph_one_adj (p q : Fin 2 × Fin 3) : (layerGraph 1).Adj p q ↔ p.2 ≠ q.2 := by
  have h1 := p.1.2
  have h2 := q.1.2
  exact ⟨fun h => h.1, fun h => ⟨h, by omega, by omega⟩⟩

/-- The octahedron: three leaders for all weights, zero forcing number four. -/
theorem octahedron :
    IsLeast {m | ∃ S : Finset (Fin 2 × Fin 3),
      S.card = m ∧ ControlsAllWeights (layerGraph 1) S} 3 ∧
    IsLeast {m | ∃ Z : Finset (Fin 2 × Fin 3),
      Z.card = m ∧ IsZeroForcing (layerGraph 1) Z} 4 :=
  (gap_main 1 le_rfl).2

/-- The statement has models. -/
theorem statement_witness : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V)
    (_ : Finset V), True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, ∅, trivial⟩

/-- Positive weights exist, and zero is a value of some signed fort: both sides of the criterion
quantify over nonempty families. -/
theorem criterion_witness : (∃ w : Sym2 (Fin 3) → ℝ, ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
    0 < w e) ∧ ∃ σ : Fin 3 → SignType, IsSignedFort (⊤ : SimpleGraph (Fin 3)) σ ∧ σ 0 = 0 := by
  refine ⟨⟨fun _ => 1, fun _ _ => one_pos⟩, ![0, 1, -1], ⟨fun h => ?_, fun v hv => Or.inr ?_⟩, rfl⟩
  · exact absurd (congrFun h 1) (by decide)
  · have hv0 : v = 0 := by
      revert v
      decide
    subst hv0
    exact ⟨⟨1, by simp, rfl⟩, 2, by simp, rfl⟩

/-- The hypothesis of the gap statement has a model. -/
theorem gap_witness : ∃ (k : ℕ) (_ : 1 ≤ k), True := ⟨1, le_rfl, trivial⟩

end LaplacianSignedForts
