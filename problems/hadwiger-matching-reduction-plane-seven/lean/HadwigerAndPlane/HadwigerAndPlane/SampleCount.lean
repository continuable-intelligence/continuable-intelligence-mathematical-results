import HadwigerAndPlane.Holes

set_option autoImplicit false

/-!
# Choice by count: the first moment for the position graph

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, Proposition
prop:raw-to-graph, Section 3, display eq:pair-exception-bound) is read as literature and credited;
its probability over the uniform space `Fin m → Ω` is written here as a ratio of cardinalities of
finite sets, with no measure and no sample. The claim's Lean is not read.

* Choice by count: `exists_sample_of_card_lt` (a finite set of functions `α → β` with fewer than
  `|β| ^ |α|` elements misses some function).
* Connected matchings: `IsTouchingMatching.subset` and `exists_isTouchingMatching_card_eq` (every
  `k ≤ cm(G)` is the size of a touching matching).
* Hole form of the event: `HoleTouching`, `isTouchingMatching_holeGraph_iff` (a candidate of
  pairwise disjoint pairs is a touching matching of the position graph iff no pair is a hole and no
  two pairs have all four cross pairs holes; through `exists_adj_holeGraph_iff`).
* First moment: `exists_connectedMatchingNumber_lt_of_count` (if the sum over the candidates `C`
  of `k` disjoint pairs of the number of lists on which `C` touches is below `|Ω| ^ m`, some list
  has connected matching number below `k`), and the interface `HoleCountFamily` with
  `holeSparseFamily_of_count : HoleCountFamily → HoleSparseFamily`.

Used by: `sparseTouchingFamily_of_holes`, hence `counterexampleFamily_of_sparse`,
`not_hadwigerFromSeven_of_family` and the first conjunct of `Statement`.
-/

namespace HadwigerAndPlane

open Module

/-- Choice by count: a finite set of functions `α → β` with fewer than `|β| ^ |α|` elements misses
some function. -/
theorem exists_sample_of_card_lt {α β : Type*} [Fintype α] [Fintype β] (Bad : Finset (α → β))
    (h : Bad.card < Fintype.card β ^ Fintype.card α) : ∃ o : α → β, o ∉ Bad := by
  classical
  by_contra hne
  push Not at hne
  have hle := Finset.card_le_card (show (Finset.univ : Finset (α → β)) ⊆ Bad from
    fun o _ => hne o)
  rw [Finset.card_univ, Fintype.card_fun] at hle
  omega

/-- A subfamily of a touching matching is a touching matching. -/
theorem IsTouchingMatching.subset {V : Type} {G : SimpleGraph V} {M N : Finset (Finset V)}
    (hM : IsTouchingMatching G M) (hNM : N ⊆ M) : IsTouchingMatching G N := by
  obtain ⟨h1, h2, h3⟩ := hM
  exact ⟨fun e he => h1 e (hNM he), fun e he f hf => h2 e (hNM he) f (hNM hf),
    fun e he f hf => h3 e (hNM he) f (hNM hf)⟩

/-- On a finite vertex type every `k ≤ cm(G)` is the size of a touching matching. -/
theorem exists_isTouchingMatching_card_eq {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ connectedMatchingNumber G) :
    ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = k := by
  have := Fintype.ofFinite V
  have hmem : connectedMatchingNumber G ∈
      {n : ℕ | ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = n} :=
    Nat.sSup_mem ⟨0, ∅, ⟨by simp, by simp, by simp⟩, rfl⟩
      ⟨Fintype.card (Finset V), fun _ ⟨M', _, hn⟩ => hn ▸ Finset.card_le_univ M'⟩
  obtain ⟨M, hM, hcard⟩ := hmem
  obtain ⟨N, hNM, hN⟩ := Finset.exists_subset_card_eq (show k ≤ M.card by omega)
  exact ⟨N, hM.subset hNM, hN⟩

/-- The candidates of the first moment: families of `k` pairwise disjoint two-element sets of
positions. -/
def pairCandidates (m k : ℕ) : Finset (Finset (Finset (Fin m))) :=
  (Finset.univ.powersetCard k).filter fun C =>
    (∀ e ∈ C, e.card = 2) ∧ ∀ e ∈ C, ∀ f ∈ C, e ≠ f → Disjoint e f

section Count

variable {X V Ω : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V]
  [Module (ZMod 2) V] (a : Dual (ZMod 2) X) (T : LinearMap.BilinForm (ZMod 2) X)
  (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V)

/-- Hole form of the event "the family `C` of position pairs touches in the position graph of the
list `o`": no pair of `C` is a hole, and no two pairs of `C` have all their cross pairs holes. -/
def HoleTouching {m : ℕ} (o : Fin m → Ω) (C : Finset (Finset (Fin m))) : Prop :=
  (∀ e ∈ C, ∀ p ∈ e, ∀ q ∈ e, p ≠ q → ¬ IsHole a T U u (o p) (o q)) ∧
    ∀ e ∈ C, ∀ f ∈ C, e ≠ f → ¬ ∀ v ∈ e, ∀ w ∈ f, IsHole a T U u (o v) (o w)

open scoped Classical in
/-- The number of lists `o : Fin m → Ω` on which the family `C` touches (in hole form). -/
noncomputable def touchCount [Fintype Ω] (m : ℕ) (C : Finset (Finset (Fin m))) : ℕ :=
  (Finset.univ.filter fun o : Fin m → Ω => HoleTouching a T U u o C).card

variable {a T U u}

/-- A family of pairwise disjoint two-element sets of positions is a touching matching of the
position graph iff it touches in hole form (two disjoint pairs fail to touch iff all four cross
pairs are holes, `exists_adj_holeGraph_iff`). -/
theorem isTouchingMatching_holeGraph_iff {m : ℕ} (o : Fin m → Ω) {C : Finset (Finset (Fin m))}
    (hC2 : ∀ e ∈ C, e.card = 2) (hCd : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → Disjoint e f) :
    IsTouchingMatching (holeGraph a T U u o) C ↔ HoleTouching a T U u o C := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨fun e he p hp q hq hpq => ((h1 e he).2 hp hq hpq).2,
      fun e he f hf hef => (exists_adj_holeGraph_iff o (hCd e he f hf hef)).1 (h3 e he f hf hef)⟩
  · rintro ⟨h1, h3⟩
    exact ⟨fun e he => ⟨hC2 e he, fun p hp q hq hpq => ⟨hpq, h1 e he p hp q hq hpq⟩⟩, hCd,
      fun e he f hf hef => (exists_adj_holeGraph_iff o (hCd e he f hf hef)).2 (h3 e he f hf hef)⟩

variable (a T U u)

/-- First moment, deterministic form (preprint, Proposition prop:raw-to-graph, read as a count): if
the sum over the candidates `C` of `k` pairwise disjoint position pairs of the number of lists on
which `C` touches is below `|Ω| ^ m`, then some list has connected matching number below `k`. -/
theorem exists_connectedMatchingNumber_lt_of_count [Fintype Ω] {m k : ℕ}
    (h : ∑ C ∈ pairCandidates m k, touchCount a T U u m C < Fintype.card Ω ^ m) :
    ∃ o : Fin m → Ω, connectedMatchingNumber (holeGraph a T U u o) < k := by
  classical
  obtain ⟨o, ho⟩ := exists_sample_of_card_lt ((pairCandidates m k).biUnion fun C =>
    Finset.univ.filter fun o : Fin m → Ω => HoleTouching a T U u o C)
    (by rw [Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_biUnion_le h)
  refine ⟨o, Nat.lt_of_not_le fun hk => ho ?_⟩
  obtain ⟨M, hM, hMk⟩ := exists_isTouchingMatching_card_eq hk
  have hM' := hM
  obtain ⟨h1, h2, -⟩ := hM'
  have hC2 : ∀ e ∈ M, e.card = 2 := fun e he => (h1 e he).1
  rw [Finset.mem_biUnion]
  refine ⟨M, ?_, ?_⟩
  · rw [pairCandidates, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hMk⟩, hC2, h2⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (isTouchingMatching_holeGraph_iff o hC2 h2).1 hM⟩

end Count

/-- In count form: for every `M` there are `m ≥ max M 5` and hole data over `ZMod 2` with symmetric
`T` and a finite set `Ω` such that the first moment of touching families of `⌈m / 100⌉` disjoint
position pairs is below `|Ω| ^ m`. A proposition stated here, neither an axiom nor a hypothesis of
`Statement`. -/
def HoleCountFamily : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, max M 5 ≤ m ∧
    ∃ (X V Ω : Type) (_ : AddCommGroup X) (_ : Module (ZMod 2) X) (_ : AddCommGroup V)
      (_ : Module (ZMod 2) V) (_ : Fintype Ω) (a : Dual (ZMod 2) X)
      (T : LinearMap.BilinForm (ZMod 2) X) (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V),
      T.IsSymm ∧
        ∑ C ∈ pairCandidates m ⌈(m : ℚ) / 100⌉₊, touchCount a T U u m C < Fintype.card Ω ^ m

theorem holeSparseFamily_of_count (h : HoleCountFamily) : HoleSparseFamily := by
  intro M
  obtain ⟨m, hm, X, V, Ω, _, _, _, _, _, a, T, U, u, hT, hc⟩ := h M
  obtain ⟨o, ho⟩ := exists_connectedMatchingNumber_lt_of_count a T U u hc
  exact ⟨m, hm, X, V, Ω, _, _, _, _, a, T, U, u, o, hT, Nat.lt_ceil.1 ho⟩

theorem sparseTouchingFamily_of_count (h : HoleCountFamily) : SparseTouchingFamily :=
  sparseTouchingFamily_of_holes (holeSparseFamily_of_count h)

end HadwigerAndPlane
