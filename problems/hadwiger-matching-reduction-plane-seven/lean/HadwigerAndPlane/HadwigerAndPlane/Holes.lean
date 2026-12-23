import HadwigerAndPlane.FamilyReduce

set_option autoImplicit false

/-!
# Holes: the parity mechanism and the reduction of independence number two to triangle-freeness

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, section 2,
Definition def:hole, Lemma lem:hole-triangle-free and display eq:sample-independence) is read as
literature and credited; the definitions and proofs here are written from mathlib
alone, and the Lean code of the claim is not used.

* Reduction: `indepNum_le_two_iff_cliqueFree_compl` (`α(G) ≤ 2` iff the complement of `G` has no
  triangle), `isTouchingMatching_compl_iff` (two disjoint edges of `Hᶜ` fail to touch iff all cross
  pairs are edges of `H`) and `sparseTouchingFamily_iff`.
* Parity: `IsHole` and `isHole_parity`. The hole relation is symmetric for all data, has no loops
  when every `U i` is injective, and has no triangle when `T` is symmetric. The triangle law needs
  neither injectivity nor distinct elements: the six evaluated identities sum to `0 = 1` in
  `ZMod 2`.
* Positions (eq:sample-independence): for every list `o : Fin m → Ω` the position graph
  `holeGraph a T U u o` has independence number at most two (`indepNum_holeGraph_le_two`), and
  two disjoint position pairs fail to touch iff all cross pairs are holes
  (`exists_adj_holeGraph_iff`).
* Interface: `HoleSparseFamily` and
  `sparseTouchingFamily_of_holes : HoleSparseFamily → SparseTouchingFamily`.

Used by: `counterexampleFamily_of_sparse`, hence `not_hadwigerFromSeven_of_family` and the first
conjunct of `Statement`.
-/

namespace HadwigerAndPlane

open Module

section Reduction

variable {V : Type}

/-- On a finite vertex type, `α(G) ≤ 2` iff the complement of `G` has no triangle. -/
theorem indepNum_le_two_iff_cliqueFree_compl [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ 2 ↔ Gᶜ.CliqueFree 3 := by
  constructor
  · intro h s hs
    rw [SimpleGraph.isNClique_compl] at hs
    have := hs.isIndepSet.card_le_indepNum
    rw [hs.card_eq] at this
    omega
  · intro h
    by_contra hlt
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ s.card by rw [hs.card_eq]; omega)
    refine h t ?_
    rw [SimpleGraph.isNClique_compl]
    exact ⟨Set.Pairwise.mono (Finset.coe_subset.2 hts) hs.isIndepSet, htc⟩

/-- Two disjoint vertex sets are joined by an edge of `Hᶜ` iff not every cross pair is an edge of
`H`. For two edges this is the touching condition in hole form. -/
theorem exists_adj_compl_iff {H : SimpleGraph V} {e f : Finset V} (hef : Disjoint e f) :
    (∃ v ∈ e, ∃ w ∈ f, Hᶜ.Adj v w) ↔ ¬ ∀ v ∈ e, ∀ w ∈ f, H.Adj v w := by
  constructor
  · rintro ⟨v, hv, w, hw, hvw⟩ hall
    exact ((SimpleGraph.compl_adj H v w).1 hvw).2 (hall v hv w hw)
  · intro h
    push Not at h
    obtain ⟨v, hv, w, hw, hvw⟩ := h
    refine ⟨v, hv, w, hw, (SimpleGraph.compl_adj H v w).2 ⟨?_, hvw⟩⟩
    rintro rfl
    exact Finset.disjoint_left.1 hef hv hw

/-- Touching matchings of `Hᶜ` in hole form: pairwise disjoint independent pairs of `H`, no two
of which have all their cross pairs in `H`. -/
theorem isTouchingMatching_compl_iff {H : SimpleGraph V} {M : Finset (Finset V)} :
    IsTouchingMatching Hᶜ M ↔
      (∀ e ∈ M, e.card = 2 ∧ H.IsIndepSet (e : Set V)) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∀ v ∈ e, ∀ w ∈ f, H.Adj v w) := by
  unfold IsTouchingMatching
  simp only [SimpleGraph.isClique_compl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun e he f hf hne =>
      (exists_adj_compl_iff (h2 e he f hf hne)).1 (h3 e he f hf hne)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun e he f hf hne =>
      (exists_adj_compl_iff (h2 e he f hf hne)).2 (h3 e he f hf hne)⟩

/-- With `H := Gᶜ`: arbitrarily large triangle-free graphs whose complements have connected matching
number below one hundredth of the number of vertices. -/
theorem sparseTouchingFamily_iff : SparseTouchingFamily ↔
    ∀ M : ℕ, ∃ m : ℕ, max M 5 ≤ m ∧ ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧
      (connectedMatchingNumber Hᶜ : ℚ) < (m : ℚ) / 100 := by
  constructor
  · intro h M
    obtain ⟨m, hm, G, hα, hcm⟩ := h M
    exact ⟨m, hm, Gᶜ, (indepNum_le_two_iff_cliqueFree_compl G).1 hα, by rwa [compl_compl]⟩
  · intro h M
    obtain ⟨m, hm, H, hH, hcm⟩ := h M
    exact ⟨m, hm, Hᶜ, (indepNum_le_two_iff_cliqueFree_compl Hᶜ).2 (by rwa [compl_compl]), hcm⟩

end Reduction

section Holes

variable {X V Ω : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V]
  [Module (ZMod 2) V]

/-- Holes of the parity mechanism (preprint, Definition def:hole): `i` and `j` have a hole between
them when there are `λ_i, λ_j` with `U i λ_i = U j λ_j`, `u j ∘ U i = a + T(λ_i, ·)`,
`u i ∘ U j = a + T(λ_j, ·)` and `a λ_i + a λ_j = 1`. -/
def IsHole (a : Dual (ZMod 2) X) (T : LinearMap.BilinForm (ZMod 2) X)
    (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V) (i j : Ω) : Prop :=
  ∃ li lj : X, U i li = U j lj ∧ (u j) ∘ₗ (U i) = a + T li ∧ (u i) ∘ₗ (U j) = a + T lj ∧
    a li + a lj = 1

variable {a : Dual (ZMod 2) X} {T : LinearMap.BilinForm (ZMod 2) X}
  {U : Ω → X →ₗ[ZMod 2] V} {u : Ω → Dual (ZMod 2) V}

/-- The hole relation is symmetric (the witnesses are interchanged). -/
theorem isHole_symm {i j : Ω} (h : IsHole a T U u i j) : IsHole a T U u j i := by
  obtain ⟨li, lj, hs, hi, hj, ha⟩ := h
  exact ⟨lj, li, hs.symm, hj, hi, by rw [add_comm]; exact ha⟩

/-- No loops: an injective `U i` forces `λ_i = λ_j`, and `a λ + a λ = 0 ≠ 1` in `ZMod 2`. -/
theorem not_isHole_self {i : Ω} (hU : Function.Injective (U i)) : ¬ IsHole a T U u i i := by
  rintro ⟨li, lj, hs, -, -, ha⟩
  rw [hU hs, CharTwo.add_self_eq_zero] at ha
  exact zero_ne_one ha

/-- No triangle (preprint, Lemma lem:hole-triangle-free): evaluate the identity of each ordered pair
at the witness of the third vertex and sum the six results. The left sides cancel in pairs by the
sharing equations, the bilinear terms in pairs by the symmetry of `T`, and the rest is
`1 + 1 + 1 = 1`. Neither injectivity nor distinctness of `i, j, k` is used. -/
theorem isHole_triangle (hT : T.IsSymm) {i j k : Ω} (hij : IsHole a T U u i j)
    (hjk : IsHole a T U u j k) (hik : IsHole a T U u i k) : False := by
  obtain ⟨xij, xji, sij, fij, fji, aij⟩ := hij
  obtain ⟨xjk, xkj, sjk, fjk, fkj, ajk⟩ := hjk
  obtain ⟨xik, xki, sik, fik, fki, aik⟩ := hik
  have e1 := LinearMap.congr_fun fij xik
  have e2 := LinearMap.congr_fun fik xij
  have e3 := LinearMap.congr_fun fji xjk
  have e4 := LinearMap.congr_fun fjk xji
  have e5 := LinearMap.congr_fun fki xkj
  have e6 := LinearMap.congr_fun fkj xki
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at e1 e2 e3 e4 e5 e6
  rw [sik] at e1
  rw [sij] at e2
  rw [sjk] at e3
  have E16 := e1.symm.trans e6
  have E24 := e2.symm.trans e4
  have E35 := e3.symm.trans e5
  have S1 := hT.eq xij xik
  have S2 := hT.eq xji xjk
  have S3 := hT.eq xki xkj
  have c2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  have h10 : (1 : ZMod 2) = 0 := by
    linear_combination -(E16 + E24 + E35 - S2 + S1 + S3 + aij + ajk + aik) +
      (a xik + a xij + a xjk + T xij xik - T xkj xki - 1) * c2
  exact one_ne_zero h10

/-- Parity lemma (preprint, Lemma lem:hole-triangle-free): for a symmetric `T` and injective `U i`
the hole relation is symmetric, has no loops and has no triangle. -/
theorem isHole_parity (hT : T.IsSymm) (hU : ∀ i, Function.Injective (U i)) :
    (∀ i j, IsHole a T U u i j → IsHole a T U u j i) ∧ (∀ i, ¬ IsHole a T U u i i) ∧
      (∀ i j k, IsHole a T U u i j → IsHole a T U u j k → IsHole a T U u i k → False) :=
  ⟨fun _ _ => isHole_symm, fun i => not_isHole_self (hU i),
    fun _ _ _ => isHole_triangle hT⟩

variable (a T U u)

/-- The position graph of a list `o` (preprint, display eq:sample-independence): two distinct
positions are adjacent when their elements have no hole. -/
def holeGraph {m : ℕ} (o : Fin m → Ω) : SimpleGraph (Fin m) where
  Adj p q := p ≠ q ∧ ¬ IsHole a T U u (o p) (o q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (isHole_symm h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {a T U u}

/-- Non-adjacent distinct positions of the position graph are exactly the holes. -/
theorem compl_holeGraph_adj {m : ℕ} (o : Fin m → Ω) (p q : Fin m) :
    (holeGraph a T U u o)ᶜ.Adj p q ↔ p ≠ q ∧ IsHole a T U u (o p) (o q) := by
  rw [SimpleGraph.compl_adj]
  change p ≠ q ∧ ¬ (p ≠ q ∧ ¬ IsHole a T U u (o p) (o q)) ↔ _
  constructor
  · rintro ⟨hpq, h⟩
    exact ⟨hpq, by_contra fun hh => h ⟨hpq, hh⟩⟩
  · rintro ⟨hpq, h⟩
    exact ⟨hpq, fun hh => hh.2 h⟩

/-- The complement of the position graph has no triangle. -/
theorem cliqueFree_compl_holeGraph (hT : T.IsSymm) {m : ℕ} (o : Fin m → Ω) :
    (holeGraph a T U u o)ᶜ.CliqueFree 3 := by
  intro s hs
  obtain ⟨p, q, r, hpq, hpr, hqr, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact isHole_triangle hT ((compl_holeGraph_adj o p q).1 hpq).2
    ((compl_holeGraph_adj o q r).1 hqr).2 ((compl_holeGraph_adj o p r).1 hpr).2

/-- eq:sample-independence: for every list `o` the position graph has independence number at
most two. -/
theorem indepNum_holeGraph_le_two (hT : T.IsSymm) {m : ℕ} (o : Fin m → Ω) :
    (holeGraph a T U u o).indepNum ≤ 2 :=
  (indepNum_le_two_iff_cliqueFree_compl _).2 (cliqueFree_compl_holeGraph hT o)

/-- Two disjoint sets of positions are joined by an edge of the position graph iff not every
cross pair is a hole; for two edges: they fail to touch iff all four cross pairs are holes. -/
theorem exists_adj_holeGraph_iff {m : ℕ} (o : Fin m → Ω) {e f : Finset (Fin m)}
    (hef : Disjoint e f) :
    (∃ v ∈ e, ∃ w ∈ f, (holeGraph a T U u o).Adj v w) ↔
      ¬ ∀ v ∈ e, ∀ w ∈ f, IsHole a T U u (o v) (o w) := by
  constructor
  · rintro ⟨v, hv, w, hw, hvw⟩ hall
    exact hvw.2 (hall v hv w hw)
  · intro h
    push Not at h
    obtain ⟨v, hv, w, hw, hvw⟩ := h
    refine ⟨v, hv, w, hw, ?_, hvw⟩
    rintro rfl
    exact Finset.disjoint_left.1 hef hv hw

end Holes

/-- In hole form: for every `M` a list of `m ≥ max M 5` elements carrying hole data over `ZMod 2`
with symmetric `T` whose position graph has connected matching number below `m / 100`. A proposition
stated here, neither an axiom nor a hypothesis of `Statement`. -/
def HoleSparseFamily : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, max M 5 ≤ m ∧
    ∃ (X V Ω : Type) (_ : AddCommGroup X) (_ : Module (ZMod 2) X) (_ : AddCommGroup V)
      (_ : Module (ZMod 2) V) (a : Dual (ZMod 2) X) (T : LinearMap.BilinForm (ZMod 2) X)
      (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V) (o : Fin m → Ω),
      T.IsSymm ∧ (connectedMatchingNumber (holeGraph a T U u o) : ℚ) < (m : ℚ) / 100

theorem sparseTouchingFamily_of_holes (h : HoleSparseFamily) : SparseTouchingFamily := by
  intro M
  obtain ⟨m, hm, X, V, Ω, _, _, _, _, a, T, U, u, o, hT, hcm⟩ := h M
  exact ⟨m, hm, holeGraph a T U u o, indepNum_holeGraph_le_two hT o, hcm⟩

/-- Regression instance (a fixed example, not evidence): the side conditions of `isHole_parity`
are satisfiable (`T = 0`, `U i = id`), and the hole relation is not empty: on
`X = V = ZMod 2 × ZMod 2` with `a = fst`, `T = 0`, `U 0 = id`, `U 1 = swap`, `u 0 = snd`,
`u 1 = fst`, the elements `0` and `1` have a hole with witnesses `(1, 0)` and `(0, 1)`. -/
theorem isHole_parity_hyps_and_hole :
    (0 : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2)).IsSymm ∧
      (∀ i : Fin 2, Function.Injective
        (![LinearMap.id, (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap] i)) ∧
      IsHole (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) 0
        ![LinearMap.id, (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap]
        ![LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2), LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)]
        0 1 := by
  refine ⟨⟨fun _ _ => rfl⟩, ?_, (1, 0), (0, 1), ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Function.injective_id
    · exact (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).injective
  · simp
  · ext <;> simp
  · ext <;> simp
  · simp

end HadwigerAndPlane
