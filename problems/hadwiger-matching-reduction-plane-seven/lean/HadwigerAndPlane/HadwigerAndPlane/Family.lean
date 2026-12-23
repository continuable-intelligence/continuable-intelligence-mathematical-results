import HadwigerAndPlane.Sanity

set_option autoImplicit false

/-!
# The counterexample family and the first conjunct of `Statement`

`CounterexampleFamily` is our own statement of the family of finite graphs with independence number
at most two and few colours below their chromatic number that is claimed with Lean by OpenAI
("A counterexample to Hadwiger's conjecture", 23 September 2026, openai/math, comparator
`exists_counterexamples` of `lean/ComparatorChallenges/HadwigerCounterexample.lean`). The
definitions here are written here (the clique minor is `HasCliqueMinor` of `Statement`);
the claim is credited, its Lean is not built, imported or run, and `CounterexampleFamily` is a
proposition stated here, neither an axiom nor a hypothesis of `Statement`.

`not_hadwigerFromSeven_of_family` proves `CounterexampleFamily → ¬ HadwigerFromSeven` from the
definitions and mathlib alone: at `M = 14` the graph has `m ≥ 14` vertices and chromatic number
`k ≥ m / 2 ≥ 7` with `h(G) < k`, so it has no `K_k` minor and is not `(k - 1)`-colourable. Used by:
the first conjunct `¬ HadwigerFromSeven` of `Statement`.
-/

namespace HadwigerAndPlane

/-- The Hadwiger number of `G`: the largest `t` such that `G` has a `K_t` minor (on a finite
vertex type the set of such `t` is bounded by the number of vertices, `le_hadwigerNumber`). -/
noncomputable def hadwigerNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | HasCliqueMinor G t}

/-- A touching (connected) matching of `G`: a family of edges of `G`, pairwise disjoint, with an
edge of `G` between any two of them. -/
def IsTouchingMatching {V : Type} (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ G.IsClique (e : Set V)) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∃ v ∈ e, ∃ w ∈ f, G.Adj v w)

/-- The connected matching number of `G`: the largest size of a touching matching. -/
noncomputable def connectedMatchingNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = n}

/-- The counterexample family: for every `M` there is a graph on `m ≥ max M 5` vertices with
independence number at most two, connected matching number below `m / 100`, Hadwiger number
below `26 m / 75 + 2 / 3`, `26 m / 75 + 2 / 3 < m / 2 ≤ χ(G)`, Hadwiger number below the
chromatic number, and finite chromatic number.

Conjuncts used by `not_hadwigerFromSeven_of_family` (at `M = 14`): `max M 5 ≤ m`,
`m / 2 ≤ χ(G)`, `h(G) < χ(G)` and `χ(G) = ↑(χ(G).toNat)`. Not used for `¬ HadwigerFromSeven`:
`α(G) ≤ 2`, the bound on the connected matching number, `h(G) < 26 m / 75 + 2 / 3`,
`26 m / 75 + 2 / 3 < m / 2` and `χ(G) ≠ ⊤` (they belong to the claimed construction and its
quantitative form). -/
def CounterexampleFamily : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, max M 5 ≤ m ∧
    ∃ G : SimpleGraph (Fin m), G.indepNum ≤ 2 ∧
      (connectedMatchingNumber G : ℚ) < (m : ℚ) / 100 ∧
      (hadwigerNumber G : ℚ) < 26 * (m : ℚ) / 75 + 2 / 3 ∧
      26 * (m : ℚ) / 75 + 2 / 3 < (m : ℚ) / 2 ∧
      (m : ℚ) / 2 ≤ (G.chromaticNumber.toNat : ℚ) ∧
      hadwigerNumber G < G.chromaticNumber.toNat ∧
      G.chromaticNumber ≠ ⊤ ∧
      G.chromaticNumber = ↑(G.chromaticNumber.toNat)

/-- On a finite vertex type every `t` with a `K_t` minor is at most the Hadwiger number. -/
theorem le_hadwigerNumber {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasCliqueMinor G t) : t ≤ hadwigerNumber G := by
  have := Fintype.ofFinite V
  exact le_csSup ⟨Fintype.card V, fun _ hs => le_card_of_hasCliqueMinor hs⟩ h

/-- A finite graph `G` and `k ≥ 7` with `h(G) < k` and `χ(G) = k` refute `HadwigerFromSeven`
at `t = k`: no `K_k` minor, and not `(k - 1)`-colourable. -/
theorem not_hadwigerFromSeven_of_graph {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hk : 7 ≤ k) (hh : hadwigerNumber G < k) (hchi : G.chromaticNumber = k) :
    ¬ HadwigerFromSeven := by
  intro hA
  have := Fintype.ofFinite V
  have hnot : ¬ HasCliqueMinor G k := fun hG => absurd (le_hadwigerNumber hG) (not_le.mpr hh)
  have hle := (hA k hk V G hnot).chromaticNumber_le
  rw [hchi] at hle
  have : k ≤ k - 1 := by exact_mod_cast hle
  omega

/-- The counterexample family refutes Hadwiger's conjecture for `t ≥ 7`. -/
theorem not_hadwigerFromSeven_of_family (h : CounterexampleFamily) : ¬ HadwigerFromSeven := by
  obtain ⟨m, hm, G, -, -, -, -, hk, hh, -, hchi⟩ := h 14
  generalize G.chromaticNumber.toNat = k at hk hh hchi
  have hm14 : (14 : ℚ) ≤ m := by exact_mod_cast le_trans (le_max_left 14 5) hm
  have hk7 : 7 ≤ k := by
    have : (7 : ℚ) ≤ k := by linarith
    exact_mod_cast this
  exact not_hadwigerFromSeven_of_graph G k hk7 hh hchi

end HadwigerAndPlane
