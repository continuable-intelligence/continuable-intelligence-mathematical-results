import HadwigerAndPlane.FamilyReduce

set_option autoImplicit false

/-!
# Touching domination: the connected matching number at independence number two

Proved here from the definitions of `Family.lean` and mathlib alone.

* `isTouchingMatching_of_nonAdj` (fibre law): pairwise disjoint edges whose vertices avoid a
  vertex `a` and are non-adjacent to it pairwise touch, since otherwise `a` and one vertex of
  each of two of them form an independent set of size three.
* `card_le_of_fibre_bound` (touching domination): take a matching `M₀` of maximum size, whose
  unmatched vertices are pairwise non-adjacent (at most `α(G) ≤ 2` of them), and a pairwise touching
  subfamily `A ⊆ M₀` of maximum size (at most `cm(G)` members). Every member of `M₀ \ A` misses some
  `f ∈ A`, so `M₀ \ A` is covered by the fibres of `A`; if every fibre has at most `B` members, then
  `m ≤ 2 cm(G) (B + 1) + 2`.
* `card_le_two_mul_cm_mul_succ`: `α(G) ≤ 2 → m ≤ 2 cm(G) (cm(G) + 1) + 2` (the fibres are
  touching matchings by the fibre law).
* `card_le_of_commonNonNbr`: if every edge has at most `2 D + 1` common non-neighbours, then
  `m ≤ 2 cm(G) (D + 1) + 2` (a fibre is a disjoint family inside the common non-neighbourhood).
* `card_le_eight_mul_cm_add_two` (class law): at most `7` common non-neighbours on every edge
  give `m ≤ 8 cm(G) + 2`, so the inequality `8 cm(G) + 4 < m` fails on every such graph.
* `le_card_of_cm_lt` (locus law): `α(G) ≤ 2` and `8 cm(G) + 4 < m` force `37 ≤ m` and
  `4 ≤ cm(G)`.
* `not_hadwigerFromSeven_of_one` and `not_hadwigerFromSeven_of_cm`.

Used by: the first conjunct `¬ HadwigerFromSeven` of `Statement`, from one graph of the locus.
-/

namespace HadwigerAndPlane

open Finset

/-- Fibre law: at `α(G) ≤ 2`, pairwise disjoint edges whose vertices are different from `a` and
non-adjacent to `a` form a touching matching. -/
theorem isTouchingMatching_of_nonAdj {V : Type} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {a : V} {M : Finset (Finset V)}
    (hM1 : ∀ e ∈ M, e.card = 2 ∧ G.IsClique (e : Set V))
    (hM2 : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)
    (ha : ∀ e ∈ M, ∀ v ∈ e, v ≠ a ∧ ¬ G.Adj v a) : IsTouchingMatching G M := by
  classical
  have := Fintype.ofFinite V
  refine ⟨hM1, hM2, fun e he f hf hef => ?_⟩
  obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by rw [(hM1 e he).1]; norm_num)
  obtain ⟨w, hw⟩ : f.Nonempty := card_pos.1 (by rw [(hM1 f hf).1]; norm_num)
  refine ⟨v, hv, w, hw, ?_⟩
  by_contra hvw
  have hvw' : v ≠ w := fun h => disjoint_left.1 (hM2 e he f hf hef) hv (h ▸ hw)
  obtain ⟨hva, h1⟩ := ha e he v hv
  obtain ⟨hwa, h2⟩ := ha f hf w hw
  have hind : G.IsIndepSet (({a, v, w} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact h1
      | exact fun h => h1 h.symm
      | exact h2
      | exact fun h => h2 h.symm
      | exact hvw
      | exact fun h => hvw h.symm
  have hcard : ({a, v, w} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair hvw']
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hva h.symm, fun h => hwa h.symm⟩
  have := hind.card_le_indepNum
  omega

/-- Touching domination: at `α(G) ≤ 2`, if in every matching every family of members that miss a
given member `f` (disjoint from `f`, no edge to `f`) has at most `B` members, then
`m ≤ 2 cm(G) (B + 1) + 2`. -/
theorem card_le_of_fibre_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) (B : ℕ)
    (hB : ∀ M : Finset (Finset V), (∀ e ∈ M, e.card = 2 ∧ G.IsClique (e : Set V)) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → ∀ f ∈ M, ∀ S ⊆ M,
      (∀ e ∈ S, e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w) → S.card ≤ B) :
    Fintype.card V ≤ 2 * connectedMatchingNumber G * (B + 1) + 2 := by
  classical
  -- a matching of maximum size
  set P := (univ : Finset (Finset (Finset V))).filter (fun M : Finset (Finset V) =>
    (∀ e ∈ M, e.card = 2 ∧ G.IsClique (e : Set V)) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)) with hP
  obtain ⟨M0, hM0P, hM0max⟩ := P.exists_max_image card ⟨∅, by simp [hP]⟩
  obtain ⟨hM1, hM2⟩ := (mem_filter.1 hM0P).2
  -- its unmatched vertices are pairwise non-adjacent
  set U := (univ : Finset V).filter (fun v => ∀ e ∈ M0, v ∉ e) with hU
  have hUind : G.IsIndepSet (U : Set V) := by
    intro v hv0 w hw0 hvw hadj
    have hv : ∀ e ∈ M0, v ∉ e := by simpa [hU] using hv0
    have hw : ∀ e ∈ M0, w ∉ e := by simpa [hU] using hw0
    have hnot : ({v, w} : Finset V) ∉ M0 := fun h => hv _ h (mem_insert_self v {w})
    have hmem : insert {v, w} M0 ∈ P := by
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · exact ⟨card_pair hvw, by rw [coe_pair]; exact SimpleGraph.isClique_pair.2 fun _ => hadj⟩
        · exact hM1 e he
      · have hfar : ∀ f ∈ M0, Disjoint ({v, w} : Finset V) f := fun f hf =>
          disjoint_left.2 fun x hx hxf => by
            rcases mem_insert.1 hx with rfl | hx
            · exact hv f hf hxf
            · rw [mem_singleton] at hx
              subst hx
              exact hw f hf hxf
        intro e he f hf hef
        rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
        · exact absurd rfl hef
        · exact hfar f hf
        · exact (hfar e he).symm
        · exact hM2 e he f hf hef
    have := hM0max _ hmem
    rw [card_insert_of_notMem hnot] at this
    omega
  have hUcard : U.card ≤ 2 := (hUind.card_le_indepNum).trans hα
  -- the vertices are covered by the matching and the unmatched set
  have hcover : Fintype.card V ≤ 2 * M0.card + U.card := by
    have hsub : (univ : Finset V) ⊆ M0.biUnion id ∪ U := by
      intro v _
      by_cases h : ∃ e ∈ M0, v ∈ e
      · obtain ⟨e, he, hve⟩ := h
        exact mem_union_left _ (mem_biUnion.2 ⟨e, he, hve⟩)
      · push Not at h
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (M0.biUnion id) U
    have h3 : (M0.biUnion id).card ≤ ∑ e ∈ M0, (id e).card := card_biUnion_le
    have htwo : ∀ e ∈ M0, (id e).card = 2 := fun e he => (hM1 e he).1
    have h4 : ∑ e ∈ M0, (id e).card = 2 * M0.card := by
      rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]
    rw [card_univ] at h1
    omega
  -- a pairwise touching subfamily of maximum size
  set Q := M0.powerset.filter (fun A : Finset (Finset V) =>
    ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∃ v ∈ e, ∃ w ∈ f, G.Adj v w) with hQ
  obtain ⟨A, hAQ, hAmax⟩ := Q.exists_max_image card ⟨∅, by simp [hQ]⟩
  have hAsub : A ⊆ M0 := mem_powerset.1 (mem_filter.1 hAQ).1
  have hAt := (mem_filter.1 hAQ).2
  have hAcm : A.card ≤ connectedMatchingNumber G :=
    card_le_connectedMatchingNumber ⟨fun e he => hM1 e (hAsub he),
      fun e he f hf => hM2 e (hAsub he) f (hAsub hf), hAt⟩
  -- every member outside it misses one of its members
  have hdom : M0 \ A ⊆ A.biUnion (fun f =>
      M0.filter fun e => e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w) := by
    intro e he
    obtain ⟨heM, heA⟩ := mem_sdiff.1 he
    by_contra hcon
    have hall : ∀ f ∈ A, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w := by
      intro f hf
      by_contra hno
      push Not at hno
      exact hcon (mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨heM, fun h => heA (h ▸ hf), hno⟩⟩)
    have hmem : insert e A ∈ Q := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset heM hAsub), ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.1 hx with hxe | hxA <;> rcases mem_insert.1 hy with hye | hyA
      · exact absurd (hxe.trans hye.symm) hxy
      · subst hxe
        exact hall y hyA
      · subst hye
        obtain ⟨v, hv, w, hw, h⟩ := hall x hxA
        exact ⟨w, hw, v, hv, h.symm⟩
      · exact hAt x hxA y hyA hxy
    have := hAmax _ hmem
    rw [card_insert_of_notMem heA] at this
    omega
  have hrest : (M0 \ A).card ≤ A.card * B := by
    calc (M0 \ A).card
        ≤ (A.biUnion (fun f =>
            M0.filter fun e => e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w)).card := card_le_card hdom
      _ ≤ ∑ f ∈ A, (M0.filter fun e => e ≠ f ∧ ∀ v ∈ e, ∀ w ∈ f, ¬ G.Adj v w).card :=
          card_biUnion_le
      _ ≤ ∑ _f ∈ A, B := sum_le_sum fun f hf => hB M0 hM1 hM2 f (hAsub hf) _
          (filter_subset _ _) fun e he => (mem_filter.1 he).2
      _ = A.card * B := by rw [sum_const, smul_eq_mul]
  have hM0 : M0.card = A.card + (M0 \ A).card := by
    rw [card_sdiff_of_subset hAsub]
    have := card_le_card hAsub
    omega
  have hmul : A.card * (B + 1) ≤ connectedMatchingNumber G * (B + 1) :=
    Nat.mul_le_mul_right _ hAcm
  have hexp : A.card * (B + 1) = A.card * B + A.card := by ring
  have hassoc : 2 * connectedMatchingNumber G * (B + 1) =
      2 * (connectedMatchingNumber G * (B + 1)) := mul_assoc _ _ _
  rw [hassoc]
  generalize connectedMatchingNumber G * (B + 1) = X at hmul
  generalize A.card * B = Y at hexp hrest
  omega

/-- At `α(G) ≤ 2`: `m ≤ 2 cm(G) (cm(G) + 1) + 2`. -/
theorem card_le_two_mul_cm_mul_succ {V : Type} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) :
    Fintype.card V ≤ 2 * connectedMatchingNumber G * (connectedMatchingNumber G + 1) + 2 := by
  classical
  refine card_le_of_fibre_bound hα _ fun M hM1 hM2 f hf S hSM hS => ?_
  obtain ⟨a, ha⟩ : f.Nonempty := card_pos.1 (by rw [(hM1 f hf).1]; norm_num)
  apply card_le_connectedMatchingNumber
  refine isTouchingMatching_of_nonAdj hα (a := a) (fun e he => hM1 e (hSM he))
    (fun e he e' he' => hM2 e (hSM he) e' (hSM he')) ?_
  intro e he v hv
  obtain ⟨hef, hno⟩ := hS e he
  refine ⟨fun h => ?_, hno v hv a ha⟩
  subst h
  exact disjoint_left.1 (hM2 e (hSM he) f hf hef) hv ha

/-- At `α(G) ≤ 2`, if every edge has at most `2 D + 1` common non-neighbours, then
`m ≤ 2 cm(G) (D + 1) + 2`. -/
theorem card_le_of_commonNonNbr {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hα : G.indepNum ≤ 2) (D : ℕ)
    (hD : ∀ a b, G.Adj a b → ((univ : Finset V).filter fun v => ¬ G.Adj a v ∧ ¬ G.Adj b v).card ≤
      2 * D + 1) :
    Fintype.card V ≤ 2 * connectedMatchingNumber G * (D + 1) + 2 := by
  classical
  refine card_le_of_fibre_bound hα _ fun M hM1 hM2 f hf S hSM hS => ?_
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hM1 f hf).1
  have hadj : G.Adj a b := (hM1 _ hf).2 (by simp) (by simp) hab
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint id := fun e he e' he' hee' =>
    hM2 e (hSM he) e' (hSM he') hee'
  have htwo : ∀ e ∈ S, (id e).card = 2 := fun e he => (hM1 e (hSM he)).1
  have hcardU : (S.biUnion id).card = 2 * S.card := by
    rw [card_biUnion hdisj, sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]
  have hle : (S.biUnion id).card ≤ 2 * D + 1 := by
    refine le_trans (card_le_card ?_) (hD a b hadj)
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
    have hno := (hS e he).2
    exact mem_filter.2 ⟨mem_univ _, fun h => hno v hve a (by simp) h.symm,
      fun h => hno v hve b (by simp) h.symm⟩
  omega

/-- Class law: at `α(G) ≤ 2`, at most `7` common non-neighbours on every edge give
`m ≤ 8 cm(G) + 2`; the inequality `8 cm(G) + 4 < m` fails on every such graph. -/
theorem card_le_eight_mul_cm_add_two {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hα : G.indepNum ≤ 2)
    (h7 : ∀ a b, G.Adj a b →
      ((univ : Finset V).filter fun v => ¬ G.Adj a v ∧ ¬ G.Adj b v).card ≤ 7) :
    Fintype.card V ≤ 8 * connectedMatchingNumber G + 2 := by
  have := card_le_of_commonNonNbr hα 3 h7
  omega

/-- Locus law: `α(G) ≤ 2` and `8 cm(G) + 4 < m` force `37 ≤ m` and `4 ≤ cm(G)`. -/
theorem le_card_of_cm_lt {V : Type} [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (h : 8 * connectedMatchingNumber G + 4 < Fintype.card V) :
    37 ≤ Fintype.card V ∧ 4 ≤ connectedMatchingNumber G := by
  have hb := card_le_two_mul_cm_mul_succ hα
  have hassoc : 2 * connectedMatchingNumber G * (connectedMatchingNumber G + 1) =
      2 * (connectedMatchingNumber G * (connectedMatchingNumber G + 1)) := mul_assoc _ _ _
  rw [hassoc] at hb
  generalize connectedMatchingNumber G = c at h hb
  generalize Fintype.card V = m at h hb
  have hc : 4 ≤ c := by
    by_contra hc
    have h3 : c * (c + 1) ≤ 3 * (c + 1) := Nat.mul_le_mul_right _ (by omega)
    have hc1 : c ≤ 1 := by omega
    have h2 : c * (c + 1) ≤ c * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  exact ⟨by omega, hc⟩

/-- One graph on `m ≥ 13` vertices with `α(G) ≤ 2` and `8 cm(G) + 4 < m` refutes
`HadwigerFromSeven` at `t = χ(G)`. -/
theorem not_hadwigerFromSeven_of_one {m : ℕ} (h13 : 13 ≤ m) (G : SimpleGraph (Fin m))
    (hα : G.indepNum ≤ 2) (hcm : 8 * connectedMatchingNumber G + 4 < m) :
    ¬ HadwigerFromSeven := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  have hchi : G.chromaticNumber = ↑(G.chromaticNumber.toNat) := (ENat.natCast_toNat hne).symm
  have hcol := G.colorable_chromaticNumber_of_fintype
  generalize G.chromaticNumber.toNat = k at hchi hcol
  have h2k : m ≤ 2 * k := by simpa using card_le_two_mul_of_colorable hα hcol
  have hbdd : BddAbove {t : ℕ | HasCliqueMinor G t} :=
    ⟨Fintype.card (Fin m), fun _ ht => le_card_of_hasCliqueMinor ht⟩
  have hmin : HasCliqueMinor G (hadwigerNumber G) :=
    Nat.sSup_mem ⟨0, hasCliqueMinor_zero G⟩ hbdd
  have h3 := three_mul_le_of_hasCliqueMinor hmin
  rw [Fintype.card_fin] at h3
  have hhk : hadwigerNumber G < k := by omega
  exact not_hadwigerFromSeven_of_graph G k (by omega) hhk hchi

/-- Without the hypothesis `13 ≤ m`: the locus law supplies `37 ≤ m`. -/
theorem not_hadwigerFromSeven_of_cm {m : ℕ} (G : SimpleGraph (Fin m)) (hα : G.indepNum ≤ 2)
    (hcm : 8 * connectedMatchingNumber G + 4 < m) : ¬ HadwigerFromSeven := by
  have h37 := (le_card_of_cm_lt hα (by rwa [Fintype.card_fin])).1
  rw [Fintype.card_fin] at h37
  exact not_hadwigerFromSeven_of_one (by omega) G hα hcm

end HadwigerAndPlane
