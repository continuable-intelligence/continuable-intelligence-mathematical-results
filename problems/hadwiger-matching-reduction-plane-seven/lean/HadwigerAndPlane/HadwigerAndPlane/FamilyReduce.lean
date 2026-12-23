import HadwigerAndPlane.Family

set_option autoImplicit false

/-!
# The counterexample family from a sparse connected-matching family

`SparseTouchingFamily` is the graph-theoretic core of the claimed construction (OpenAI, "A
counterexample to Hadwiger's conjecture", 23 September 2026, main theorem of its introduction,
read as literature): for every `M` there is a graph on `m ≥ max M 5` vertices with independence
number at most two and connected matching number below `m / 100`.
`counterexampleFamily_of_sparse` derives `CounterexampleFamily` from it by two finite lemmas
proved here:

* `three_mul_le_of_hasCliqueMinor`: a `K_h` minor of a graph on `m` vertices gives
  `3 h ≤ m + 4 cm(G) + 2` (singleton branch sets are paired into edges, two-vertex branch sets are
  edges, and every branch set has at least one vertex).
* `card_le_two_mul_of_colorable`: `α(G) ≤ 2` and a `k`-colouring give `m ≤ 2 k`.

Used by: `not_hadwigerFromSeven_of_family`, hence the first conjunct of `Statement`.
-/

namespace HadwigerAndPlane

/-- The core of the claimed construction: arbitrarily large graphs with independence number at most
two and connected matching number below one hundredth of the number of vertices. -/
def SparseTouchingFamily : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, max M 5 ≤ m ∧
    ∃ G : SimpleGraph (Fin m), G.indepNum ≤ 2 ∧
      (connectedMatchingNumber G : ℚ) < (m : ℚ) / 100

/-- A touching matching has at most `cm(G)` edges. -/
theorem card_le_connectedMatchingNumber {V : Type} [Finite V] {G : SimpleGraph V}
    {M : Finset (Finset V)} (hM : IsTouchingMatching G M) : M.card ≤ connectedMatchingNumber G := by
  have := Fintype.ofFinite V
  exact le_csSup ⟨Fintype.card (Finset V), fun _ ⟨M', _, hn⟩ => hn ▸ Finset.card_le_univ M'⟩
    ⟨M, hM, rfl⟩

/-- An indexed family of pairwise disjoint, pairwise touching two-vertex cliques gives a touching
matching of the same size. -/
theorem card_le_connectedMatchingNumber_of_family {V ι : Type} [Finite V]
    {G : SimpleGraph V} (J : Finset ι) (F : ι → Finset V)
    (hcard : ∀ j ∈ J, (F j).card = 2) (hcl : ∀ j ∈ J, G.IsClique (F j : Set V))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j))
    (htouch : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ v ∈ F i, ∃ w ∈ F j, G.Adj v w) :
    J.card ≤ connectedMatchingNumber G := by
  classical
  have hinj : Set.InjOn F J := by
    intro i hi j hj hij
    by_contra hne
    have hd := hdisj i hi j hj hne
    rw [hij, disjoint_self] at hd
    have := hcard j hj
    rw [hd] at this
    simp at this
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_connectedMatchingNumber ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    exact ⟨hcard j hj, hcl j hj⟩
  · intro e he f hf hef
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
    exact hdisj i hi j hj fun h => hef (h ▸ rfl)
  · intro e he f hf hef
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
    exact htouch i hi j hj fun h => hef (h ▸ rfl)

/-- A two-vertex set inducing a connected subgraph is an edge. -/
theorem adj_of_induce_connected {V : Type} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hsub : ∀ x ∈ S, x = a ∨ x = b) :
    G.Adj a b := by
  obtain ⟨p⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ c _ hac _ =>
    have hac' : G.Adj a c.1 := hac
    rcases hsub c.1 c.2 with h | h
    · exact absurd h.symm (G.ne_of_adj hac')
    · exact h ▸ hac'

/-- A `K_h` minor gives `3 h ≤ m + 4 cm(G) + 2`. -/
theorem three_mul_le_of_hasCliqueMinor {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}
    (hG : HasCliqueMinor G h) : 3 * h ≤ Fintype.card V + 4 * connectedMatchingNumber G + 2 := by
  classical
  obtain ⟨B, hc, hd, ha⟩ := hG
  set T : Fin h → Finset V := fun i => Finset.univ.filter (· ∈ B i) with hT
  have hmemT : ∀ i v, v ∈ T i ↔ v ∈ B i := fun i v => by simp [hT]
  have hTne : ∀ i, (T i).Nonempty := fun i => by
    obtain ⟨⟨v, hv⟩⟩ := (hc i).nonempty
    exact ⟨v, (hmemT i v).2 hv⟩
  have hTd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := fun i j hij =>
    Finset.disjoint_left.2 fun _ hi hj =>
      Set.disjoint_left.1 (hd i j hij) ((hmemT _ _).1 hi) ((hmemT _ _).1 hj)
  have hsum : ∑ i, (T i).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hTd i j hij]
    exact Finset.card_le_univ _
  set I1 := Finset.univ.filter fun i => (T i).card = 1 with hI1
  set I2 := Finset.univ.filter fun i => (T i).card = 2 with hI2
  -- the count of vertices
  have h3 : 3 * h ≤ Fintype.card V + 2 * I1.card + I2.card := by
    have hpt : ∀ i, 3 ≤ (T i).card + 2 * (if (T i).card = 1 then 1 else 0) +
        (if (T i).card = 2 then 1 else 0) := fun i => by
      have := (hTne i).card_pos
      split_ifs <;> omega
    have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin h))) => hpt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [hI1, hI2, Finset.card_filter, Finset.card_filter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  -- the pairing of singleton branch sets
  obtain ⟨P, hPI, hPc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self I1.card 2)
  set Q := I1 \ P with hQ
  have hQc : P.card ≤ Q.card := by
    rw [hQ, Finset.card_sdiff_of_subset hPI]
    omega
  obtain ⟨φ⟩ : Nonempty (P ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hQc)
  let partner : Fin h → Fin h := fun i => if hi : i ∈ P then (φ ⟨i, hi⟩ : Fin h) else i
  have hpQ : ∀ i (hi : i ∈ P), partner i ∈ Q := fun i hi => by
    simp only [partner, dif_pos hi]
    exact (φ ⟨i, hi⟩).2
  have hpP : ∀ i, i ∉ P → partner i = i := fun i hi => by simp [partner, hi]
  have hQI1 : ∀ i ∈ Q, i ∈ I1 ∧ i ∉ P := fun i hi => Finset.mem_sdiff.1 hi
  have hpinj : ∀ i (hi : i ∈ P) j (hj : j ∈ P), partner i = partner j → i = j := by
    intro i hi j hj e
    simp only [partner, dif_pos hi, dif_pos hj] at e
    have := φ.injective (Subtype.ext e)
    exact congrArg Subtype.val this
  let vtx : Fin h → V := fun i => (hTne i).choose
  have hvtx : ∀ i, vtx i ∈ T i := fun i => (hTne i).choose_spec
  have hsing : ∀ i ∈ I1, T i = {vtx i} := fun i hi => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hi).2
    have := hvtx i
    rw [ha] at this ⊢
    rw [Finset.mem_singleton.1 this]
  let F : Fin h → Finset V := fun i => if i ∈ P then {vtx i, vtx (partner i)} else T i
  set J := P ∪ I2 with hJ
  have hP1 : ∀ i ∈ P, i ∈ I1 := fun i hi => hPI hi
  have hI12 : ∀ i ∈ I2, i ∉ I1 := fun i hi h1 => by
    have e2 := (Finset.mem_filter.1 hi).2
    have e1 := (Finset.mem_filter.1 h1).2
    omega
  -- every branch set lies in its edge, and the edge lies in two branch sets
  have hTF : ∀ i ∈ J, T i ⊆ F i := fun i hi => by
    by_cases hiP : i ∈ P
    · simp only [F, if_pos hiP]
      rw [hsing i (hP1 i hiP)]
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · simp [F, hiP]
  have hFT : ∀ i, F i ⊆ T i ∪ T (partner i) := fun i => by
    by_cases hiP : i ∈ P
    · simp only [F, if_pos hiP]
      intro v hv
      rcases Finset.mem_insert.1 hv with h | h
      · exact Finset.mem_union_left _ (h ▸ hvtx i)
      · exact Finset.mem_union_right _ ((Finset.mem_singleton.1 h) ▸ hvtx _)
    · simp only [F, if_neg hiP]
      exact Finset.subset_union_left
  have hpne : ∀ i ∈ P, partner i ≠ i := fun i hi e =>
    (hQI1 _ (hpQ i hi)).2 (by rw [e]; exact hi)
  -- index separation
  have hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      i ≠ j ∧ i ≠ partner j ∧ partner i ≠ j ∧ partner i ≠ partner j := by
    intro i hi j hj hij
    rcases Finset.mem_union.1 hi with hiP | hiI <;> rcases Finset.mem_union.1 hj with hjP | hjI
    · refine ⟨hij, fun e => (hQI1 _ (hpQ j hjP)).2 (e ▸ hiP), fun e => (hQI1 _ (hpQ i hiP)).2
        (e ▸ hjP), fun e => hij (hpinj i hiP j hjP e)⟩
    · have hjP : j ∉ P := fun h => hI12 j hjI (hP1 j h)
      rw [hpP j hjP]
      refine ⟨hij, hij, fun e => hI12 j hjI (e ▸ (hQI1 _ (hpQ i hiP)).1), fun e =>
        hI12 j hjI (e ▸ (hQI1 _ (hpQ i hiP)).1)⟩
    · have hiP : i ∉ P := fun h => hI12 i hiI (hP1 i h)
      rw [hpP i hiP]
      refine ⟨hij, fun e => hI12 i hiI (e ▸ (hQI1 _ (hpQ j hjP)).1), hij, fun e =>
        hI12 i hiI (e ▸ (hQI1 _ (hpQ j hjP)).1)⟩
    · have hiP : i ∉ P := fun h => hI12 i hiI (hP1 i h)
      have hjP : j ∉ P := fun h => hI12 j hjI (hP1 j h)
      rw [hpP i hiP, hpP j hjP]
      exact ⟨hij, hij, hij, hij⟩
  have hcm : J.card ≤ connectedMatchingNumber G := by
    refine card_le_connectedMatchingNumber_of_family J F ?_ ?_ ?_ ?_
    · intro i hi
      by_cases hiP : i ∈ P
      · simp only [F, if_pos hiP]
        refine Finset.card_pair fun e => ?_
        have h1 := hvtx i
        have h2 := hvtx (partner i)
        rw [← e] at h2
        exact Finset.disjoint_left.1 (hTd i (partner i) (hpne i hiP).symm) h1 h2
      · simp only [F, if_neg hiP]
        rcases Finset.mem_union.1 hi with h | h
        · exact absurd h hiP
        · exact (Finset.mem_filter.1 h).2
    · intro i hi
      by_cases hiP : i ∈ P
      · simp only [F, if_pos hiP, Finset.coe_pair]
        refine SimpleGraph.isClique_pair.2 fun _ => ?_
        obtain ⟨v, hv, w, hw, hvw⟩ := ha i (partner i) (hpne i hiP).symm
        have hv' : v = vtx i := by
          have := (hmemT i v).2 hv
          rwa [hsing i (hP1 i hiP), Finset.mem_singleton] at this
        have hw' : w = vtx (partner i) := by
          have := (hmemT _ w).2 hw
          rwa [hsing _ (hQI1 _ (hpQ i hiP)).1, Finset.mem_singleton] at this
        exact hv' ▸ hw' ▸ hvw
      · simp only [F, if_neg hiP]
        have hi2 : i ∈ I2 := by
          rcases Finset.mem_union.1 hi with h | h
          · exact absurd h hiP
          · exact h
        obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 hi2).2
        rw [hTab, Finset.coe_pair]
        refine SimpleGraph.isClique_pair.2 fun _ => ?_
        have hmem : ∀ x, x ∈ B i ↔ x = a ∨ x = b := fun x => by
          rw [← hmemT, hTab]
          simp
        exact adj_of_induce_connected (hc i) ((hmem a).2 (Or.inl rfl)) ((hmem b).2 (Or.inr rfl))
          hab fun x hx => (hmem x).1 hx
    · intro i hi j hj hij
      obtain ⟨s1, s2, s3, s4⟩ := hsep i hi j hj hij
      refine Finset.disjoint_of_subset_left (hFT i) (Finset.disjoint_of_subset_right (hFT j) ?_)
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hTd _ _ s1, hTd _ _ s2⟩, hTd _ _ s3, hTd _ _ s4⟩
    · intro i hi j hj hij
      obtain ⟨v, hv, w, hw, hvw⟩ := ha i j hij
      exact ⟨v, hTF i hi ((hmemT i v).2 hv), w, hTF j hj ((hmemT j w).2 hw), hvw⟩
  have hJc : J.card = P.card + I2.card := by
    rw [hJ, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.2 fun i hiP hi2 => hI12 i hi2 (hP1 i hiP)
  omega

/-- Independence number at most two: a `k`-colourable graph on `m` vertices has `m ≤ 2 k`. -/
theorem card_le_two_mul_of_colorable {V : Type} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {k : ℕ} (hk : G.Colorable k) : Fintype.card V ≤ 2 * k := by
  classical
  obtain ⟨C⟩ := hk
  have h := Finset.card_le_mul_card_image (f := C) Finset.univ 2 fun c _ => by
    have hind : G.IsIndepSet (↑(Finset.univ.filter fun a => C a = c) : Set V) := by
      intro v hv w hw _ hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hv hw
      have hv' : C v = c := hv
      have hw' : C w = c := hw
      exact C.valid hvw (hv'.trans hw'.symm)
    exact (hind.card_le_indepNum).trans hα
  have himg : (Finset.univ.image C).card ≤ k := by
    simpa using Finset.card_le_univ (Finset.univ.image C)
  rw [Finset.card_univ] at h
  omega

/-- The sparse connected-matching family gives the counterexample family (the quantitative
corollary of the claimed construction). -/
theorem counterexampleFamily_of_sparse (h : SparseTouchingFamily) : CounterexampleFamily := by
  intro M
  obtain ⟨m, hm, G, hα, hcm⟩ := h M
  refine ⟨m, hm, G, hα, hcm, ?_⟩
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  have hchi : G.chromaticNumber = ↑(G.chromaticNumber.toNat) := (ENat.natCast_toNat hne).symm
  have hcol := G.colorable_chromaticNumber_of_fintype
  generalize G.chromaticNumber.toNat = k at hchi hcol ⊢
  have h2k : m ≤ 2 * k := by simpa using card_le_two_mul_of_colorable hα hcol
  have hbdd : BddAbove {t : ℕ | HasCliqueMinor G t} :=
    ⟨Fintype.card (Fin m), fun _ ht => le_card_of_hasCliqueMinor ht⟩
  have hmin : HasCliqueMinor G (hadwigerNumber G) :=
    Nat.sSup_mem ⟨0, hasCliqueMinor_zero G⟩ hbdd
  have h3 := three_mul_le_of_hasCliqueMinor hmin
  rw [Fintype.card_fin] at h3
  have h3q : 3 * (hadwigerNumber G : ℚ) ≤ m + 4 * (connectedMatchingNumber G : ℚ) + 2 := by
    exact_mod_cast h3
  have h5 : (5 : ℚ) ≤ m := by exact_mod_cast le_trans (le_max_right M 5) hm
  have h2kq : (m : ℚ) ≤ 2 * k := by exact_mod_cast h2k
  have hh : (hadwigerNumber G : ℚ) < 26 * (m : ℚ) / 75 + 2 / 3 := by linarith
  have hhk : (hadwigerNumber G : ℚ) < k := by linarith
  exact ⟨hh, by linarith, by linarith, by exact_mod_cast hhk, hchi ▸ ENat.natCast_ne_top k, hchi⟩

end HadwigerAndPlane
