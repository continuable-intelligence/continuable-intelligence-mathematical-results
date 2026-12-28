import HadwigerAndPlane.CapZeroFibration

set_option autoImplicit false

/-!
# The defect form of the zero-fibre law

For a ZMod 2-module `V` and `S : Finset V`, `capGraph S` joins distinct `x, y` with `x + y ∉ S`.
For a surjective additive `π : V → W` with kernel `N`, `T_z = {s ∈ S | s + z ∈ S}` and
`P(d, f) = {s ∈ S | s + d, s + f, s + d + f ∈ S}`:

* `card_le_cm_add_card_of_family` (deletion law): pairwise disjoint edges whose non-touching
  ordered pairs lie in `B` give `|J| ≤ cm + |B|`.
* `capGraph_adj_add_of_notMem`, `exists_notMem_of_card_lt` (shifted lift): `z ∉ S` over `a + b`,
  `a ≠ b`, makes `{u, u + z}` an edge over `{a, b}` for every `u` over `a`; such `z` exists when
  the fibre of `S` over `a + b` is not full.
* `card_mul_card_le_cm_add_of_lift` (lift law with defect): pairwise disjoint pairs
  `{a_e, b_e}` of `W` and `z_e ∉ S` over `a_e + b_e` give
  `|M| |N| ≤ cm + |N| (∑_e |T_(z_e) ∩ N| + ∑_(e ≠ f) |P(z_e, z_f) ∩ π⁻¹(a_e + a_f)|)`.
* `card_ker_mul_card_le_cm_add_of_matching`: for a touching matching `M` of `capGraph S₁` and
  `E = {s ∈ S | π s ≠ 0, π s ∉ S₁}`, `|N| |M| ≤ cm + |N| Φ(E)`, with `Φ(E)` the masses of `E`
  over the sums `a_e + b_e` and over the touching sums `v_ef + w_ef`;
  `card_ker_mul_cm_le_of_defect_eq_zero`: `E = ∅` gives the zero-fibre law.
* `card_le_eight_mul_cm_add_of_capBound`, `pos_defect_of_lt`: under `CapBound j` for `W`,
  `|V| ≤ 8 cm + 8 |N| Φ(E)` for every quotient cap `S₁` and maximum touching matching, so
  `8 cm < |V|` forces `Φ(E) ≥ 1`.
-/

namespace HadwigerAndPlane

open Finset

section Deletion

/-- Deletion law: pairwise disjoint two-vertex cliques `F j` (`j ∈ J`) of `G` whose non-touching
ordered pairs lie in `B` give `|J| ≤ cm G + |B|`. -/
theorem card_le_cm_add_card_of_family {V ι : Type} [Finite V] {G : SimpleGraph V}
    (J : Finset ι) (F : ι → Finset V) (B : Finset (ι × ι))
    (hcard : ∀ j ∈ J, (F j).card = 2) (hcl : ∀ j ∈ J, G.IsClique (F j : Set V))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j))
    (hB : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (¬ ∃ v ∈ F i, ∃ w ∈ F j, G.Adj v w) → (i, j) ∈ B) :
    J.card ≤ connectedMatchingNumber G + B.card := by
  classical
  have h1 : (J.filter fun i => ∀ j ∈ J, i ≠ j → ∃ v ∈ F i, ∃ w ∈ F j, G.Adj v w).card ≤
      connectedMatchingNumber G :=
    card_le_connectedMatchingNumber_of_family _ F
      (fun j hj => hcard j (mem_filter.1 hj).1) (fun j hj => hcl j (mem_filter.1 hj).1)
      (fun i hi j hj hij => hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij)
      (fun i hi j hj hij => (mem_filter.1 hi).2 j (mem_filter.1 hj).1 hij)
  have hsub : (J.filter fun i => ¬ ∀ j ∈ J, i ≠ j → ∃ v ∈ F i, ∃ w ∈ F j, G.Adj v w) ⊆
      B.image Prod.fst := by
    intro i hi
    obtain ⟨hiJ, hiP⟩ := mem_filter.1 hi
    by_contra hni
    refine hiP fun j hj hij => ?_
    by_contra hnt
    exact hni (mem_image.2 ⟨(i, j), hB i hiJ j hj hij hnt, rfl⟩)
  have h2 := (card_le_card hsub).trans card_image_le
  have h3 := card_filter_add_card_filter_not (s := J)
    (fun i => ∀ j ∈ J, i ≠ j → ∃ v ∈ F i, ∃ w ∈ F j, G.Adj v w)
  omega

end Deletion

section Lift

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

/-- Shifted lift: `z ∉ S` over `a + b` with `a ≠ b` makes `{u, u + z}` an edge of `capGraph S`
over `{a, b}` for every `u` over `a`. -/
theorem capGraph_adj_add_of_notMem (π : V →+ W) {S : Finset V} {a b : W} (hab : a ≠ b) {z : V}
    (hz : π z = a + b) (hzS : z ∉ S) {u : V} (hu : π u = a) :
    (capGraph S).Adj u (u + z) ∧ π (u + z) = b := by
  have hb : π (u + z) = b := by
    rw [map_add, hu, hz, ← add_assoc, add_self_zmod_two, zero_add]
  refine ⟨capGraph_adj.2 ⟨fun h => hab ?_, ?_⟩, hb⟩
  · rw [← hu, ← hb, ← h]
  · rwa [← add_assoc, add_self_zmod_two, zero_add]

omit [Module (ZMod 2) V] [Module (ZMod 2) W] in
/-- Every fibre of an additive map over a point of its image has as many points as the
kernel. -/
theorem card_fibre_eq_card_ker [Fintype V] [DecidableEq W] (π : V →+ W) {x : W} {v : V}
    (hv : π v = x) :
    ((univ : Finset V).filter fun y => π y = x).card =
      ((univ : Finset V).filter fun y => π y = 0).card := by
  subst hv
  refine card_bij (fun y _ => y - v) (fun y hy => ?_) (fun y _ y' _ h => sub_left_inj.1 h)
    (fun k hk => ⟨k + v, ?_, add_sub_cancel_right k v⟩)
  · rw [mem_filter] at hy ⊢
    rw [map_sub, hy.2, sub_self]
    exact ⟨mem_univ _, rfl⟩
  · rw [mem_filter] at hk ⊢
    rw [map_add, hk.2, zero_add]
    exact ⟨mem_univ _, rfl⟩

omit [Module (ZMod 2) V] [Module (ZMod 2) W] in
/-- A fibre of `S` over `x` that is not full leaves a point `z ∉ S` over `x`. -/
theorem exists_notMem_of_card_lt [Fintype V] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} (x : W)
    (h : (S.filter fun s => π s = x).card < ((univ : Finset V).filter fun y => π y = 0).card) :
    ∃ z, π z = x ∧ z ∉ S := by
  by_contra hno
  obtain ⟨v, hv⟩ := hπ x
  refine absurd h (not_lt.2 ?_)
  rw [← card_fibre_eq_card_ker π hv]
  refine card_le_card fun y hy => ?_
  rw [mem_filter] at hy ⊢
  refine ⟨?_, hy.2⟩
  by_contra hyS
  exact hno ⟨y, hy.2, hyS⟩

/-- Lift law with defect: for pairwise disjoint pairs `{a e, b e}` of `W` (`e ∈ M`) and
`z e ∉ S` over `a e + b e`, the lifts `{u, u + z e}` (`π u = a e`) give
`|M| |N| ≤ cm (capGraph S) + |N| Φ`, where `Φ` sums `|T_(z e) ∩ N|` over the pairs and
`|P(z e, z f) ∩ π⁻¹(a e + a f)|` over the ordered pairs of distinct pairs. -/
theorem card_mul_card_le_cm_add_of_lift [Fintype V] [DecidableEq V] [DecidableEq W]
    (π : V →+ W) (hπ : Function.Surjective π) {S : Finset V} (M : Finset (Finset W))
    (a b : Finset W → W) (z : Finset W → V)
    (hab : ∀ e ∈ M, a e ∈ e ∧ b e ∈ e ∧ a e ≠ b e)
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)
    (hz : ∀ e ∈ M, π (z e) = a e + b e ∧ z e ∉ S) :
    M.card * ((univ : Finset V).filter fun y => π y = 0).card ≤
      connectedMatchingNumber (capGraph S) +
        ((univ : Finset V).filter fun y => π y = 0).card *
          (∑ e ∈ M, (S.filter fun d => π d = 0 ∧ d + z e ∈ S).card +
            ∑ e ∈ M, ∑ f ∈ M.erase e, (S.filter fun d => π d = a e + a f ∧ d + z e ∈ S ∧
              d + z f ∈ S ∧ d + z e + z f ∈ S).card) := by
  classical
  set k := ((univ : Finset V).filter fun y => π y = 0).card with hk
  set I := (M ×ˢ (univ : Finset V)).filter fun p => π p.2 = a p.1 with hI
  have hmemI : ∀ p, p ∈ I ↔ p.1 ∈ M ∧ π p.2 = a p.1 := fun p => by
    rw [hI, mem_filter, mem_product]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩
  set F : Finset W × V → Finset V := fun p => {p.2, p.2 + z p.1} with hF
  have hlift : ∀ p ∈ I, (capGraph S).Adj p.2 (p.2 + z p.1) ∧ π (p.2 + z p.1) = b p.1 :=
    fun p hp => capGraph_adj_add_of_notMem π ((hab _ ((hmemI p).1 hp).1).2.2)
      (hz _ ((hmemI p).1 hp).1).1 (hz _ ((hmemI p).1 hp).1).2 ((hmemI p).1 hp).2
  have hπF : ∀ p ∈ I, ∀ x ∈ F p, π x ∈ p.1 := by
    intro p hp x hx
    obtain ⟨he, hu⟩ := (hmemI p).1 hp
    simp only [hF, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [hu]
      exact (hab _ he).1
    · rw [(hlift p hp).2]
      exact (hab _ he).2.1
  have hfib : ∀ e ∈ M, (I.filter fun p => p.1 = e).card = k := by
    intro e he
    obtain ⟨v, hv⟩ := hπ (a e)
    rw [hk, ← card_fibre_eq_card_ker π hv]
    refine card_nbij' (fun p => p.2) (fun u => (e, u)) (fun p hp => ?_) (fun u hu => ?_)
      (fun p hp => ?_) (fun u _ => rfl)
    · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [((hmemI p).1 hp1).2, hp2]
    · exact mem_filter.2 ⟨(hmemI _).2 ⟨he, (mem_filter.1 hu).2⟩, rfl⟩
    · exact Prod.ext (mem_filter.1 hp).2.symm rfl
  have hIcard : I.card = M.card * k := by
    rw [card_eq_sum_card_fiberwise (s := I) (f := Prod.fst) (t := M)
      (fun p hp => ((hmemI p).1 hp).1), sum_congr rfl hfib, sum_const, smul_eq_mul]
  set B := (I ×ˢ I).filter fun pq => pq.1 ≠ pq.2 ∧
    ¬ ∃ v ∈ F pq.1, ∃ w ∈ F pq.2, (capGraph S).Adj v w with hB
  have hdel : I.card ≤ connectedMatchingNumber (capGraph S) + B.card := by
    refine card_le_cm_add_card_of_family I F B (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp q hq hpq => ?_) (fun p hp q hq hpq hnt => ?_)
    · exact card_pair (capGraph_adj.1 (hlift p hp).1).1
    · change (capGraph S).IsClique ((({p.2, p.2 + z p.1} : Finset V)) : Set V)
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun _ => (hlift p hp).1
    · by_cases hpq1 : p.1 = q.1
      · have hpq2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext hpq1 h)
        have hab' := (hab _ ((hmemI p).1 hp).1).2.2
        have hpu := ((hmemI p).1 hp).2
        have hqa : π q.2 = a p.1 := by
          rw [hpq1]
          exact ((hmemI q).1 hq).2
        have hzq : z q.1 = z p.1 := by rw [hpq1]
        have hqb : π (q.2 + z p.1) = b p.1 := by
          rw [map_add, hqa, (hz _ ((hmemI p).1 hp).1).1, ← add_assoc, add_self_zmod_two,
            zero_add]
        refine disjoint_left.2 fun x hxp hxq => ?_
        simp only [hF, mem_insert, mem_singleton] at hxp hxq
        rw [hzq] at hxq
        rcases hxp with rfl | rfl <;> rcases hxq with h | h
        · exact hpq2 h
        · exact hab' (by rw [← hpu, h, hqb])
        · exact hab' (by rw [← hqa, ← h, (hlift p hp).2])
        · exact hpq2 (add_right_cancel h)
      · exact disjoint_left.2 fun x hxp hxq =>
          disjoint_left.1 (hdisj _ ((hmemI p).1 hp).1 _ ((hmemI q).1 hq).1 hpq1)
            (hπF p hp x hxp) (hπF q hq x hxq)
    · exact mem_filter.2 ⟨mem_product.2 ⟨hp, hq⟩, hpq, hnt⟩
  have hnadj : ∀ x y : V, x ≠ y → ¬ (capGraph S).Adj x y → x + y ∈ S := fun x y hxy h => by
    by_contra hs
    exact h (capGraph_adj.2 ⟨hxy, hs⟩)
  have hBp : ∀ p ∈ I, (B.filter fun pq => pq.1 = p).card ≤
      (S.filter fun d => π d = 0 ∧ d + z p.1 ∈ S).card +
        ∑ f ∈ M.erase p.1, (S.filter fun d => π d = a p.1 + a f ∧ d + z p.1 ∈ S ∧
          d + z f ∈ S ∧ d + z p.1 + z f ∈ S).card := by
    intro p hp
    obtain ⟨he, hu⟩ := (hmemI p).1 hp
    have hmaps : ∀ pq ∈ B.filter (fun pq => pq.1 = p), pq.2 ∈ I ∧ pq.1 = p ∧ pq.1 ≠ pq.2 ∧
        ¬ ∃ v ∈ F pq.1, ∃ w ∈ F pq.2, (capGraph S).Adj v w := by
      intro pq hpq
      obtain ⟨hpqB, hpq1⟩ := mem_filter.1 hpq
      obtain ⟨hpqI, hne, hnt⟩ := mem_filter.1 hpqB
      exact ⟨(mem_product.1 hpqI).2, hpq1, hne, hnt⟩
    rw [card_eq_sum_card_fiberwise (s := B.filter fun pq => pq.1 = p)
      (f := fun pq : (Finset W × V) × (Finset W × V) => pq.2.1)
      (t := M) (fun pq hpq => ((hmemI _).1 (hmaps pq hpq).1).1), ← add_sum_erase M _ he]
    refine add_le_add ?_ (sum_le_sum fun f hf => ?_)
    · refine card_le_card_of_injOn (fun pq => p.2 + pq.2.2) (fun pq hpq => ?_)
        (fun pq hpq pq' hpq' h => ?_)
      · beta_reduce
        obtain ⟨hpq0, hq1⟩ := mem_filter.1 (mem_coe.1 hpq)
        replace hq1 : pq.2.1 = p.1 := hq1
        obtain ⟨hqI, hpq1, hne, hnt⟩ := hmaps pq hpq0
        rw [hpq1] at hne hnt
        have hq := (hmemI _).1 hqI
        have hp2 : p.2 ≠ pq.2.2 := fun h => hne (Prod.ext hq1.symm h)
        have hzq : z pq.2.1 = z p.1 := by rw [hq1]
        have hs1 : p.2 + pq.2.2 ∈ S := hnadj _ _ hp2 fun h =>
          hnt ⟨p.2, mem_insert_self _ _, pq.2.2, mem_insert_self _ _, h⟩
        have hqb : π (pq.2.2 + z p.1) = b p.1 := by
          rw [← hzq, (hlift _ hqI).2, hq1]
        have hp3 : p.2 ≠ pq.2.2 + z p.1 := fun h =>
          (hab _ he).2.2 (by rw [← hu, h, hqb])
        have hs2 : p.2 + (pq.2.2 + z p.1) ∈ S := hnadj _ _ hp3 fun h =>
          hnt ⟨p.2, mem_insert_self _ _, pq.2.2 + z pq.2.1,
            mem_insert_of_mem (mem_singleton_self _), by rw [hzq]; exact h⟩
        refine mem_coe.2 (mem_filter.2 ⟨hs1, ?_, ?_⟩)
        · rw [map_add, hu, hq.2, hq1, add_self_zmod_two]
        · rw [add_assoc]
          exact hs2
      · obtain ⟨hpq0, hq1⟩ := mem_filter.1 (mem_coe.1 hpq)
        obtain ⟨hpq0', hq1'⟩ := mem_filter.1 (mem_coe.1 hpq')
        have e1 := (hmaps pq hpq0).2.1
        have e1' := (hmaps pq' hpq0').2.1
        have e2 : pq.2.2 = pq'.2.2 := add_left_cancel h
        exact Prod.ext (e1.trans e1'.symm) (Prod.ext (hq1.trans hq1'.symm) e2)
    · obtain ⟨hfe, hfM⟩ := mem_erase.1 hf
      refine card_le_card_of_injOn (fun pq => p.2 + pq.2.2) (fun pq hpq => ?_)
        (fun pq hpq pq' hpq' h => ?_)
      · beta_reduce
        obtain ⟨hpq0, hq1⟩ := mem_filter.1 (mem_coe.1 hpq)
        replace hq1 : pq.2.1 = f := hq1
        obtain ⟨hqI, hpq1, -, hnt⟩ := hmaps pq hpq0
        rw [hpq1] at hnt
        have hq := (hmemI _).1 hqI
        have hzq : z pq.2.1 = z f := by rw [hq1]
        have hqa : π pq.2.2 = a f := by rw [hq.2, hq1]
        have hqb : π (pq.2.2 + z f) = b f := by rw [← hzq, (hlift _ hqI).2, hq1]
        have hpf : Disjoint p.1 f := hdisj _ he _ hfM (Ne.symm hfe)
        have hd : ∀ x y : V, π x ∈ p.1 → π y ∈ f → x ≠ y := fun x y hx hy hxy =>
          disjoint_left.1 hpf hx (hxy ▸ hy)
        have hpa : π p.2 ∈ p.1 := by rw [hu]; exact (hab _ he).1
        have hpb : π (p.2 + z p.1) ∈ p.1 := by rw [(hlift p hp).2]; exact (hab _ he).2.1
        have hfa : π pq.2.2 ∈ f := by rw [hqa]; exact (hab _ hfM).1
        have hfb : π (pq.2.2 + z f) ∈ f := by rw [hqb]; exact (hab _ hfM).2.1
        have hm1 : p.2 ∈ F p := mem_insert_self _ _
        have hm2 : p.2 + z p.1 ∈ F p := mem_insert_of_mem (mem_singleton_self _)
        have hm3 : pq.2.2 ∈ F pq.2 := mem_insert_self _ _
        have hm4 : pq.2.2 + z f ∈ F pq.2 := by
          rw [← hzq]
          exact mem_insert_of_mem (mem_singleton_self _)
        have s1 := hnadj _ _ (hd _ _ hpa hfa) fun h => hnt ⟨_, hm1, _, hm3, h⟩
        have s2 := hnadj _ _ (hd _ _ hpa hfb) fun h => hnt ⟨_, hm1, _, hm4, h⟩
        have s3 := hnadj _ _ (hd _ _ hpb hfa) fun h => hnt ⟨_, hm2, _, hm3, h⟩
        have s4 := hnadj _ _ (hd _ _ hpb hfb) fun h => hnt ⟨_, hm2, _, hm4, h⟩
        refine mem_coe.2 (mem_filter.2 ⟨s1, ?_, ?_, ?_, ?_⟩)
        · rw [map_add, hu, hqa]
        · rw [add_right_comm]
          exact s3
        · rw [add_assoc]
          exact s2
        · have e : p.2 + pq.2.2 + z p.1 + z f = p.2 + z p.1 + (pq.2.2 + z f) := by abel
          rw [e]
          exact s4
      · obtain ⟨hpq0, hq1⟩ := mem_filter.1 (mem_coe.1 hpq)
        obtain ⟨hpq0', hq1'⟩ := mem_filter.1 (mem_coe.1 hpq')
        have e1 := (hmaps pq hpq0).2.1
        have e1' := (hmaps pq' hpq0').2.1
        have e2 : pq.2.2 = pq'.2.2 := add_left_cancel h
        exact Prod.ext (e1.trans e1'.symm) (Prod.ext (hq1.trans hq1'.symm) e2)
  have hsumI : ∀ g : Finset W → ℕ, ∑ p ∈ I, g p.1 = k * ∑ e ∈ M, g e := by
    intro g
    rw [← sum_fiberwise_of_maps_to' (s := I) (t := M) (g := Prod.fst)
      (fun p hp => ((hmemI p).1 hp).1) g, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [sum_const, smul_eq_mul, hfib e he]
  have hBcard : B.card ≤ k * ∑ e ∈ M, ((S.filter fun d => π d = 0 ∧ d + z e ∈ S).card +
      ∑ f ∈ M.erase e, (S.filter fun d => π d = a e + a f ∧ d + z e ∈ S ∧
        d + z f ∈ S ∧ d + z e + z f ∈ S).card) := by
    rw [card_eq_sum_card_fiberwise (s := B) (f := Prod.fst) (t := I)
      (fun pq hpq => (mem_product.1 (mem_filter.1 hpq).1).1)]
    exact (sum_le_sum hBp).trans (le_of_eq (hsumI fun e =>
      (S.filter fun d => π d = 0 ∧ d + z e ∈ S).card +
        ∑ f ∈ M.erase e, (S.filter fun d => π d = a e + a f ∧ d + z e ∈ S ∧
          d + z f ∈ S ∧ d + z e + z f ∈ S).card))
  rw [← sum_add_distrib, ← hIcard]
  exact hdel.trans (Nat.add_le_add_left hBcard _)

omit [Module (ZMod 2) V] [Module (ZMod 2) W] in
/-- The masses of `E = {s ∈ S | π s ≠ 0, π s ∉ S₁}` and of `S` agree over a point outside
`S₁ ∪ {0}`. -/
theorem card_filter_defect_eq [DecidableEq W] (π : V →+ W) (S : Finset V) (S1 : Finset W)
    {x : W} (hx0 : x ≠ 0) (hx1 : x ∉ S1) :
    ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter fun s => π s = x).card =
      (S.filter fun s => π s = x).card := by
  rw [filter_filter]
  congr 1
  refine filter_congr fun s _ => ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · rw [h]
    exact hx0
  · rw [h]
    exact hx1

/-- Defect form of the zero-fibre law: for a touching matching `M` of `capGraph S₁` with
`e = {a e, b e}` and touching pairs `v e f ∈ e`, `w e f ∈ f`, and
`E = {s ∈ S | π s ≠ 0, π s ∉ S₁}`, `|N| |M| ≤ cm (capGraph S) + |N| Φ(E)` with `Φ(E)` the sum
of the masses of `E` over every `a e + b e` and over every `v e f + w e f` (`e ≠ f`). -/
theorem card_ker_mul_card_le_cm_add_of_matching [Fintype V] [DecidableEq W]
    (π : V →+ W) (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    {M : Finset (Finset W)} (hM : IsTouchingMatching (capGraph S1) M) (a b : Finset W → W)
    (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f)) :
    ((univ : Finset V).filter fun y => π y = 0).card * M.card ≤
      connectedMatchingNumber (capGraph S) +
        ((univ : Finset V).filter fun y => π y = 0).card *
          (∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
              fun s => π s = a e + b e).card +
            ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
              fun s => π s = v e f + w e f).card) := by
  classical
  set k := ((univ : Finset V).filter fun y => π y = 0).card with hk
  have hk1 : 1 ≤ k := card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, map_zero π⟩⟩
  have hedge : ∀ e ∈ M, a e ≠ b e ∧ a e + b e ≠ 0 ∧ a e + b e ∉ S1 := by
    intro e he
    have hc := (hM.1 e he).2
    have h2 := (hM.1 e he).1
    rw [hab e he] at hc h2
    have hne : a e ≠ b e := fun h => by
      rw [h, pair_eq_singleton, card_singleton] at h2
      omega
    rw [coe_pair] at hc
    have hadj := SimpleGraph.isClique_pair.1 hc hne
    exact ⟨hne, fun h => hne (eq_of_add_eq_zero_of_two h), (capGraph_adj.1 hadj).2⟩
  have hmemab : ∀ e ∈ M, a e ∈ e ∧ b e ∈ e := fun e he =>
    ⟨(Finset.ext_iff.1 (hab e he) (a e)).2 (mem_insert_self _ _),
      (Finset.ext_iff.1 (hab e he) (b e)).2 (mem_insert_of_mem (mem_singleton_self _))⟩
  have hvab : ∀ e ∈ M, ∀ x ∈ e, x = a e ∨ x = b e := fun e he x hx =>
    (mem_insert.1 ((Finset.ext_iff.1 (hab e he) x).1 hx)).imp_right mem_singleton.1
  set M' := M.filter fun e => (S.filter fun s => π s = a e + b e).card < k with hM'
  have hzex : ∀ e : Finset W, ∃ z : V, e ∈ M' → π z = a e + b e ∧ z ∉ S := by
    intro e
    by_cases he : e ∈ M'
    · obtain ⟨z, hz1, hz2⟩ := exists_notMem_of_card_lt π hπ (S := S) (a e + b e)
        (mem_filter.1 he).2
      exact ⟨z, fun _ => ⟨hz1, hz2⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose z hz using hzex
  have hM'M : M' ⊆ M := filter_subset _ _
  have hfam := card_mul_card_le_cm_add_of_lift π hπ M' a b z
    (fun e he => ⟨(hmemab e (hM'M he)).1, (hmemab e (hM'M he)).2, (hedge e (hM'M he)).1⟩)
    (fun e he f hf hef => hM.2.1 e (hM'M he) f (hM'M hf) hef) hz
  have hζ : ∀ e ∈ M', (S.filter fun d => π d = 0 ∧ d + z e ∈ S).card ≤
      (S.filter fun s => π s = a e + b e).card := by
    intro e he
    refine card_le_card_of_injOn (fun d => d + z e) (fun d hd => ?_)
      (fun d _ d' _ h => add_right_cancel h)
    obtain ⟨-, hd0, hdz⟩ := mem_filter.1 (mem_coe.1 hd)
    refine mem_coe.2 (mem_filter.2 ⟨hdz, ?_⟩)
    rw [map_add, hd0, (hz e he).1, zero_add]
  have hpl : ∀ e ∈ M', ∀ f ∈ M'.erase e, (S.filter fun d => π d = a e + a f ∧ d + z e ∈ S ∧
      d + z f ∈ S ∧ d + z e + z f ∈ S).card ≤ (S.filter fun s => π s = v e f + w e f).card := by
    intro e he f hf
    obtain ⟨hfe, hfM'⟩ := mem_erase.1 hf
    have heM := hM'M he
    have hfM := hM'M hfM'
    obtain ⟨hv, hw, -⟩ := hvw e heM f hfM (Ne.symm hfe)
    have hze := (hz e he).1
    have hzf := (hz f hfM').1
    have key : ∃ c : V, ∀ d ∈ S.filter (fun d => π d = a e + a f ∧ d + z e ∈ S ∧
        d + z f ∈ S ∧ d + z e + z f ∈ S), d + c ∈ S ∧ π (d + c) = v e f + w e f := by
      rcases hvab e heM _ hv with hva | hvb <;> rcases hvab f hfM _ hw with hwa | hwb
      · refine ⟨0, fun d hd => ?_⟩
        obtain ⟨hdS, hd0, -, -, -⟩ := mem_filter.1 hd
        rw [add_zero, hd0, hva, hwa]
        exact ⟨hdS, rfl⟩
      · refine ⟨z f, fun d hd => ?_⟩
        obtain ⟨-, hd0, -, hdf, -⟩ := mem_filter.1 hd
        refine ⟨hdf, ?_⟩
        rw [map_add, hd0, hzf, hva, hwb]
        have e1 : a e + a f + (a f + b f) = a e + b f + (a f + a f) := by abel
        rw [e1, add_self_zmod_two, add_zero]
      · refine ⟨z e, fun d hd => ?_⟩
        obtain ⟨-, hd0, hde, -, -⟩ := mem_filter.1 hd
        refine ⟨hde, ?_⟩
        rw [map_add, hd0, hze, hvb, hwa]
        have e1 : a e + a f + (a e + b e) = b e + a f + (a e + a e) := by abel
        rw [e1, add_self_zmod_two, add_zero]
      · refine ⟨z e + z f, fun d hd => ?_⟩
        obtain ⟨-, hd0, -, -, hdef⟩ := mem_filter.1 hd
        refine ⟨by rw [← add_assoc]; exact hdef, ?_⟩
        rw [map_add, map_add, hd0, hze, hzf, hvb, hwb]
        have e1 : a e + a f + (a e + b e + (a f + b f)) = b e + b f + (a e + a e) + (a f + a f) :=
          by abel
        rw [e1, add_self_zmod_two, add_self_zmod_two, add_zero, add_zero]
    obtain ⟨c, hc⟩ := key
    refine card_le_card_of_injOn (fun d => d + c) (fun d hd => ?_)
      (fun d _ d' _ h => add_right_cancel h)
    obtain ⟨h1, h2⟩ := hc d (mem_coe.1 hd)
    exact mem_coe.2 (mem_filter.2 ⟨h1, h2⟩)
  set R := M.filter fun e => ¬ (S.filter fun s => π s = a e + b e).card < k with hR
  have hrest : ∀ e ∈ R, k ≤ k * (S.filter fun s => π s = a e + b e).card := by
    intro e he
    have h := not_lt.1 (mem_filter.1 he).2
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * (S.filter fun s => π s = a e + b e).card := Nat.mul_le_mul_left _ (hk1.trans h)
  have hsplit : M'.card + R.card = M.card := card_filter_add_card_filter_not _
  have hsum : ∑ e ∈ M', (S.filter fun s => π s = a e + b e).card +
      ∑ e ∈ R, (S.filter fun s => π s = a e + b e).card =
      ∑ e ∈ M, (S.filter fun s => π s = a e + b e).card := sum_filter_add_sum_filter_not _ _ _
  have h1 : ∑ e ∈ M', (S.filter fun d => π d = 0 ∧ d + z e ∈ S).card ≤
      ∑ e ∈ M', (S.filter fun s => π s = a e + b e).card := sum_le_sum hζ
  have h2 : ∑ e ∈ M', ∑ f ∈ M'.erase e, (S.filter fun d => π d = a e + a f ∧ d + z e ∈ S ∧
      d + z f ∈ S ∧ d + z e + z f ∈ S).card ≤
      ∑ e ∈ M, ∑ f ∈ M.erase e, (S.filter fun s => π s = v e f + w e f).card := by
    refine (sum_le_sum fun e he => sum_le_sum fun f hf => hpl e he f hf).trans ?_
    refine (sum_le_sum fun e _ => sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase e hM'M) fun _ _ _ => Nat.zero_le _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hM'M fun _ _ _ => Nat.zero_le _
  have h3 : k * R.card ≤ k * ∑ e ∈ R, (S.filter fun s => π s = a e + b e).card := by
    have h := card_nsmul_le_sum R (fun e => k * (S.filter fun s => π s = a e + b e).card) k
      hrest
    rw [smul_eq_mul, ← mul_sum] at h
    exact (mul_comm _ _).trans_le h
  have hE1 : ∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
      fun s => π s = a e + b e).card = ∑ e ∈ M, (S.filter fun s => π s = a e + b e).card :=
    sum_congr rfl fun e he =>
      card_filter_defect_eq π S S1 (hedge e he).2.1 (hedge e he).2.2
  have hE2 : ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
      fun s => π s = v e f + w e f).card =
      ∑ e ∈ M, ∑ f ∈ M.erase e, (S.filter fun s => π s = v e f + w e f).card := by
    refine sum_congr rfl fun e he => sum_congr rfl fun f hf => ?_
    obtain ⟨hfe, hfM⟩ := mem_erase.1 hf
    obtain ⟨-, -, hadj⟩ := hvw e he f hfM (Ne.symm hfe)
    obtain ⟨hne, hS1⟩ := capGraph_adj.1 hadj
    exact card_filter_defect_eq π S S1 (fun h => hne (eq_of_add_eq_zero_of_two h)) hS1
  rw [hE1, hE2, ← hsum]
  have hm1 := Nat.mul_le_mul_left k h1
  have hm2 := Nat.mul_le_mul_left k h2
  rw [← hk] at hfam
  have hfam' := (mul_comm k M'.card).trans_le hfam
  rw [mul_add] at hfam'
  have hcard : k * M.card = k * M'.card + k * R.card := by rw [← hsplit, mul_add]
  rw [mul_add, mul_add, hcard]
  omega

/-- With an empty defect, `E = ∅`, the defect law is the zero-fibre law
`|N| cm (capGraph S₁) ≤ cm (capGraph S)`. -/
theorem card_ker_mul_cm_le_of_defect_eq_zero [Fintype V] [Finite W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    (hS : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1) :
    ((univ : Finset V).filter fun y => π y = 0).card * connectedMatchingNumber (capGraph S1) ≤
      connectedMatchingNumber (capGraph S) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨M, hM, hc⟩ := exists_touchingMatching_card_eq (capGraph S1)
  have hpair : ∀ e : Finset W, ∃ a b : W, e ∈ M → e = {a, b} := fun e => by
    by_cases he : e ∈ M
    · obtain ⟨a, b, -, h⟩ := card_eq_two.1 (hM.1 e he).1
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose a b hab using hpair
  have hwit : ∀ e f : Finset W, ∃ v w : W, e ∈ M → f ∈ M → e ≠ f →
      v ∈ e ∧ w ∈ f ∧ (capGraph S1).Adj v w := fun e f => by
    by_cases h : e ∈ M ∧ f ∈ M ∧ e ≠ f
    · obtain ⟨v, hv, w, hw, hvw⟩ := hM.2.2 e h.1 f h.2.1 h.2.2
      exact ⟨v, w, fun _ _ _ => ⟨hv, hw, hvw⟩⟩
    · exact ⟨0, 0, fun he hf hef => absurd ⟨he, hf, hef⟩ h⟩
  choose v w hvw using hwit
  have h := card_ker_mul_card_le_cm_add_of_matching π hπ (S := S) hM a b hab v w
    (fun e he f hf hef => hvw e f he hf hef)
  have hE : (S.filter fun s => π s ≠ 0 ∧ π s ∉ S1) = ∅ :=
    filter_eq_empty_iff.2 fun s hs h => (hS s hs).elim h.1 h.2
  rw [hE] at h
  simp only [filter_empty, card_empty, sum_const_zero, add_zero, mul_zero] at h
  rwa [hc] at h

/-- Under `CapBound j` for `W`, every cap `S₁` of `W` and every maximum touching matching of
`capGraph S₁` give `|V| ≤ 8 cm (capGraph S) + 8 |N| Φ(E)`. -/
theorem card_le_eight_mul_cm_add_of_capBound [Fintype V] [Fintype W] [DecidableEq W] {j : ℕ}
    (hj : CapBound j) (hW : Fintype.card W = 2 ^ j) (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) {M : Finset (Finset W)}
    (hM : IsTouchingMatching (capGraph S1) M) (hMc : M.card = connectedMatchingNumber (capGraph S1))
    (a b : Finset W → W) (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) +
      8 * ((univ : Finset V).filter fun y => π y = 0).card *
        (∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
            fun s => π s = a e + b e).card +
          ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
            fun s => π s = v e f + w e f).card) := by
  classical
  have h := card_ker_mul_card_le_cm_add_of_matching π hπ (S := S) hM a b hab v w hvw
  have h1 := hj W hW S1 hcap1
  rw [card_eq_card_ker_mul π hπ, hW]
  rw [← hMc] at h1
  nlinarith

/-- A set with `8 cm (capGraph S) < |V|` has a positive defect `Φ(E) ≥ 1` for every cap `S₁` of
a quotient `W` with `CapBound j` and every maximum touching matching of `capGraph S₁`. -/
theorem pos_defect_of_lt [Fintype V] [Fintype W] [DecidableEq W] {j : ℕ}
    (hj : CapBound j) (hW : Fintype.card W = 2 ^ j) (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) {M : Finset (Finset W)}
    (hM : IsTouchingMatching (capGraph S1) M) (hMc : M.card = connectedMatchingNumber (capGraph S1))
    (a b : Finset W → W) (hab : ∀ e ∈ M, e = {a e, b e}) (v w : Finset W → Finset W → W)
    (hvw : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      v e f ∈ e ∧ w e f ∈ f ∧ (capGraph S1).Adj (v e f) (w e f))
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) :
    0 < ∑ e ∈ M, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = a e + b e).card +
        ∑ e ∈ M, ∑ f ∈ M.erase e, ((S.filter fun s => π s ≠ 0 ∧ π s ∉ S1).filter
          fun s => π s = v e f + w e f).card := by
  classical
  have h := card_le_eight_mul_cm_add_of_capBound hj hW π hπ (S := S) hcap1 hM hMc a b hab v w hvw
  by_contra h0
  rw [not_lt, Nat.le_zero] at h0
  rw [h0, mul_zero, add_zero] at h
  omega

end Lift

end HadwigerAndPlane
