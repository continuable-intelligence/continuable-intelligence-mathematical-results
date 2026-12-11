import SpiderPathCovers.Spider

/-!
# Every spider is an explicit spider

A tree in which every vertex other than `c` has degree at most two is isomorphic to a center with
paths attached to it.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false

namespace SpiderPathCovers

open Finset SimpleGraph

section Tree

variable {V : Type} {G : SimpleGraph V}

theorem exists_par (hG : G.IsTree) (c : V) {v : V} (hv : v ≠ c) :
    ∃ w, G.Adj v w ∧ G.dist c w + 1 = G.dist c v := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist v c
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ h q =>
    refine ⟨w, h, ?_⟩
    have h1 : G.dist w c ≤ q.length := dist_le q
    rw [Walk.length_cons] at hp
    rw [dist_comm] at hp h1
    rw [dist_comm] at h1
    have h2 := hG.dist_eq_dist_add_one_of_adj c h
    have h3 : G.dist v c = G.dist c v := dist_comm
    have h4 : G.dist w c = G.dist c w := dist_comm
    omega

theorem par_unique (hG : G.IsTree) (c : V) {v w w' : V} (h : G.Adj w v) (h' : G.Adj w' v)
    (hd : G.dist c w + 1 = G.dist c v) (hd' : G.dist c w' + 1 = G.dist c v) : w = w' := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist c w
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist c w'
  have h1 : (p.concat h).IsPath := Walk.isPath_of_length_eq_dist _ (by
    rw [Walk.length_concat, hp, hd])
  have h2 : (q.concat h').IsPath := Walk.isPath_of_length_eq_dist _ (by
    rw [Walk.length_concat, hq, hd'])
  have he : p.concat h = q.concat h' :=
    congrArg Subtype.val ((hG.isAcyclic.subsingleton_path c v).elim ⟨_, h1⟩ ⟨_, h2⟩)
  have := congrArg Walk.penultimate he
  simpa using this

open Classical in
/-- The neighbour of `v` on the way to the center; the center itself at the center. -/
noncomputable def par (G : SimpleGraph V) (c v : V) : V :=
  if h : ∃ w, G.Adj v w ∧ G.dist c w + 1 = G.dist c v then Classical.choose h else c

theorem par_spec (hG : G.IsTree) (c : V) {v : V} (hv : v ≠ c) :
    G.Adj v (par G c v) ∧ G.dist c (par G c v) + 1 = G.dist c v := by
  have h := exists_par hG c hv
  rw [par, dif_pos h]
  exact Classical.choose_spec h

/-- The vertex next to the center on the way from `v` to the center. -/
noncomputable def rt (G : SimpleGraph V) (c v : V) : V := (par G c)^[G.dist c v - 1] v

theorem ne_of_dist {c v : V} {d : ℕ} (h : G.dist c v = d + 1) : v ≠ c := by
  rintro rfl
  simp at h

theorem rt_par (hG : G.IsTree) {c v : V} {d : ℕ} (h : G.dist c v = d + 2) :
    rt G c (par G c v) = rt G c v := by
  have hp := (par_spec hG c (ne_of_dist h)).2
  unfold rt
  rw [h, show G.dist c (par G c v) - 1 = d by omega, show d + 2 - 1 = d + 1 by omega,
    Function.iterate_succ_apply]

theorem rt_one {c v : V} (h : G.dist c v = 1) : rt G c v = v := by
  simp [rt, h]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem coord_inj (hG : G.IsTree) {c : V} (hc : ∀ v, v ≠ c → G.degree v ≤ 2) :
    ∀ (d : ℕ) (u v : V), G.dist c u = d + 1 → G.dist c v = d + 1 → rt G c u = rt G c v →
      u = v := by
  classical
  intro d
  induction d with
  | zero =>
    intro u v hu hv h
    rwa [rt_one hu, rt_one hv] at h
  | succ d ih =>
    intro u v hu hv h
    obtain ⟨au, du⟩ := par_spec hG c (ne_of_dist hu)
    obtain ⟨av, dv⟩ := par_spec hG c (ne_of_dist hv)
    have hw : par G c u = par G c v :=
      ih _ _ (by omega) (by omega) (by rw [rt_par hG hu, rt_par hG hv, h])
    by_contra hne
    have dw : G.dist c (par G c u) = d + 1 := by omega
    obtain ⟨aw, dw'⟩ := par_spec hG c (ne_of_dist dw)
    have hsub : ({par G c (par G c u), u, v} : Finset V) ⊆ G.neighborFinset (par G c u) := by
      intro x hx
      rw [mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact aw
      · exact au.symm
      · rw [hw]
        exact av.symm
    have hcard := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_eq_three.mpr
      ⟨_, _, _, ?_, ?_, hne, rfl⟩] at hcard
    · have := hc _ (ne_of_dist dw)
      omega
    · intro he
      have := congrArg (G.dist c) he
      omega
    · intro he
      have := congrArg (G.dist c) he
      omega

/-- The length of the leg with first vertex `a` (zero when there is none). -/
noncomputable def legLen (G : SimpleGraph V) (c a : V) : ℕ :=
  ((univ : Finset V).filter fun v => v ≠ c ∧ rt G c v = a).card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_on_leg (hG : G.IsTree) {c : V} : ∀ (d : ℕ) (v : V), G.dist c v = d + 1 →
    ∀ j, 1 ≤ j → j ≤ d + 1 → ∃ w, w ≠ c ∧ rt G c w = rt G c v ∧ G.dist c w = j := by
  intro d
  induction d with
  | zero =>
    intro v hv j h1 h2
    exact ⟨v, ne_of_dist hv, rfl, by omega⟩
  | succ d ih =>
    intro v hv j h1 h2
    by_cases hj : j = d + 2
    · exact ⟨v, ne_of_dist hv, rfl, by omega⟩
    · have := (par_spec hG c (ne_of_dist hv)).2
      obtain ⟨w, hw, hr, hd⟩ := ih (par G c v) (by omega) j h1 (by omega)
      exact ⟨w, hw, hr.trans (rt_par hG hv), hd⟩

omit [DecidableRel G.Adj] in
theorem dist_le_legLen (hG : G.IsTree) {c v : V} (hv : v ≠ c) :
    G.dist c v ≤ legLen G c (rt G c v) := by
  have hpos : 0 < G.dist c v := hG.connected.pos_dist_of_ne hv.symm
  have hsub : Icc 1 (G.dist c v) ⊆
      ((univ : Finset V).filter fun w => w ≠ c ∧ rt G c w = rt G c v).image (G.dist c) := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    obtain ⟨w, hw, hr, hd⟩ :=
      exists_on_leg hG (c := c) (G.dist c v - 1) v (by omega) j h1 (by omega)
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw, hr⟩, hd⟩
  have := (card_le_card hsub).trans card_image_le
  simpa [legLen] using this

/-- The coordinates of a vertex. -/
noncomputable def coord (hG : G.IsTree) (c v : V) : Vertex (legLen G c) :=
  if h : v = c then none
  else some ⟨rt G c v, ⟨G.dist c v - 1, by
    have := dist_le_legLen hG h
    have hpos : 0 < G.dist c v := hG.connected.pos_dist_of_ne (Ne.symm h)
    omega⟩⟩

omit [DecidableRel G.Adj] in
theorem coord_self (hG : G.IsTree) (c : V) : coord hG c c = none := by simp [coord]

omit [DecidableRel G.Adj] in
theorem coord_of_ne (hG : G.IsTree) {c v : V} (h : v ≠ c) :
    ∃ hd : G.dist c v - 1 < legLen G c (rt G c v),
      coord hG c v = some ⟨rt G c v, ⟨G.dist c v - 1, hd⟩⟩ := by
  have := dist_le_legLen hG h
  have hpos : 0 < G.dist c v := hG.connected.pos_dist_of_ne (Ne.symm h)
  exact ⟨by omega, by simp [coord, h]⟩

theorem coord_injective (hG : G.IsTree) {c : V} (hc : ∀ v, v ≠ c → G.degree v ≤ 2) :
    Function.Injective (coord hG c) := by
  intro u v h
  by_cases hu : u = c <;> by_cases hv : v = c
  · rw [hu, hv]
  · obtain ⟨_, he⟩ := coord_of_ne hG hv
    rw [hu, coord_self, he] at h
    cases h
  · obtain ⟨_, he⟩ := coord_of_ne hG hu
    rw [hv, coord_self, he] at h
    cases h
  · obtain ⟨_, eu⟩ := coord_of_ne hG hu
    obtain ⟨_, ev⟩ := coord_of_ne hG hv
    rw [eu, ev] at h
    have h1 : rt G c u = rt G c v := tip_arm_eq (L := legLen G c) h
    have h2 : G.dist c u - 1 = G.dist c v - 1 := congrArg depth h
    have pu : 0 < G.dist c u := hG.connected.pos_dist_of_ne (Ne.symm hu)
    have pv : 0 < G.dist c v := hG.connected.pos_dist_of_ne (Ne.symm hv)
    exact coord_inj hG hc (G.dist c u - 1) u v (by omega) (by omega) h1

theorem card_legs (G : SimpleGraph V) (c : V) : ∑ a, legLen G c a + 1 = Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (f := rt G c) (s := (univ : Finset V).erase c)
    (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_erase_of_mem (mem_univ c), card_univ] at h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  have he : ∀ a, ((univ : Finset V).erase c).filter (fun v => rt G c v = a) =
      (univ : Finset V).filter fun v => v ≠ c ∧ rt G c v = a := by
    intro a
    ext v
    simp
  simp only [he] at h
  change _ = ∑ a, legLen G c a at h
  omega

theorem coord_bijective (hG : G.IsTree) {c : V} (hc : ∀ v, v ≠ c → G.degree v ≤ 2) :
    Function.Bijective (coord hG c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨coord_injective hG hc, ?_⟩
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (card_legs G c).symm

theorem coord_adj (hG : G.IsTree) {c : V} (hc : ∀ v, v ≠ c → G.degree v ≤ 2) (u v : V) :
    (graph (legLen G c)).Adj (coord hG c u) (coord hG c v) ↔ G.Adj u v := by
  have h0 : ∀ w, w ≠ c → 0 < G.dist c w := fun w hw =>
    hG.connected.pos_dist_of_ne (Ne.symm hw)
  by_cases hu : u = c <;> by_cases hv : v = c
  · subst hu
    subst hv
    simp
  · subst hu
    obtain ⟨_, e⟩ := coord_of_ne hG hv
    rw [coord_self, e, ← dist_eq_one_iff_adj (G := G)]
    change G.dist u v - 1 = 0 ↔ _
    have := h0 v hv
    omega
  · subst hv
    obtain ⟨_, e⟩ := coord_of_ne hG hu
    rw [coord_self, e, G.adj_comm, ← dist_eq_one_iff_adj (G := G)]
    change G.dist v u - 1 = 0 ↔ _
    have := h0 u hu
    omega
  · obtain ⟨_, eu⟩ := coord_of_ne hG hu
    obtain ⟨_, ev⟩ := coord_of_ne hG hv
    rw [eu, ev]
    change (rt G c u = rt G c v ∧ (G.dist c u - 1 + 1 = G.dist c v - 1 ∨
      G.dist c v - 1 + 1 = G.dist c u - 1)) ↔ _
    have pu := h0 u hu
    have pv := h0 v hv
    -- a vertex one step further on the same leg
    have key : ∀ x y, x ≠ c → y ≠ c → G.dist c x + 1 = G.dist c y →
        (rt G c x = rt G c y ↔ G.Adj x y) := by
      intro x y hx hy hd
      have px := h0 x hx
      obtain ⟨ay, dy⟩ := par_spec hG c hy
      have hr : rt G c (par G c y) = rt G c y :=
        rt_par hG (d := G.dist c y - 2) (by omega)
      constructor
      · intro h
        have : x = par G c y := coord_inj hG hc (G.dist c x - 1) _ _ (by omega) (by omega)
          (h.trans hr.symm)
        rw [this]
        exact ay.symm
      · intro h
        have : x = par G c y := par_unique hG c h ay.symm hd dy
        rw [this, hr]
    constructor
    · rintro ⟨hr, hd | hd⟩
      · exact (key u v hu hv (by omega)).mp hr
      · exact ((key v u hv hu (by omega)).mp hr.symm).symm
    · intro h
      rcases hG.dist_eq_dist_add_one_of_adj c h with hd | hd
      · exact ⟨((key v u hv hu (by omega)).mpr h.symm).symm, Or.inr (by omega)⟩
      · exact ⟨(key u v hu hv (by omega)).mpr h, Or.inl (by omega)⟩

/-- A tree whose vertices other than `c` have degree at most two is an explicit spider. -/
noncomputable def coordIso (hG : G.IsTree) {c : V} (hc : ∀ v, v ≠ c → G.degree v ≤ 2) :
    G ≃g graph (legLen G c) where
  toEquiv := Equiv.ofBijective _ (coord_bijective hG hc)
  map_rel_iff' := coord_adj hG hc _ _

omit [DecidableEq V] in
theorem exists_center (h : IsSpider G) : ∃ c, ∀ v, v ≠ c → G.degree v ≤ 2 := by
  by_cases hex : ∃ c, 3 ≤ G.degree c
  · obtain ⟨c, hc⟩ := hex
    refine ⟨c, fun v hv => ?_⟩
    by_contra hcon
    exact hv (h.2 v c (by omega) hc)
  · push Not at hex
    obtain ⟨c⟩ := h.1.connected.nonempty
    exact ⟨c, fun v _ => by
      have := hex v
      omega⟩

end Tree

/-! ### Transport along isomorphisms -/

section Transport

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

theorem IsPVC.map (e : G ≃g H) {S : Finset V} (h : IsPVC G k S) :
    IsPVC H k (S.map e.toEquiv.toEmbedding) := by
  intro u v p hp hlen
  obtain ⟨x, hx, hS⟩ := h _ _ (p.map e.symm.toHom)
    (hp.map e.symm.injective) (by rw [Walk.length_map, hlen])
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, mem_map.mpr ⟨_, hS, ?_⟩⟩
  exact e.apply_symm_apply y

variable [DecidableEq V] [DecidableEq W]

theorem Slide.map (e : G ≃g H) {S T : Finset V} (h : Slide G k S T) :
    Slide H k (S.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) := by
  obtain ⟨hS, hT, u, v, huv, hu, hv, rfl⟩ := h
  refine ⟨hS.map e, hT.map e, e u, e v, e.map_adj_iff.mpr huv, mem_map_of_mem _ hu, ?_, ?_⟩
  · intro hmem
    obtain ⟨w, hw, he⟩ := mem_map.mp hmem
    exact hv (e.injective he ▸ hw)
  · rw [map_insert, map_erase]
    rfl

theorem Route.map (e : G ≃g H) {n : ℕ} {S T : Finset V} (h : Route G k n S T) :
    Route H k n (S.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) := by
  induction h with
  | nil hS => exact Route.nil (hS.map e)
  | cons hs _ ih => exact Route.cons (hs.map e) ih

omit [DecidableEq V] [DecidableEq W] in
theorem map_symm_map (e : G ≃g H) (S : Finset V) :
    (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S := by
  ext x
  simp only [mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have : e.symm (e z) = z := e.symm_apply_apply z
    exact this.symm ▸ hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

end Transport

/-- On spiders `3 * n ^ 2` slides suffice, for every `k ≥ 2`. -/
theorem mainExplicit : StatementExplicit := by
  intro k hk V _ _ G _ hG X Y ⟨n, hr⟩
  obtain ⟨c, hc⟩ := exists_center hG
  let e := coordIso hG.1 hc
  obtain ⟨m, hm, hm'⟩ := model_bound hk (hr.map e)
  rw [card_legs G c] at hm
  refine ⟨m, hm, ?_⟩
  have := hm'.map e.symm
  rwa [map_symm_map, map_symm_map] at this

/-- A quadratic number of slides suffices on spiders, with one constant for all `k`. -/
theorem main : Statement := ⟨3, mainExplicit⟩

end SpiderPathCovers
