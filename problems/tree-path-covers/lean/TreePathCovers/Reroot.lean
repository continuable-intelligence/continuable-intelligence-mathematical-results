import TreePathCovers.Invariant

/-!
# Changing the root of the packing
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreePathCovers

open Classical

namespace RT

variable {V : Type} {B : ℕ}

/-- the same tree with another root or another order of children -/
structure Same (B : ℕ) (t t' : RT V) : Prop where
  perm : t.verts.Perm t'.verts
  ok : ∀ S, ok B S t ↔ ok B S t'
  adj : ∀ a b, Adj t a b ↔ Adj t' a b

theorem Same.refl (t : RT V) : Same B t t := ⟨List.Perm.refl _, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem Same.symm {t t' : RT V} (h : Same B t t') : Same B t' t :=
  ⟨h.perm.symm, fun S => (h.ok S).symm, fun a b => (h.adj a b).symm⟩

theorem Same.trans {t t' t'' : RT V} (h : Same B t t') (h' : Same B t' t'') : Same B t t'' :=
  ⟨h.perm.trans h'.perm, fun S => (h.ok S).trans (h'.ok S), fun a b => (h.adj a b).trans (h'.adj a b)⟩

theorem Same.good {t t' : RT V} (h : Same B t t') (hg : Good t) : Good t' := h.perm.nodup_iff.1 hg

theorem Same.size {t t' : RT V} (h : Same B t t') : size t = size t' := h.perm.length_eq

theorem Same.cnt {t t' : RT V} (h : Same B t t') (S : Finset V) : cnt S t = cnt S t' :=
  h.perm.countP_eq _

theorem Same.eqv {t t' : RT V} (h : Same B t t') {S S' : Finset V} (he : Eqv t S S') : Eqv t' S S' :=
  fun x hx => he x (h.perm.mem_iff.2 hx)

theorem Same.step {t t' : RT V} (h : Same B t t') {S S' : Finset V} (hs : Step B t S S') :
    Step B t' S S' := by
  obtain ⟨h1, h2, a, b, hab, ha, hb, ha', hb', hx⟩ := hs
  exact ⟨(h.ok S).1 h1, (h.ok S').1 h2, a, b, (h.adj a b).1 hab, ha, hb, ha', hb',
    fun x hxt => hx x (h.perm.mem_iff.2 hxt)⟩

theorem Same.W {t t' : RT V} (h : Same B t t') {m : ℕ} {S S' : Finset V} (hs : W B t m S S') :
    W B t' m S S' := by
  induction hs with
  | nil h1 h2 => exact RT.W.nil ((h.ok _).1 h1) (h.eqv h2)
  | step h1 _ ih => exact RT.W.step (h.step h1) ih

theorem Same.NR {t t' : RT V} (h : Same B t t') {S : Finset V} (hs : NR B t S) : NR B t' S := by
  refine ⟨(h.ok S).1 hs.1, fun x hx => ?_⟩
  obtain ⟨m, S', h1, h2⟩ := hs.2 x (h.perm.mem_iff.2 hx)
  exact ⟨m, S', h.W h1, h2⟩

theorem same_perm {v : V} {L L' : List (RT V)} (h : L.Perm L') : Same B (node v L) (node v L') := by
  refine ⟨?_, fun S => ?_, fun a b => ?_⟩
  · rw [verts_node, verts_node]
    exact (h.flatMap_right _).cons v
  · rw [ok_node, ok_node]
    have h1 : (∀ c ∈ L, ok B S c) ↔ ∀ c ∈ L', ok B S c :=
      ⟨fun hf c hc => hf c (h.mem_iff.2 hc), fun hf c hc => hf c (h.mem_iff.1 hc)⟩
    have h2 : Fits B L (val S) ↔ Fits B L' (val S) :=
      ⟨fun hf => hf.subset h.symm.subset, fun hf => hf.subset h.subset⟩
    rw [h1, h2]
  · rw [adj_node, adj_node]
    simp only [h.mem_iff]

theorem fits_cons {c : RT V} {M : List (RT V)} {f : RT V → ℕ} (hr : ∀ c' ∈ M, c.root ≠ c'.root) :
    Fits B (c :: M) f ↔ Fits B M f ∧ f c + lmax (M.map f) ≤ B := by
  constructor
  · intro h
    refine ⟨h.subset (List.subset_cons_self _ _), ?_⟩
    have h0 := h.1 c (by simp)
    have : lmax (M.map f) ≤ B - f c := by
      apply lmax_le
      intro a ha
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 ha
      have := h.2 c (by simp) c' (by simp [hc']) (hr c' hc')
      omega
    omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ c' ∈ M, f c + f c' ≤ B := fun c' hc' => by
      have := le_lmax (List.mem_map_of_mem (f := f) hc')
      omega
    constructor
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h1.1 x hx
    · intro x hx y hy hxy
      rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
      · exact absurd (by rw [ex, ey]) hxy
      · rw [ex]; exact h3 y hy'
      · rw [ey, add_comm]; exact h3 x hx'
      · exact h1.2 x hx' y hy' hxy

/-- roots of the children of an edge -/
theorem Good.flip_roots {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) :
    (∀ c ∈ M, w ≠ c.root) ∧ (∀ c ∈ M', v ≠ c.root) := by
  constructor
  · intro c hc e
    have h1 := hg.eq_of_root (c := node w M') (c' := c) (by simp) (by simp [hc]) e
    have h2 := hg.nodup
    rw [List.nodup_cons] at h2
    exact h2.1 (h1 ▸ hc)
  · intro c hc e
    apply hg.notMem (c := node w M') (by simp)
    exact mem_verts_node.2 (Or.inr ⟨c, hc, e ▸ root_mem c⟩)

theorem adj_flip {v w : V} {M M' : List (RT V)} {a b : V}
    (h : Adj (node v (node w M' :: M)) a b) : Adj (node w (node v M :: M')) a b := by
  have hm : node v M ∈ node v M :: M' := by simp
  rcases adj_node.1 h with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, h⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Adj.up (c := node a M) hm
    · exact Adj.sub hm (Adj.down hc)
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Adj.down (c := node b M) hm
    · exact Adj.sub hm (Adj.up hc)
  · rcases List.mem_cons.1 hc with rfl | hc
    · rcases adj_node.1 h with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, h⟩
      · exact Adj.down (List.mem_cons_of_mem _ hc)
      · exact Adj.up (List.mem_cons_of_mem _ hc)
      · exact Adj.sub (List.mem_cons_of_mem _ hc) h
    · exact Adj.sub hm (Adj.sub hc h)

/-- Moving the root to a child gives the same tree: the same vertices, covers and adjacency. -/
theorem same_flip {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) :
    Same B (node v (node w M' :: M)) (node w (node v M :: M')) := by
  obtain ⟨hr1, hr2⟩ := hg.flip_roots
  refine ⟨?_, fun S => ?_, fun a b => ?_⟩
  · rw [verts_node, verts_node, List.flatMap_cons, List.flatMap_cons, verts_node, verts_node]
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_append, List.cons_append]
    omega
  · rw [ok_node, ok_node, fits_cons (c := node w M') hr1, fits_cons (c := node v M) hr2]
    simp only [List.forall_mem_cons, ok_node, val_node]
    have e1 : Fits B M (val S) → lmax (M.map (val S)) ≤ B := fun h => lmax_le fun a ha => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact h.1 c hc
    have e2 : Fits B M' (val S) → lmax (M'.map (val S)) ≤ B := fun h => lmax_le fun a ha => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact h.1 c hc
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · simp [hv, hw]; tauto
    · simp [hv, hw]; tauto
    · simp [hv, hw]; tauto
    · simp only [hv, hw, if_false, false_or]
      constructor
      · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩
        exact ⟨⟨⟨a3, a4⟩, a1⟩, a2, by omega⟩
      · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩
        exact ⟨⟨⟨a3, a4⟩, a1⟩, a2, by omega⟩
  · exact ⟨adj_flip, adj_flip⟩

variable [LinearOrder V]

theorem kan_perm {v : V} {L L' : List (RT V)} (hi : Inj L) (h : L.Perm L') {n : ℕ} {S : Finset V}
    (hk : Kan B (node v L) n S) : Kan B (node v L') n S := by
  rw [kan_node] at hk ⊢
  rw [← (h.map (need B)).sum_eq, ← gs_congr B hi h]
  exact ⟨hk.1, fun c hc => hk.2 c (h.mem_iff.2 hc)⟩

theorem Sides.cnt {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) :
    (L.map (cnt S)).sum = (L.map (need B)).sum + (L.map g).sum := by
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun c hcL => (hs.spec hg hc hcL).2.1

/-- normalisation with the number of tokens as the index -/
theorem norm_cnt {v : V} {L : List (RT V)} (hg : Good (node v L)) {g : RT V → ℕ} {S : Finset V}
    (hc : ∀ c ∈ L, g c ≤ cap B c) (hs : Sides B L g S) (hv : v ∈ S) (hf : Free B L g) :
    ∃ S', W B (node v L) (size (node v L) ^ 2) S S' ∧ Kan B (node v L) (cnt S (node v L)) S' := by
  obtain ⟨S', h1, h2⟩ := norm_kan hg hc hs hv hf
  refine ⟨S', h1, ?_⟩
  rw [cnt_node, if_pos hv, hs.cnt hg hc, ← add_assoc]
  exact h2

/-- last step of the change of the root: the new root is occupied -/
theorem reroot_fin {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M')))
    {g' : RT V → ℕ} {S S₁ : Finset V} (hNR : NR B (node w (node v M :: M')) S) (hw : w ∈ S)
    (hc' : ∀ c ∈ M', g' c ≤ cap B c) (hs' : Sides B M' g' S) {m : ℕ}
    (hW : W B (node v M) m S S₁) (hk : Kan B (node v M) (cnt S (node v M)) S₁) :
    ∃ S₂, W B (node w (node v M :: M')) (m + size (node w (node v M :: M')) ^ 2) S S₂ ∧
      Kan B (node w (node v M :: M')) (cnt S (node w (node v M :: M'))) S₂ := by
  have hnot : node v M ∉ M' := (List.nodup_cons.1 hg.nodup).1
  have hmem : node v M ∈ node v M :: M' := by simp
  have hW' := hW.lift hg hmem S (Eqv.refl _ _) hw (ok_node.1 hNR.1).1
  set R := patch (node v M) S S₁ with hR
  have hwR : w ∈ R := (mem_patch_of_notMem (hg.notMem hmem)).2 hw
  have hfat := ((fat_node.1 (hNR.fat hg)).1 _ hmem).need_le
  have hcl := cnt_le S (node v M)
  set h : RT V → ℕ := fun c => if c = node v M then cnt S (node v M) - need B (node v M) else g' c
    with hh
  have hcap : ∀ c ∈ node v M :: M', h c ≤ cap B c := by
    intro c hc
    by_cases e : c = node v M
    · subst e; simp only [hh, if_true, cap]; omega
    · simp only [hh, if_neg e]
      exact hc' c ((List.mem_cons.1 hc).resolve_left e)
  have hsides : Sides B (node v M :: M') h R := by
    intro c hc
    by_cases e : c = node v M
    · subst e
      have : need B (node v M) + h (node v M) = cnt S (node v M) := by
        simp only [hh, if_true]; omega
      rw [this]
      exact hk.congr fun x hx => (mem_patch_of_mem hx).symm
    · have e2 : h c = g' c := by simp only [hh, if_neg e]
      rw [e2]
      have hcM := (List.mem_cons.1 hc).resolve_left e
      refine (hs' c hcM).congr fun x hx => ?_
      rw [hR, mem_patch_of_notMem]
      exact fun hx' => e (hg.eq_of_mem hc hmem hx hx')
  have hfree : Free B (node v M :: M') h :=
    (hNR.of_W hW').free hg hwR fun c hc => (hsides.spec hg hcap hc).2.1
  obtain ⟨S₂, h1, h2⟩ := norm_cnt hg hcap hsides hwR hfree
  refine ⟨S₂, hW'.trans h1, ?_⟩
  rw [hW'.cnt_eq hg]
  exact h2

omit [LinearOrder V] in
theorem dd_mono [LinearOrder V] {L L' : List (RT V)} (hs : L' ⊆ L) (h : dd B L = 0) : dd B L' = 0 :=
  (dd_eq_zero_iff B).2 (((dd_eq_zero_iff B).1 h).subset hs)

theorem need_kid_le {v : V} {L : List (RT V)} : (L.map (need B)).sum ≤ need B (node v L) := by
  rw [need_node]; omega

/-- The root of the packing moves along one edge. -/
theorem reroot {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) {S : Finset V}
    (hNR : NR B (node v (node w M' :: M)) S) {n : ℕ} (hn : n = cnt S (node v (node w M' :: M)))
    (hk : Kan B (node v (node w M' :: M)) n S) :
    ∃ S', W B (node v (node w M' :: M)) (2 * size (node v (node w M' :: M)) ^ 2) S S' ∧
      Kan B (node w (node v M :: M')) n S' := by
  have hsame := same_flip (B := B) hg
  have hg' := hsame.good hg
  have hNR' := hsame.NR hNR
  have hnc : n = cnt S (node w (node v M :: M')) := hn.trans (hsame.cnt S)
  have hfatA := (hNR.fat hg).need_le
  have hnsz := cnt_le S (node v (node w M' :: M))
  rw [← hn] at hfatA hnsz
  rw [need_node] at hfatA
  have hszA := size_node v (node w M' :: M)
  have hcapA := cap_sum (B := B) (node w M' :: M)
  rw [kan_node] at hk
  obtain ⟨hv, hs⟩ := hk
  set L := node w M' :: M with hL
  set N := (L.map (need B)).sum with hN
  set j := n - 1 - N with hj
  set g := gs B L j with hgdef
  have hV'L : node w M' ∈ L := by simp [hL]
  have hML : M ⊆ L := by rw [hL]; exact List.subset_cons_self _ _
  have hcL : ∀ c ∈ L, g c ≤ cap B c := fun c _ => gs_le_cap B hg.nodup j c
  have hcM : ∀ c ∈ M, g c ≤ cap B c := fun c hc => hcL c (hML hc)
  have hsM : Sides B M g S := fun c hc => hs c (hML hc)
  have hgV : Good (node v M) := hg'.kid (by simp)
  have hgV' : Good (node w M') := hg.kid hV'L
  have hVmem : node v M ∈ node v M :: M' := by simp
  have hNeq : N = need B (node w M') + (M.map (need B)).sum := by rw [hN, hL]; simp
  have hV'M : node w M' ∉ M := (List.nodup_cons.1 hg.nodup).1
  have hkV' := hs _ hV'L
  rw [kan_node] at hkV'
  obtain ⟨hw', hsM'⟩ := hkV'
  have hcM' : ∀ i, ∀ c ∈ M', gs B M' i c ≤ cap B c := fun i c _ => gs_le_cap B hgV'.nodup i c
  have hsumg : (L.map g).sum = j := gs_sum B hg.nodup (by omega)
  have hsumgM : g (node w M') + (M.map g).sum = j := by rw [← hsumg, hL]; simp
  have hszV : size (node v M) + 1 ≤ size (node v L) := by
    rw [hsame.size]
    exact size_lt_of_mem hVmem
  have harith : 1 + size (node v M) + size (node v M) ^ 2 + size (node v L) ^ 2 ≤
      2 * size (node v L) ^ 2 := by
    obtain ⟨q, hq⟩ : ∃ q, size (node v L) = size (node v M) + 1 + q :=
      ⟨size (node v L) - (size (node v M) + 1), by omega⟩
    rw [hq]; nlinarith
  by_cases hwS : w ∈ S
  · -- the new root is occupied
    have hpart : ∃ S₁, W B (node v M) (size (node v M) ^ 2) S S₁ ∧
        Kan B (node v M) (cnt S (node v M)) S₁ := by
      by_cases hvS : v ∈ S
      · refine norm_cnt hgV hcM hsM hvS ?_
        rcases hNR.free hg hvS (fun c hc => (hs.spec hg hcL hc).2.1) with h | ⟨c, hc, h⟩
        · exact Or.inl (Fits.subset h hML)
        · by_cases e : c = node w M'
          · left
            refine (Fits.subset h hML : adm B M (inc g c)).mono fun x hx => ?_
            have : x ≠ c := fun e' => hV'M (by rw [← e, ← e']; exact hx)
            simp [inc, this]
          · exact Or.inr ⟨c, (List.mem_cons.1 hc).resolve_left e, Fits.subset h hML⟩
      · have hnN : ¬ N < n := fun h => hvS (hv.2 h)
        have hj0 : j = 0 := by omega
        have hdd : dd B M = 0 := dd_mono hML (by omega)
        have hg0 : ∀ c, g c = 0 := fun c => by rw [hgdef, hj0]; exact gs_zero B L c
        refine ⟨S, W.nil ((ok_node.1 hNR'.1).1 _ hVmem) (Eqv.refl _ _), ?_⟩
        have hcnt : cnt S (node v M) = (M.map (need B)).sum := by
          rw [cnt_node, if_neg hvS, hsM.cnt hgV hcM]
          have : (M.map g).sum = 0 := by omega
          omega
        rw [hcnt, kan_node]
        refine ⟨by simp [hvS], ?_⟩
        intro c hc
        have h1 := hsM c hc
        rw [hg0] at h1
        rw [show (M.map (need B)).sum - 1 - (M.map (need B)).sum = 0 by omega, gs_zero]
        exact h1
    obtain ⟨S₁, hW, hkan⟩ := hpart
    obtain ⟨S₂, h1, h2⟩ := reroot_fin hg' hNR' hwS (hcM' _) hsM' hW hkan
    refine ⟨S₂, hsame.symm.W (h1.mono ?_), by rw [hnc]; exact h2⟩
    rw [← hsame.size]
    omega
  · -- the new root is free
    have hV'0 : g (node w M') = 0 := by
      by_contra h
      exact hwS ((hs.spec hg hcL hV'L).2.2.1 h)
    rw [hV'0] at hw' hsM' hsumgM
    have hneedV' : need B (node w M') = (M'.map (need B)).sum := by
      have h1 := need_kid_le (B := B) (v := w) (L := M')
      by_contra hne
      exact hwS (hw'.2 (by omega))
    have hM'0 : ∀ c, gs B M' (need B (node w M') + 0 - 1 - (M'.map (need B)).sum) c = 0 := by
      intro c
      rw [show need B (node w M') + 0 - 1 - (M'.map (need B)).sum = 0 by omega]
      exact gs_zero B M' c
    by_cases hvS : v ∈ S
    · have hNn : N < n := hv.1 hvS
      by_cases hadm : adm B M g
      · -- the slide from the old root to the new one
        set S₁ := insert w (S.erase v) with hS₁
        have hvw : w ≠ v := hg.ne hV'L (root_mem (node w M'))
        have hvS₁ : v ∉ S₁ := by simp [hS₁, Ne.symm hvw]
        have hwS₁ : w ∈ S₁ := by simp [hS₁]
        have eM : ∀ c ∈ M, Eqv c S S₁ := by
          intro c hc x hx
          have h1 : x ≠ v := hg.ne (hML hc) hx
          have h2 : x ≠ w := by
            rintro rfl
            have := hg.eq_of_mem (hML hc) hV'L hx (root_mem (node x M'))
            exact hV'M (this ▸ hc)
          simp [hS₁, h1, h2]
        have eM' : ∀ c ∈ M', Eqv c S S₁ := by
          intro c hc x hx
          have h1 : x ≠ v := hg.ne hV'L (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩))
          have h2 : x ≠ w := hgV'.ne hc hx
          simp [hS₁, h1, h2]
        have hsM₁ : Sides B M g S₁ := fun c hc => (hsM c hc).congr (eM c hc)
        have hsM'₁ : Sides B M' (fun _ => 0) S₁ := fun c hc => by
          have := (hsM' c hc).congr (eM' c hc)
          rw [hM'0] at this
          exact this
        have hok₁ : ok B S₁ (node w (node v M :: M')) := by
          rw [ok_node]
          refine ⟨?_, Or.inl hwS₁⟩
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hsM₁.ok_of_adm hgV hcM hadm
          · exact (hsM'₁.spec hgV' (fun _ _ => Nat.zero_le _) hc).1
        have hstep : Step B (node w (node v M :: M')) S S₁ := by
          refine ⟨hNR'.1, hok₁, v, w, ?_, hvS, hwS, hvS₁, hwS₁, ?_⟩
          · exact Adj.up (c := node v M) (by simp)
          · intro x _ h1 h2
            simp [hS₁, h1, h2]
        have hNR₁ := hNR'.of_W (W.one hstep)
        have hpart : ∃ S₂, W B (node v M) (size (node v M) + size (node v M) ^ 2) S₁ S₂ ∧
            Kan B (node v M) (cnt S₁ (node v M)) S₂ := by
          by_cases hz : ∃ C ∈ M, g C ≠ 0
          · obtain ⟨C, hC, hgC⟩ := hz
            obtain ⟨S₂, a1, a2, a3⟩ := closeRoot hgV hcM hsM₁ hvS₁ hadm hC
              (Nat.one_le_iff_ne_zero.2 hgC) (ins_rem C (hgV.kid hC)).2
            have hfree : Free B M (dec g C) := by
              refine Or.inr ⟨C, hC, hadm.mono fun c _ => ?_⟩
              unfold inc dec
              split_ifs <;> omega
            obtain ⟨S₃, b1, b2⟩ := norm_cnt hgV (dec_le hcM) a3 a2 hfree
            refine ⟨S₃, (a1.trans b1).mono ?_, ?_⟩
            · have := size_lt_of_mem (v := v) hC
              omega
            · rw [a1.cnt_eq hgV]; exact b2
          · push Not at hz
            refine ⟨S₁, W.nil ((ok_node.1 hok₁).1 _ hVmem) (Eqv.refl _ _), ?_⟩
            have hdd : dd B M = 0 := by
              rw [dd_eq_zero_iff]
              refine Fits.mono hadm fun c hc => ?_
              rw [if_pos (hz c hc)]
            have hcnt : cnt S₁ (node v M) = (M.map (need B)).sum := by
              rw [cnt_node, if_neg hvS₁, hsM₁.cnt hgV hcM]
              have : (M.map g).sum = 0 := by
                rw [List.map_congr_left hz]; simp
              omega
            rw [hcnt, kan_node]
            refine ⟨by simp [hvS₁], ?_⟩
            intro c hc
            have h1 := hsM₁ c hc
            rw [hz c hc] at h1
            rw [show (M.map (need B)).sum - 1 - (M.map (need B)).sum = 0 by omega, gs_zero]
            exact h1
        obtain ⟨S₂, hW, hkan⟩ := hpart
        obtain ⟨S₃, h1, h2⟩ := reroot_fin hg' hNR₁ hwS₁ (fun _ _ => Nat.zero_le _) hsM'₁ hW hkan
        refine ⟨S₃, hsame.symm.W (((W.one hstep).trans h1).mono ?_), ?_⟩
        · rw [← hsame.size]
          omega
        · rw [hnc, hstep.cnt_eq hg']; exact h2
      · -- the tight case: the two canonical states coincide
        have hskip : g = gs B M j := gs_skip B hV'0
        have hlt : j < dd B M := by
          by_contra hge
          push Not at hge
          exact hadm (by rw [hskip]; exact (adm_gs_iff B).2 hge)
        have hfV := ((fat_node.1 (hNR'.fat hg')).1 _ hVmem).need_le
        rw [need_node, cnt_node, if_pos hvS, hsM.cnt hgV hcM] at hfV
        have hdd : dd B M = j + 1 := by omega
        have hneedV : need B (node v M) = (M.map (need B)).sum + (j + 1) := by
          rw [need_node, hdd]
        refine ⟨S, W.nil hNR.1 (Eqv.refl _ _), ?_⟩
        rw [kan_node]
        have hN' : ((node v M :: M').map (need B)).sum = n := by
          rw [List.map_cons, List.sum_cons, hneedV, ← hneedV']
          omega
        rw [hN']
        refine ⟨by simp [hwS], ?_⟩
        rw [show n - 1 - n = 0 by omega]
        intro c hc
        rw [gs_zero, add_zero]
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [kan_node]
          refine ⟨by simp only [hvS, true_iff]; omega, ?_⟩
          rw [show need B (node v M) - 1 - (M.map (need B)).sum = j by omega, ← hskip]
          exact hsM
        · have := hsM' c hc
          rw [hM'0] at this
          exact this
    · have hnN : ¬ N < n := fun h => hvS (hv.2 h)
      have hj0 : j = 0 := by omega
      have hdd : dd B M = 0 := dd_mono hML (by omega)
      have hg0 : ∀ c, g c = 0 := fun c => by rw [hgdef, hj0]; exact gs_zero B L c
      have hneedV : need B (node v M) = (M.map (need B)).sum := by rw [need_node, hdd]; rfl
      refine ⟨S, W.nil hNR.1 (Eqv.refl _ _), ?_⟩
      rw [kan_node]
      have hN' : ((node v M :: M').map (need B)).sum = n := by
        rw [List.map_cons, List.sum_cons, hneedV, ← hneedV']
        omega
      rw [hN']
      refine ⟨by simp [hwS], ?_⟩
      rw [show n - 1 - n = 0 by omega]
      intro c hc
      rw [gs_zero, add_zero]
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [kan_node]
        refine ⟨by simp only [hvS, false_iff]; omega, ?_⟩
        rw [show need B (node v M) - 1 - (M.map (need B)).sum = 0 by omega]
        intro c hc
        have h1 := hsM c hc
        rw [hg0] at h1
        rw [gs_zero]
        exact h1
      · have := hsM' c hc
        rw [hM'0] at this
        exact this

end RT

end TreePathCovers
