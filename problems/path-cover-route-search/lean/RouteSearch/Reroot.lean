import RouteSearch.Slides

/-!
# The slides of a change of the root
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} [LinearOrder V] (B : ℕ)

/-- normalisation at the new root -/
def finS (v w : V) (M M' : List (RT V)) (a i : ℕ) : List (V × V) :=
  normS B w (node v M :: M')
    ((node v M :: M').map fun c => if c = node v M then a else gs B M' i c).sum
    ((node v M :: M').map fun c => if c = node v M then a else gs B M' i c).sum
    (fun c => if c = node v M then a else gs B M' i c)

/-- the old root is refilled -/
def closeS (v : V) (M : List (RT V)) (g : RT V → ℕ) : List (V × V) :=
  if (M.map g).sum = 0 then []
  else
    match (seq B M)[(M.map g).sum - 1]? with
    | some C => (C.root, v) :: remS B (size C) C (need B C + g C)
    | none => []

/-- the root of the packing with `n` tokens moves from `v` to its child `w` -/
def rerootS (v w : V) (M M' : List (RT V)) (n : ℕ) : List (V × V) :=
  if (M'.map (need B)).sum < need B (node w M') +
      gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum) (node w M') then
    [] ++ finS B v w M M'
      ((if ((node w M' :: M).map (need B)).sum < n then 1 else 0) + ((M.map (need B)).sum +
        (M.map (gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum))).sum) -
          need B (node v M))
      (need B (node w M') + gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum)
        (node w M') - 1 - (M'.map (need B)).sum)
  else if ((node w M' :: M).map (need B)).sum < n ∧
      adm B M (gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum)) then
    [(v, w)] ++ (closeS B v M
      (gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum)) ++
      finS B v w M M' ((M.map (need B)).sum +
        (M.map (gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum))).sum -
          need B (node v M)) 0)
  else []

variable {B}

/-- last step of the change of the root: the new root is occupied -/
theorem finS_spec {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M')))
    {i : ℕ} {S S₁ : Finset V} (hNR : NR B (node w (node v M :: M')) S) (hw : w ∈ S)
    (hiM : i ≤ (M'.map (cap B)).sum) (hs' : Sides B M' (gs B M' i) S) {m : ℕ}
    {l : List (V × V)} (hW : Q B (node v M) l m S S₁) (hk : Kan B (node v M) (cnt S (node v M)) S₁) {D : ℕ}
    (hD : size (node w (node v M :: M')) ≤ D ∨ (chg B v M' ≤ D ∧
      (i ≤ D ∨ cnt S (node v M) = size (node v M)))) :
    ∃ S₂, Q B (node w (node v M :: M'))
      (l ++ finS B v w M M' (cnt S (node v M) - need B (node v M)) i) (m + D * (size (node w (node v M :: M')) + 1)) S S₂ ∧
      Kan B (node w (node v M :: M')) (cnt S (node w (node v M :: M'))) S₂ := by
  have hnot : node v M ∉ M' := (List.nodup_cons.1 hg.nodup).1
  have hmem : node v M ∈ node v M :: M' := by simp
  have hW' := hW.lift hg hmem S (Eqv.refl _ _) hw (ok_node.1 hNR.1).1
  set R := patch (node v M) S S₁ with hR
  have hwR : w ∈ R := (mem_patch_of_notMem (hg.notMem hmem)).2 hw
  have hfat := ((fat_node.1 (hNR.fat hg)).1 _ hmem).need_le
  have hcl := cnt_le S (node v M)
  have hndM' : M'.Nodup := (List.nodup_cons.1 hg.nodup).2
  have hc' : ∀ c ∈ M', gs B M' i c ≤ cap B c := fun c _ => gs_le_cap B hndM' i c
  set h : RT V → ℕ := fun c => if c = node v M then cnt S (node v M) - need B (node v M)
    else gs B M' i c with hh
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
    · have e2 : h c = gs B M' i c := by simp only [hh, if_neg e]
      rw [e2]
      have hcM := (List.mem_cons.1 hc).resolve_left e
      refine (hs' c hcM).congr fun x hx => ?_
      rw [hR, mem_patch_of_notMem]
      exact fun hx' => e (hg.eq_of_mem hc hmem hx hx')
  have hfree : Free B (node v M :: M') h :=
    (hNR.of_W hW'.W).free hg hwR fun c hc => (hsides.spec hg hcap hc).2.1
  have hδ : ((node v M :: M').map fun c => h c - gs B (node v M :: M')
      ((node v M :: M').map h).sum c).sum ≤ D := by
    rcases hD with hD | ⟨hD, hiD⟩
    · have h1 : ((node v M :: M').map fun c => h c - gs B (node v M :: M')
          ((node v M :: M').map h).sum c).sum ≤ ((node v M :: M').map h).sum :=
        List.sum_le_sum fun c _ => Nat.sub_le _ _
      have h2 : ((node v M :: M').map h).sum ≤ ((node v M :: M').map (cap B)).sum :=
        List.sum_le_sum hcap
      have h3 := cap_sum (B := B) (node v M :: M')
      have h4 := size_node w (node v M :: M')
      omega
    · have hJcap : ((node v M :: M').map h).sum ≤ ((node v M :: M').map (cap B)).sum :=
        List.sum_le_sum hcap
      have hM'sum : (M'.map h).sum = i := by
        rw [← gs_sum B hndM' hiM]
        congr 1
        refine List.map_congr_left fun c hc => ?_
        have e : c ≠ node v M := fun e => hnot (e ▸ hc)
        simp only [hh, if_neg e]
      have hJ : ((node v M :: M').map h).sum = h (node v M) + i := by
        rw [List.map_cons, List.sum_cons, hM'sum]
      have hVcap := hcap (node v M) hmem
      set J := ((node v M :: M').map h).sum with hJdef
      set t := gs B (node v M :: M') J (node v M) with ht
      have htcap : t ≤ cap B (node v M) := gs_le_cap B hg.nodup J _
      rw [List.map_cons, List.sum_cons]
      have hrest : (M'.map fun c => h c - gs B (node v M :: M') J c).sum =
          (M'.map fun c => gs B M' i c - gs B M' (J - t) c).sum := by
        congr 1
        refine List.map_congr_left fun c hc => ?_
        have e : c ≠ node v M := fun e => hnot (e ▸ hc)
        rw [gs_restrict B hg.nodup hg.inj J e]
        simp only [hh, if_neg e, ht]
      rw [hrest]
      rcases Nat.lt_or_ge (h (node v M)) t with hlt | hge
      · have h1 : (M'.map fun c => gs B M' i c - gs B M' (J - t) c).sum ≤
            (M'.map (gs B M' i)).sum := List.sum_le_sum fun c _ => Nat.sub_le _ _
        rw [gs_sum B hndM' hiM] at h1
        rcases hiD with hiD | hiD
        · omega
        · exfalso
          have : h (node v M) = cap B (node v M) := by
            simp only [hh, if_true, cap, hiD]
          omega
      · have h1 : (M'.map fun c => gs B M' i c - gs B M' (J - t) c).sum = 0 := by
          rw [List.sum_eq_zero]
          intro x hx
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
          have := gs_mono B M' (show i ≤ J - t by omega) c
          omega
        rw [h1]
        rcases Nat.lt_or_ge t (h (node v M)) with hlt | hle
        · have h2 := gs_short hg.nodup hg.inj hJcap (by omega : t < cap B (node v M))
          rw [root_node, ← ht] at h2
          omega
        · omega
  obtain ⟨S₂, h1, h2⟩ := normS_cnt hg hcap hsides hwR hfree hδ
  refine ⟨S₂, hW'.trans h1, ?_⟩
  rw [hW'.cnt_eq hg]
  exact h2

/-- The root of the packing moves along one edge. -/
theorem rerootS_spec {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) {S : Finset V}
    (hNR : NR B (node v (node w M' :: M)) S) {n : ℕ} (hn : n = cnt S (node v (node w M' :: M)))
    (hk : Kan B (node v (node w M' :: M)) n S) {D : ℕ}
    (hD : size (node v (node w M' :: M)) ≤ D ∨ (chg B v M' ≤ D ∧ ∀ c ∈ M, c.root < w)) :
    ∃ S', Q B (node v (node w M' :: M)) (rerootS B v w M M' n) ((D + 1) * (size (node v (node w M' :: M)) + 1)) S S' ∧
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
  have hcapM' := cap_sum (B := B) M'
  have hszV' := size_node w M'
  have hgV'cap := hcL _ hV'L
  have hneedltV' := need_lt_size B (node w M')
  have hMnd : M.Nodup := (List.nodup_cons.1 hg.nodup).2
  have hres : ∀ c ∈ M, g c = gs B M (j - g (node w M')) c := by
    intro c hc
    have hne : c ≠ node w M' := fun e => hV'M (e ▸ hc)
    exact gs_restrict B hg.nodup hg.inj j hne
  have hMeq : j - g (node w M') = (M.map g).sum := by omega
  have hjM : (M.map g).sum ≤ (M.map (cap B)).sum := List.sum_le_sum hcM
  by_cases hwS : w ∈ S
  · -- the new root is occupied
    have hcV : cnt S (node v M) =
        (if N < n then 1 else 0) + ((M.map (need B)).sum + (M.map g).sum) := by
      rw [cnt_node, hsM.cnt hgV hcM]
      simp only [hv]
    have hpart : ∃ S₁, Q B (node v M) [] 0 S S₁ ∧
        Kan B (node v M) (cnt S (node v M)) S₁ := by
      by_cases hvS : v ∈ S
      · refine ⟨S, Q.nil ((ok_node.1 hNR'.1).1 _ hVmem) (Eqv.refl _ _), ?_⟩
        rw [cnt_node, if_pos hvS, hsM.cnt hgV hcM, kan_node]
        refine ⟨by simp only [hvS, true_iff]; omega, ?_⟩
        rw [show 1 + ((M.map (need B)).sum + (M.map g).sum) - 1 - (M.map (need B)).sum =
          (M.map g).sum by omega]
        intro c hc
        have h1 := hsM c hc
        rw [hres c hc, hMeq] at h1
        exact h1
      · have hnN : ¬ N < n := fun h => hvS (hv.2 h)
        have hj0 : j = 0 := by omega
        have hdd : dd B M = 0 := dd_mono hML (by omega)
        have hg0 : ∀ c, g c = 0 := fun c => by rw [hgdef, hj0]; exact gs_zero B L c
        refine ⟨S, Q.nil ((ok_node.1 hNR'.1).1 _ hVmem) (Eqv.refl _ _), ?_⟩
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
    have hi : need B (node w M') + g (node w M') - 1 - (M'.map (need B)).sum ≤
        (M'.map (cap B)).sum := by
      unfold cap at hgV'cap
      omega
    have hD' : size (node w (node v M :: M')) ≤ D ∨ (chg B v M' ≤ D ∧
        (need B (node w M') + g (node w M') - 1 - (M'.map (need B)).sum ≤ D ∨
          cnt S (node v M) = size (node v M))) := by
      rcases hD with hD | ⟨hD, hord⟩
      · left; rw [← hsame.size]; exact hD
      · right
        refine ⟨hD, ?_⟩
        rcases Nat.lt_or_ge (g (node w M')) 2 with hlt | hge
        · left
          have h1 := need_node B w M'
          have h2 := dd_le_length B M'
          have h3 : M'.length ≤ chg B v M' := Nat.le_add_left _ _
          omega
        · right
          have hfull : ∀ c ∈ M, g c = cap B c := fun c hc =>
            gs_full B hg.nodup (x := node w M') (y := c) (hML hc) (hord c hc) hge
          have hvS : v ∈ S := hv.2 (by omega)
          rw [cnt_node, if_pos hvS, hsM.cnt hgV hcM, size_node, List.map_congr_left hfull]
          have := cap_sum (B := B) M
          omega
    obtain ⟨S₂, h1, h2⟩ := finS_spec hg' hNR' hwS hi hsM' hW hkan hD'
    have e0 : rerootS B v w M M' n = [] ++ finS B v w M M' (cnt S (node v M) - need B (node v M))
        (need B (node w M') + g (node w M') - 1 - (M'.map (need B)).sum) := by
      unfold rerootS
      rw [if_pos (hw'.1 hwS), hcV]
    rw [e0]
    refine ⟨S₂, hsame.symm.Q (h1.mono ?_), by rw [hnc]; exact h2⟩
    rw [← hsame.size, add_mul]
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
        have hstep : StepAt B (node w (node v M :: M')) v w S S₁ := by
          refine ⟨hNR'.1, hok₁, ?_, hvS, hwS, hvS₁, hwS₁, ?_⟩
          · exact Adj.up (c := node v M) (by simp)
          · intro x _ h1 h2
            simp [hS₁, h1, h2]
        have hNR₁ := hNR'.of_W (Q.one hstep).W
        have hcV₁ : cnt S₁ (node v M) = (M.map (need B)).sum + (M.map g).sum := by
          rw [cnt_node, if_neg hvS₁, hsM₁.cnt hgV hcM, Nat.zero_add]
        have hpart : ∃ S₂, Q B (node v M) (closeS B v M g) (size (node v M)) S₁ S₂ ∧
            Kan B (node v M) (cnt S₁ (node v M)) S₂ := by
          by_cases hz : ∃ C ∈ M, g C ≠ 0
          · have hpos : 0 < (M.map g).sum := by
              obtain ⟨C, hC, hgC⟩ := hz
              have := List.single_le_sum (l := M.map g) (by simp) _ (List.mem_map_of_mem hC)
              omega
            obtain ⟨C, hC, hget, he⟩ := gs_succ_get (B := B) (L := M) (j := (M.map g).sum - 1) (by omega)
            rw [show (M.map g).sum - 1 + 1 = (M.map g).sum by omega] at he
            have hgM : ∀ c ∈ M, g c = inc (gs B M ((M.map g).sum - 1)) C c := fun c hc => by
              rw [hres c hc, hMeq, he]
            have hgC : 1 ≤ g C := by rw [hgM C hC]; simp [inc]
            obtain ⟨S₂, a1, a2, a3⟩ := closeRootS hgV hcM hsM₁ hvS₁ hadm hC hgC
              (ins_remS C (hgV.kid hC)).2 le_rfl
            have e1 : closeS B v M g = (C.root, v) :: remS B (size C) C (need B C + g C) := by
              unfold closeS
              rw [if_neg (by omega), hget]
            rw [e1]
            refine ⟨S₂, a1.mono ?_, ?_⟩
            · exact size_lt_of_mem (v := v) hC
            · rw [a1.cnt_eq hgV, cnt_node, if_pos a2, a3.cnt hgV (dec_le hcM), kan_node]
              have hd : ∀ c ∈ M, dec g C c = gs B M ((M.map g).sum - 1) c := by
                intro c hc
                have h1 := hgM c hc
                unfold dec
                unfold inc at h1
                split_ifs at h1 ⊢ <;> omega
              have hdsum : (M.map (dec g C)).sum = (M.map g).sum - 1 := by
                rw [List.map_congr_left hd]
                exact gs_sum B hMnd (by omega)
              refine ⟨by simp only [a2, true_iff]; omega, ?_⟩
              rw [show 1 + ((M.map (need B)).sum + (M.map (dec g C)).sum) - 1 -
                (M.map (need B)).sum = (M.map g).sum - 1 by omega]
              intro c hc
              rw [← hd c hc]
              exact a3 c hc
          · push Not at hz
            have e1 : closeS B v M g = [] := by
              unfold closeS
              rw [if_pos (by rw [List.map_congr_left hz]; simp)]
            rw [e1]
            refine ⟨S₁, Q.nil ((ok_node.1 hok₁).1 _ hVmem) (Eqv.refl _ _), ?_⟩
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
        have hsM'₂ : Sides B M' (gs B M' 0) S₁ := fun c hc => by
          rw [gs_zero]; exact hsM'₁ c hc
        have hD' : size (node w (node v M :: M')) ≤ D ∨ (chg B v M' ≤ D ∧
            (0 ≤ D ∨ cnt S₁ (node v M) = size (node v M))) := by
          rcases hD with hD | ⟨hD, _⟩
          · left; rw [← hsame.size]; exact hD
          · exact Or.inr ⟨hD, Or.inl (Nat.zero_le _)⟩
        obtain ⟨S₃, h1, h2⟩ := finS_spec hg' hNR₁ hwS₁ (Nat.zero_le _) hsM'₂ hW hkan hD'
        have e0 : rerootS B v w M M' n = [(v, w)] ++ (closeS B v M g ++
            finS B v w M M' (cnt S₁ (node v M) - need B (node v M)) 0) := by
          unfold rerootS
          rw [if_neg (by rw [show gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum)
            (node w M') = 0 from hV'0]; exact fun h => hwS (hw'.2 h)), if_pos ⟨hNn, hadm⟩, hcV₁]
        rw [e0]
        refine ⟨S₃, hsame.symm.Q (((Q.one hstep).trans h1).mono ?_), ?_⟩
        · rw [← hsame.size, add_mul]
          omega
        · rw [hnc, hstep.step.cnt_eq hg']; exact h2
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
        have e0 : rerootS B v w M M' n = [] := by
          unfold rerootS
          rw [if_neg (by rw [show gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum)
            (node w M') = 0 from hV'0]; exact fun h => hwS (hw'.2 h)), if_neg fun h => hadm h.2]
        rw [e0]
        refine ⟨S, Q.nil hNR.1 (Eqv.refl _ _), ?_⟩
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
      have e0 : rerootS B v w M M' n = [] := by
        unfold rerootS
        rw [if_neg (by rw [show gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum)
          (node w M') = 0 from hV'0]; exact fun h => hwS (hw'.2 h)), if_neg fun h => hnN h.1]
      rw [e0]
      refine ⟨S, Q.nil hNR.1 (Eqv.refl _ _), ?_⟩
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

end RouteSearch
