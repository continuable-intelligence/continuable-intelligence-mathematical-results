import RouteSearch.Moves
import RouteSearch.Cuts
import RouteSearch.Up

/-!
# Counted programs for the change of the root and for one thawing step
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace RouteSearch

namespace RT

variable {V : Type} [LinearOrder V] [Cmp V] (B : ℕ)

/-- normalisation at the new root -/
def cfin (v w : V) (M M' : List (RT V)) (a i : ℕ) : T (List (V × V)) := do
  let rv ← crow B (node v M)
  let rows ← crows B M'
  let G ← cgl rows i
  cnormal B w ((rv, a) :: G)

open Classical in
theorem fin_list {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M'))) (a i : ℕ) :
    ((node v M :: M').map fun c => (mk B c, if c = node v M then a else gs B M' i c)) =
      (mk B (node v M), a) :: M'.map fun c => (mk B c, gs B M' i c) := by
  have hn := (List.nodup_cons.1 hg.nodup).1
  rw [List.map_cons, if_pos rfl]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [if_neg fun h => hn (by rw [← h]; exact hc)]

open Classical in
theorem fin_sum {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M'))) (a i : ℕ) :
    ((node v M :: M').map fun c => if c = node v M then a else gs B M' i c).sum =
      a + (M'.map (gs B M' i)).sum := by
  have hn := (List.nodup_cons.1 hg.nodup).1
  rw [List.map_cons, List.sum_cons, if_pos rfl]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  rw [if_neg fun h => hn (by rw [← h]; exact hc)]

theorem val_cfin {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M'))) (a i : ℕ) :
    (cfin B v w M M' a i).val = finS B v w M M' a i := by
  have hg1 : Good (node v M) := hg.kid (by simp)
  have hg2 : ∀ c ∈ M', Good c := fun c hc => hg.kid (by simp [hc])
  have hi : Inj M' := fun c hc c' hc' => hg.inj c (by simp [hc]) c' (by simp [hc'])
  simp only [cfin, T.val_bind, val_crow B hg1, val_crows B hg2, val_cgl B hi]
  rw [← fin_list B hg, val_cnormal B hg]
  rfl

theorem sum_gs_le (L L' : List (RT V)) (hn : L.Nodup) (j : ℕ) :
    (L'.map (gs B L j)).sum ≤ (L'.map size).sum :=
  List.sum_le_sum fun c _ => (gs_le_cap B hn j c).trans (Nat.sub_le _ _)

theorem length_finS {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M'))) {a : ℕ}
    (i : ℕ) {N : ℕ} (h : size (node w (node v M :: M')) < N) (ha : a ≤ N) :
    (finS B v w M M' a i).length ≤ 4 * N ^ 2 := by
  have hn : M'.Nodup := (List.nodup_cons.1 hg.nodup).2
  have h1 := sum_gs_le B M' M' hn i
  have hs := sum_lt h
  unfold finS
  rw [fin_sum B hg]
  refine (length_normS B _ _ _ _ _).trans ?_
  have h2 : a + (M'.map (gs B M' i)).sum ≤ 2 * N := by
    rw [List.map_cons, List.sum_cons] at hs; omega
  calc (a + (M'.map (gs B M' i)).sum) * (2 * ((node v M :: M').map size).sum + 2) ≤
      (2 * N) * (2 * N) := Nat.mul_le_mul h2 (by omega)
    _ = 4 * N ^ 2 := by ring

theorem cost_cfin {v w : V} {M M' : List (RT V)} (hg : Good (node w (node v M :: M'))) {a : ℕ}
    (i : ℕ) {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N) (h : size (node w (node v M :: M')) < N) (ha : a ≤ N) :
    (cfin B v w M M' a i).cost ≤ 1700 * N ^ 7 := by
  have hN : 1 ≤ N := by omega
  have hg1 : Good (node v M) := hg.kid (by simp)
  have hg2 : ∀ c ∈ M', Good c := fun c hc => hg.kid (by simp [hc])
  have hi : Inj M' := fun c hc c' hc' => hg.inj c (by simp [hc]) c' (by simp [hc'])
  have hn : M'.Nodup := (List.nodup_cons.1 hg.nodup).2
  have hs := sum_lt h
  have h0 := sum_gs_le B M' M' hn i
  have hs' := hs
  rw [List.map_cons, List.sum_cons] at hs'
  have h1 := cost_crow B (c := node v M) hb (M := N) (by omega)
  have h2 := cost_crows B (L := M') hN hb (by omega)
  have h3 := cost_cgl B (L := M') hN hb (by omega) i
  have h4 := cost_cnormal B hg (fun c => @ite _ (c = node v M) (Classical.propDecidable _) a (gs B M' i c))
    hb h (by
      have := fin_sum B hg a i
      have e : ((node v M :: M').map fun c => @ite _ (c = node v M) (Classical.propDecidable _) a
        (gs B M' i c)).sum = a + (M'.map (gs B M' i)).sum := by rw [← this]
      rw [e]; omega)
  have e : ((node v M :: M').map fun c => (mk B c, @ite _ (c = node v M) (Classical.propDecidable _) a
        (gs B M' i c))) = (mk B (node v M), a) :: M'.map fun c => (mk B c, gs B M' i c) := by
    rw [← fin_list B hg]
  rw [e] at h4
  have p1 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  simp only [cfin, T.cost_bind, val_crow B hg1, val_crows B hg2, val_cgl B hi]
  omega

/-- the old root is refilled -/
def cclose (v : V) (G : List (Row V × ℕ)) : T (List (V × V)) := do
  let s ← csum Prod.snd G
  let b ← T.eqn s 0
  if b then T.op [] else do
    let rows ← T.map (fun p => T.op p.1) G
    let sq ← cseq rows
    let C ← T.get? sq (s - 1)
    match C with
    | some C => do
      let x ← T.find? (fun p => T.test (p.1.c.root = C.c.root)) G
      match x with
      | some p => do
        let l ← crem B C.size C.c (C.need + p.2)
        T.op ((C.c.root, v) :: l)
      | none => T.op []
    | none => T.op []

theorem find_row {L : List (RT V)} (hi : Inj L) {C : RT V} (hC : C ∈ L) (g : RT V → ℕ) :
    (T.find? (fun p : Row V × ℕ => T.test (p.1.c.root = C.root)) (L.map fun c => (mk B c, g c))).val =
      some (mk B C, g C) := by
  rw [T.val_find?]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun p : Row V × ℕ =>
    (T.test (p.1.c.root = C.root)).val) (xs := L.map fun c => (mk B c, g c)) |>.2
    ⟨_, List.mem_map_of_mem hC, by simp [mk]⟩)
  rw [hx]
  have h1 := List.mem_of_find?_eq_some hx
  have h2 := List.find?_some hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
  have h3 : c.root = C.root := of_decide_eq_true h2
  rw [hi c hc C hC h3]

theorem map_fst_mk (L : List (RT V)) (g : RT V → ℕ) :
    ((L.map fun c => (mk B c, g c)).map fun p => p.1) = L.map (mk B) := by
  rw [List.map_map]; rfl

theorem val_cclose {v : V} {L : List (RT V)} (hg : Good (node v L)) (g : RT V → ℕ) :
    (cclose B v (L.map fun c => (mk B c, g c))).val = closeS B v L g := by
  have e2 : ((L.map fun c => (mk B c, g c)).map Prod.snd).sum = (L.map g).sum := by
    rw [List.map_map]; rfl
  rw [cclose, closeS]
  simp only [T.val_bind, val_csum, e2, T.val_eqn, decide_eq_true_eq]
  by_cases h0 : (L.map g).sum = 0
  · rw [if_pos h0, if_pos h0]
    rfl
  · rw [if_neg h0, if_neg h0]
    simp only [T.val_bind, T.val_map, T.val_op, map_fst_mk, val_cseq, T.val_get?, List.getElem?_map]
    generalize hC : (seq B L)[(L.map g).sum - 1]? = C
    cases C with
    | none => rfl
    | some C =>
      have hCL : C ∈ L := mem_seq B (List.mem_of_getElem? hC)
      simp only [Option.map_some, T.val_bind]
      have := find_row B hg.inj hCL g
      change (match (T.find? (fun p : Row V × ℕ => T.test (p.1.c.root = C.root))
        (L.map fun c => (mk B c, g c))).val with
        | some p => _
        | none => _ : T (List (V × V))).val = _
      rw [this]
      simp only [T.val_bind, T.val_op]
      change (C.root, v) :: (crem B (size C) C (need B C + g C)).val = _
      rw [val_crem B _ _ _ (hg.kid hCL)]

theorem cost_cclose {v : V} {L : List (RT V)} (hg : Good (node v L)) (g : RT V → ℕ) {N : ℕ}
    (hb : Cmp.bnd V ≤ 8 * N) (h : size (node v L) < N) :
    (cclose B v (L.map fun c => (mk B c, g c))).cost ≤ 200 * N ^ 6 := by
  have hN : 1 ≤ N := by omega
  have hs := sum_lt h
  have hll := length_le_sum L
  have h1 := cost_cseq B hN hb hs
  have h2 := length_cseq B L
  have h3 := T.cost_get?_le (cseq (L.map (mk B))).val ((L.map g).sum - 1)
  have p1 : N ^ 3 ≤ N ^ 6 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 1 ≤ N ^ 6 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p2
  have e2 : ((L.map fun c => (mk B c, g c)).map Prod.snd).sum = (L.map g).sum := by
    rw [List.map_map]; rfl
  rw [cclose]
  simp only [T.cost_bind, val_csum, e2, T.cost_eqn, cost_csum, List.length_map]
  generalize (T.eqn (L.map g).sum 0).val = b
  cases b
  swap
  · simp only [if_true, T.cost_op]; omega
  · simp only [Bool.false_eq_true, if_false, T.cost_bind, T.val_map, T.val_op, map_fst_mk, T.cost_map, T.cost_op, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_map]
    generalize hC : (T.get? (cseq (L.map (mk B))).val ((L.map g).sum - 1)).val = C
    cases C with
    | none => simp only [T.cost_op]; omega
    | some C =>
      have hC' := hC
      rw [val_cseq, T.val_get?, List.getElem?_map, Option.map_eq_some_iff] at hC'
      obtain ⟨c, hc, rfl⟩ := hC'
      have hcL : c ∈ L := mem_seq B (List.mem_of_getElem? hc)
      have hsz := size_le_sum hcL
      have h4 := T.cost_find?_le (p := fun p : Row V × ℕ => T.test (p.1.c.root = c.root))
        (l := L.map fun c => (mk B c, g c)) (b := 1) fun _ _ => by simp
      rw [List.length_map] at h4
      have h5 := cost_crem_size B (need B c + g c) hb (hg.kid hcL) (by omega)
      have h6 := find_row B hg.inj hcL g
      simp only [T.cost_bind]
      change _ + (_ + (_ + (_ + (_ + ((T.find? (fun p : Row V × ℕ => T.test (p.1.c.root = c.root))
        (L.map fun c => (mk B c, g c))).cost + (match (T.find? (fun p : Row V × ℕ =>
          T.test (p.1.c.root = c.root)) (L.map fun c => (mk B c, g c))).val with
        | some p => _
        | none => _ : T (List (V × V))).cost))))) ≤ _
      rw [h6]
      simp only [T.cost_bind, T.cost_op]
      have e3 : (crem B (mk B c).size (mk B c).c ((mk B c).need + g c)).cost =
        (crem B (size c) c (need B c + g c)).cost := rfl
      rw [e3]
      omega

theorem length_closeS (v : V) (L : List (RT V)) (g : RT V → ℕ) :
    (closeS B v L g).length ≤ (L.map size).sum + 1 := by
  unfold closeS
  split
  · simp
  · split
    · rename_i C hC
      have := size_le_sum (mem_seq B (List.mem_of_getElem? hC))
      have h2 := length_remS B (size C) C (need B C + g C)
      rw [List.length_cons]; omega
    · simp

/-- the root of the packing moves from `v` to its child `w` -/
def creroot (v w : V) (M M' : List (RT V)) (n : ℕ) : T (List (V × V)) := do
  let full ← crows B (node w M' :: M)
  let sF ← csum Row.need full
  let m ← T.op (n - 1 - sF)
  let G ← cgl full m
  match G with
  | [] => T.op []
  | p :: GM => do
    let rows ← crows B M'
    let s' ← csum Row.need rows
    let b ← T.lt s' (p.1.need + p.2)
    let sM ← csum (fun q => q.1.need) GM
    let gM ← csum Prod.snd GM
    let nv ← cneed B (node v M)
    let c ← T.lt sF n
    if b then do
      let a ← T.op ((if c then 1 else 0) + (sM + gM) - nv)
      let i ← T.op (p.1.need + p.2 - 1 - s')
      cfin B v w M M' a i
    else do
      let x ← cadm B GM
      if c && x then do
        let l ← cclose B v GM
        let a ← T.op (sM + gM - nv)
        let f ← cfin B v w M M' a 0
        let r ← T.append l f
        T.op ((v, w) :: r)
      else T.op []

theorem good_drop {v : V} {c : RT V} {M : List (RT V)} (hg : Good (node v (c :: M))) :
    Good (node v M) := by
  rw [good_node] at hg ⊢
  exact ⟨fun c hc => hg.1 c (by simp [hc]), fun c hc => hg.2.1 c (by simp [hc]),
    (List.pairwise_cons.1 hg.2.2).2⟩

theorem lt_iff {a b : ℕ} : (T.lt a b).val = true ↔ a < b := decide_eq_true_iff

theorem lt_ite {a b : ℕ} : (if (T.lt a b).val = true then 1 else 0) = if a < b then 1 else 0 := by
  by_cases h : a < b
  · rw [if_pos (lt_iff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (lt_iff.1 h')), if_neg h]

theorem val_creroot {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) (n : ℕ) :
    (creroot B v w M M' n).val = rerootS B v w M M' n := by
  have hgf := (same_flip (B := B) hg).good hg
  have hgw : Good (node w M') := hg.kid (by simp)
  have hgv : Good (node v M) := good_drop hg
  rw [creroot, rerootS]
  simp only [T.val_bind, val_crows B hg.kids, val_csum, T.val_op, List.map_map]
  have e : ∀ L : List (RT V), (L.map (Row.need ∘ mk B)).sum = (L.map (need B)).sum := fun _ => rfl
  rw [e]
  generalize hm : n - 1 - ((node w M' :: M).map (need B)).sum = m
  rw [val_cgl B hg.inj, List.map_cons]
  simp only [T.val_bind, val_crows B hgw.kids, val_csum, T.val_op, List.map_map, e,
    val_cneed B _ hgv]
  have e1 : (mk B (node w M')).need = need B (node w M') := rfl
  have e2 : (M.map ((fun q : Row V × ℕ => q.1.need) ∘ fun c => (mk B c, gs B (node w M' :: M) m c))).sum =
    (M.map (need B)).sum := rfl
  have e3 : (M.map (Prod.snd ∘ fun c => (mk B c, gs B (node w M' :: M) m c))).sum =
    (M.map (gs B (node w M' :: M) m)).sum := rfl
  rw [e1, e2, e3]
  by_cases h0 : (M'.map (need B)).sum < need B (node w M') + gs B (node w M' :: M) m (node w M')
  · rw [if_pos (lt_iff.2 h0), if_pos h0]
    simp only [T.val_bind, T.val_op, List.nil_append]
    rw [val_cfin B hgf, lt_ite]
  · rw [if_neg (fun h => h0 (lt_iff.1 h)), if_neg h0]
    simp only [T.val_bind]
    have ha := val_cadm B M (gs B (node w M' :: M) m)
    by_cases h1 : ((node w M' :: M).map (need B)).sum < n
    · by_cases h2 : adm B M (gs B (node w M' :: M) m)
      · rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨lt_iff.2 h1, ha.2 h2⟩), if_pos ⟨h1, h2⟩]
        simp only [T.val_bind, T.val_op, T.val_append]
        rw [val_cclose B hgv, val_cfin B hgf]
        rfl
      · rw [if_neg (by rw [Bool.and_eq_true, ha]; exact fun h => h2 h.2), if_neg (fun h => h2 h.2)]
        rfl
    · rw [if_neg (by rw [Bool.and_eq_true]; exact fun h => h1 (lt_iff.1 h.1)),
        if_neg (fun h => h1 h.1)]
      rfl

theorem reroot_a {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) (m : ℕ) {N : ℕ}
    (h : size (node v (node w M' :: M)) < N) :
    1 + ((M.map (need B)).sum + (M.map (gs B (node w M' :: M) m)).sum) ≤ N := by
  have hs := sum_lt h
  rw [List.map_cons, List.sum_cons] at hs
  have : (M.map (need B)).sum + (M.map (gs B (node w M' :: M) m)).sum ≤ (M.map size).sum := by
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun c _ => ?_
    have h1 := gs_le_cap B hg.nodup m c
    have h2 := need_lt_size B c
    unfold cap at h1
    omega
  have := size_pos (node w M')
  omega

theorem length_rerootS {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) (n : ℕ)
    {N : ℕ} (h : size (node v (node w M' :: M)) < N) :
    (rerootS B v w M M' n).length ≤ 6 * N ^ 2 := by
  have hgf := (same_flip (B := B) hg).good hg
  have hsf := (same_flip (B := B) hg).size
  have ha := reroot_a B hg (n - 1 - ((node w M' :: M).map (need B)).sum) h
  have hs := sum_lt h
  rw [List.map_cons, List.sum_cons] at hs
  have hN : N ≤ N ^ 2 := Nat.le_self_pow (by omega) _
  unfold rerootS
  split
  · rw [List.nil_append]
    refine (length_finS B hgf _ (hsf ▸ h) ?_).trans (by omega)
    split <;> omega
  · split
    · have h1 := length_closeS B v M (gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum))
      have h2 := length_finS B hgf (a := (M.map (need B)).sum +
        (M.map (gs B (node w M' :: M) (n - 1 - ((node w M' :: M).map (need B)).sum))).sum -
          need B (node v M)) 0 (hsf ▸ h) (by omega)
      rw [List.length_append, List.length_append, List.length_singleton]
      omega
    · simp

set_option maxHeartbeats 1600000 in
-- many linear bounds are added up in one goal
theorem cost_creroot {v w : V} {M M' : List (RT V)} (hg : Good (node v (node w M' :: M))) (n : ℕ)
    {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N) (h : size (node v (node w M' :: M)) < N) :
    (creroot B v w M M' n).cost ≤ 2300 * N ^ 7 := by
  have hN : 1 ≤ N := by omega
  have hgf := (same_flip (B := B) hg).good hg
  have hsf := (same_flip (B := B) hg).size
  have hgw : Good (node w M') := hg.kid (by simp)
  have hgv : Good (node v M) := good_drop hg
  have hs := sum_lt h
  have hs2 := hs
  rw [List.map_cons, List.sum_cons, size_node] at hs2
  have hl1 := length_le_sum M
  have hl2 := length_le_sum M'
  have p1 : N ^ 1 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 2 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p4 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p5 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  have p6 : N ^ 6 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p1
  rw [creroot]
  simp only [T.cost_bind, val_crows B hg.kids, val_csum, T.val_op, List.map_map, cost_csum, T.cost_op]
  have e : ∀ L : List (RT V), (L.map (Row.need ∘ mk B)).sum = (L.map (need B)).sum := fun _ => rfl
  rw [e]
  have ha0 := reroot_a B hg (n - 1 - ((node w M' :: M).map (need B)).sum) h
  generalize hm : n - 1 - ((node w M' :: M).map (need B)).sum = m at ha0 ⊢
  have a1 := cost_crows B hN hb hs
  have a2 := cost_cgl B hN hb hs m
  have a3 := cost_crows B (L := M') hN hb (by omega)
  have a4 := cost_cneed B (node v M) hb (M := N) (by rw [size_node]; omega)
  have a5 := cost_cadm B (st := M.map fun c => (mk B c, gs B (node w M' :: M) m c)) hN
    (by rw [List.length_map]; omega)
  have a6 := cost_cclose B hgv (gs B (node w M' :: M) m) hb (N := N) (by rw [size_node]; omega)
  rw [val_cgl B hg.inj, show ((node w M' :: M).map fun c => (mk B c, gs B (node w M' :: M) m c)) =
    (mk B (node w M'), gs B (node w M' :: M) m (node w M')) ::
      M.map fun c => (mk B c, gs B (node w M' :: M) m c) from rfl]
  simp only [T.cost_bind, val_crows B hgw.kids, val_csum, T.val_op, List.map_map, e,
    val_cneed B _ hgv, T.cost_op, T.cost_lt, cost_csum, List.length_map,
    List.length_cons]
  have e1 : (mk B (node w M')).need = need B (node w M') := rfl
  have e2 : (M.map ((fun q : Row V × ℕ => q.1.need) ∘ fun c => (mk B c, gs B (node w M' :: M) m c))).sum =
    (M.map (need B)).sum := rfl
  have e3 : (M.map (Prod.snd ∘ fun c => (mk B c, gs B (node w M' :: M) m c))).sum =
    (M.map (gs B (node w M' :: M) m)).sum := rfl
  rw [e1, e2, e3]
  by_cases h0 : (M'.map (need B)).sum < need B (node w M') + gs B (node w M' :: M) m (node w M')
  · rw [if_pos (lt_iff.2 h0)]
    simp only [T.cost_bind, T.cost_op, T.val_op, lt_ite]
    generalize hq : (if ((node w M' :: M).map (need B)).sum < n then 1 else 0) +
      ((M.map (need B)).sum + (M.map (gs B (node w M' :: M) m)).sum) - need B (node v M) = q
    have hq' : q ≤ N := by
      rw [← hq]; split <;> omega
    have a7 := cost_cfin B hgf (a := q) (need B (node w M') + gs B (node w M' :: M) m (node w M') - 1 -
      (M'.map (need B)).sum) hb (hsf ▸ h) hq'
    omega
  · rw [if_neg (fun h => h0 (lt_iff.1 h))]
    simp only [T.cost_bind]
    generalize ((T.lt ((node w M' :: M).map (need B)).sum n).val &&
      (cadm B (M.map fun c => (mk B c, gs B (node w M' :: M) m c))).val) = b
    cases b
    swap
    · simp only [if_true, T.cost_bind, T.cost_op, T.val_op, T.cost_append]
      have a7 := cost_cfin B hgf (a := (M.map (need B)).sum + (M.map (gs B (node w M' :: M) m)).sum -
        need B (node v M)) 0 hb (hsf ▸ h) (by omega)
      have a8 := length_closeS B v M (gs B (node w M' :: M) m)
      rw [val_cclose B hgv]
      clear ha0 hm h0 hsf hb hgf hgw hgv hg h e e1 e2 e3
      omega
    · simp only [Bool.false_eq_true, if_false, T.cost_op]; omega

/-- the root of the packing moves from the root of the part to the top -/
def cup : Ctx V → RT V → ℕ → T (List (V × V))
  | [], _, _ => T.op []
  | (w, R₁, R₂) :: X, c, n => do
    let u ← cupl X
    let a ← T.append R₁ R₂
    let l ← T.append u a
    let s ← creroot B c.root w c.kids l n
    let b ← T.append R₁ (c :: R₂)
    let r ← cup X (node w b) n
    T.append s r

theorem val_cup : ∀ (X : Ctx V) (c : RT V) (n : ℕ), Good (plug X c) →
    (cup B X c n).val = upS B X c n := by
  intro X
  induction X with
  | nil => intro c n _; rfl
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ n hg
    have hgf : Good (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) :=
      (same_foc (B := B) ((w, R₁, R₂) :: X) (node v M) hg).good hg
    rw [cup, upS]
    simp only [T.val_bind, T.val_append, val_cupl]
    rw [ih _ _ hg]
    change (creroot B v w M _ n).val ++ _ = _
    rw [val_creroot B hgf]
    rfl

theorem length_upS : ∀ (X : Ctx V) (c : RT V) (n : ℕ) {N : ℕ}, Good (plug X c) → size (plug X c) < N →
    (upS B X c n).length ≤ X.length * (6 * N ^ 2) := by
  intro X
  induction X with
  | nil => intro c n N _ _; simp [upS]
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ n N hg h
    have hgf : Good (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) :=
      (same_foc (B := B) ((w, R₁, R₂) :: X) (node v M) hg).good hg
    have hsz : size (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) < N :=
      (size_foc ((w, R₁, R₂) :: X) v M).trans_lt h
    have h1 := length_rerootS B hgf n hsz
    have h2 := ih (node w (R₁ ++ node v M :: R₂)) n hg h
    rw [upS, List.length_append, List.length_cons, add_mul, one_mul]
    simp only [root, kids]
    omega

theorem cost_cup : ∀ (X : Ctx V) (c : RT V) (n : ℕ) {N : ℕ}, Cmp.bnd V ≤ 8 * N → Good (plug X c) →
    size (plug X c) < N → (cup B X c n).cost ≤ X.length * (2400 * N ^ 7) + 1 := by
  intro X
  induction X with
  | nil => intro c n N _ _ _; simp [cup]
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ n N hb hg h
    have hN : 1 ≤ N := by omega
    have hgf : Good (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) :=
      (same_foc (B := B) ((w, R₁, R₂) :: X) (node v M) hg).good hg
    have hsz : size (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) < N :=
      (size_foc ((w, R₁, R₂) :: X) v M).trans_lt h
    have h1 := length_rerootS B hgf n hsz
    have h2 := ih (node w (R₁ ++ node v M :: R₂)) n hb hg h
    have h3 := cost_creroot B hgf n hb hsz
    have h4 := ctx_len ((w, R₁, R₂) :: X) (node v M)
    rw [List.map_cons, List.sum_cons, List.length_cons] at h4
    dsimp only at h4
    have h5 := cost_cupl X
    have h6 := length_upl X
    have p1 : N ^ 1 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
    have p2 : N ^ 2 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by omega)
    rw [pow_one] at p1
    rw [cup, List.length_cons, add_mul, one_mul]
    simp only [T.cost_bind, T.cost_append, T.val_append, val_cupl]
    change _ + (_ + (_ + ((creroot B v w M (upl X ++ (R₁ ++ R₂)) n).cost + (_ + (_ +
      ((creroot B v w M (upl X ++ (R₁ ++ R₂)) n).val.length + 1)))))) ≤ _
    rw [val_creroot B hgf]
    omega

/-- the reversed list of slides -/
def crev (l : List (V × V)) : T (List (V × V)) := do
  let a ← T.map (fun p => T.op (p.2, p.1)) l
  T.revAux a []

@[simp] theorem val_crev (l : List (V × V)) : (crev l).val = rev l := by
  simp [crev, T.val_revAux, rev]

@[simp] theorem cost_crev (l : List (V × V)) : (crev l).cost = 3 * l.length + 2 := by
  simp [crev, T.cost_revAux, T.cost_map]; omega

/-- the part above the vertex is brought to the canonical state for the neighbour -/
def cside (S : List V) : Ctx V → T (List (V × V))
  | [] => T.op []
  | (w, R₁, R₂) :: X => do
    let a ← T.append R₁ R₂
    let p ← cplug X (node w a)
    let n ← ccnt S p
    let l ← cup B X (node w a) n
    crev l

theorem val_cside (S : List V) {X : Ctx V} {c : RT V} (hg : Good (plug X c)) :
    (cside B S X).val = sideS B S.toFinset X := by
  cases X with
  | nil => rfl
  | cons e X =>
    obtain ⟨w, R₁, R₂⟩ := e
    have hg' : Good (plug X (node w (R₁ ++ R₂))) := good_remove hg
    rw [cside, sideS]
    simp only [T.val_bind, T.val_append, val_cplug, val_ccnt, val_crev]
    rw [val_cup B _ _ _ hg']

theorem size_remove (X : Ctx V) (w : V) (R₁ R₂ : List (RT V)) (c : RT V) :
    size (plug X (node w (R₁ ++ R₂))) ≤ size (plug ((w, R₁, R₂) :: X) c) := by
  rw [size_plug, size_plug]
  simp only [size_node, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem length_sideS (S : Finset V) {X : Ctx V} {c : RT V} (hg : Good (plug X c)) {N : ℕ}
    (h : size (plug X c) < N) : (sideS B S X).length ≤ X.length * (6 * N ^ 2) := by
  cases X with
  | nil => simp [sideS]
  | cons e X =>
    obtain ⟨w, R₁, R₂⟩ := e
    have hg' : Good (plug X (node w (R₁ ++ R₂))) := good_remove hg
    have h1 := size_remove X w R₁ R₂ c
    rw [sideS, length_rev, List.length_cons, add_mul]
    have := length_upS B X (node w (R₁ ++ R₂)) (cnt S (plug X (node w (R₁ ++ R₂)))) hg' (h1.trans_lt h)
    omega

theorem ctx_mul {X : Ctx V} {c : RT V} {N : ℕ} (h : size (plug X c) < N) (Q : ℕ) :
    X.length * Q ≤ N * Q := Nat.mul_le_mul_right _ (by have := ctx_len X c; omega)

theorem cost_cside {S : List V} {X : Ctx V} {c : RT V} (hg : Good (plug X c)) {N : ℕ}
    (hb : Cmp.bnd V ≤ 8 * N) (hS : S.length < N) (h : size (plug X c) < N) :
    (cside B S X).cost ≤ 2450 * N ^ 8 := by
  have hN : 1 ≤ N := by omega
  have p1 : N ^ 1 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 2 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p1
  cases X with
  | nil => rw [cside, T.cost_op]; omega
  | cons e X =>
    obtain ⟨w, R₁, R₂⟩ := e
    have hg' : Good (plug X (node w (R₁ ++ R₂))) := good_remove hg
    have h1 := (size_remove X w R₁ R₂ c).trans_lt h
    have h2 := ctx_len ((w, R₁, R₂) :: X) c
    rw [List.map_cons, List.sum_cons, List.length_cons] at h2
    dsimp only at h2
    have h3 := cost_ccnt hS h1
    rw [cside]
    simp only [T.cost_bind, T.cost_append, T.val_append, val_cplug, cost_crev, cost_cplug, val_ccnt]
    generalize cnt S.toFinset (plug X (node w (R₁ ++ R₂))) = n
    have h4 := cost_cup B X (node w (R₁ ++ R₂)) n hb hg' h1
    have h5 := length_upS B X (node w (R₁ ++ R₂)) n hg' h1
    rw [← val_cup B _ _ _ hg'] at h5
    have h6 := ctx_mul h1 (2400 * N ^ 7)
    have h7 := ctx_mul h1 (6 * N ^ 2)
    have e1 : N * (2400 * N ^ 7) = 2400 * N ^ 8 := by ring
    have e2 : N * (6 * N ^ 2) = 6 * N ^ 3 := by ring
    omega

/-- the numbers of movable tokens of the neighbouring parts -/
def cgr (S : List V) (L : List (RT V)) : T (List (Row V × ℕ)) :=
  T.map (fun c => do
    let r ← crow B c
    let n ← ccnt S c
    T.op (r, n - r.need)) L

theorem val_cgr (S : List V) {L : List (RT V)} (hg : ∀ c ∈ L, Good c) :
    (cgr B S L).val = L.map fun c => (mk B c, cnt S.toFinset c - need B c) := by
  rw [cgr, T.val_map]
  refine List.map_congr_left fun c hc => ?_
  simp only [T.val_bind, T.val_op, val_crow B (hg c hc), val_ccnt]
  rfl

theorem cost_cgr {S : List V} {L : List (RT V)} {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N) (hS : S.length < N)
    (hl : (L.map size).sum < N) : (cgr B S L).cost ≤ 77 * N ^ 5 := by
  have hN : 1 ≤ N := by omega
  have hll := length_le_sum L
  refine T.cost_map_pow (k := 75) (e := 4) hN (by omega) fun c hc => ?_
  have hsz := size_le_sum hc
  have h1 := cost_crow B (c := c) hb (M := N) (by omega)
  have h2 := cost_ccnt (t := c) hS (by omega)
  have p1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by omega)
  have p2 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN
  simp only [T.cost_bind, T.cost_op]
  omega

/-- the slides of one thawing step -/
def cthaw (S : List V) (X : Ctx V) (r : V) (M : List (RT V)) : T (List (V × V)) := do
  let u ← cupl X
  let L ← T.append u M
  let gr ← cgr B S L
  let s ← cside B S X
  let nm ← cnormal B r gr
  let p ← cplug X (node r M)
  let n ← ccnt S p
  let up ← cup B X (node r M) n
  let a ← T.append s nm
  T.append a up

theorem val_cthaw (S : List V) {X : Ctx V} {r : V} {M : List (RT V)} (hg : Good (plug X (node r M))) :
    (cthaw B S X r M).val = thawS B S.toFinset X r M := by
  have hgf : Good (node r (upl X ++ M)) := (same_foc (B := B) X (node r M) hg).good hg
  simp only [cthaw, T.val_bind, T.val_append, val_cupl, val_cplug, val_ccnt, val_cgr B S hgf.kids,
    val_cside B S hg, val_cup B _ _ _ hg, val_cnormal B hgf, thawS]

theorem sum_cnt_le (S : Finset V) (L : List (RT V)) :
    (L.map fun c => cnt S c - need B c).sum ≤ (L.map size).sum :=
  List.sum_le_sum fun c _ => (Nat.sub_le _ _).trans (cnt_le S c)

theorem length_thawS (S : Finset V) {X : Ctx V} {r : V} {M : List (RT V)}
    (hg : Good (plug X (node r M))) {N : ℕ} (h : size (plug X (node r M)) < N) :
    (thawS B S X r M).length ≤ 14 * N ^ 3 := by
  have hsz := (size_foc X r M).trans_lt h
  have hs := sum_lt hsz
  have hN : 1 ≤ N := by omega
  have h1 := length_sideS B S hg h
  have h2 := length_upS B X (node r M) (cnt S (plug X (node r M))) hg h
  have h3 := ctx_mul h (6 * N ^ 2)
  have e2 : N * (6 * N ^ 2) = 6 * N ^ 3 := by ring
  have h4 := length_normS B r (upl X ++ M) ((upl X ++ M).map fun c => cnt S c - need B c).sum
    ((upl X ++ M).map fun c => cnt S c - need B c).sum (fun c => cnt S c - need B c)
  have h5 := sum_cnt_le B S (upl X ++ M)
  have h6 : ((upl X ++ M).map fun c => cnt S c - need B c).sum * (2 * ((upl X ++ M).map size).sum + 2) ≤
      N * (2 * N) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : N * (2 * N) = 2 * N ^ 2 := by ring
  have p1 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by omega)
  unfold thawS
  rw [List.length_append, List.length_append]
  omega

theorem cost_cthaw {S : List V} {X : Ctx V} {r : V} {M : List (RT V)} (hg : Good (plug X (node r M)))
    {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N) (hS : S.length < N) (h : size (plug X (node r M)) < N) :
    (cthaw B S X r M).cost ≤ 6500 * N ^ 8 := by
  have hgf : Good (node r (upl X ++ M)) := (same_foc (B := B) X (node r M) hg).good hg
  have hsz := (size_foc X r M).trans_lt h
  have hs := sum_lt hsz
  have hN : 1 ≤ N := by omega
  have p1 : N ^ 1 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 2 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p5 : N ^ 5 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p7 : N ^ 7 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p1
  have a1 := ctx_len X (node r M)
  have a2 := cost_cupl X
  have a3 := length_upl X
  have a4 := cost_cgr B (L := upl X ++ M) hb hS hs
  have a5 := cost_cside B hg hb hS h
  have a6 := cost_cnormal B hgf (fun c => cnt S.toFinset c - need B c) hb hsz (by
    have := sum_cnt_le B S.toFinset (upl X ++ M); omega)
  have a7 := cost_ccnt hS h
  have a8 := cost_cup B X (node r M) (cnt S.toFinset (plug X (node r M))) hb hg h
  have a9 := ctx_mul h (2400 * N ^ 7)
  have e1 : N * (2400 * N ^ 7) = 2400 * N ^ 8 := by ring
  have b1 := length_sideS B S.toFinset hg h
  have b2 := ctx_mul h (6 * N ^ 2)
  have e2 : N * (6 * N ^ 2) = 6 * N ^ 3 := by ring
  have b3 := length_thawS B S.toFinset hg h
  unfold thawS at b3
  rw [List.length_append] at b3
  simp only [cthaw, T.cost_bind, T.val_append, T.cost_append, val_cupl, val_cplug, val_ccnt,
    val_cgr B S hgf.kids, val_cside B S hg, val_cnormal B hgf, cost_cplug]
  rw [List.length_append] at b3 ⊢
  omega

end RT

end RouteSearch
