import RouteSearch.Walks
import RouteSearch.Find

/-!
# The counted search for a route in a rooted tree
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

variable {V : Type} [LinearOrder V] [Cmp V] (B : ℕ) (t : RT V) (S : List V)

/-- the component of a vertex -/
def ccomp (r : V) (cs : List (RT V)) : T (Option (RT V)) :=
  T.find? (fun D => do
    let vs ← cverts D
    T.mem r vs) cs

theorem val_ccomp (r : V) (cs : List (RT V)) :
    (ccomp r cs).val = cs.find? fun D => decide (r ∈ D.verts) := by
  rw [ccomp, T.val_find?]
  simp only [T.val_bind, val_cverts, T.val_mem]

/-- the test of one frozen token -/
def ctry (F : List V) (r : V) : T (Option (Ctx V × List (RT V))) := do
  let F' ← T.erase r F
  let cs ← ccomps F' t
  let D ← ccomp r cs
  match D with
  | none => T.op none
  | some D => do
    let p ← cloc r D
    match p with
    | none => T.op none
    | some (X, M) => do
      let u ← cupl X
      let L ← T.append u M
      let gr ← cgr B S L
      let b ← cfree B gr
      T.op (if !L.isEmpty && b then some (X, M) else none)

theorem mem_of_ccomp {F : List V} {r : V} {D : RT V}
    (h : (comps F.toFinset t).find? (fun D => decide (r ∈ D.verts)) = some D) :
    D ∈ comps F.toFinset t := List.mem_of_find?_eq_some h

theorem val_ctry (hg : Good t) (F : List V) (r : V) :
    (ctry B t S F r).val = tryThaw B t S.toFinset F r := by
  rw [ctry, tryThaw]
  simp only [T.val_bind, T.val_erase, val_ccomps, val_ccomp]
  generalize hD : ((comps (F.erase r).toFinset t).find? fun D => decide (r ∈ D.verts)) = D
  cases D with
  | none => rfl
  | some D =>
    have hgD := good_comps hg (mem_of_ccomp t hD)
    simp only [T.val_bind, val_cloc]
    generalize hl : loc r D = p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨X, M⟩ := p
      have e := loc_plug hl
      rw [e] at hgD
      have hgf : Good (node r (upl X ++ M)) := (same_foc (B := B) X (node r M) hgD).good hgD
      simp only [T.val_bind, T.val_op, val_cupl, T.val_append, val_cgr B S hgf.kids]
      have hf := val_cfree B hgf.inj fun c => cnt S.toFinset c - need B c
      by_cases h1 : upl X ++ M = []
      · rw [if_neg (by rw [h1]; simp), if_neg (fun h => h.1 h1)]
      · by_cases h2 : Free B (upl X ++ M) fun c => cnt S.toFinset c - need B c
        · rw [if_pos (by
            rw [Bool.and_eq_true, hf]
            exact ⟨by simpa [List.isEmpty_iff] using h1, h2⟩), if_pos ⟨h1, h2⟩]
        · rw [if_neg (by rw [Bool.and_eq_true, hf]; exact fun h => h2 h.2), if_neg fun h => h2 h.2]

theorem cost_ctry {t : RT V} {S : List V} (hg : Good t) {F : List V} (r : V) {N : ℕ}
    (hb : Cmp.bnd V ≤ 8 * N) (hS : S.length < N) (hF : F.length < N) (h : size t < N) :
    (ctry B t S F r).cost ≤ 200 * N ^ 5 := by
  have hN : 1 ≤ N := by omega
  have p1 : N ^ 1 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by omega)
  have q1 : N ^ 1 ≤ N ^ 2 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p1 q1
  have a1 := T.cost_erase_le r F
  have hF' : (F.erase r).length < N := (List.length_erase_le).trans_lt hF
  have a2 := cost_ccomps (F.erase r) t hF' h
  have a3 : (ccomp r (comps (F.erase r).toFinset t)).cost ≤ 10 * N ^ 3 :=
    T.cost_find?_pow (k := 8) (e := 2) hN ((length_comps_le _ t).trans h.le) fun D hD => by
      have hsz := (size_comps hD).trans_lt h
      have b1 := cost_cverts D hsz
      simp only [T.cost_bind, val_cverts, T.cost_mem, length_verts]
      omega
  rw [ctry]
  simp only [T.cost_bind, T.val_erase, val_ccomps, val_ccomp]
  generalize hD : ((comps (F.erase r).toFinset t).find? fun D => decide (r ∈ D.verts)) = D
  cases D with
  | none => simp only [T.cost_op]; omega
  | some D =>
    have hDm := mem_of_ccomp t hD
    have hgD := good_comps hg hDm
    have hsz := (size_comps hDm).trans_lt h
    have a4 := cost_cloc r hsz
    simp only [T.cost_bind, val_cloc]
    generalize hl : loc r D = p
    cases p with
    | none => simp only [T.cost_op]; omega
    | some p =>
      obtain ⟨X, M⟩ := p
      have e := loc_plug hl
      rw [e] at hgD hsz
      have hgf : Good (node r (upl X ++ M)) := (same_foc (B := B) X (node r M) hgD).good hgD
      have hs := sum_lt ((size_foc X r M).trans_lt hsz)
      have hll := length_le_sum (upl X ++ M)
      have b1 := cost_cupl X
      have b2 := ctx_len X (node r M)
      have b3 := length_upl X
      have b4 := cost_cgr B hb hS hs
      have b5 := cost_cfree B (st := (upl X ++ M).map fun c =>
        (mk B c, cnt S.toFinset c - need B c)) hN (by rw [List.length_map]; omega)
      simp only [T.cost_bind, val_cupl, T.val_append, T.cost_append, T.cost_op,
        val_cgr B S hgf.kids]
      omega

/-- the first frozen token that can be thawed -/
def cnext (F : List V) : T (Option (V × Ctx V × List (RT V))) :=
  T.findSome? (fun r => do
    let p ← ctry B t S F r
    T.op (p.map fun p => (r, p))) F

theorem val_cnext (hg : Good t) (F : List V) : (cnext B t S F).val =
    F.findSome? fun r => (tryThaw B t S.toFinset F r).map fun p => (r, p) := by
  rw [cnext, T.val_findSome?]
  simp only [T.val_bind, T.val_op, val_ctry B t S hg]

/-- the thawing loop -/
def cloop : ℕ → List V → T (List V × List (V × V))
  | 0, F => T.op (F, [])
  | k + 1, F => do
    let x ← cnext B t S F
    match x with
    | none => T.op (F, [])
    | some (r, X, M) => do
      let s ← cthaw B S X r M
      let F' ← T.erase r F
      let y ← cloop k F'
      let l ← T.append s y.2
      T.op (y.1, l)

theorem good_next {t : RT V} (hg : Good t) {S : Finset V} {F : List V} (hn : F.Nodup) {r : V}
    {X : Ctx V} {M : List (RT V)}
    (h : (F.findSome? fun r => (tryThaw B t S F r).map fun p => (r, p)) = some (r, X, M)) :
    Good (plug X (node r M)) ∧ size (plug X (node r M)) ≤ size t ∧ r ∈ F := by
  obtain ⟨r', hr', h1⟩ := List.exists_of_findSome?_eq_some h
  rw [Option.map_eq_some_iff] at h1
  obtain ⟨⟨X', M'⟩, h1, h2⟩ := h1
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  have hD := (tryThaw_some hn h1).1
  exact ⟨good_comps hg hD, size_comps hD, hr'⟩

theorem val_cloop (hg : Good t) : ∀ (k : ℕ) (F : List V), F.Nodup →
    (cloop B t S k F).val = loop B t S.toFinset k F := by
  intro k
  induction k with
  | zero => intro F _; rfl
  | succ k ih =>
    intro F hn
    rw [cloop, loop]
    simp only [T.val_bind, val_cnext B t S hg]
    generalize hx : (F.findSome? fun r => (tryThaw B t S.toFinset F r).map fun p => (r, p)) = x
    cases x with
    | none => rfl
    | some x =>
      obtain ⟨r, X, M⟩ := x
      obtain ⟨hgp, _, _⟩ := good_next B hg hn hx
      simp only [T.val_bind, T.val_op, T.val_erase, T.val_append, val_cthaw B S hgp,
        ih _ (hn.erase r)]

theorem length_loop {t : RT V} (hg : Good t) (S : Finset V) {N : ℕ} (h : size t < N) :
    ∀ (k : ℕ) (F : List V), F.Nodup → (loop B t S k F).2.length ≤ k * (14 * N ^ 3) := by
  intro k
  induction k with
  | zero => intro F _; simp [loop]
  | succ k ih =>
    intro F hn
    rw [loop]
    split
    · simp
    · rename_i r X M hx
      obtain ⟨hgp, hsz, _⟩ := good_next B hg hn hx
      have h1 := length_thawS B S hgp (hsz.trans_lt h)
      have h2 := ih (F.erase r) (hn.erase r)
      rw [List.length_append, add_mul, one_mul]
      omega

theorem cost_cloop {t : RT V} {S : List V} (hg : Good t) {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N)
    (hS : S.length < N) (h : size t < N) : ∀ (k : ℕ) (F : List V), F.Nodup → F.length < N →
    (cloop B t S k F).cost ≤ (k + 1) * (6800 * N ^ 8) := by
  have hN : 1 ≤ N := by omega
  have p0 : 1 ≤ N ^ 8 := Nat.one_le_pow _ _ hN
  have p1 : N ^ 1 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  have p6 : N ^ 6 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p1
  intro k
  induction k with
  | zero => intro F _ _; rw [cloop, T.cost_op]; omega
  | succ k ih =>
    intro F hn hF
    have a1 : (cnext B t S F).cost ≤ 203 * N ^ 6 :=
      T.cost_findSome?_pow (k := 201) (e := 5) hN hF.le fun r _ => by
        have b1 := cost_ctry B hg r hb hS hF h
        have b2 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN
        simp only [T.cost_bind, T.cost_op]
        omega
    rw [cloop, add_mul (k + 1) 1, one_mul]
    simp only [T.cost_bind, val_cnext B t S hg]
    generalize hx : (F.findSome? fun r => (tryThaw B t S.toFinset F r).map fun p => (r, p)) = x
    cases x with
    | none => simp only [T.cost_op]; omega
    | some x =>
      obtain ⟨r, X, M⟩ := x
      obtain ⟨hgp, hsz, _⟩ := good_next B hg hn hx
      have a2 := cost_cthaw B hgp hb hS (hsz.trans_lt h)
      have a3 := length_thawS B S.toFinset hgp (hsz.trans_lt h)
      rw [← val_cthaw B S hgp] at a3
      have a4 := T.cost_erase_le r F
      have a5 := ih (F.erase r) (hn.erase r) ((List.length_erase_le).trans_lt hF)
      simp only [T.cost_bind, T.cost_op, T.val_erase, T.cost_append]
      omega

/-- the tokens of the tree -/
def ctokl : T (List V) := do
  let vs ← cverts t
  T.filter (fun x => T.mem x S) vs

theorem val_ctokl : (ctokl t S).val = tokl t S.toFinset := by
  simp only [ctokl, T.val_bind, val_cverts, T.val_filter, T.val_mem, tokl, List.mem_toFinset]

/-- number of entries -/
def clen {α : Type} : List α → T ℕ
  | [] => T.op 0
  | _ :: l => do
    let n ← clen l
    T.op (n + 1)

@[simp] theorem val_clen {α : Type} (l : List α) : (clen l).val = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [clen, ih]

@[simp] theorem cost_clen {α : Type} (l : List α) : (clen l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [clen, ih]

def crun : T (List V × List (V × V)) := do
  let F ← ctokl t S
  let k ← clen F
  cloop B t S k F

theorem tokl_nodup {t : RT V} (hg : Good t) (S : Finset V) : (tokl t S).Nodup :=
  List.Nodup.filter _ hg

theorem val_crun (hg : Good t) : (crun B t S).val = run B t S.toFinset := by
  simp only [crun, T.val_bind, val_ctokl, val_clen, val_cloop B t S hg _ _ (tokl_nodup hg _), run]

theorem length_tokl (t : RT V) (S : Finset V) : (tokl t S).length ≤ size t := List.length_filter_le _ _

theorem cost_crun {t : RT V} {S : List V} (hg : Good t) {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N)
    (hS : S.length < N) (h : size t < N) : (crun B t S).cost ≤ 6820 * N ^ 9 := by
  have hN : 1 ≤ N := by omega
  have p1 : N ^ 1 ≤ N ^ 9 := Nat.pow_le_pow_right hN (by omega)
  have p2 : N ^ 2 ≤ N ^ 9 := Nat.pow_le_pow_right hN (by omega)
  rw [pow_one] at p1
  have a1 := cost_cverts t h
  have a2 : (T.filter (fun x => T.mem x S) (verts t)).cost ≤ 4 * N ^ 2 :=
    T.cost_filter_pow (k := 2) (e := 1) hN (by rw [length_verts]; omega) fun x _ => by
      rw [T.cost_mem, pow_one]; omega
  have a3 := length_tokl t S.toFinset
  have a4 := cost_cloop B hg hb hS h (tokl t S.toFinset).length (tokl t S.toFinset)
    (tokl_nodup hg _) (by omega)
  have a5 : ((tokl t S.toFinset).length + 1) * (6800 * N ^ 8) ≤ N * (6800 * N ^ 8) :=
    Nat.mul_le_mul_right _ (by omega)
  have e : N * (6800 * N ^ 8) = 6800 * N ^ 9 := by ring
  have a6 : (ctokl t S).cost = (cverts t).cost + (T.filter (fun x => T.mem x S) (verts t)).cost := by
    simp only [ctokl, T.cost_bind, val_cverts]
  simp only [crun, T.cost_bind, val_ctokl, val_clen, cost_clen]
  omega

theorem length_run {t : RT V} (hg : Good t) (S : Finset V) {N : ℕ} (h : size t < N) :
    (run B t S).2.length ≤ 14 * N ^ 4 := by
  have h1 := length_loop B hg S h (tokl t S).length (tokl t S) (tokl_nodup hg _)
  have h2 : (tokl t S).length * (14 * N ^ 3) ≤ N * (14 * N ^ 3) :=
    Nat.mul_le_mul_right _ ((length_tokl t S).trans h.le)
  have e : N * (14 * N ^ 3) = 14 * N ^ 4 := by ring
  unfold run
  omega

theorem loop_subset (S : Finset V) : ∀ (k : ℕ) (F : List V), ∀ x ∈ (loop B t S k F).1, x ∈ F := by
  intro k
  induction k with
  | zero => intro F x h; simpa [loop] using h
  | succ k ih =>
    intro F x h
    rw [loop] at h
    split at h
    · exact h
    · exact List.mem_of_mem_erase (ih _ x h)

theorem length_loop_fst (S : Finset V) : ∀ (k : ℕ) (F : List V),
    (loop B t S k F).1.length ≤ F.length := by
  intro k
  induction k with
  | zero => intro F; simp [loop]
  | succ k ih =>
    intro F
    rw [loop]
    split
    · exact le_rfl
    · exact (ih _).trans List.length_erase_le

theorem length_run_fst {t : RT V} (S : Finset V) {N : ℕ} (h : size t < N) :
    (run B t S).1.length < N := by
  have h1 := length_loop_fst B t S (tokl t S).length (tokl t S)
  have h2 := length_tokl t S
  unfold run
  omega

/-- every entry of the first list is in the second list -/
def csub (l l' : List V) : T Bool := T.all (fun x => T.mem x l') l

theorem val_csub (l l' : List V) : (csub l l').val = true ↔ l.toFinset ⊆ l'.toFinset := by
  simp only [csub, T.val_all, T.val_mem, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h x hx
    exact List.mem_toFinset.2 (h x (List.mem_toFinset.1 hx))
  · intro h x hx
    exact List.mem_toFinset.1 (h (List.mem_toFinset.2 hx))

theorem cost_csub {l l' : List V} {N : ℕ} (h : l.length < N) (h' : l'.length < N) :
    (csub l l').cost ≤ 4 * N ^ 2 :=
  T.cost_all_pow (k := 2) (e := 1) (by omega) h.le fun x _ => by
    rw [T.cost_mem, pow_one]; omega

/-- the search for a route from `X` to `Y` -/
def cfindS (X Y : List V) : T (Option (List (V × V))) := do
  let a ← cokv B X t
  let b ← cokv B Y t
  let p ← crun B t X
  let q ← crun B t Y
  let e₁ ← csub p.1 q.1
  let e₂ ← csub q.1 p.1
  let cs ← ccomps p.1 t
  let c ← T.all (fun D => do
    let m ← ccnt X D
    let n ← ccnt Y D
    T.eqn m n) cs
  if a.1 && b.1 && (e₁ && e₂) && c then do
    let r ← crev q.2
    let l ← T.append p.2 r
    T.op (some l)
  else T.op none

theorem val_cfindS (hg : Good t) (X Y : List V) :
    (cfindS B t X Y).val = findS B t X.toFinset Y.toFinset := by
  have h1 := (val_cokv B X t).1
  have h2 := (val_cokv B Y t).1
  have h3 := val_csub (run B t X.toFinset).1 (run B t Y.toFinset).1
  have h4 := val_csub (run B t Y.toFinset).1 (run B t X.toFinset).1
  rw [cfindS, findS]
  simp only [T.val_bind, val_crun B t _ hg, val_ccomps, T.val_all, T.val_eqn, val_ccnt]
  by_cases h : ok B X.toFinset t ∧ ok B Y.toFinset t ∧
      (run B t X.toFinset).1.toFinset = (run B t Y.toFinset).1.toFinset ∧
      ∀ D ∈ comps (run B t X.toFinset).1.toFinset t, cnt X.toFinset D = cnt Y.toFinset D
  · rw [if_pos h, if_pos]
    · simp only [T.val_bind, T.val_op, T.val_append, val_crev]
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, h1, h2, h3, h4,
        List.all_eq_true]
      exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1.le, h.2.2.1.ge⟩, fun D hD => decide_eq_true (h.2.2.2 D hD)⟩
  · rw [if_neg h, if_neg]
    · rfl
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, h1, h2, h3, h4,
        List.all_eq_true]
      rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩
      exact h ⟨a1, a2, Finset.Subset.antisymm a3 a4, fun D hD => of_decide_eq_true (a5 D hD)⟩

theorem cost_cfindS {t : RT V} (hg : Good t) {X Y : List V} {N : ℕ} (hb : Cmp.bnd V ≤ 8 * N)
    (hX : X.length < N) (hY : Y.length < N) (h : size t < N) :
    (cfindS B t X Y).cost ≤ 14000 * N ^ 9 := by
  have hN : 1 ≤ N := by omega
  have p0 : 1 ≤ N ^ 9 := Nat.one_le_pow _ _ hN
  have p2 : N ^ 2 ≤ N ^ 9 := Nat.pow_le_pow_right hN (by omega)
  have p3 : N ^ 3 ≤ N ^ 9 := Nat.pow_le_pow_right hN (by omega)
  have p4 : N ^ 4 ≤ N ^ 9 := Nat.pow_le_pow_right hN (by omega)
  have p5 : N ^ 5 ≤ N ^ 9 := Nat.pow_le_pow_right hN (by omega)
  have q0 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have a1 := cost_cokv B X t hX h
  have a2 := cost_cokv B Y t hY h
  have a3 := cost_crun B hg hb hX h
  have a4 := cost_crun B hg hb hY h
  have l1 := length_run_fst B (t := t) X.toFinset h
  have l2 := length_run_fst B (t := t) Y.toFinset h
  have a5 := cost_csub l1 l2
  have a6 := cost_csub l2 l1
  have a7 := cost_ccomps (run B t X.toFinset).1 t l1 h
  have a8 : (T.all (fun D => do
      let m ← ccnt X D
      let n ← ccnt Y D
      T.eqn m n) (comps (run B t X.toFinset).1.toFinset t)).cost ≤ 19 * N ^ 3 :=
    T.cost_all_pow (k := 17) (e := 2) hN ((length_comps_le _ t).trans h.le) fun D hD => by
      have hsz := (size_comps hD).trans_lt h
      have b1 := cost_ccnt hX hsz
      have b2 := cost_ccnt hY hsz
      simp only [T.cost_bind, T.cost_eqn]
      omega
  have l3 := length_run B hg X.toFinset h
  have l4 := length_run B hg Y.toFinset h
  rw [cfindS]
  simp only [T.cost_bind, val_crun B t _ hg, val_ccomps]
  generalize (_ && _ : Bool) = b
  cases b
  · simp only [Bool.false_eq_true, if_false, T.cost_op]; omega
  · simp only [if_true, T.cost_bind, T.cost_op, T.cost_append, cost_crev]
    omega

end RT

end RouteSearch
