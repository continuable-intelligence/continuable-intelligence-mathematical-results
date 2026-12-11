import RouteSearch.Need

/-!
# The static data of the children of a vertex, the filling order and the filling vectors
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace RouteSearch

/-- a child with its data -/
structure Row (V : Type) : Type where
  c : RT V
  tau : ℕ
  need : ℕ
  size : ℕ

namespace RT

variable {V : Type} [LinearOrder V] [Cmp V] (B : ℕ)

/-- the data of a child (specification) -/
noncomputable def mk (c : RT V) : Row V := ⟨c, tau B c, need B c, size c⟩

/-- the data of a child -/
def crow (c : RT V) : T (Row V) := do
  let a ← ctau B c
  let d ← cneed B c
  let s ← csize c
  T.op ⟨c, a, d, s⟩

theorem val_crow {c : RT V} (hg : Good c) : (crow B c).val = mk B c := by
  simp [crow, mk, val_ctau, val_cneed B c hg]

theorem cost_crow {c : RT V} {M : ℕ} (hb : Cmp.bnd V ≤ 8 * M) (h : size c < M) :
    (crow B c).cost ≤ 66 * M ^ 4 := by
  have hM : 1 ≤ M := by omega
  have h1 := cost_ctau_pow B c h
  have h2 := cost_cneed B c hb h
  have h3 := cost_csize c h
  have h4 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by omega)
  have h5 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by omega)
  have h6 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM
  simp only [crow, T.cost_bind, T.cost_op]
  omega

/-- the data of the children -/
def crows (L : List (RT V)) : T (List (Row V)) := T.map (crow B) L

theorem val_crows {L : List (RT V)} (hg : ∀ c ∈ L, Good c) : (crows B L).val = L.map (mk B) := by
  rw [crows, T.val_map]
  exact List.map_congr_left fun c hc => val_crow B (hg c hc)

theorem cost_crows {L : List (RT V)} {M : ℕ} (hM : 1 ≤ M) (hb : Cmp.bnd V ≤ 8 * M)
    (hl : (L.map size).sum < M) : (crows B L).cost ≤ 68 * M ^ 5 :=
  T.cost_map_pow hM ((length_le_sum L).trans hl.le) fun c hc =>
    cost_crow B hb (by have := size_le_sum hc; omega)

/-- sum of a field -/
def csum {α : Type} (f : α → ℕ) (l : List α) : T ℕ := do
  let ms ← T.map (fun a => T.op (f a)) l
  T.sum ms

theorem val_csum {α : Type} (f : α → ℕ) (l : List α) : (csum f l).val = (l.map f).sum := by
  simp [csum]

theorem cost_csum {α : Type} (f : α → ℕ) (l : List α) : (csum f l).cost = 3 * l.length + 2 := by
  simp [csum, T.cost_map]; omega

/-- the filling order -/
def cleR (a b : Row V) : T Bool := cleP (a.c.root, a.tau) (b.c.root, b.tau)

/-- the order of the roots -/
def crle (a b : Row V) : T Bool := Cmp.cmp a.c.root b.c.root

/-- the filling order with repetitions -/
def cseq (rows : List (Row V)) : T (List (Row V)) := do
  let s ← T.sort cleR rows
  let o ← T.sort crle rows
  let f ← T.flatMap (fun r => do
    let m ← T.op (r.size - r.need - 1)
    T.rep m r) o
  T.append s f

def leR (a b : Row V) : Prop := leP (a.c.root, a.tau) (b.c.root, b.tau)

instance : DecidableRel (leR (V := V)) := fun p q => by unfold leR; infer_instance

theorem val_cseq (L : List (RT V)) : (cseq (L.map (mk B))).val = (seq B L).map (mk B) := by
  have h1 : (T.sort cleR (L.map (mk B))).val = (sl B L).map (mk B) := by
    rw [T.val_sort (r := cleR) (R := leR) fun a b => val_cleP _ _, sl]
    symm
    convert List.map_insertionSort (r := le B) (s := leR) (mk B) L ?_
    intro a _ b _
    rfl
  have h2 : (T.sort crle (L.map (mk B))).val = (ol L).map (mk B) := by
    rw [T.val_sort (r := crle) (R := fun a b : Row V => a.c.root ≤ b.c.root)
      fun a b => Cmp.val_cmp _ _, ol]
    symm
    convert List.map_insertionSort (r := rle) (s := fun a b : Row V => a.c.root ≤ b.c.root) (mk B) L ?_
    intro a _ b _
    rfl
  rw [cseq]
  simp only [T.val_bind, T.val_append, T.val_flatMap, T.val_op, T.val_rep, h1, h2, seq, List.map_append,
    List.map_flatMap, List.flatMap_map, List.map_replicate]
  rfl

theorem cost_cseq {L : List (RT V)} {M : ℕ} (hM : 1 ≤ M) (hb : Cmp.bnd V ≤ 8 * M)
    (hl : (L.map size).sum < M) : (cseq (L.map (mk B))).cost ≤ 40 * M ^ 3 := by
  have hll := length_le_sum L
  have hlen : (L.map (mk B)).length ≤ M := by rw [List.length_map]; omega
  have hp : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
  have hp' : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  rw [pow_one] at hp
  have h1 : (T.sort cleR (L.map (mk B))).cost ≤ 15 * M ^ 3 :=
    T.cost_sort_pow (k := 11) (e := 1) hM hlen fun x _ y _ => by
      have := cost_cleP (x.c.root, x.tau) (y.c.root, y.tau)
      rw [pow_one]; unfold cleR; omega
  have h2 : (T.sort crle (L.map (mk B))).cost ≤ 12 * M ^ 3 :=
    T.cost_sort_pow (k := 8) (e := 1) hM hlen fun x _ y _ => by
      have := Cmp.cost_cmp x.c.root y.c.root
      rw [pow_one]; unfold crle; omega
  have hperm : (T.sort crle (L.map (mk B))).val.Perm (L.map (mk B)) := T.perm_sort _ _
  set o := (T.sort crle (L.map (mk B))).val with ho
  have hol : o.length ≤ M := by rw [hperm.length_eq]; exact hlen
  have hfl : (o.flatMap fun r : Row V => List.replicate (r.size - r.need - 1) r).length ≤ M := by
    rw [List.length_flatMap, (hperm.map _).sum_eq, List.map_map]
    refine le_trans (List.sum_le_sum (g := size) fun c _ => ?_) hl.le
    simp only [Function.comp, List.length_replicate, mk]
    omega
  have h3 : (T.flatMap (fun r : Row V => do
      let m ← T.op (r.size - r.need - 1)
      T.rep m r) o).cost ≤ 8 * M ^ 2 := by
    have h := T.cost_flatMap_le (b := M + 2) (l := o) (f := fun r : Row V => do
      let m ← T.op (r.size - r.need - 1)
      T.rep m r) fun r hr => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hr)
        have := size_le_sum hc
        simp only [T.cost_bind, T.cost_op, T.cost_rep, T.val_op, mk]
        omega
    simp only [T.val_bind, T.val_op, T.val_rep] at h
    have h5 : o.length * (M + 2 + 2) ≤ M * (M + 2 + 2) := Nat.mul_le_mul_right _ hol
    have h6 : M * (M + 2 + 2) = M ^ 2 + 4 * M := by ring
    omega
  have hsl : (T.sort cleR (L.map (mk B))).val.length ≤ M := by
    rw [(T.perm_sort _ _).length_eq]; exact hlen
  simp only [cseq, T.cost_bind, T.cost_append]
  rw [← ho]
  omega

theorem length_cseq (L : List (RT V)) : (cseq (L.map (mk B))).val.length ≤ (L.map size).sum := by
  rw [val_cseq, List.length_map, seq_length]
  exact List.sum_le_sum fun c _ => Nat.sub_le _ _

/-- how often a child occurs in a list -/
def cmult (tk : List (Row V)) (r : Row V) : T ℕ := T.countP (fun q => T.test (q.c.root = r.c.root)) tk

open Classical in
theorem val_cmult {L : List (RT V)} (hi : Inj L) {l : List (RT V)} (hl : ∀ x ∈ l, x ∈ L) {c : RT V}
    (hc : c ∈ L) : (cmult (l.map (mk B)) (mk B c)).val = l.count c := by
  rw [cmult, T.val_countP, List.countP_map, List.count_eq_countP]
  refine List.countP_congr fun x hx => ?_
  rw [beq_iff_eq]
  change decide (x.root = c.root) = true ↔ x = c
  rw [decide_eq_true_eq]
  exact ⟨fun h => hi x (hl x hx) c hc h, fun h => by rw [h]⟩

theorem cost_cmult {tk : List (Row V)} {r : Row V} {M : ℕ} (h : tk.length ≤ M) :
    (cmult tk r).cost ≤ 2 * M + 1 := by
  have := T.cost_countP_le (p := fun q : Row V => T.test (q.c.root = r.c.root)) (l := tk) (b := 1)
    fun _ _ => by simp
  unfold cmult
  omega

/-- the first entries of the filling order -/
def ctk (rows : List (Row V)) (j : ℕ) : T (List (Row V)) := do
  let sq ← cseq rows
  T.take j sq

theorem val_ctk (L : List (RT V)) (j : ℕ) :
    (ctk (L.map (mk B)) j).val = ((seq B L).take j).map (mk B) := by
  simp [ctk, val_cseq, List.map_take]

theorem length_ctk (L : List (RT V)) (j : ℕ) :
    (ctk (L.map (mk B)) j).val.length ≤ (L.map size).sum := by
  have := length_cseq B L
  simp only [ctk, T.val_bind, T.val_take, List.length_take]
  omega

theorem cost_ctk {L : List (RT V)} {M : ℕ} (hM : 1 ≤ M) (hb : Cmp.bnd V ≤ 8 * M)
    (hl : (L.map size).sum < M) (j : ℕ) : (ctk (L.map (mk B)) j).cost ≤ 41 * M ^ 3 := by
  have h1 := cost_cseq B hM hb hl
  have h2 := length_cseq B L
  have h3 := T.cost_take_le j (cseq (L.map (mk B))).val
  have h4 : M ^ 1 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  rw [pow_one] at h4
  simp only [ctk, T.cost_bind]
  omega

/-- the filling vector as a list -/
def cgl (rows : List (Row V)) (j : ℕ) : T (List (Row V × ℕ)) := do
  let tk ← ctk rows j
  T.map (fun r => do
    let g ← cmult tk r
    T.op (r, g)) rows

theorem val_cgl {L : List (RT V)} (hi : Inj L) (j : ℕ) :
    (cgl (L.map (mk B)) j).val = L.map fun c => (mk B c, gs B L j c) := by
  simp only [cgl, T.val_bind, T.val_map, val_ctk, T.val_op, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp]
  rw [val_cmult B hi (fun x hx => mem_seq B (List.mem_of_mem_take hx)) hc]
  rfl

theorem cost_cgl {L : List (RT V)} {M : ℕ} (hM : 1 ≤ M) (hb : Cmp.bnd V ≤ 8 * M)
    (hl : (L.map size).sum < M) (j : ℕ) : (cgl (L.map (mk B)) j).cost ≤ 47 * M ^ 3 := by
  have h1 := cost_ctk B hM hb hl j
  have h2 := length_ctk B L j
  have hll := length_le_sum L
  have hlen : (L.map (mk B)).length ≤ M := by rw [List.length_map]; omega
  have h3 : (T.map (fun r : Row V => do
      let g ← cmult (ctk (L.map (mk B)) j).val r
      T.op (r, g)) (L.map (mk B))).cost ≤ 6 * M ^ 2 :=
    T.cost_map_pow (k := 4) (e := 1) hM hlen fun r _ => by
      have := cost_cmult (tk := (ctk (L.map (mk B)) j).val) (r := r) (M := M) (by omega)
      simp only [T.cost_bind, T.cost_op, pow_one]
      omega
  have h4 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  rw [cgl, T.cost_bind]
  omega

/-- the test `adm` -/
def cadm (st : List (Row V × ℕ)) : T Bool := do
  let ps ← T.map (fun p => do
    let b ← T.eqn p.2 0
    T.op (p.1.c.root, if b then p.1.tau else 0)) st
  cfits B ps

theorem val_cadm (L : List (RT V)) (g : RT V → ℕ) :
    (cadm B (L.map fun c => (mk B c, g c))).val = true ↔ adm B L g := by
  simp only [cadm, T.val_bind, T.val_map, T.val_op, T.val_eqn, List.map_map, decide_eq_true_eq]
  exact val_cfits B L fun c => if g c = 0 then tau B c else 0

theorem cost_cadm {st : List (Row V × ℕ)} {M : ℕ} (hM : 1 ≤ M) (h : st.length ≤ M) :
    (cadm B st).cost ≤ 16 * M ^ 2 := by
  have h1 : (T.map (fun p : Row V × ℕ => do
      let b ← T.eqn p.2 0
      T.op (p.1.c.root, if b then p.1.tau else 0)) st).cost ≤ 4 * M ^ 2 := by
    have := T.cost_map_pow (k := 2) (e := 0) (f := fun p : Row V × ℕ => do
      let b ← T.eqn p.2 0
      T.op (p.1.c.root, if b then p.1.tau else 0)) hM h fun _ _ => by simp
    have h2 : M ^ (0 + 1) ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
    omega
  have h2 := cost_cfits_pow B (T.map (fun p : Row V × ℕ => do
      let b ← T.eqn p.2 0
      T.op (p.1.c.root, if b then p.1.tau else 0)) st).val hM
    (by rw [T.val_map, List.length_map]; exact h)
  rw [cadm, T.cost_bind]
  omega

/-- one more at a child -/
def cinc (A : Row V) (st : List (Row V × ℕ)) : T (List (Row V × ℕ)) :=
  T.map (fun p => do
    let b ← T.test (p.1.c.root = A.c.root)
    T.op (p.1, if b then p.2 + 1 else p.2)) st

theorem val_cinc {L : List (RT V)} (hi : Inj L) {A : RT V} (hA : A ∈ L) (g : RT V → ℕ) :
    (cinc (mk B A) (L.map fun c => (mk B c, g c))).val = L.map fun c => (mk B c, inc g A c) := by
  simp only [cinc, T.val_map, T.val_bind, T.val_op, T.val_test, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  change (mk B c, if decide ((mk B c).c.root = (mk B A).c.root) = true then g c + 1 else g c) =
    (mk B c, inc g A c)
  unfold inc
  by_cases h : c = A
  · rw [if_pos h, if_pos (decide_eq_true (by rw [h]))]
  · have h0 : ¬ decide ((mk B c).c.root = (mk B A).c.root) = true :=
      fun h' => h (hi c hc A hA (of_decide_eq_true h'))
    rw [if_neg h, if_neg h0]

theorem cost_cinc (A : Row V) (st : List (Row V × ℕ)) : (cinc A st).cost = 3 * st.length + 1 := by
  simp [cinc, T.cost_map]; omega

@[simp] theorem length_cinc (A : Row V) (st : List (Row V × ℕ)) : (cinc A st).val.length = st.length := by
  simp [cinc]

/-- the test `Free` -/
def cfree (st : List (Row V × ℕ)) : T Bool := do
  let a ← cadm B st
  let b ← T.any (fun p => do
    let s ← cinc p.1 st
    cadm B s) st
  T.op (a || b)

theorem val_cfree {L : List (RT V)} (hi : Inj L) (g : RT V → ℕ) :
    (cfree B (L.map fun c => (mk B c, g c))).val = true ↔ Free B L g := by
  simp only [cfree, T.val_bind, T.val_op, T.val_any, Bool.or_eq_true, val_cadm, List.any_eq_true,
    List.mem_map, Free]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    rw [val_cinc B hi hc, val_cadm] at h
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    rw [val_cinc B hi hc, val_cadm]
    exact h

theorem cost_cfree {st : List (Row V × ℕ)} {M : ℕ} (hM : 1 ≤ M) (h : st.length ≤ M) :
    (cfree B st).cost ≤ 40 * M ^ 3 := by
  have h1 := cost_cadm B hM h
  have hp : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
  have hp' : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  have hp1 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  rw [pow_one] at hp
  have h2 : (T.any (fun p => do
      let s ← cinc p.1 st
      cadm B s) st).cost ≤ 22 * M ^ 3 :=
    T.cost_any_pow (k := 20) (e := 2) hM h fun p _ => by
      have h3 := cost_cadm B (st := (cinc p.1 st).val) hM (by rw [length_cinc]; exact h)
      rw [T.cost_bind, cost_cinc]
      omega
  simp only [cfree, T.cost_bind, T.cost_op]
  omega

end RT

end RouteSearch
