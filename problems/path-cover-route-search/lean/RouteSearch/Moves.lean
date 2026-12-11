import RouteSearch.Rows
import RouteSearch.Slides

/-!
# Counted programs for the slides of insertion, removal and normalisation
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

theorem Good.kids {v : V} {L : List (RT V)} (h : Good (node v L)) : ∀ c ∈ L, Good c :=
  fun _ hc => h.kid hc

theorem sum_lt {v : V} {L : List (RT V)} {M : ℕ} (h : size (node v L) < M) :
    (L.map size).sum < M := by
  rw [size_node] at h; omega

def cins : ℕ → RT V → ℕ → T (List (V × V))
  | 0, _, _ => T.op []
  | k + 1, node v L, n => do
    let rows ← crows B L
    let s ← csum Row.need rows
    let b ← T.lt s n
    if b then do
      let m ← T.op (n - 1 - s)
      let sq ← cseq rows
      let A ← T.get? sq m
      match A with
      | some A => do
        let tk ← T.take m sq
        let g ← cmult tk A
        let r ← cins k A.c (A.need + g)
        T.append r [(v, A.c.root)]
      | none => T.op []
    else T.op []

def crem : ℕ → RT V → ℕ → T (List (V × V))
  | 0, _, _ => T.op []
  | k + 1, node v L, n => do
    let rows ← crows B L
    let s ← csum Row.need rows
    let m ← T.op (n - 1 - s)
    let b ← T.eqn m 0
    if b then T.op [] else do
      let sq ← cseq rows
      let A ← T.get? sq (m - 1)
      match A with
      | some A => do
        let tk ← T.take m sq
        let g ← cmult tk A
        let r ← crem k A.c (A.need + g)
        T.op ((A.c.root, v) :: r)
      | none => T.op []

theorem val_cins : ∀ (k : ℕ) (t : RT V) (n : ℕ), Good t → (cins B k t n).val = insS B k t n := by
  intro k
  induction k with
  | zero => intro t n _; rfl
  | succ k ih =>
    rintro ⟨v, L⟩ n hg
    rw [cins, insS]
    simp only [T.val_bind, val_crows B hg.kids, val_csum, T.val_lt, T.val_eqn, T.val_op,
      decide_eq_true_eq, List.map_map]
    have e : (L.map (Row.need ∘ mk B)).sum = (L.map (need B)).sum := rfl
    rw [e]
    by_cases hlt : (L.map (need B)).sum < n
    · rw [if_pos hlt, if_pos hlt]
      simp only [T.val_bind, T.val_op, val_cseq, T.val_get?, T.val_take, List.getElem?_map,
        ← List.map_take]
      generalize hA : (seq B L)[n - 1 - (L.map (need B)).sum]? = A
      cases A with
      | none => rfl
      | some A =>
        have hAL : A ∈ L := mem_seq B (List.mem_of_getElem? hA)
        simp only [Option.map_some, T.val_bind, T.val_append, T.val_take, ← List.map_take]
        rw [val_cmult B hg.inj (fun x hx => mem_seq B (List.mem_of_mem_take hx)) hAL]
        change (cins B k A _).val ++ _ = _
        rw [ih _ _ (hg.kid hAL)]
        rfl
    · rw [if_neg hlt, if_neg hlt]
      rfl

theorem val_crem : ∀ (k : ℕ) (t : RT V) (n : ℕ), Good t → (crem B k t n).val = remS B k t n := by
  intro k
  induction k with
  | zero => intro t n _; rfl
  | succ k ih =>
    rintro ⟨v, L⟩ n hg
    rw [crem, remS]
    simp only [T.val_bind, val_crows B hg.kids, val_csum, T.val_lt, T.val_eqn, T.val_op,
      decide_eq_true_eq, List.map_map]
    have e : (L.map (Row.need ∘ mk B)).sum = (L.map (need B)).sum := rfl
    rw [e]
    by_cases hlt : n - 1 - (L.map (need B)).sum = 0
    · rw [if_pos hlt, if_pos hlt]
      rfl
    · rw [if_neg hlt, if_neg hlt]
      simp only [T.val_bind, T.val_op, val_cseq, T.val_get?, T.val_take, List.getElem?_map,
        ← List.map_take]
      generalize hA : (seq B L)[n - 1 - (L.map (need B)).sum - 1]? = A
      cases A with
      | none => rfl
      | some A =>
        have hAL : A ∈ L := mem_seq B (List.mem_of_getElem? hA)
        simp only [Option.map_some, T.val_bind, T.val_op, T.val_take, ← List.map_take]
        rw [val_cmult B hg.inj (fun x hx => mem_seq B (List.mem_of_mem_take hx)) hAL]
        change (A.root, v) :: (crem B k A _).val = _
        rw [ih _ _ (hg.kid hAL)]
        rfl

theorem length_insS : ∀ (k : ℕ) (t : RT V) (n : ℕ), (insS B k t n).length ≤ k := by
  intro k
  induction k with
  | zero => intro t n; simp [insS]
  | succ k ih =>
    rintro ⟨v, L⟩ n
    rw [insS]
    split
    · split
      · rename_i A _
        have := ih A (need B A + gs B L (n - 1 - (L.map (need B)).sum) A)
        rw [List.length_append, List.length_singleton]
        omega
      · simp
    · simp

theorem length_remS : ∀ (k : ℕ) (t : RT V) (n : ℕ), (remS B k t n).length ≤ k := by
  intro k
  induction k with
  | zero => intro t n; simp [remS]
  | succ k ih =>
    rintro ⟨v, L⟩ n
    rw [remS]
    split
    · simp
    · split
      · rename_i A _
        have := ih A (need B A + gs B L (n - 1 - (L.map (need B)).sum) A)
        rw [List.length_cons]
        omega
      · simp

/-- the cost of the part of `cins` and `crem` at one vertex -/
theorem cost_level {v : V} {L : List (RT V)} {M : ℕ} (hb : Cmp.bnd V ≤ 8 * M)
    (hg : Good (node v L)) (h : size (node v L) < M) : 1 ≤ M ∧ M ≤ M ^ 5 ∧ (crows B L).cost ≤ 68 * M ^ 5 ∧
      (csum Row.need (crows B L).val).cost ≤ 5 * M ∧ (cseq (crows B L).val).cost ≤ 40 * M ^ 5 ∧
      (∀ j, (T.get? (cseq (crows B L).val).val j).cost ≤ M) ∧
      (∀ j, (T.take j (cseq (crows B L).val).val).cost ≤ M) ∧
      (∀ j A, (cmult (T.take j (cseq (crows B L).val).val).val A).cost ≤ 3 * M) := by
  have hM : 1 ≤ M := by omega
  have hs := sum_lt h
  have hll := length_le_sum L
  have h1 := cost_crows B hM hb hs
  have h2 := cost_cseq B hM hb hs
  have h3 := length_cseq B L
  have h4 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by omega)
  have h5 : M ^ 1 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by omega)
  rw [pow_one] at h5
  rw [val_crows B hg.kids]
  refine ⟨hM, h5, h1, ?_, by omega, fun j => ?_, fun j => ?_, fun j A => ?_⟩
  · rw [cost_csum, List.length_map]; omega
  · exact (T.cost_get?_le _ _).trans (by omega)
  · exact (T.cost_take_le _ _).trans (by omega)
  · have := cost_cmult (tk := (T.take j (cseq (L.map (mk B))).val).val) (r := A) (M := M)
      (by rw [T.val_take, List.length_take]; omega)
    omega

theorem mem_cseq {L : List (RT V)} (hg : ∀ c ∈ L, Good c) {j : ℕ} {A : Row V}
    (h : (T.get? (cseq (crows B L).val).val j).val = some A) : A.c ∈ L := by
  rw [val_crows B hg, val_cseq, T.val_get?, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact mem_seq B (List.mem_of_getElem? hc)

theorem cost_cins : ∀ (k : ℕ) (t : RT V) (n : ℕ) {M : ℕ}, Cmp.bnd V ≤ 8 * M → Good t → size t < M →
    k ≤ M → (cins B k t n).cost ≤ (k + 1) * (130 * M ^ 5) := by
  intro k
  induction k with
  | zero =>
    intro t n M hb _ h _
    have : 1 ≤ M ^ 5 := Nat.one_le_pow _ _ (by omega)
    rw [cins, T.cost_op]; omega
  | succ k ih =>
    rintro ⟨v, L⟩ n M hb hg h hk
    obtain ⟨hM, h5, h1, h2, h3, h4, h6, h7⟩ := cost_level B hb hg h
    rw [cins, add_mul (k + 1) 1, one_mul]
    simp only [T.cost_bind, T.cost_lt]
    generalize (T.lt (csum Row.need (crows B L).val).val n).val = b
    cases b
    · simp only [Bool.false_eq_true, if_false, T.cost_op]; omega
    · simp only [if_true, T.cost_bind, T.cost_op, T.val_op]
      have a1 := h4 (n - 1 - (csum Row.need (crows B L).val).val)
      generalize hA : (T.get? (cseq (crows B L).val).val
        (n - 1 - (csum Row.need (crows B L).val).val)).val = A
      cases A with
      | none => simp only [T.cost_op]; omega
      | some A =>
        have hAL := mem_cseq B hg.kids hA
        have hsz := size_le_sum hAL
        have hs := sum_lt h
        have a2 := h6 (n - 1 - (csum Row.need (crows B L).val).val)
        have a3 := h7 (n - 1 - (csum Row.need (crows B L).val).val) A
        simp only [T.cost_bind, T.cost_append]
        generalize A.need + (cmult _ A).val = q
        have a4 := ih A.c q hb (hg.kid hAL) (by omega) (by omega)
        have a5 := length_insS B k A.c q
        rw [← val_cins B _ _ _ (hg.kid hAL)] at a5
        omega

theorem cost_crem : ∀ (k : ℕ) (t : RT V) (n : ℕ) {M : ℕ}, Cmp.bnd V ≤ 8 * M → Good t → size t < M →
    (crem B k t n).cost ≤ (k + 1) * (130 * M ^ 5) := by
  intro k
  induction k with
  | zero =>
    intro t n M hb _ h
    have : 1 ≤ M ^ 5 := Nat.one_le_pow _ _ (by omega)
    rw [crem, T.cost_op]; omega
  | succ k ih =>
    rintro ⟨v, L⟩ n M hb hg h
    obtain ⟨hM, h5, h1, h2, h3, h4, h6, h7⟩ := cost_level B hb hg h
    rw [crem, add_mul (k + 1) 1, one_mul]
    simp only [T.cost_bind, T.cost_eqn, T.cost_op, T.val_op]
    generalize (T.eqn (n - 1 - (csum Row.need (crows B L).val).val) 0).val = b
    cases b
    swap
    · simp only [if_true, T.cost_op]; omega
    · simp only [Bool.false_eq_true, if_false, T.cost_bind]
      have a1 := h4 (n - 1 - (csum Row.need (crows B L).val).val - 1)
      generalize hA : (T.get? (cseq (crows B L).val).val
        (n - 1 - (csum Row.need (crows B L).val).val - 1)).val = A
      cases A with
      | none => simp only [T.cost_op]; omega
      | some A =>
        have hAL := mem_cseq B hg.kids hA
        have hsz := size_le_sum hAL
        have hs := sum_lt h
        have a2 := h6 (n - 1 - (csum Row.need (crows B L).val).val)
        have a3 := h7 (n - 1 - (csum Row.need (crows B L).val).val) A
        simp only [T.cost_bind, T.cost_op]
        generalize A.need + (cmult _ A).val = q
        have a4 := ih A.c q hb (hg.kid hAL) (by omega)
        omega

/-- insertion with the size as fuel -/
theorem cost_cins_size {t : RT V} (n : ℕ) {M : ℕ} (hb : Cmp.bnd V ≤ 8 * M) (hg : Good t)
    (h : size t < M) : (cins B (size t) t n).cost ≤ 130 * M ^ 6 := by
  refine (cost_cins B (size t) t n hb hg h h.le).trans ?_
  calc (size t + 1) * (130 * M ^ 5) ≤ M * (130 * M ^ 5) := Nat.mul_le_mul_right _ h
    _ = 130 * M ^ 6 := by ring

theorem cost_crem_size {t : RT V} (n : ℕ) {M : ℕ} (hb : Cmp.bnd V ≤ 8 * M) (hg : Good t)
    (h : size t < M) : (crem B (size t) t n).cost ≤ 130 * M ^ 6 := by
  refine (cost_crem B (size t) t n hb hg h).trans ?_
  calc (size t + 1) * (130 * M ^ 5) ≤ M * (130 * M ^ 5) := Nat.mul_le_mul_right _ h
    _ = 130 * M ^ 6 := by ring

/-- removes one token from the number of a child -/
def cdec (A : Row V) (st : List (Row V × ℕ)) : T (List (Row V × ℕ)) :=
  T.map (fun p => do
    let b ← T.test (p.1.c.root = A.c.root)
    T.op (p.1, if b then p.2 - 1 else p.2)) st

theorem val_cdec {L : List (RT V)} (hi : Inj L) {A : RT V} (hA : A ∈ L) (g : RT V → ℕ) :
    (cdec (mk B A) (L.map fun c => (mk B c, g c))).val = L.map fun c => (mk B c, dec g A c) := by
  simp only [cdec, T.val_map, T.val_bind, T.val_op, T.val_test, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  change (mk B c, if decide ((mk B c).c.root = (mk B A).c.root) = true then g c - 1 else g c) =
    (mk B c, dec g A c)
  unfold dec
  by_cases h : c = A
  · rw [if_pos h, if_pos (decide_eq_true (by rw [h]))]
  · have h0 : ¬ decide ((mk B c).c.root = (mk B A).c.root) = true :=
      fun h' => h (hi c hc A hA (of_decide_eq_true h'))
    rw [if_neg h, if_neg h0]

theorem cost_cdec (A : Row V) (st : List (Row V × ℕ)) : (cdec A st).cost = 3 * st.length + 1 := by
  simp [cdec, T.cost_map]; omega

/-- a child that has to get a token -/
def cfindA (tk : List (Row V)) (st : List (Row V × ℕ)) : T (Option (Row V × ℕ)) :=
  T.find? (fun p => do
    let q ← cmult tk p.1
    let b ← T.lt p.2 q
    let s ← cinc p.1 st
    let a ← cadm B s
    T.op (b && a)) st

/-- a child that has to give a token -/
def cfindC (tk : List (Row V)) (st : List (Row V × ℕ)) : T (Option (Row V × ℕ)) :=
  T.find? (fun p => do
    let q ← cmult tk p.1
    T.lt q p.2) st

def cnorm (v : V) (tk : List (Row V)) : ℕ → List (Row V × ℕ) → T (List (V × V))
  | 0, _ => T.op []
  | δ + 1, st => do
    let a ← cfindA B tk st
    let c ← cfindC tk st
    match a, c with
    | some A, some C => do
      let l₁ ← cins B A.1.size A.1.c (A.1.need + A.2)
      let l₂ ← T.append l₁ [(v, A.1.c.root)]
      let l₃ ← crem B C.1.size C.1.c (C.1.need + C.2)
      let l₄ ← T.append l₂ ((C.1.c.root, v) :: l₃)
      let s₁ ← cinc A.1 st
      let s₂ ← cdec C.1 s₁
      let r ← cnorm v tk δ s₂
      T.append l₄ r
    | _, _ => T.op []

theorem find?_map_eq {α β : Type} (f : α → β) {p : β → Bool} {q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p (f a) = q a) : (l.map f).find? p = (l.find? q).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, h a (by simp),
      ih fun x hx => h x (by simp [hx])]
    cases q a <;> rfl

open Classical in
theorem val_cfindA {L : List (RT V)} (hi : Inj L) (j : ℕ) (g : RT V → ℕ) :
    (cfindA B (((seq B L).take j).map (mk B)) (L.map fun c => (mk B c, g c))).val =
      (L.find? fun A => decide (g A < gs B L j A ∧ adm B L (inc g A))).map
        fun c => (mk B c, g c) := by
  rw [cfindA, T.val_find?]
  refine find?_map_eq _ fun c hc => ?_
  simp only [T.val_bind, T.val_op, T.val_lt]
  rw [val_cmult B hi (fun x hx => mem_seq B (List.mem_of_mem_take hx)) hc, val_cinc B hi hc]
  have h := val_cadm B L (inc g c)
  rw [Bool.eq_iff_iff, Bool.and_eq_true, h, decide_eq_true_eq, decide_eq_true_eq]
  rfl

open Classical in
theorem val_cfindC {L : List (RT V)} (hi : Inj L) (j : ℕ) (g : RT V → ℕ) :
    (cfindC (((seq B L).take j).map (mk B)) (L.map fun c => (mk B c, g c))).val =
      (L.find? fun C => decide (gs B L j C < g C)).map
        fun c => (mk B c, g c) := by
  rw [cfindC, T.val_find?]
  refine find?_map_eq _ fun c hc => ?_
  simp only [T.val_bind, T.val_lt]
  rw [val_cmult B hi (fun x hx => mem_seq B (List.mem_of_mem_take hx)) hc, Bool.eq_iff_iff,
    decide_eq_true_eq, decide_eq_true_eq]
  rfl

open Classical in
theorem val_cnorm {v : V} {L : List (RT V)} (hg : Good (node v L)) (j : ℕ) : ∀ (δ : ℕ) (g : RT V → ℕ),
    (cnorm B v (((seq B L).take j).map (mk B)) δ (L.map fun c => (mk B c, g c))).val =
      normS B v L j δ g := by
  intro δ
  induction δ with
  | zero => intro g; rfl
  | succ δ ih =>
    intro g
    rw [cnorm, normS]
    simp only [T.val_bind, val_cfindA B hg.inj, val_cfindC B hg.inj]
    generalize hA : (L.find? fun A => decide (g A < gs B L j A ∧ adm B L (inc g A))) = a
    generalize hC : (L.find? fun C => decide (gs B L j C < g C)) = c
    cases a with
    | none => rfl
    | some A =>
      cases c with
      | none => rfl
      | some C =>
        have hAL := List.mem_of_find?_eq_some hA
        have hCL := List.mem_of_find?_eq_some hC
        simp only [Option.map_some, T.val_bind, T.val_append]
        rw [val_cinc B hg.inj hAL, val_cdec B hg.inj hCL, ih]
        change ((cins B (size A) A (need B A + g A)).val ++ [(v, A.root)]) ++
          ((C.root, v) :: (crem B (size C) C (need B C + g C)).val) ++ _ = _
        rw [val_cins B _ _ _ (hg.kid hAL), val_crem B _ _ _ (hg.kid hCL)]

theorem length_normS (v : V) (L : List (RT V)) (j : ℕ) : ∀ (δ : ℕ) (g : RT V → ℕ),
    (normS B v L j δ g).length ≤ δ * (2 * (L.map size).sum + 2) := by
  intro δ
  induction δ with
  | zero => intro g; simp [normS]
  | succ δ ih =>
    intro g
    rw [normS, add_mul, one_mul]
    split
    · rename_i A C hA hC
      have hAL := size_le_sum (List.mem_of_find?_eq_some hA)
      have hCL := size_le_sum (List.mem_of_find?_eq_some hC)
      have h1 := length_insS B (size A) A (need B A + g A)
      have h2 := length_remS B (size C) C (need B C + g C)
      have h3 := ih (dec (inc g A) C)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp

open Classical in
theorem cost_cnorm {v : V} {L : List (RT V)} (hg : Good (node v L)) (j : ℕ) {M : ℕ}
    (hb : Cmp.bnd V ≤ 8 * M) (h : size (node v L) < M) : ∀ (δ : ℕ) (g : RT V → ℕ),
    (cnorm B v (((seq B L).take j).map (mk B)) δ (L.map fun c => (mk B c, g c))).cost ≤
      (δ + 1) * (350 * M ^ 6) := by
  have hM : 1 ≤ M := by omega
  have hs := sum_lt h
  have hll := length_le_sum L
  have p1 : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM (by omega)
  have p2 : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right hM (by omega)
  have p3 : M ^ 3 ≤ M ^ 6 := Nat.pow_le_pow_right hM (by omega)
  have p4 : 1 ≤ M ^ 6 := Nat.one_le_pow _ _ hM
  rw [pow_one] at p1
  have htk : (((seq B L).take j).map (mk B)).length ≤ M := by
    rw [List.length_map, List.length_take, seq_length]
    have : (L.map (cap B)).sum ≤ (L.map size).sum := List.sum_le_sum fun c _ => Nat.sub_le _ _
    omega
  intro δ
  induction δ with
  | zero => intro g; rw [cnorm, T.cost_op]; omega
  | succ δ ih =>
    intro g
    have hst : (L.map fun c => (mk B c, g c)).length ≤ M := by rw [List.length_map]; omega
    have a1 : (cfindA B (((seq B L).take j).map (mk B)) (L.map fun c => (mk B c, g c))).cost ≤
        28 * M ^ 3 :=
      T.cost_find?_pow (k := 26) (e := 2) hM hst fun p _ => by
        have b1 := cost_cmult (r := p.1) htk
        have b2 := cost_cadm B (st := (cinc p.1 (L.map fun c => (mk B c, g c))).val) hM
          (by rw [length_cinc]; exact hst)
        simp only [T.cost_bind, T.cost_lt, T.cost_op, cost_cinc]
        omega
    have a2 : (cfindC (((seq B L).take j).map (mk B)) (L.map fun c => (mk B c, g c))).cost ≤
        6 * M ^ 2 :=
      T.cost_find?_pow (k := 4) (e := 1) hM hst fun p _ => by
        have b1 := cost_cmult (r := p.1) htk
        simp only [T.cost_bind, T.cost_lt, pow_one]
        omega
    rw [cnorm, add_mul (δ + 1) 1, one_mul]
    simp only [T.cost_bind, val_cfindA B hg.inj, val_cfindC B hg.inj]
    generalize hA : (L.find? fun A => decide (g A < gs B L j A ∧ adm B L (inc g A))) = a
    generalize hC : (L.find? fun C => decide (gs B L j C < g C)) = c
    cases a with
    | none => simp only [Option.map_none, T.cost_op]; omega
    | some A =>
      cases c with
      | none => simp only [Option.map_none, Option.map_some, T.cost_op]; omega
      | some C =>
        have hAL := List.mem_of_find?_eq_some hA
        have hCL := List.mem_of_find?_eq_some hC
        have hA1 := size_le_sum hAL
        have hC1 := size_le_sum hCL
        simp only [Option.map_some, T.cost_bind, T.cost_append, T.val_append]
        rw [val_cinc B hg.inj hAL, val_cdec B hg.inj hCL, cost_cinc, cost_cdec]
        have c1 := cost_cins_size B (need B A + g A) hb (hg.kid hAL) (by omega)
        have c2 := cost_crem_size B (need B C + g C) hb (hg.kid hCL) (by omega)
        have c3 := length_insS B (size A) A (need B A + g A)
        have c4 := length_remS B (size C) C (need B C + g C)
        rw [← val_cins B _ _ _ (hg.kid hAL)] at c3
        rw [← val_crem B _ _ _ (hg.kid hCL)] at c4
        have c5 := ih (dec (inc g A) C)
        have e1 : (mk B A).size = size A := rfl
        have e2 : (mk B A).c = A := rfl
        have e3 : (mk B A).need = need B A := rfl
        have f1 : (mk B C).size = size C := rfl
        have f2 : (mk B C).c = C := rfl
        have f3 : (mk B C).need = need B C := rfl
        simp only [e1, e2, e3, f1, f2, f3, List.length_append, List.length_cons, List.length_nil,
          List.length_map]
        omega

/-- the normalisation of a vector -/
def cnormal (v : V) (st : List (Row V × ℕ)) : T (List (V × V)) := do
  let j ← csum Prod.snd st
  let rows ← T.map (fun p => T.op p.1) st
  let tk ← ctk rows j
  cnorm B v tk j st

theorem val_cnormal {v : V} {L : List (RT V)} (hg : Good (node v L)) (g : RT V → ℕ) :
    (cnormal B v (L.map fun c => (mk B c, g c))).val =
      normS B v L (L.map g).sum (L.map g).sum g := by
  have e : ((L.map fun c => (mk B c, g c)).map fun p => p.1) = L.map (mk B) := by
    rw [List.map_map]; rfl
  have e2 : ((L.map fun c => (mk B c, g c)).map Prod.snd).sum = (L.map g).sum := by
    rw [List.map_map]; rfl
  simp only [cnormal, T.val_bind, val_csum, T.val_map, T.val_op]
  rw [e, e2, val_ctk, val_cnorm B hg]

theorem cost_cnormal {v : V} {L : List (RT V)} (hg : Good (node v L)) (g : RT V → ℕ) {M : ℕ}
    (hb : Cmp.bnd V ≤ 8 * M) (h : size (node v L) < M) (hδ : (L.map g).sum ≤ 3 * M) :
    (cnormal B v (L.map fun c => (mk B c, g c))).cost ≤ 1500 * M ^ 7 := by
  have hM : 1 ≤ M := by omega
  have hs := sum_lt h
  have hll := length_le_sum L
  have e : ((L.map fun c => (mk B c, g c)).map fun p => p.1) = L.map (mk B) := by
    rw [List.map_map]; rfl
  have e2 : ((L.map fun c => (mk B c, g c)).map Prod.snd).sum = (L.map g).sum := by
    rw [List.map_map]; rfl
  simp only [cnormal, T.cost_bind, val_csum, T.val_map, T.val_op, cost_csum, T.cost_map, T.cost_op]
  rw [e, e2, val_ctk]
  have h1 := cost_ctk B hM hb hs (L.map g).sum
  have h2 := cost_cnorm B hg (L.map g).sum hb h (L.map g).sum g
  have h3 : ((L.map g).sum + 1) * (350 * M ^ 6) ≤ (4 * M) * (350 * M ^ 6) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : (4 * M) * (350 * M ^ 6) = 1400 * M ^ 7 := by ring
  have p1 : M ^ 1 ≤ M ^ 7 := Nat.pow_le_pow_right hM (by omega)
  have p2 : M ^ 3 ≤ M ^ 7 := Nat.pow_le_pow_right hM (by omega)
  rw [pow_one] at p1
  simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

end RT

end RouteSearch
