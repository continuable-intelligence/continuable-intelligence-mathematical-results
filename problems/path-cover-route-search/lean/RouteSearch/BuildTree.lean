import RouteSearch.Search
import RouteSearch.FindGraph

/-!
# The rooted tree of a graph given by an adjacency table, and the whole program
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace RouteSearch

open RT

/-! ## the order of the labels -/

/-- the place of a vertex in a list -/
def cidx {n : ℕ} (x : Fin n) : List (Fin n) → T ℕ
  | [] => T.op 0
  | a :: l => do
    let b ← T.test (a = x)
    if b then T.op 0 else do
      let i ← cidx x l
      T.op (i + 1)

theorem val_cidx {n : ℕ} (x : Fin n) (l : List (Fin n)) : (cidx x l).val = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [cidx, T.val_bind, T.val_test, decide_eq_true_eq, List.idxOf_cons]
    by_cases h : a = x
    · simp [h]
    · rw [if_neg h, beq_false_of_ne h]
      simp [ih]

theorem cost_cidx {n : ℕ} (x : Fin n) (l : List (Fin n)) : (cidx x l).cost ≤ 2 * l.length + 1 := by
  induction l with
  | nil => simp [cidx]
  | cons a l ih =>
    simp only [cidx, T.cost_bind, T.cost_test, T.val_test, decide_eq_true_eq, List.length_cons]
    by_cases h : a = x
    · rw [if_pos h, T.cost_op]; omega
    · rw [if_neg h]; simp only [T.cost_bind, T.cost_op]; omega

/-- `a` is below `b`: `a` comes later in the list (ties by the number) -/
def ordLe {n : ℕ} (l : List (Fin n)) (a b : Fin n) : Prop :=
  l.idxOf b < l.idxOf a ∨ (l.idxOf a = l.idxOf b ∧ a.val ≤ b.val)

instance {n : ℕ} (l : List (Fin n)) : DecidableRel (ordLe l) := fun a b => by
  unfold ordLe; infer_instance

/-- the order in which the labels of the tree decrease downwards; the equality test is that of `Fin n` -/
@[reducible] def ord {n : ℕ} (l : List (Fin n)) : LinearOrder (Fin n) where
  le := ordLe l
  lt a b := ordLe l a b ∧ ¬ ordLe l b a
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by unfold ordLe at *; omega
  lt_iff_le_not_ge a b := Iff.rfl
  le_antisymm a b h1 h2 := by unfold ordLe at *; exact Fin.ext (by omega)
  le_total a b := by unfold ordLe; omega
  toDecidableLE := fun a b => inferInstanceAs (Decidable (ordLe l a b))
  toDecidableEq := instDecidableEqFin n
  toDecidableLT := fun a b => inferInstanceAs (Decidable (ordLe l a b ∧ ¬ ordLe l b a))
  min a b := if ordLe l a b then a else b
  max a b := if ordLe l a b then b else a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b := if ordLe l a b ∧ ¬ ordLe l b a then .lt else if a = b then .eq else .gt
  compare_eq_compareOfLessAndEq _ _ := rfl

/-- comparison of two labels by their places in the list -/
def ccmp {n : ℕ} (l : List (Fin n)) (a b : Fin n) : T Bool := do
  let i ← cidx a l
  let j ← cidx b l
  let x ← T.test (j < i)
  let y ← T.test (i = j)
  let z ← T.test (a.val ≤ b.val)
  T.op (x || (y && z))

theorem val_ccmp {n : ℕ} (l : List (Fin n)) (a b : Fin n) :
    (ccmp l a b).val = decide (ordLe l a b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [ccmp, T.val_bind, T.val_op, T.val_test, val_cidx, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Iff.rfl

/-- the counted comparison of that order -/
@[reducible] def cmpOf {n : ℕ} (l : List (Fin n)) : @Cmp (Fin n) (ord l) :=
  @Cmp.mk (Fin n) (ord l) (ccmp l)
    (val_ccmp l)
    (4 * l.length + 6)
    (fun a b => by
      have h1 := cost_cidx a l
      have h2 := cost_cidx b l
      simp only [ccmp, T.cost_bind, T.cost_op, T.cost_test]
      omega)

/-! ## the rooted tree -/

section build

variable {V : Type} [DecidableEq V]

/-- depth-first recursion: the children of `v` are its neighbours except the parent -/
def cbuild (adj : V → V → Bool) (vs : List V) : ℕ → Option V → V → T (RT V)
  | 0, _, v => T.op (node v [])
  | k + 1, p, v => do
    let ch ← T.filter (fun u => do
      let a ← T.op (adj v u)
      let b ← T.test (some u = p)
      T.op (a && !b)) vs
    let L ← T.map (cbuild adj vs k (some v)) ch
    T.op (node v L)

theorem cost_cbuild (adj : V → V → Bool) (vs : List V) {N : ℕ} (hN : vs.length < N) :
    ∀ (k : ℕ) (p : Option V) (v : V),
    (cbuild adj vs k p v).cost ≤ size (cbuild adj vs k p v).val * (8 * N) := by
  intro k
  induction k with
  | zero =>
    intro p v
    have := size_pos (cbuild adj vs 0 p v).val
    rw [cbuild, T.cost_op]
    have h2 : 1 * (8 * N) ≤ size (T.op (node v [])).val * (8 * N) :=
      Nat.mul_le_mul_right _ (size_pos _)
    omega
  | succ k ih =>
    intro p v
    rw [cbuild]
    simp only [T.cost_bind, T.val_bind, T.val_op, T.cost_op, T.val_map, T.cost_map, size_node]
    generalize hc : (T.filter (fun u => do
      let a ← T.op (adj v u)
      let b ← T.test (some u = p)
      T.op (a && !b)) vs).val = ch
    have h1 := T.cost_filter_le (p := fun u => do
      let a ← T.op (adj v u)
      let b ← T.test (some u = p)
      T.op (a && !b)) (l := vs) (b := 3) fun u _ => by simp
    have h2 : ch.length ≤ vs.length := by rw [← hc, T.val_filter]; exact List.length_filter_le _ _
    have h3 : (ch.map fun a => (cbuild adj vs k (some v) a).cost + 1).sum ≤
        (ch.map fun a => size (cbuild adj vs k (some v) a).val * (8 * N) + 1).sum :=
      List.sum_le_sum fun a _ => Nat.succ_le_succ (ih _ a)
    have h4 : (ch.map fun a => size (cbuild adj vs k (some v) a).val * (8 * N) + 1).sum =
        (ch.map fun a => size (cbuild adj vs k (some v) a).val).sum * (8 * N) + ch.length := by
      rw [List.sum_map_add, List.sum_map_mul_right, List.map_const', List.sum_replicate, smul_eq_mul,
        mul_one]
    rw [List.map_map, add_mul, one_mul]
    simp only [Function.comp_def]
    omega

/-- the neighbours of every vertex are its children and its parent -/
inductive Nb (G : SimpleGraph V) : RT V → Option V → Prop
  | mk {v : V} {L : List (RT V)} {p : Option V} :
      (∀ x, G.Adj v x ↔ (∃ c ∈ L, x = c.root) ∨ some x = p) → (∀ c ∈ L, some c.root ≠ p) →
      (∀ c ∈ L, Nb G c (some v)) → Nb G (node v L) p

theorem nb_of_adj (G : SimpleGraph V) (t : RT V) : ∀ p : Option V, Good t →
    (∀ y, some y = p → y ∉ t.verts) →
    (∀ x ∈ t.verts, ∀ y, G.Adj x y ↔ RT.Adj t x y ∨ (x = t.root ∧ some y = p)) → Nb G t p := by
  induction t using ind with
  | h v L ih =>
    intro p hg hp hA
    have hv : ∀ c ∈ L, v ∉ c.verts := fun c hc => hg.notMem hc
    refine Nb.mk (fun x => ?_) (fun c hc hcp => ?_) fun c hc => ?_
    · rw [hA v (root_mem (node v L)) x, adj_node]
      constructor
      · rintro ((⟨_, c, hc, h⟩ | ⟨_, c, hc, h⟩ | ⟨c, hc, h⟩) | ⟨_, h⟩)
        · exact Or.inl ⟨c, hc, h⟩
        · exact absurd (h ▸ root_mem c) (hv c hc)
        · exact absurd h.mem.1 (hv c hc)
        · exact Or.inr h
      · rintro (⟨c, hc, h⟩ | h)
        · exact Or.inl (Or.inl ⟨rfl, c, hc, h⟩)
        · exact Or.inr ⟨rfl, h⟩
    · exact hp _ hcp (mem_verts_node.2 (Or.inr ⟨c, hc, root_mem c⟩))
    · refine ih c hc (some v) (hg.kid hc) (fun y hy => ?_) fun x hx y => ?_
      · rw [Option.some.injEq] at hy; exact hy ▸ hv c hc
      · have hxv : x ≠ v := fun h => hv c hc (h ▸ hx)
        rw [hA x (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩)) y, adj_node]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h1, d, hd, h⟩ | ⟨d, hd, h⟩) | ⟨h, _⟩)
          · exact absurd h hxv
          · have : c = d := hg.eq_of_mem hc hd hx (h ▸ root_mem d)
            subst this
            exact Or.inr ⟨h, by rw [h1]⟩
          · have : c = d := hg.eq_of_mem hc hd hx h.mem.1
            subst this
            exact Or.inl h
          · exact absurd h hxv
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨c, hc, h⟩))
          · rw [Option.some.injEq] at h2
            exact Or.inl (Or.inr (Or.inl ⟨h2, c, hc, h1⟩))

theorem val_cbuild {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    {vs : List V} (hn : vs.Nodup) (hall : ∀ x, x ∈ vs) : ∀ (k : ℕ) (t : RT V) (p : Option V),
    size t ≤ k → Good t → Nb G t p → (cbuild adj vs k p t.root).val.root = t.root ∧
      (cbuild adj vs k p t.root).val.verts.Perm t.verts ∧
      ∀ a b, RT.Adj (cbuild adj vs k p t.root).val a b ↔ RT.Adj t a b := by
  intro k
  induction k with
  | zero => intro t p h; have := size_pos t; omega
  | succ k ih =>
    intro t p h hg hN
    cases hN with
    | @mk v L p h1 h2 h3 =>
      rw [root_node, cbuild]
      simp only [T.val_bind, T.val_op, T.val_map, T.val_filter, T.val_test]
      generalize hc : (vs.filter fun u => adj v u && !decide (some u = p)) = ch
      have hmem : ∀ x, x ∈ ch ↔ ∃ c ∈ L, x = c.root := by
        intro x
        rw [← hc, List.mem_filter, Bool.and_eq_true, hadj, h1]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨_, h4 | h4, h5⟩
          · exact h4
          · exact absurd h4 h5
        · rintro ⟨c, hcL, rfl⟩
          exact ⟨hall _, Or.inl ⟨c, hcL, rfl⟩, h2 c hcL⟩
      have hnd : (L.map root).Nodup := by
        rw [List.nodup_map_iff_inj_on hg.nodup]
        intro c hc c' hc' hr
        exact hg.eq_of_root hc hc' hr
      have hperm : ch.Perm (L.map root) := by
        rw [List.perm_ext_iff_of_nodup (by rw [← hc]; exact hn.filter _) hnd]
        intro x
        rw [hmem, List.mem_map]
        exact ⟨fun ⟨c, hcL, h⟩ => ⟨c, hcL, h.symm⟩, fun ⟨c, hcL, h⟩ => ⟨c, hcL, h.symm⟩⟩
      have hk : ∀ c ∈ L, _ := fun c hcL => ih c (some v) (by
        have := size_le_sum hcL; rw [size_node] at h; omega) (hg.kid hcL) (h3 c hcL)
      refine ⟨rfl, ?_, fun a b => ?_⟩
      · rw [verts_node, verts_node]
        refine List.Perm.cons v ?_
        refine ((hperm.map _).flatMap_right _).trans ?_
        rw [List.map_map, List.flatMap_map]
        exact List.Perm.flatMap_left _ fun c hcL => (hk c hcL).2.1
      · rw [adj_node, adj_node]
        have e : ∀ q : RT V → Prop, (∃ c ∈ ch.map fun u => (cbuild adj vs k (some v) u).val, q c) ↔
            ∃ c ∈ L, q (cbuild adj vs k (some v) c.root).val := by
          intro q
          constructor
          · rintro ⟨_, hd, hq⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
            obtain ⟨c, hcL, rfl⟩ := (hmem x).1 hx
            exact ⟨c, hcL, hq⟩
          · rintro ⟨c, hcL, hq⟩
            exact ⟨_, List.mem_map_of_mem ((hmem _).2 ⟨c, hcL, rfl⟩), hq⟩
        rw [e fun c => b = c.root, e fun c => a = c.root, e fun c => RT.Adj c a b]
        refine or_congr (and_congr Iff.rfl (exists_congr fun c => ?_))
          (or_congr (and_congr Iff.rfl (exists_congr fun c => ?_)) (exists_congr fun c => ?_))
        · exact and_congr_right fun hcL => by rw [(hk c hcL).1]
        · exact and_congr_right fun hcL => by rw [(hk c hcL).1]
        · exact and_congr_right fun hcL => (hk c hcL).2.2 a b

end build

/-- the list of all vertices -/
def cfinAux (n : ℕ) : (i : ℕ) → i ≤ n → T (List (Fin n))
  | 0, _ => T.op []
  | i + 1, h => do
    let r ← cfinAux n i (by omega)
    T.op (⟨i, h⟩ :: r)

theorem mem_cfinAux (n : ℕ) : ∀ (i : ℕ) (h : i ≤ n) (x : Fin n),
    x ∈ (cfinAux n i h).val ↔ x.val < i := by
  intro i
  induction i with
  | zero => intro h x; simp [cfinAux]
  | succ i ih =>
    intro h x
    simp only [cfinAux, T.val_bind, T.val_op, List.mem_cons, ih, Fin.ext_iff]
    omega

theorem nodup_cfinAux (n : ℕ) : ∀ (i : ℕ) (h : i ≤ n), (cfinAux n i h).val.Nodup := by
  intro i
  induction i with
  | zero => intro h; simp [cfinAux]
  | succ i ih =>
    intro h
    simp only [cfinAux, T.val_bind, T.val_op, List.nodup_cons, mem_cfinAux]
    exact ⟨by simp, ih _⟩

theorem length_cfinAux (n : ℕ) : ∀ (i : ℕ) (h : i ≤ n), (cfinAux n i h).val.length = i := by
  intro i
  induction i with
  | zero => intro h; rfl
  | succ i ih => intro h; simp [cfinAux, ih]

theorem cost_cfinAux (n : ℕ) : ∀ (i : ℕ) (h : i ≤ n), (cfinAux n i h).cost = i + 1 := by
  intro i
  induction i with
  | zero => intro h; rfl
  | succ i ih => intro h; simp [cfinAux, ih]

/-- the search with the order of a list of labels -/
def cfindL {n : ℕ} (l : List (Fin n)) (B : ℕ) (t : RT (Fin n)) (X Y : List (Fin n)) :
    T (Option (List (Fin n × Fin n))) :=
  @RT.cfindS (Fin n) (ord l) (cmpOf l) B t X Y

/-- The program. Input: the number of vertices, the adjacency table, `k`, and the two sets as lists. -/
def cfind (n : ℕ) (adj : Fin n → Fin n → Bool) (k : ℕ) (X Y : List (Fin n)) :
    T (Option (List (Fin n × Fin n))) := do
  let vs ← cfinAux n n le_rfl
  match vs with
  | [] => T.op none
  | r :: _ => do
    let t ← cbuild adj vs n none r
    let l ← cverts t
    let B ← T.op (k - 2)
    cfindL l B t X Y

/-- the rooted tree built from the table presents the graph -/
theorem presents_cbuild {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {adj : Fin n → Fin n → Bool}
    (hadj : ∀ a b, adj a b = true ↔ G.Adj a b) {vs : List (Fin n)} (hn : vs.Nodup)
    (hall : ∀ x, x ∈ vs) (r : Fin n) :
    @Presents (Fin n) (ord (cbuild adj vs n none r).val.verts) (cbuild adj vs n none r).val G ∧
      size (cbuild adj vs n none r).val = n := by
  obtain ⟨t₀, hg₀, hs₀, hall₀, hA₀⟩ := exists_rt hG
  obtain ⟨t, hr, hsame⟩ := exists_root 0 hg₀ (hall₀ r)
  have hg := hsame.good hg₀
  have hA : ∀ a b, RT.Adj t a b ↔ G.Adj a b := fun a b => (hsame.adj a b).symm.trans (hA₀ a b)
  have hs : size t = n := by rw [← hsame.size, hs₀, Fintype.card_fin]
  have hNb : Nb G t none := nb_of_adj G t none hg (fun y hy => by simp at hy) fun x _ y => by
    rw [hA]; simp
  obtain ⟨_, h2, h3⟩ := val_cbuild hadj hn hall n t none hs.le hg hNb
  rw [hr] at h2 h3
  set b := (cbuild adj vs n none r).val with hb
  have hgb : Good b := h2.nodup_iff.2 hg
  refine ⟨?_, h2.length_eq.trans hs⟩
  refine @Presents.mk _ (ord b.verts) _ _ hgb ?_ (fun x => h2.mem_iff.2 (hsame.perm.mem_iff.1 (hall₀ x)))
    fun a c => (h3 a c).trans (hA a c)
  let := ord b.verts
  refine dec_of_pairwise b ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have k1 : b.verts.idxOf b.verts[i] = i := List.Nodup.idxOf_getElem hgb i hi
  have k2 : b.verts.idxOf b.verts[j] = j := List.Nodup.idxOf_getElem hgb j hj
  change ordLe b.verts b.verts[j] b.verts[i] ∧ ¬ ordLe b.verts b.verts[i] b.verts[j]
  unfold ordLe
  rw [k1, k2]
  omega

/-- The counted program `cfind` decides reachability and finds a route of at most `18 * n ^ 3`
slides in every tree on `n` vertices, for every `k ≥ 2`, with at most `14100 * (n + 1) ^ 9` operations. -/
theorem find_poly (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ a b, adj a b = true ↔ G.Adj a b) (k : ℕ) (hk : 2 ≤ k) (X Y : List (Fin n))
    (hX : X.Nodup) (hY : Y.Nodup) :
    (cfind n adj k X Y).cost ≤ 14100 * (n + 1) ^ 9 ∧
      ((cfind n adj k X Y).val.isSome ↔ Reachable G k X.toFinset Y.toFinset) ∧
      ∀ l, (cfind n adj k X Y).val = some l →
        RouteList G k l X.toFinset Y.toFinset ∧ l.length ≤ 18 * n ^ 3 := by
  have hne : 0 < n := by
    have := hG.connected.nonempty
    exact Fin.pos_iff_nonempty.2 this
  obtain ⟨vs, hvs⟩ : ∃ vs, (cfinAux n n le_rfl).val = vs := ⟨_, rfl⟩
  have hn : vs.Nodup := hvs ▸ nodup_cfinAux n n le_rfl
  have hall : ∀ x, x ∈ vs := fun x => hvs ▸ (mem_cfinAux n n le_rfl x).2 x.isLt
  have hlen : vs.length = n := hvs ▸ length_cfinAux n n le_rfl
  have hcard : ∀ Z : List (Fin n), Z.Nodup → Z.length < n + 1 := fun Z hZ => by
    have := List.Nodup.length_le_card hZ
    rw [Fintype.card_fin] at this
    omega
  have p0 : 1 ≤ (n + 1) ^ 9 := Nat.one_le_pow _ _ (by omega)
  have p1 : (n + 1) ^ 1 ≤ (n + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : (n + 1) ^ 2 ≤ (n + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at p1
  cases vs with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons r rest =>
    obtain ⟨hP, hsz⟩ := presents_cbuild hG hadj hn hall r
    have c1 := cost_cbuild adj (r :: rest) (N := n + 1) (by omega) n none r
    rw [hsz] at c1
    have c2 : n * (8 * (n + 1)) ≤ (n + 1) * (8 * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
    have e2 : (n + 1) * (8 * (n + 1)) = 8 * (n + 1) ^ 2 := by ring
    obtain ⟨B, rfl⟩ : ∃ B, k = B + 2 := ⟨k - 2, by omega⟩
    have hval : (cfind n adj (B + 2) X Y).val =
        (cfindL (cbuild adj (r :: rest) n none r).val.verts B
          (cbuild adj (r :: rest) n none r).val X Y).val := by
      rw [cfind, T.val_bind, hvs]
      simp only [T.val_bind, T.val_op, val_cverts, Nat.add_sub_cancel]
    have hcost : (cfind n adj (B + 2) X Y).cost = (n + 1) + ((cbuild adj (r :: rest) n none r).cost +
        ((cverts (cbuild adj (r :: rest) n none r).val).cost + (1 +
        (cfindL (cbuild adj (r :: rest) n none r).val.verts B
          (cbuild adj (r :: rest) n none r).val X Y).cost))) := by
      rw [cfind, T.cost_bind, hvs, cost_cfinAux]
      simp only [T.cost_bind, T.val_op, T.cost_op, val_cverts, Nat.add_sub_cancel]
    set b := (cbuild adj (r :: rest) n none r).val with hb
    have c3 := cost_cverts b (M := n + 1) (by omega)
    let i1 : LinearOrder (Fin n) := ord b.verts
    let i2 : Cmp (Fin n) := cmpOf b.verts
    have c4 := RT.cost_cfindS B hP.good (N := n + 1) (by
      change 4 * b.verts.length + 6 ≤ _
      have : b.verts.length = n := hsz
      omega) (hcard X hX) (hcard Y hY) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hcost]
      unfold cfindL
      omega
    · rw [hval]
      unfold cfindL
      rw [RT.val_cfindS B b hP.good]
      have := find_correct hP B X.toFinset Y.toFinset
      rw [Fintype.card_fin] at this
      exact this

end RouteSearch
