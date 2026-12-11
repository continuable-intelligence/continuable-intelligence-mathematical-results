import RouteSearch.Need
import RouteSearch.Locate

/-!
# Counted programs for the components of the tree without the frozen tokens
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

variable {V : Type}

mutual

/-- the vertices -/
def cverts : RT V → T (List V)
  | node v L => do
    let l ← cvertss L
    T.op (v :: l)

def cvertss : List (RT V) → T (List V)
  | [] => T.op []
  | c :: L => do
    let a ← cverts c
    let r ← cvertss L
    T.append a r

end

theorem val_cvertss_of {L : List (RT V)} (h : ∀ c ∈ L, (cverts c).val = verts c) :
    (cvertss L).val = L.flatMap verts := by
  induction L with
  | nil => rw [cvertss]; rfl
  | cons c L ih =>
    rw [cvertss]
    simp only [T.val_bind, T.val_append, List.flatMap_cons, h c (by simp),
      ih fun x hx => h x (by simp [hx])]

@[simp] theorem val_cverts (t : RT V) : (cverts t).val = verts t := by
  induction t using ind with
  | h v L ih => rw [cverts, verts_node]; simp only [T.val_bind, T.val_op, val_cvertss_of ih]

theorem cost_cvertss (L : List (RT V)) : (cvertss L).cost =
    (L.map fun c => (cverts c).cost).sum + (L.map size).sum + L.length + 1 := by
  induction L with
  | nil => rw [cvertss]; rfl
  | cons c L ih =>
    rw [cvertss]
    simp only [T.cost_bind, T.cost_append, List.map_cons, List.sum_cons, ih, List.length_cons,
      val_cverts, size]
    omega

theorem cost_cverts (t : RT V) {M : ℕ} (ht : size t < M) : (cverts t).cost ≤ 4 * M ^ 2 := by
  have h := tree_cost (f := fun t : RT V => (cverts t).cost) (Q := 4 * M) (M := M) (by
    intro v L hL
    have h1 := length_le_sum L
    rw [size_node] at hL
    beta_reduce
    rw [cverts]
    simp only [T.cost_bind, T.cost_op, cost_cvertss]
    omega) t ht.le
  refine h.trans ?_
  calc size t * (4 * M) ≤ M * (4 * M) := Nat.mul_le_mul_right _ ht.le
    _ = 4 * M ^ 2 := by ring

theorem length_verts (t : RT V) : (verts t).length = size t := rfl

variable [DecidableEq V]

/-- number of tokens -/
def ccnt (S : List V) (t : RT V) : T ℕ := do
  let l ← cverts t
  T.countP (fun x => T.mem x S) l

theorem val_ccnt (S : List V) (t : RT V) : (ccnt S t).val = cnt S.toFinset t := by
  simp only [ccnt, T.val_bind, val_cverts, T.val_countP, T.val_mem, cnt, List.mem_toFinset]

theorem cost_ccnt {S : List V} {t : RT V} {M : ℕ} (hS : S.length < M) (ht : size t < M) :
    (ccnt S t).cost ≤ 8 * M ^ 2 := by
  have hM : 1 ≤ M := by omega
  have h1 := cost_cverts t ht
  have h2 : (T.countP (fun x => T.mem x S) (verts t)).cost ≤ 4 * M ^ 2 :=
    T.cost_countP_pow (k := 2) (e := 1) hM (by rw [length_verts]; omega) fun x _ => by
      rw [T.cost_mem, pow_one]; omega
  simp only [ccnt, T.cost_bind, val_cverts]
  omega

variable (F : List V)

mutual

/-- the component of the root -/
def ccut : RT V → T (RT V)
  | node v L => do
    let l ← ccuts L
    T.op (node v l)

def ccuts : List (RT V) → T (List (RT V))
  | [] => T.op []
  | c :: L => do
    let b ← T.mem c.root F
    let a ← ccut c
    let r ← ccuts L
    T.op (if b then r else a :: r)

end

theorem val_ccuts_of {L : List (RT V)} (h : ∀ c ∈ L, (ccut F c).val = cut F.toFinset c) :
    (ccuts F L).val = L.flatMap (top F.toFinset) := by
  induction L with
  | nil => rw [ccuts]; rfl
  | cons c L ih =>
    rw [ccuts]
    simp only [T.val_bind, T.val_op, List.flatMap_cons, h c (by simp),
      ih fun x hx => h x (by simp [hx]), T.val_mem, decide_eq_true_eq]
    by_cases hc : c.root ∈ F
    · rw [if_pos hc, top_mem (List.mem_toFinset.2 hc), List.nil_append]
    · rw [if_neg hc, top_notMem fun h => hc (List.mem_toFinset.1 h), List.singleton_append]

@[simp] theorem val_ccut (t : RT V) : (ccut F t).val = cut F.toFinset t := by
  induction t using ind with
  | h v L ih => rw [ccut, cut_node]; simp only [T.val_bind, T.val_op, val_ccuts_of F ih]

theorem cost_ccuts (L : List (RT V)) : (ccuts F L).cost =
    (L.map fun c => (ccut F c).cost).sum + L.length * (2 * F.length + 3) + 1 := by
  induction L with
  | nil => rw [ccuts]; simp
  | cons c L ih =>
    rw [ccuts]
    simp only [T.cost_bind, T.cost_op, T.cost_mem, List.map_cons, List.sum_cons, ih, List.length_cons,
      add_mul, one_mul]
    omega

theorem cost_ccut (t : RT V) {M : ℕ} (hF : F.length < M) (ht : size t < M) :
    (ccut F t).cost ≤ 5 * M ^ 3 := by
  have hM : 1 ≤ M := by omega
  have h := tree_cost (f := fun t : RT V => (ccut F t).cost) (Q := 5 * M ^ 2) (M := M - 1) (by
    intro v L hL
    have h1 := length_le_sum L
    rw [size_node] at hL
    beta_reduce
    rw [ccut]
    simp only [T.cost_bind, T.cost_op, cost_ccuts]
    have h2 : L.length * (2 * F.length + 3) ≤ M * (3 * M) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : M * (3 * M) = 3 * M ^ 2 := by ring
    have h4 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
    omega) t (by omega)
  refine h.trans ?_
  calc size t * (5 * M ^ 2) ≤ M * (5 * M ^ 2) := Nat.mul_le_mul_right _ ht.le
    _ = 5 * M ^ 3 := by ring

/-- the component of the root, if the root is not frozen -/
def ctop (t : RT V) : T (List (RT V)) := do
  let b ← T.mem t.root F
  let a ← ccut F t
  T.op (if b then [] else [a])

theorem val_ctop (t : RT V) : (ctop F t).val = top F.toFinset t := by
  simp only [ctop, T.val_bind, T.val_op, T.val_mem, decide_eq_true_eq, val_ccut]
  by_cases hc : t.root ∈ F
  · rw [if_pos hc, top_mem (List.mem_toFinset.2 hc)]
  · rw [if_neg hc, top_notMem fun h => hc (List.mem_toFinset.1 h)]

theorem cost_ctop (t : RT V) {M : ℕ} (hF : F.length < M) (ht : size t < M) :
    (ctop F t).cost ≤ 8 * M ^ 3 := by
  have h1 := cost_ccut F t hF ht
  have h2 : M ^ 1 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at h2
  simp only [ctop, T.cost_bind, T.cost_mem, T.cost_op]
  omega

theorem length_top_le (F : Finset V) (t : RT V) : (top F t).length ≤ 1 := by
  by_cases h : t.root ∈ F
  · rw [top_mem h]; simp
  · rw [top_notMem h]; simp

theorem length_comps_le (F : Finset V) (t : RT V) : (comps F t).length ≤ size t := by
  have h1 := (verts_comps F t).length_eq.le.trans (List.length_filter_le _ _)
  have h2 := length_le_sum (comps F t)
  rw [List.length_flatMap] at h1
  exact h2.trans h1

theorem length_low_le (F : Finset V) (t : RT V) : (low F t).length ≤ size t := by
  have := length_comps_le F t
  unfold comps at this
  rw [List.length_append] at this
  omega

theorem size_comps {F : Finset V} {t D : RT V} (hD : D ∈ comps F t) : size D ≤ size t := by
  have h1 := (verts_comps F t).length_eq.le.trans (List.length_filter_le _ _)
  rw [List.length_flatMap] at h1
  exact (size_le_sum hD).trans h1

mutual

/-- the components below -/
def clow : RT V → T (List (RT V))
  | node v L => do
    let b ← T.mem v F
    clows b L

def clows : Bool → List (RT V) → T (List (RT V))
  | _, [] => T.op []
  | b, c :: L => do
    let a ← ctop F c
    let l ← clow c
    let r ← clows b L
    let s ← T.append l r
    T.append (if b then a else []) s

end

theorem val_clows_of {L : List (RT V)} (h : ∀ c ∈ L, (clow F c).val = low F.toFinset c) (b : Bool) :
    (clows F b L).val = L.flatMap fun c => (if b then top F.toFinset c else []) ++ low F.toFinset c := by
  induction L with
  | nil => rw [clows]; rfl
  | cons c L ih =>
    rw [clows]
    simp only [T.val_bind, T.val_append, List.flatMap_cons, h c (by simp),
      ih fun x hx => h x (by simp [hx]), val_ctop, List.append_assoc]

@[simp] theorem val_clow (t : RT V) : (clow F t).val = low F.toFinset t := by
  induction t using ind with
  | h v L ih =>
    rw [clow, low_node]
    simp only [T.val_bind, val_clows_of F ih, T.val_mem, decide_eq_true_eq, List.mem_toFinset]

theorem cost_clows (b : Bool) (L : List (RT V)) {M : ℕ} (hF : F.length < M)
    (hL : (L.map size).sum < M) : (clows F b L).cost ≤
      (L.map fun c => (clow F c).cost).sum + L.length * (8 * M ^ 3 + 3) + (L.map size).sum + 1 := by
  induction L with
  | nil => rw [clows]; simp
  | cons c L ih =>
    rw [List.map_cons, List.sum_cons] at hL
    have h1 := ih (by omega)
    have h2 := cost_ctop F c hF (by omega)
    have h3 := length_low_le F.toFinset c
    have h4 : (if b = true then (ctop F c).val else []).length ≤ 1 := by
      rw [val_ctop]
      have := length_top_le F.toFinset c
      split
      · exact this
      · simp
    rw [clows]
    simp only [T.cost_bind, T.cost_append, List.map_cons, List.sum_cons, List.length_cons, val_clow,
      add_mul, one_mul]
    omega

theorem cost_clow (t : RT V) {M : ℕ} (hF : F.length < M) (ht : size t < M) :
    (clow F t).cost ≤ 16 * M ^ 5 := by
  have hM : 1 ≤ M := by omega
  have h := tree_cost (f := fun t : RT V => (clow F t).cost) (Q := 16 * M ^ 4) (M := M - 1) (by
    intro v L hL
    have h1 := length_le_sum L
    rw [size_node] at hL
    have h2 := cost_clows F (T.mem v F).val L hF (by omega)
    beta_reduce
    rw [clow]
    simp only [T.cost_bind, T.cost_mem]
    have h5 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
    have h6 : L.length * (8 * M ^ 3 + 3) ≤ M * (11 * M ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : M * (11 * M ^ 3) = 11 * M ^ 4 := by ring
    have h4 : M ^ 1 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by omega)
    rw [pow_one] at h4
    omega) t (by omega)
  refine h.trans ?_
  calc size t * (16 * M ^ 4) ≤ M * (16 * M ^ 4) := Nat.mul_le_mul_right _ ht.le
    _ = 16 * M ^ 5 := by ring

/-- the components -/
def ccomps (t : RT V) : T (List (RT V)) := do
  let a ← ctop F t
  let l ← clow F t
  T.append a l

@[simp] theorem val_ccomps (t : RT V) : (ccomps F t).val = comps F.toFinset t := by
  simp only [ccomps, T.val_bind, T.val_append, val_ctop, val_clow, comps]

theorem cost_ccomps (t : RT V) {M : ℕ} (hF : F.length < M) (ht : size t < M) :
    (ccomps F t).cost ≤ 26 * M ^ 5 := by
  have h1 := cost_ctop F t hF ht
  have h2 := cost_clow F t hF ht
  have h3 := length_top_le F.toFinset t
  rw [← val_ctop] at h3
  have h4 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 1 ≤ M ^ 5 := Nat.one_le_pow _ _ (by omega)
  simp only [ccomps, T.cost_bind, T.cost_append]
  omega

section locate

omit [DecidableEq V]

def csplits {α : Type} : List α → List α → T (List (List α × α × List α))
  | _, [] => T.op []
  | p, c :: l => do
    let q ← T.append p [c]
    let r ← csplits q l
    T.op ((p, c, l) :: r)

@[simp] theorem val_csplits {α : Type} : ∀ (l p : List α), (csplits p l).val = splits p l := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons a l ih => intro p; simp [csplits, splits, ih]

theorem cost_csplits {α : Type} : ∀ (l p : List α),
    (csplits p l).cost ≤ l.length * (p.length + l.length + 2) + 1 := by
  intro l
  induction l with
  | nil => intro p; simp [csplits]
  | cons a l ih =>
    intro p
    have h := ih (p ++ [a])
    rw [List.length_append, List.length_singleton] at h
    simp only [csplits, T.cost_bind, T.cost_append, T.val_append, T.cost_op, List.length_cons]
    rw [add_mul l.length 1, one_mul]
    have e : p.length + 1 + l.length + 2 = p.length + (l.length + 1) + 2 := by omega
    rw [e] at h
    omega

theorem splits_map {α : Type} : ∀ (l p : List α), (splits p l).map (fun q => q.2.1) = l := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons a l ih => intro p; simp [splits, ih]

end locate

/-- the part above a vertex and its children -/
def clocate (r : V) : ℕ → RT V → Ctx V → T (Option (Ctx V × List (RT V)))
  | 0, _, _ => T.op none
  | k + 1, node v L, X => do
    let b ← T.test (v = r)
    if b then T.op (some (X, L)) else do
      let sp ← csplits [] L
      T.findSome? (fun p => clocate r k p.2.1 ((v, p.1, p.2.2) :: X)) sp

theorem val_clocate (r : V) : ∀ (k : ℕ) (t : RT V) (X : Ctx V),
    (clocate r k t X).val = locate r k t X := by
  intro k
  induction k with
  | zero => intro t X; rfl
  | succ k ih =>
    rintro ⟨v, L⟩ X
    rw [clocate, locate]
    simp only [T.val_bind, T.val_test, decide_eq_true_eq]
    by_cases h : v = r
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
      simp only [T.val_bind, T.val_findSome?, val_csplits, ih]

theorem cost_clocate (r : V) {M : ℕ} : ∀ (k : ℕ) (t : RT V) (X : Ctx V), size t < M →
    (clocate r k t X).cost ≤ size t * (6 * M ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro t X ht
    have h1 := size_pos t
    have h2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [clocate, T.cost_op]
    nlinarith
  | succ k ih =>
    rintro ⟨v, L⟩ X ht
    rw [size_node] at ht
    have h1 := length_le_sum L
    have h2 := cost_csplits L []
    have h3 : L.length * (([] : List (RT V)).length + L.length + 2) ≤ M * (2 * M) :=
      Nat.mul_le_mul (by omega) (by simp only [List.length_nil]; omega)
    have h3' : M * (2 * M) = 2 * M ^ 2 := by ring
    have hM : 1 ≤ M := by omega
    have h4 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) _
    have h5 := T.cost_findSome?_sum (fun p : List (RT V) × RT V × List (RT V) =>
      clocate r k p.2.1 ((v, p.1, p.2.2) :: X)) (splits [] L)
    have h6 : ((splits [] L).map fun p => (clocate r k p.2.1 ((v, p.1, p.2.2) :: X)).cost + 1).sum ≤
        ((splits [] L).map fun p => size p.2.1 * (6 * M ^ 2) + 1).sum := by
      refine List.sum_le_sum fun p hp => Nat.succ_le_succ (ih _ _ ?_)
      have hp' : p.2.1 ∈ L := by
        have := List.mem_map_of_mem (f := fun q : List (RT V) × RT V × List (RT V) => q.2.1) hp
        rwa [splits_map] at this
      have := size_le_sum hp'
      omega
    have h7 : ((splits [] L).map fun p => size p.2.1 * (6 * M ^ 2) + 1) =
        L.map fun c => size c * (6 * M ^ 2) + 1 := by
      conv_rhs => rw [← splits_map L []]
      rw [List.map_map]; rfl
    have h8 : (L.map fun c => size c * (6 * M ^ 2) + 1).sum =
        (L.map size).sum * (6 * M ^ 2) + L.length := by
      rw [List.sum_map_add, List.sum_map_mul_right, List.map_const', List.sum_replicate, smul_eq_mul,
        mul_one]
    rw [h7, h8] at h6
    rw [clocate, size_node, add_mul, one_mul]
    simp only [T.cost_bind, T.cost_test, T.val_test, decide_eq_true_eq]
    by_cases h : v = r
    · rw [if_pos h, T.cost_op]; omega
    · rw [if_neg h]
      simp only [T.cost_bind, val_csplits]
      omega

/-- the place of a vertex -/
def cloc (r : V) (D : RT V) : T (Option (Ctx V × List (RT V))) := do
  let k ← csize D
  clocate r k D []

@[simp] theorem val_cloc (r : V) (D : RT V) : (cloc r D).val = loc r D := by
  simp only [cloc, T.val_bind, val_csize, val_clocate, loc]

theorem cost_cloc (r : V) {D : RT V} {M : ℕ} (h : size D < M) : (cloc r D).cost ≤ 9 * M ^ 3 := by
  have h1 := cost_csize D h
  have h2 := cost_clocate r (M := M) (size D) D [] h
  have h3 : size D * (6 * M ^ 2) ≤ M * (6 * M ^ 2) := Nat.mul_le_mul_right _ h.le
  have h4 : M * (6 * M ^ 2) = 6 * M ^ 3 := by ring
  have h5 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [cloc, T.cost_bind, val_csize]
  omega

section ctx

omit [DecidableEq V]

/-- the part above as a list of children -/
def cupl : Ctx V → T (List (RT V))
  | [] => T.op []
  | (w, R₁, R₂) :: X => do
    let u ← cupl X
    let a ← T.append R₁ R₂
    let l ← T.append u a
    T.op [node w l]

@[simp] theorem val_cupl (X : Ctx V) : (cupl X).val = upl X := by
  induction X with
  | nil => rfl
  | cons e X ih => obtain ⟨w, R₁, R₂⟩ := e; simp [cupl, upl, ih]

theorem length_upl (X : Ctx V) : (upl X).length ≤ 1 := by
  cases X with
  | nil => simp [upl]
  | cons e X => simp [upl]

theorem cost_cupl (X : Ctx V) : (cupl X).cost ≤ (X.map fun e => e.2.1.length).sum + 5 * X.length + 1 := by
  induction X with
  | nil => simp [cupl]
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    have := length_upl X
    simp only [cupl, T.cost_bind, T.cost_append, T.cost_op, val_cupl, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

/-- the tree with its old root -/
def cplug : Ctx V → RT V → T (RT V)
  | [], c => T.op c
  | (w, R₁, R₂) :: X, c => do
    let a ← T.append R₁ (c :: R₂)
    cplug X (node w a)

@[simp] theorem val_cplug : ∀ (X : Ctx V) (c : RT V), (cplug X c).val = plug X c := by
  intro X
  induction X with
  | nil => intro c; rfl
  | cons e X ih => obtain ⟨w, R₁, R₂⟩ := e; intro c; simp [cplug, plug, ih]

theorem cost_cplug : ∀ (X : Ctx V) (c : RT V),
    (cplug X c).cost = (X.map fun e => e.2.1.length).sum + X.length + 1 := by
  intro X
  induction X with
  | nil => intro c; rfl
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    intro c
    simp only [cplug, T.cost_bind, T.cost_append, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- the size of the part above -/
theorem size_plug : ∀ (X : Ctx V) (c : RT V), size (plug X c) =
    size c + (X.map fun e => (e.2.1.map size).sum + (e.2.2.map size).sum + 1).sum := by
  intro X
  induction X with
  | nil => intro c; rfl
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    intro c
    simp only [plug, ih, size_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

theorem ctx_len (X : Ctx V) (c : RT V) :
    (X.map fun e => e.2.1.length).sum + X.length < size (plug X c) := by
  rw [size_plug]
  have := size_pos c
  induction X with
  | nil => simp; omega
  | cons e X ih =>
    have h1 := length_le_sum e.2.1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem size_foc (X : Ctx V) (v : V) (M : List (RT V)) :
    size (node v (upl X ++ M)) = size (plug X (node v M)) := by
  rw [size_plug, size_node, size_node, List.map_append, List.sum_append]
  have : ((upl X).map size).sum =
      (X.map fun e => (e.2.1.map size).sum + (e.2.2.map size).sum + 1).sum := by
    induction X with
    | nil => rfl
    | cons e X ih =>
      obtain ⟨w, R₁, R₂⟩ := e
      simp only [upl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_node,
        List.map_append, List.sum_append, ih]
      omega
  omega

end ctx

section ok

variable (B : ℕ) (S : List V)

mutual

/-- is the set a cover below, and the value of the root -/
def cokv : RT V → T (Bool × ℕ)
  | node v L => do
    let ps ← cokvs L
    let b ← T.mem v S
    let a ← T.all (fun p => T.op p.1) ps
    let qs ← T.map (fun p => T.op p.2) ps
    let f ← cfits B qs
    let ms ← T.map (fun p => T.op p.2) qs
    let m ← T.maxi ms
    T.op (a && (b || f), if b then 0 else 1 + m)

def cokvs : List (RT V) → T (List (Bool × V × ℕ))
  | [] => T.op []
  | c :: L => do
    let a ← cokv c
    let r ← cokvs L
    T.op ((a.1, c.root, a.2) :: r)

end

theorem val_cokvs (L : List (RT V)) :
    (cokvs B S L).val = L.map fun c => ((cokv B S c).val.1, c.root, (cokv B S c).val.2) := by
  induction L with
  | nil => rw [cokvs]; rfl
  | cons c L ih => rw [cokvs]; simp only [T.val_bind, T.val_op, List.map_cons, ih]

theorem val_cokv (t : RT V) : ((cokv B S t).val.1 = true ↔ ok B S.toFinset t) ∧
    (cokv B S t).val.2 = val S.toFinset t := by
  induction t using ind with
  | h v L ih =>
    have e : (L.map fun c => (c.root, (cokv B S c).val.2)) =
        L.map fun c => (c.root, val S.toFinset c) :=
      List.map_congr_left fun c hc => by rw [(ih c hc).2]
    have e2 : (L.map fun c => (cokv B S c).val.2) = L.map (val S.toFinset) :=
      List.map_congr_left fun c hc => (ih c hc).2
    rw [cokv, ok_node, val_node]
    simp only [T.val_bind, T.val_op, val_cokvs, T.val_mem, T.val_all, T.val_map, T.val_maxi,
      List.map_map, Function.comp_def, decide_eq_true_eq, List.mem_toFinset]
    rw [e, e2]
    constructor
    · rw [Bool.and_eq_true, Bool.or_eq_true, val_cfits, decide_eq_true_eq, List.all_eq_true]
      refine and_congr ?_ Iff.rfl
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h c hc => (ih c hc).1.1 (h c hc), fun h c hc => (ih c hc).1.2 (h c hc)⟩
    · by_cases h : v ∈ S
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; rfl

theorem cost_cokvs (L : List (RT V)) : (cokvs B S L).cost =
    (L.map fun c => (cokv B S c).cost).sum + L.length + 1 := by
  induction L with
  | nil => rw [cokvs]; rfl
  | cons c L ih =>
    rw [cokvs]
    simp only [T.cost_bind, T.cost_op, List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem cost_cokv (t : RT V) {M : ℕ} (hS : S.length < M) (ht : size t < M) :
    (cokv B S t).cost ≤ 30 * M ^ 3 := by
  have hM : 1 ≤ M := by omega
  have h := tree_cost (f := fun t : RT V => (cokv B S t).cost) (Q := 30 * M ^ 2) (M := M - 1) (by
    intro v L hL
    have h1 := length_le_sum L
    rw [size_node] at hL
    beta_reduce
    rw [cokv]
    simp only [T.cost_bind, T.cost_op, cost_cokvs, T.cost_mem, T.cost_map, T.val_map, T.val_op,
      T.cost_maxi, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul, List.map_map, Function.comp_def]
    have hlen : (cokvs B S L).val.length = L.length := by rw [val_cokvs, List.length_map]
    have h2 := T.cost_all_le (p := fun p : Bool × V × ℕ => T.op p.1) (l := (cokvs B S L).val) (b := 1)
      fun _ _ => by simp
    have h3 := cost_cfits B ((cokvs B S L).val.map fun p => p.2)
    rw [List.length_map] at h3
    have h4 : (cokvs B S L).val.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h5 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) _
    rw [hlen] at h2 h3 h4
    rw [hlen]
    omega) t (by omega)
  refine h.trans ?_
  calc size t * (30 * M ^ 2) ≤ M * (30 * M ^ 2) := Nat.mul_le_mul_right _ ht.le
    _ = 30 * M ^ 3 := by ring

end ok

end RT

end RouteSearch
