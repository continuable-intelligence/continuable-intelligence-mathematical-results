import RouteSearch.Static

/-!
# Bounds of the form `k * M ^ e` for counted programs, and a few more counted list programs
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RouteSearch

namespace T

variable {α β : Type}

theorem loop_pow {M n k e c : ℕ} (hM : 1 ≤ M) (hn : n ≤ M) (h : c ≤ n * (k * M ^ e + 1) + 1) :
    c ≤ (k + 2) * M ^ (e + 1) := by
  have h1 : n * (k * M ^ e + 1) ≤ M * (k * M ^ e + 1) := Nat.mul_le_mul_right _ hn
  have h2 : M * (k * M ^ e + 1) = k * M ^ (e + 1) + M := by ring
  have h3 : M ^ 1 ≤ M ^ (e + 1) := Nat.pow_le_pow_right hM (by omega)
  have h4 : (k + 2) * M ^ (e + 1) = k * M ^ (e + 1) + 2 * M ^ (e + 1) := by ring
  rw [pow_one] at h3
  omega

theorem cost_map_pow {f : α → T β} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) : (map f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_map_le h)

theorem cost_filter_pow {f : α → T Bool} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) : (filter f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_filter_le h)

theorem cost_find?_pow {f : α → T Bool} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) : (find? f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_find?_le h)

theorem cost_findSome?_pow {f : α → T (Option β)} {l : List α} {M k e : ℕ} (hM : 1 ≤ M)
    (hl : l.length ≤ M) (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) :
    (findSome? f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_findSome?_le h)

theorem cost_all_pow {f : α → T Bool} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) : (all f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_all_le h)

theorem cost_findSome?_sum (f : α → T (Option β)) (l : List α) :
    (findSome? f l).cost ≤ (l.map fun a => (f a).cost + 1).sum + 1 := by
  induction l with
  | nil => simp [findSome?]
  | cons a l ih =>
    simp only [findSome?, cost_bind, List.map_cons, List.sum_cons]
    cases (f a).val
    · simp only [cost_bind, cost_op]; omega
    · simp only [cost_op]; omega

/-- number of entries that pass a test -/
def countP (p : α → T Bool) : List α → T ℕ
  | [] => op 0
  | a :: l => do
    let b ← p a
    let s ← countP p l
    op (if b then s + 1 else s)

@[simp] theorem val_countP (p : α → T Bool) (l : List α) :
    (countP p l).val = l.countP fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [countP, ih, List.countP_cons]; split <;> rfl

theorem cost_countP_le {p : α → T Bool} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ b) :
    (countP p l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [countP]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [countP, cost_bind, cost_op, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]; omega

theorem cost_countP_pow {f : α → T Bool} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) : (countP f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_countP_le h)

/-- is one number less than another -/
def lt (a b : ℕ) : T Bool := op (decide (a < b))

@[simp] theorem val_lt (a b : ℕ) : (lt a b).val = decide (a < b) := rfl
@[simp] theorem cost_lt (a b : ℕ) : (lt a b).cost = 1 := rfl

/-- are two numbers equal -/
def eqn (a b : ℕ) : T Bool := op (decide (a = b))

@[simp] theorem val_eqn (a b : ℕ) : (eqn a b).val = decide (a = b) := rfl
@[simp] theorem cost_eqn (a b : ℕ) : (eqn a b).cost = 1 := rfl

/-- is there an entry that passes the test -/
def any (p : α → T Bool) : List α → T Bool
  | [] => op false
  | a :: l => do
    let b ← p a
    let r ← any p l
    op (b || r)

@[simp] theorem val_any (p : α → T Bool) (l : List α) :
    (any p l).val = l.any fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [any, ih]

theorem cost_any_le {p : α → T Bool} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ b) :
    (any p l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [any]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [any, cost_bind, cost_op, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]; omega

theorem cost_any_pow {f : α → T Bool} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ a ∈ l, (f a).cost ≤ k * M ^ e) : (any f l).cost ≤ (k + 2) * M ^ (e + 1) :=
  loop_pow hM hl (cost_any_le h)

/-- a list of equal entries -/
def rep : ℕ → α → T (List α)
  | 0, _ => op []
  | m + 1, a => do
    let r ← rep m a
    op (a :: r)

@[simp] theorem val_rep (m : ℕ) (a : α) : (rep m a).val = List.replicate m a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rep, ih, List.replicate_succ]

@[simp] theorem cost_rep (m : ℕ) (a : α) : (rep m a).cost = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rep, ih]

/-- removal of the first occurrence -/
def erase [DecidableEq α] (x : α) : List α → T (List α)
  | [] => op []
  | a :: l => do
    let b ← test (a = x)
    if b then op l else do
      let r ← erase x l
      op (a :: r)

@[simp] theorem val_erase [DecidableEq α] (x : α) (l : List α) : (erase x l).val = l.erase x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [erase, val_bind, val_test, List.erase_cons]
    by_cases h : a = x <;> simp [h, ih]

theorem cost_erase_le [DecidableEq α] (x : α) (l : List α) : (erase x l).cost ≤ 2 * l.length + 1 := by
  induction l with
  | nil => simp [erase]
  | cons a l ih =>
    simp only [erase, cost_bind, cost_test, List.length_cons, val_test]
    by_cases h : a = x
    · simp [h]; omega
    · simp [h]; omega

/-- reversed list, with an accumulator -/
def revAux : List α → List α → T (List α)
  | [], r => op r
  | a :: l, r => do
    let s ← op (a :: r)
    revAux l s

theorem val_revAux (l r : List α) : (revAux l r).val = l.reverse ++ r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [revAux, ih]

theorem cost_revAux (l r : List α) : (revAux l r).cost = l.length + 1 := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [revAux, ih]; omega

theorem length_insert (r : α → α → T Bool) (a : α) (l : List α) :
    (insert r a l).val.length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [insert, val_bind]
    cases (r a b).val <;> simp [ih]

theorem perm_insert (r : α → α → T Bool) (a : α) (l : List α) :
    (insert r a l).val.Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    simp only [insert, val_bind]
    cases (r a b).val
    · simp only [Bool.false_eq_true, if_false, val_bind, val_op]
      exact (ih.cons b).trans (List.Perm.swap _ _ _)
    · simp

theorem perm_sort (r : α → α → T Bool) (l : List α) : (sort r l).val.Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    simp only [sort, val_bind]
    exact (perm_insert r a _).trans (ih.cons a)

/-- the cost of sorting -/
theorem cost_sort_le {r : α → α → T Bool} {l : List α} {b : ℕ}
    (h : ∀ x ∈ l, ∀ y ∈ l, (r x y).cost ≤ b) :
    (sort r l).cost ≤ l.length * (l.length * (b + 1) + 1) + 1 := by
  induction l with
  | nil => simp [sort]
  | cons a l ih =>
    have h1 := ih fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
    have h2 : (insert r a (sort r l).val).cost ≤ (sort r l).val.length * (b + 1) + 1 :=
      cost_insert_le fun x hx => h a (by simp) x (by simp [(perm_sort r l).mem_iff.1 hx])
    rw [(perm_sort r l).length_eq] at h2
    simp only [sort, cost_bind, List.length_cons]
    have h3 : l.length * (l.length * (b + 1) + 1) ≤ l.length * ((l.length + 1) * (b + 1) + 1) :=
      Nat.mul_le_mul_left _ (by gcongr; omega)
    have h4 : (l.length + 1) * ((l.length + 1) * (b + 1) + 1) =
      l.length * ((l.length + 1) * (b + 1) + 1) + (l.length * (b + 1) + (b + 1) + 1) := by ring
    omega

theorem cost_sort_pow {r : α → α → T Bool} {l : List α} {M k e : ℕ} (hM : 1 ≤ M) (hl : l.length ≤ M)
    (h : ∀ x ∈ l, ∀ y ∈ l, (r x y).cost ≤ k * M ^ e) : (sort r l).cost ≤ (k + 4) * M ^ (e + 2) := by
  refine loop_pow (k := k + 2) (e := e + 1) hM hl ((cost_sort_le h).trans ?_)
  refine Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_))
  have := loop_pow (n := l.length) (c := l.length * (k * M ^ e + 1) + 1) hM hl le_rfl
  omega

end T

/-- an order with a counted comparison -/
class Cmp (V : Type) [LinearOrder V] where
  cmp : V → V → T Bool
  val_cmp : ∀ a b, (cmp a b).val = decide (a ≤ b)
  bnd : ℕ
  cost_cmp : ∀ a b, (cmp a b).cost ≤ bnd

namespace RT

variable {V : Type}

theorem size_le_sum {L : List (RT V)} {c : RT V} (hc : c ∈ L) : size c ≤ (L.map size).sum :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem hc)

theorem length_le_sum (L : List (RT V)) : L.length ≤ (L.map size).sum := by
  have := length_le_size (v := (0 : ℕ)) (L := ([] : List (RT ℕ)))
  induction L with
  | nil => simp
  | cons c L ih =>
    have := size_pos c
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- the cost of a recursion over the tree: the sum over the children and a local part -/
theorem tree_cost {f : RT V → ℕ} {Q M : ℕ}
    (h : ∀ v L, size (node v L) ≤ M → f (node v L) ≤ (L.map f).sum + Q) :
    ∀ t, size t ≤ M → f t ≤ size t * Q := by
  intro t
  induction t using ind with
  | h v L ih =>
    intro ht
    have h1 := h v L ht
    rw [size_node] at ht
    have h2 := sum_cost (f := f) (Q := Q) fun c hc => ih c hc (by
      have := size_le_sum hc; omega)
    rw [size_node, add_mul, one_mul]
    omega

end RT

end RouteSearch
