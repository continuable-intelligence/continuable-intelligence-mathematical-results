import Mathlib

/-!
# A monad that counts operations

`T α` is a value with a number of ticks. A tick stands for a bounded number of elementary actions
(the README lists them). The monad does not enforce this: the content of the theorem on the cost is
the definitions of the programs. Nothing here is classical: the programs run.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RouteSearch

structure T (α : Type) : Type where
  val : α
  cost : ℕ

namespace T

instance : Monad T where
  pure a := ⟨a, 0⟩
  bind x f :=
    let y := f x.val
    ⟨y.val, x.cost + y.cost⟩

variable {α β : Type}

@[simp] theorem val_pure (a : α) : (pure a : T α).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a : T α).cost = 0 := rfl
@[simp] theorem val_bind (x : T α) (f : α → T β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem cost_bind (x : T α) (f : α → T β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl

/-- one operation -/
def op (a : α) : T α := ⟨a, 1⟩

@[simp] theorem val_op (a : α) : (op a).val = a := rfl
@[simp] theorem cost_op (a : α) : (op a).cost = 1 := rfl

/-- one test -/
def test (p : Prop) [Decidable p] : T Bool := op (decide p)

@[simp] theorem val_test (p : Prop) [Decidable p] : (test p).val = decide p := rfl
@[simp] theorem cost_test (p : Prop) [Decidable p] : (test p).cost = 1 := rfl

def map (f : α → T β) : List α → T (List β)
  | [] => op []
  | a :: l => do
    let b ← f a
    let bs ← map f l
    op (b :: bs)

@[simp] theorem val_map (f : α → T β) (l : List α) : (map f l).val = l.map fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [map, ih]

theorem cost_map (f : α → T β) (l : List α) :
    (map f l).cost = (l.map fun a => (f a).cost + 1).sum + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [map, ih]; omega

theorem sum_le_of {l : List α} {f : α → ℕ} {b : ℕ} (h : ∀ a ∈ l, f a ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [add_mul, one_mul]; omega

theorem cost_map_le {f : α → T β} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (f a).cost ≤ b) :
    (map f l).cost ≤ l.length * (b + 1) + 1 := by
  rw [cost_map]
  exact Nat.succ_le_succ (sum_le_of fun a ha => Nat.succ_le_succ (h a ha))

def append : List α → List α → T (List α)
  | [], l => op l
  | a :: l, l' => do
    let r ← append l l'
    op (a :: r)

@[simp] theorem val_append (l l' : List α) : (append l l').val = l ++ l' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [append, ih]

@[simp] theorem cost_append (l l' : List α) : (append l l').cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [append, ih]

def flat : List (List α) → T (List α)
  | [] => op []
  | l :: L => do
    let r ← flat L
    append l r

@[simp] theorem val_flat (L : List (List α)) : (flat L).val = L.flatten := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [flat, ih]

theorem cost_flat (L : List (List α)) : (flat L).cost = L.flatten.length + L.length + 1 := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [flat, ih]; omega

def flatMap (f : α → T (List β)) (l : List α) : T (List β) := do
  let L ← map f l
  flat L

@[simp] theorem val_flatMap (f : α → T (List β)) (l : List α) :
    (flatMap f l).val = l.flatMap fun a => (f a).val := by
  simp [flatMap, List.flatMap_def]

theorem cost_flatMap_le {f : α → T (List β)} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (f a).cost ≤ b) :
    (flatMap f l).cost ≤
      l.length * (b + 2) + (l.flatMap fun a => (f a).val).length + 2 := by
  have h1 := cost_map_le h
  simp only [flatMap, cost_bind, val_map, cost_flat, List.length_map, ← List.flatMap_def]
  rw [mul_add] at h1 ⊢
  omega

def filter (p : α → T Bool) : List α → T (List α)
  | [] => op []
  | a :: l => do
    let b ← p a
    let r ← filter p l
    op (if b then a :: r else r)

@[simp] theorem val_filter (p : α → T Bool) (l : List α) :
    (filter p l).val = l.filter fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [filter, ih, List.filter_cons]

theorem cost_filter_le {p : α → T Bool} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ b) :
    (filter p l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [filter]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [filter, cost_bind, cost_op, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]; omega

def find? (p : α → T Bool) : List α → T (Option α)
  | [] => op none
  | a :: l => do
    let b ← p a
    if b then op (some a) else do
      let r ← find? p l
      op r

@[simp] theorem val_find? (p : α → T Bool) (l : List α) :
    (find? p l).val = l.find? fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [find?, val_bind, List.find?_cons]
    cases (p a).val <;> simp [ih]

theorem cost_find?_le {p : α → T Bool} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ b) :
    (find? p l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [find?]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [find?, cost_bind, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]
    cases (p a).val
    · simp only [Bool.false_eq_true, if_false, cost_bind, cost_op]; omega
    · simp only [if_true, cost_op]; omega

def findSome? (f : α → T (Option β)) : List α → T (Option β)
  | [] => op none
  | a :: l => do
    let b ← f a
    match b with
    | some b => op (some b)
    | none => do
      let r ← findSome? f l
      op r

@[simp] theorem val_findSome? (f : α → T (Option β)) (l : List α) :
    (findSome? f l).val = l.findSome? fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [findSome?, val_bind, List.findSome?_cons]
    cases (f a).val <;> simp [ih]

theorem cost_findSome?_le {f : α → T (Option β)} {l : List α} {b : ℕ}
    (h : ∀ a ∈ l, (f a).cost ≤ b) : (findSome? f l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [findSome?]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [findSome?, cost_bind, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]
    cases (f a).val
    · simp only [cost_bind, cost_op]; omega
    · simp only [cost_op]; omega

def all (p : α → T Bool) : List α → T Bool
  | [] => op true
  | a :: l => do
    let b ← p a
    let r ← all p l
    op (b && r)

@[simp] theorem val_all (p : α → T Bool) (l : List α) :
    (all p l).val = l.all fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [all, ih]

theorem cost_all_le {p : α → T Bool} {l : List α} {b : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ b) :
    (all p l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [all]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [all, cost_bind, cost_op, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]; omega

def sum : List ℕ → T ℕ
  | [] => op 0
  | a :: l => do
    let s ← sum l
    op (a + s)

@[simp] theorem val_sum (l : List ℕ) : (sum l).val = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sum, ih]

@[simp] theorem cost_sum (l : List ℕ) : (sum l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sum, ih]

/-- largest entry -/
def maxi : List ℕ → T ℕ
  | [] => op 0
  | a :: l => do
    let s ← maxi l
    op (max a s)

@[simp] theorem val_maxi (l : List ℕ) : (maxi l).val = l.foldr max 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [maxi, ih]

@[simp] theorem cost_maxi (l : List ℕ) : (maxi l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [maxi, ih]

def take : ℕ → List α → T (List α)
  | 0, _ => op []
  | _ + 1, [] => op []
  | j + 1, a :: l => do
    let r ← take j l
    op (a :: r)

@[simp] theorem val_take (j : ℕ) (l : List α) : (take j l).val = l.take j := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons a l ih => cases j <;> simp [take, ih]

theorem cost_take_le (j : ℕ) (l : List α) : (take j l).cost ≤ l.length + 1 := by
  induction l generalizing j with
  | nil => cases j <;> simp [take]
  | cons a l ih =>
    cases j with
    | zero => simp [take]
    | succ j => have := ih j; simp only [take, cost_bind, cost_op, List.length_cons]; omega

def get? : List α → ℕ → T (Option α)
  | [], _ => op none
  | a :: _, 0 => op (some a)
  | _ :: l, j + 1 => do
    let r ← get? l j
    op r

@[simp] theorem val_get? (l : List α) (j : ℕ) : (get? l j).val = l[j]? := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => cases j <;> simp [get?, ih]

theorem cost_get?_le (l : List α) (j : ℕ) : (get? l j).cost ≤ l.length + 1 := by
  induction l generalizing j with
  | nil => simp [get?]
  | cons a l ih =>
    cases j with
    | zero => simp [get?]
    | succ j => have := ih j; simp only [get?, cost_bind, cost_op, List.length_cons]; omega

/-- number of occurrences -/
def count [DecidableEq α] (x : α) : List α → T ℕ
  | [] => op 0
  | a :: l => do
    let b ← test (a = x)
    let s ← count x l
    op (if b then s + 1 else s)

@[simp] theorem val_count [DecidableEq α] (x : α) (l : List α) : (count x l).val = l.count x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [count, ih, List.count_cons]; split <;> rfl

@[simp] theorem cost_count [DecidableEq α] (x : α) (l : List α) :
    (count x l).cost = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [count, ih]; omega

def mem [DecidableEq α] (x : α) (l : List α) : T Bool := do
  let n ← count x l
  test (0 < n)

@[simp] theorem val_mem [DecidableEq α] (x : α) (l : List α) : (mem x l).val = decide (x ∈ l) := by
  simp [mem, List.count_pos_iff]

@[simp] theorem cost_mem [DecidableEq α] (x : α) (l : List α) : (mem x l).cost = 2 * l.length + 2 := by
  simp [mem]

/-- insertion into a sorted list -/
def insert (r : α → α → T Bool) (a : α) : List α → T (List α)
  | [] => op [a]
  | b :: l => do
    let c ← r a b
    if c then op (a :: b :: l) else do
      let l' ← insert r a l
      op (b :: l')

def sort (r : α → α → T Bool) : List α → T (List α)
  | [] => op []
  | a :: l => do
    let l' ← sort r l
    insert r a l'

theorem val_insert {r : α → α → T Bool} {R : α → α → Prop} [DecidableRel R]
    (h : ∀ a b, (r a b).val = decide (R a b)) (a : α) (l : List α) :
    (insert r a l).val = l.orderedInsert R a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [insert, val_bind, h, List.orderedInsert]
    by_cases hR : R a b <;> simp [hR, ih]

theorem val_sort {r : α → α → T Bool} {R : α → α → Prop} [DecidableRel R]
    (h : ∀ a b, (r a b).val = decide (R a b)) (l : List α) :
    (sort r l).val = l.insertionSort R := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sort, ih, val_insert h]

theorem cost_insert_le {r : α → α → T Bool} {a : α} {l : List α} {b : ℕ}
    (h : ∀ x ∈ l, (r a x).cost ≤ b) : (insert r a l).cost ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [insert]
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [insert, cost_bind, List.length_cons]
    rw [add_mul (l.length) 1, one_mul]
    cases (r a x).val
    · simp only [Bool.false_eq_true, if_false, cost_bind, cost_op]; omega
    · simp only [if_true, cost_op]; omega

end T

end RouteSearch
