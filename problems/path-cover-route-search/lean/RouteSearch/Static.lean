import RouteSearch.Tick
import RouteSearch.FillC

/-!
# Counted programs for the static data
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RouteSearch

/-- a comparison of two numbers -/
def T.le (a b : ℕ) : T Bool := T.test (a ≤ b)

@[simp] theorem T.val_le (a b : ℕ) : (T.le a b).val = decide (a ≤ b) := rfl
@[simp] theorem T.cost_le (a b : ℕ) : (T.le a b).cost = 1 := rfl

namespace RT

variable {V : Type} [DecidableEq V] (B : ℕ)

/-- the test `Fits` on the list of the roots with their values -/
def cfits (ps : List (V × ℕ)) : T Bool := do
  let a ← T.all (fun p => T.le p.2 B) ps
  let b ← T.all (fun p => T.all (fun q => do
    let e ← T.test (p.1 = q.1)
    let s ← T.op (p.2 + q.2)
    let c ← T.le s B
    T.op (e || c)) ps) ps
  T.op (a && b)

theorem val_cfits (L : List (RT V)) (f : RT V → ℕ) :
    (cfits B (L.map fun c => (c.root, f c))).val = true ↔ Fits B L f := by
  simp only [cfits, T.val_bind, T.val_all, T.val_op, T.val_test, T.val_le, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq,
    Bool.or_eq_true, Fits]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h c hc c' hc' hne
    exact (h c hc c' hc').resolve_left hne
  · intro h c hc c' hc'
    by_cases e : c.root = c'.root
    · exact Or.inl e
    · exact Or.inr (h c hc c' hc' e)

theorem cost_cfits (ps : List (V × ℕ)) :
    (cfits B ps).cost ≤ 5 * ps.length ^ 2 + 4 * ps.length + 3 := by
  have h1 : (T.all (fun p : V × ℕ => T.le p.2 B) ps).cost ≤ ps.length * (1 + 1) + 1 :=
    T.cost_all_le fun p _ => by simp
  have h2 : (T.all (fun p : V × ℕ => T.all (fun q : V × ℕ => do
      let e ← T.test (p.1 = q.1)
      let s ← T.op (p.2 + q.2)
      let c ← T.le s B
      T.op (e || c)) ps) ps).cost ≤ ps.length * ((ps.length * (4 + 1) + 1) + 1) + 1 :=
    T.cost_all_le fun p _ => T.cost_all_le fun q _ => by simp
  have e : ps.length * ((ps.length * (4 + 1) + 1) + 1) = 5 * ps.length ^ 2 + 2 * ps.length := by ring
  rw [e] at h2
  simp only [cfits, T.cost_bind, T.cost_op]
  omega

mutual

/-- the value `tau`; the values of the children are computed once -/
def ctau : RT V → T ℕ
  | node _ L => do
    let ps ← ctaus L
    let b ← cfits B ps
    let ms ← T.map (fun p => T.op p.2) ps
    let m ← T.maxi ms
    T.op (if b then 1 + m else 0)

/-- the roots and the values of the children -/
def ctaus : List (RT V) → T (List (V × ℕ))
  | [] => T.op []
  | c :: L => do
    let a ← ctau c
    let r ← ctaus L
    T.op ((c.root, a) :: r)

end

theorem val_ctaus_of {L : List (RT V)} (h : ∀ c ∈ L, (ctau B c).val = tau B c) :
    (ctaus B L).val = L.map fun c => (c.root, tau B c) := by
  induction L with
  | nil => rw [ctaus]; rfl
  | cons c L ih =>
    rw [ctaus]
    simp only [T.val_bind, T.val_op, List.map_cons, h c (by simp),
      ih fun x hx => h x (by simp [hx])]

theorem val_ctau (t : RT V) : (ctau B t).val = tau B t := by
  induction t using ind with
  | h v L ih =>
    rw [ctau, tau_node]
    simp only [T.val_bind, T.val_op, T.val_maxi, T.val_map, val_ctaus_of B ih, List.map_map]
    have h := val_cfits B L (tau B)
    by_cases hf : Fits B L (tau B)
    · rw [if_pos hf, if_pos (h.2 hf)]; rfl
    · rw [if_neg hf, if_neg fun h' => hf (h.1 h')]

theorem val_ctaus (L : List (RT V)) : (ctaus B L).val = L.map fun c => (c.root, tau B c) :=
  val_ctaus_of B fun c _ => val_ctau B c

theorem cost_ctaus (L : List (RT V)) :
    (ctaus B L).cost = (L.map fun c => (ctau B c).cost + 1).sum + 1 := by
  induction L with
  | nil => rw [ctaus]; rfl
  | cons c L ih =>
    rw [ctaus]
    simp only [T.cost_bind, T.cost_op, List.map_cons, List.sum_cons, ih]
    omega

omit [DecidableEq V] in
theorem length_le_size {v : V} {L : List (RT V)} : L.length + 1 ≤ size (node v L) := by
  rw [size_node]
  have : L.length ≤ (L.map size).sum := by
    induction L with
    | nil => simp
    | cons c L ih =>
      have := size_pos c
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  omega

omit [DecidableEq V] in
/-- a cost that is the sum over the children and a local part is at most the size times the local part -/
theorem sum_cost {L : List (RT V)} {f : RT V → ℕ} {Q : ℕ} (h : ∀ c ∈ L, f c ≤ size c * Q) :
    (L.map f).sum ≤ (L.map size).sum * Q := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, add_mul]; omega

theorem cost_ctau (t : RT V) : ∀ N, size t ≤ N → (ctau B t).cost ≤ size t * (12 * (N + 1) ^ 2) := by
  induction t using ind with
  | h v L ih =>
    intro N hN
    have hlen := length_le_size (v := v) (L := L)
    rw [ctau]
    simp only [T.cost_bind, T.cost_op, T.cost_maxi, T.val_map, T.cost_map, val_ctaus, List.length_map,
      cost_ctaus, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
    have h1 := cost_cfits B (L.map fun c => (c.root, tau B c))
    rw [List.length_map] at h1
    have h2 : (L.map fun c => (ctau B c).cost).sum ≤ (L.map size).sum * (12 * (N + 1) ^ 2) :=
      sum_cost fun c hc => ih c hc N (by
        have : size c ≤ (L.map size).sum :=
          List.single_le_sum (by simp) _ (List.mem_map_of_mem hc)
        rw [size_node] at hN; omega)
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, size_node,
      add_mul, one_mul]
    have h3 : L.length ≤ N := by omega
    have h4 : L.length ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left h3 2
    have h5 : 12 * (N + 1) ^ 2 = 12 * N ^ 2 + 24 * N + 12 := by ring
    rw [h5] at h2 ⊢
    omega

end RT

end RouteSearch
