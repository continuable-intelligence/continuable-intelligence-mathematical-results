import RouteSearch.TickPow
import RouteSearch.PackedC

/-!
# Counted programs for the size and for the least number of tokens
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

section size

variable {V : Type}

mutual

def csize : RT V → T ℕ
  | node _ L => do
    let s ← csizes L
    T.op (1 + s)

def csizes : List (RT V) → T ℕ
  | [] => T.op 0
  | c :: L => do
    let a ← csize c
    let r ← csizes L
    T.op (a + r)

end

theorem val_csizes_of {L : List (RT V)} (h : ∀ c ∈ L, (csize c).val = size c) :
    (csizes L).val = (L.map size).sum := by
  induction L with
  | nil => rw [csizes]; rfl
  | cons c L ih =>
    rw [csizes]
    simp only [T.val_bind, T.val_op, List.map_cons, List.sum_cons, h c (by simp),
      ih fun x hx => h x (by simp [hx])]

@[simp] theorem val_csize (t : RT V) : (csize t).val = size t := by
  induction t using ind with
  | h v L ih => rw [csize, size_node]; simp only [T.val_bind, T.val_op, val_csizes_of ih]

theorem cost_csizes (L : List (RT V)) :
    (csizes L).cost = (L.map fun c => (csize c).cost).sum + L.length + 1 := by
  induction L with
  | nil => rw [csizes]; rfl
  | cons c L ih =>
    rw [csizes]
    simp only [T.cost_bind, T.cost_op, List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem cost_csize (t : RT V) {M : ℕ} (ht : size t < M) : (csize t).cost ≤ 3 * M ^ 2 := by
  have h := tree_cost (f := fun t : RT V => (csize t).cost) (Q := 3 * M) (M := M) (by
    intro v L hL
    have := length_le_size (v := v) (L := L)
    beta_reduce
    rw [csize]
    simp only [T.cost_bind, T.cost_op, cost_csizes]
    omega) t ht.le
  refine h.trans ?_
  calc size t * (3 * M) ≤ M * (3 * M) := Nat.mul_le_mul_right _ ht.le
    _ = 3 * M ^ 2 := by ring

end size

variable {V : Type} [LinearOrder V] [Cmp V] (B : ℕ)

/-- the filling order on the pairs (root, value) -/
def cleP (p q : V × ℕ) : T Bool := do
  let a ← T.test (q.2 < p.2)
  let b ← T.test (p.2 = q.2)
  let c ← Cmp.cmp p.1 q.1
  T.op (a || (b && c))

def leP (p q : V × ℕ) : Prop := q.2 < p.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)

instance : DecidableRel (leP (V := V)) := fun p q => by unfold leP; infer_instance

theorem val_cleP (p q : V × ℕ) : (cleP p q).val = decide (leP p q) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [cleP, Cmp.val_cmp, T.val_bind, T.val_test, T.val_op, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Iff.rfl

theorem cost_cleP (p q : V × ℕ) : (cleP p q).cost ≤ Cmp.bnd V + 3 := by
  have := Cmp.cost_cmp p.1 q.1
  simp only [cleP, T.cost_bind, T.cost_test, T.cost_op]; omega

/-- the number of children to be covered; `dz`: the covered ones, `rest`: the others in order -/
def cddGo : List (V × ℕ) → List (V × ℕ) → T ℕ
  | _, [] => T.op 0
  | dz, p :: rest => do
    let l ← T.append dz (p :: rest)
    let b ← cfits B l
    if b then T.op 0 else do
      let r ← cddGo ((p.1, 0) :: dz) rest
      T.op (r + 1)

def cdd (ps : List (V × ℕ)) : T ℕ := do
  let qs ← T.sort cleP ps
  cddGo B [] qs

/-- the pair of a child -/
noncomputable def pr (c : RT V) : V × ℕ := (c.root, tau B c)

theorem val_sortP (L : List (RT V)) :
    (T.sort cleP (L.map (pr B))).val = (sl B L).map (pr B) := by
  rw [T.val_sort (R := leP) val_cleP, sl]
  symm
  convert List.map_insertionSort (r := le B) (s := leP) (pr B) L ?_
  intro a _ b _
  rfl

theorem fits_pairs (l : List (V × ℕ)) : (cfits B l).val = true ↔
    (∀ p ∈ l, p.2 ≤ B) ∧ ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.2 + q.2 ≤ B := by
  simp only [cfits, T.val_bind, T.val_all, T.val_op, T.val_test, T.val_le, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h p hp q hq hne
    exact (h p hp q hq).resolve_left hne
  · intro h p hp q hq
    by_cases e : p.1 = q.1
    · exact Or.inl e
    · exact Or.inr (h p hp q hq e)

/-- the test on a list of pairs that lists the values `f` of the children in some order -/
theorem fits_pairs_iff {L : List (RT V)} {f : RT V → ℕ} {l : List (V × ℕ)}
    (h : ∀ p, p ∈ l ↔ ∃ c ∈ L, p = (c.root, f c)) : (cfits B l).val = true ↔ Fits B L f := by
  rw [fits_pairs]
  simp only [h, forall_exists_index, and_imp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun c hc => h1 _ c hc rfl, fun c hc c' hc' hne => h2 _ c hc rfl _ c' hc' rfl hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ c hc rfl; exact h1 c hc
    · rintro _ c hc rfl _ c' hc' rfl hne; exact h2 c hc c' hc' hne

open Classical in
theorem val_cddGo {L : List (RT V)} (hn : L.Nodup) : ∀ (b a : List (RT V)) (dz : List (V × ℕ)),
    sl B L = a ++ b → (∀ p, p ∈ dz ↔ ∃ c ∈ a, p = (c.root, 0)) →
    (∀ i < a.length, ¬ adm B L (tops B L i)) →
    a.length + (cddGo B dz (b.map (pr B))).val = dd B L := by
  intro b
  induction b with
  | nil =>
    intro a dz hs hdz hi
    have h1 : dd B L = a.length := by
      apply le_antisymm
      · have h2 := sl_length B L
        rw [hs, List.append_nil] at h2
        rw [h2]
        exact dd_le_length B L
      · by_contra hlt
        exact hi _ (not_le.1 hlt) (Nat.find_spec (exists_tops B L))
    rw [h1, List.map_nil, cddGo]
    simp
  | cons c b ih =>
    intro a dz hs hdz hi
    have hnd := sl_nodup B hn
    have htop : ∀ x ∈ L, tops B L a.length x = 0 ↔ x ∉ a := by
      intro x _
      unfold tops
      rw [hs, List.take_left, List.count_eq_zero]
    have hfit : (cfits B (dz ++ (c :: b).map (pr B))).val = true ↔ adm B L (tops B L a.length) := by
      refine fits_pairs_iff B fun p => ?_
      rw [List.mem_append, hdz, List.mem_map]
      rw [hs, List.nodup_append] at hnd
      have hmem : ∀ x, x ∈ L ↔ x ∈ a ∨ x ∈ c :: b := by
        intro x; rw [← mem_sl B, hs, List.mem_append]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · have hxL := (hmem x).2 (Or.inl hx)
          exact ⟨x, hxL, by rw [if_neg (by rw [htop x hxL]; simpa using hx)]⟩
        · have hxL := (hmem x).2 (Or.inr hx)
          refine ⟨x, hxL, ?_⟩
          rw [if_pos ((htop x hxL).2 fun hxa => hnd.2.2 x hxa x hx rfl)]
          rfl
      · rintro ⟨x, hxL, rfl⟩
        by_cases hxa : x ∈ a
        · left
          exact ⟨x, hxa, by rw [if_neg (by rw [htop x hxL]; simpa using hxa)]⟩
        · right
          exact ⟨x, ((hmem x).1 hxL).resolve_left hxa, by rw [if_pos ((htop x hxL).2 hxa)]; rfl⟩
    rw [List.map_cons, cddGo]
    simp only [T.val_bind, T.val_append]
    rw [← List.map_cons]
    by_cases hf : adm B L (tops B L a.length)
    · rw [if_pos (hfit.2 hf), T.val_op, Nat.add_zero]
      apply le_antisymm
      · by_contra hlt
        exact hi _ (not_le.1 hlt) (Nat.find_spec (exists_tops B L))
      · exact Nat.find_min' (exists_tops B L) hf
    · rw [if_neg fun h => hf (hfit.1 h)]
      simp only [T.val_bind, T.val_op]
      have := ih (a ++ [c]) (((pr B c).1, 0) :: dz) (by rw [hs]; simp) (by
        intro p
        rw [List.mem_cons, hdz]
        constructor
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact ⟨c, by simp, rfl⟩
          · exact ⟨x, by simp [hx], rfl⟩
        · rintro ⟨x, hx, rfl⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact Or.inr ⟨x, hx, rfl⟩
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl rfl) (by
        intro i hi'
        rw [List.length_append, List.length_singleton] at hi'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
        · exact hi i h
        · exact hf)
      rw [List.length_append, List.length_singleton] at this
      omega

theorem val_cdd {L : List (RT V)} (hn : L.Nodup) : (cdd B (L.map (pr B))).val = dd B L := by
  rw [cdd, T.val_bind, val_sortP]
  have := val_cddGo B hn (sl B L) [] [] rfl (by simp) (by simp)
  simpa using this

theorem cost_cfits_pow (ps : List (V × ℕ)) {M : ℕ} (hM : 1 ≤ M) (h : ps.length ≤ M) :
    (cfits B ps).cost ≤ 12 * M ^ 2 := by
  have h1 := cost_cfits B ps
  have h2 : ps.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
  omega

theorem cost_cddGo {M : ℕ} (hM : 1 ≤ M) : ∀ (rest dz : List (V × ℕ)), dz.length + rest.length ≤ M →
    (cddGo B dz rest).cost ≤ (rest.length + 1) * (15 * M ^ 2) := by
  intro rest
  have h3 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
  induction rest with
  | nil =>
    intro dz h
    rw [cddGo]
    simp only [T.cost_op, List.length_nil]
    omega
  | cons p rest ih =>
    intro dz h
    rw [List.length_cons] at h
    have h1 := cost_cfits_pow B (dz ++ p :: rest) hM (by simpa using h)
    have h2 := ih ((p.1, 0) :: dz) (by rw [List.length_cons]; omega)
    rw [cddGo]
    simp only [T.cost_bind, T.cost_append, T.val_append, List.length_cons]
    rw [add_mul (rest.length + 1) 1, one_mul]
    split
    · rw [T.cost_op]; omega
    · simp only [T.cost_bind, T.cost_op]; omega

theorem cost_sortP {ps : List (V × ℕ)} {M : ℕ} (hM : 1 ≤ M) (hb : Cmp.bnd V ≤ 8 * M)
    (h : ps.length ≤ M) : (T.sort cleP ps).cost ≤ 15 * M ^ 3 :=
  T.cost_sort_pow (k := 11) (e := 1) hM h fun x _ y _ => by
    have := cost_cleP x y
    rw [pow_one]; omega

theorem cost_cdd {ps : List (V × ℕ)} {M : ℕ} (hM : 1 ≤ M) (hb : Cmp.bnd V ≤ 8 * M)
    (h : ps.length < M) : (cdd B ps).cost ≤ 30 * M ^ 3 := by
  have h1 := cost_sortP hM hb h.le
  have hl : (T.sort cleP ps).val.length = ps.length := (T.perm_sort _ _).length_eq
  have h2 := cost_cddGo B hM (T.sort cleP ps).val [] (by simp only [List.length_nil]; omega)
  have h3 : ((T.sort cleP ps).val.length + 1) * (15 * M ^ 2) ≤ M * (15 * M ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : M * (15 * M ^ 2) = 15 * M ^ 3 := by ring
  rw [cdd, T.cost_bind]
  omega

mutual

/-- the least number of tokens -/
def cneed : RT V → T ℕ
  | node _ L => do
    let s ← cneeds L
    let ps ← ctaus B L
    let d ← cdd B ps
    T.op (s + d)

def cneeds : List (RT V) → T ℕ
  | [] => T.op 0
  | c :: L => do
    let a ← cneed c
    let r ← cneeds L
    T.op (a + r)

end

theorem val_cneeds_of {L : List (RT V)} (h : ∀ c ∈ L, (cneed B c).val = need B c) :
    (cneeds B L).val = (L.map (need B)).sum := by
  induction L with
  | nil => rw [cneeds]; rfl
  | cons c L ih =>
    rw [cneeds]
    simp only [T.val_bind, T.val_op, List.map_cons, List.sum_cons, h c (by simp),
      ih fun x hx => h x (by simp [hx])]

/-- the least number of tokens is computed by a counted program -/
theorem val_cneed (t : RT V) : Good t → (cneed B t).val = need B t := by
  induction t using ind with
  | h v L ih =>
    intro hg
    rw [cneed, need_node]
    simp only [T.val_bind, T.val_op, val_cneeds_of B fun c hc => ih c hc (hg.kid hc), val_ctaus]
    congr 1
    exact val_cdd B hg.nodup

theorem cost_cneeds (L : List (RT V)) :
    (cneeds B L).cost = (L.map fun c => (cneed B c).cost).sum + L.length + 1 := by
  induction L with
  | nil => rw [cneeds]; rfl
  | cons c L ih =>
    rw [cneeds]
    simp only [T.cost_bind, T.cost_op, List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem cost_ctau_pow (t : RT V) {M : ℕ} (ht : size t < M) : (ctau B t).cost ≤ 12 * M ^ 3 := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  refine (cost_ctau B t N (by omega)).trans ?_
  calc size t * (12 * (N + 1) ^ 2) ≤ (N + 1) * (12 * (N + 1) ^ 2) := Nat.mul_le_mul_right _ ht.le
    _ = 12 * (N + 1) ^ 3 := by ring

theorem cost_ctaus_pow (v : V) (L : List (RT V)) {M : ℕ} (hL : size (node v L) < M) :
    (ctaus B L).cost ≤ 14 * M ^ 3 := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hl := length_le_size (v := v) (L := L)
  rw [size_node] at hL hl
  have h1 := sum_cost (f := fun c => (ctau B c).cost) (Q := 12 * (N + 1) ^ 2) (L := L)
    fun c hc => cost_ctau B c N (by have := size_le_sum hc; omega)
  have h2 : (L.map size).sum * (12 * (N + 1) ^ 2) ≤ (N + 1) * (12 * (N + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (N + 1) * (12 * (N + 1) ^ 2) = 12 * (N + 1) ^ 3 := by ring
  have h4 : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by omega) _
  rw [cost_ctaus, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  omega

theorem cost_cneed (t : RT V) {M : ℕ} (hb : Cmp.bnd V ≤ 8 * M) (ht : size t < M) :
    (cneed B t).cost ≤ 50 * M ^ 4 := by
  have hM : 1 ≤ M := by omega
  have h := tree_cost (f := fun t : RT V => (cneed B t).cost) (Q := 50 * M ^ 3) (M := M - 1) (by
    intro v L hL
    have hlen := length_le_size (v := v) (L := L)
    have h1 := cost_ctaus_pow B v L (M := M) (by omega)
    have h2 := cost_cdd B (ps := L.map (pr B)) hM hb (by rw [List.length_map]; omega)
    have h3 : M ≤ M ^ 3 := Nat.le_self_pow (by omega) _
    have h4 : (ctaus B L).val = L.map (pr B) := val_ctaus B L
    beta_reduce
    rw [cneed]
    simp only [T.cost_bind, T.cost_op, cost_cneeds, h4]
    omega) t (by omega)
  refine h.trans ?_
  calc size t * (50 * M ^ 3) ≤ M * (50 * M ^ 3) := Nat.mul_le_mul_right _ ht.le
    _ = 50 * M ^ 4 := by ring

end RT

end RouteSearch
