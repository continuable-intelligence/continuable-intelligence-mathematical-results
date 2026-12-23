import ZarembaSeven.Machine

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! A forbidden factor for every odd pure-prefix step (the fixed finite certificate).
For `t ∈ {2, 3, 4, 5}` the tail of `T_t` on a word `w` is the image of the reversed word of `w`
under `G_t = [[7, -t], [t, 0]]`; after its first letter `b₁` the matrix `G_t · M([b₁])` is
nonnegative, and Raney's machine reads the rest. `statesTwo`, ..., `statesFive` list the states
(with the next symbol) reachable from the five start states `G_t · M([b₁])`, `b₁ ∈ 1..5`, by
letters `1..5`; `certB` checks that the list contains the start states, is closed under one
letter, has positive rows, and that reading the fixed word `killWord` from every listed state
writes six equal symbols in a row. Each `cert*` theorem is one `decide +kernel` on one fixed
certificate (a finite table that does not grow with the word or the exponent). -/

/-- Equality of two states with their next symbols, by `Nat.beq`. -/
def eqS (e f : Q4 × Bool) : Bool :=
  e.1.1 == f.1.1 && e.1.2.1 == f.1.2.1 && e.1.2.2.1 == f.1.2.2.1 && e.1.2.2.2 == f.1.2.2.2 &&
    e.2 == f.2

/-- Membership in a list of states. -/
def memS (e : Q4 × Bool) (S : List (Q4 × Bool)) : Bool := S.any (eqS e)

theorem memS_spec (e : Q4 × Bool) (S : List (Q4 × Bool)) (h : memS e S = true) : e ∈ S := by
  obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
  obtain ⟨⟨q, b, a, s⟩, p⟩ := e
  obtain ⟨⟨q', b', a', s'⟩, p'⟩ := f
  simp only [eqS, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  exact hf

/-- The letters one to five. -/
def letters5 : List ℕ := [1, 2, 3, 4, 5]

/-- The forbidden factor, read backwards in the word `w`: `(2, 5)⁴ (1, 4)⁵`. -/
def killWord : List ℕ := [2, 5, 2, 5, 2, 5, 2, 5, 1, 4, 1, 4, 1, 4, 1, 4, 1, 4]

/-- The checker of the certificate for the factor `t`. -/
def certB (S : List (Q4 × Bool)) (t : ℕ) : Bool :=
  letters5.all (fun b₁ => memS ((7 * b₁ - t, 7, t * b₁, t), true) S) &&
    S.all fun e =>
      letters5.all (fun k => memS ((readCF [k] e.2 [] e.1).2.1, (readCF [k] e.2 [] e.1).2.2) S) &&
        hasRun 6 (readCF killWord e.2 [] e.1).1 &&
          (decide (0 < e.1.1 + e.1.2.1) && decide (0 < e.1.2.2.1 + e.1.2.2.2))

theorem certB_init (S : List (Q4 × Bool)) (t : ℕ) (h : certB S t = true) (b₁ : ℕ)
    (hb : 1 ≤ b₁ ∧ b₁ ≤ 5) : ((7 * b₁ - t, 7, t * b₁, t), true) ∈ S := by
  simp only [certB, Bool.and_eq_true, List.all_eq_true] at h
  exact memS_spec _ _ (h.1 b₁ (by simp only [letters5, List.mem_cons, List.not_mem_nil]; omega))

theorem certB_state (S : List (Q4 × Bool)) (t : ℕ) (h : certB S t = true) (e : Q4 × Bool)
    (he : e ∈ S) :
    (∀ k, 1 ≤ k ∧ k ≤ 5 →
        ((readCF [k] e.2 [] e.1).2.1, (readCF [k] e.2 [] e.1).2.2) ∈ S) ∧
      hasRun 6 (readCF killWord e.2 [] e.1).1 = true ∧ 0 < e.1.1 + e.1.2.1 ∧
        0 < e.1.2.2.1 + e.1.2.2.2 := by
  simp only [certB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h.2 e he
  refine ⟨fun k hk => memS_spec _ _ (h3 k ?_), h4, h5, h6⟩
  simp only [letters5, List.mem_cons, List.not_mem_nil]
  omega

/-- The listed states are closed under reading any word of letters `1..5`. -/
theorem certB_closed (S : List (Q4 × Bool)) (t : ℕ) (h : certB S t = true) (u : List ℕ)
    (hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 5) (e : Q4 × Bool) (he : e ∈ S) (o : List Bool) :
    ((readCF u e.2 o e.1).2.1, (readCF u e.2 o e.1).2.2) ∈ S := by
  induction u generalizing e o with
  | nil => simpa [readCF] using he
  | cons k l ih =>
    have e1 : readCF (k :: l) e.2 o e.1 = readCF ([k] ++ l) e.2 o e.1 := rfl
    rw [e1, readCF_append, readCF_acc [k] e.2 o e.1]
    exact ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      ((readCF [k] e.2 [] e.1).2.1, (readCF [k] e.2 [] e.1).2.2)
      ((certB_state S t h e he).1 k (hu k List.mem_cons_self)) _

/-- The states reachable from the start states of the tail map of `T_2` (a closure computed
outside Lean; 21 entries; the list is checked by `certTwo`, not trusted). -/
def statesTwo : List (Q4 × Bool) :=
  [((0, 1, 4, 0), false), ((0, 1, 4, 0), true), ((0, 2, 2, 1), false), ((0, 2, 2, 1), true),
   ((0, 4, 1, 0), false), ((0, 4, 1, 0), true), ((0, 4, 1, 1), false), ((0, 4, 1, 2), false),
   ((0, 4, 1, 3), false), ((1, 1, 4, 0), true), ((1, 2, 2, 0), false), ((1, 2, 2, 0), true),
   ((1, 3, 2, 2), false), ((2, 1, 4, 0), true), ((2, 2, 3, 1), true), ((3, 1, 4, 0), true),
   ((5, 7, 2, 2), true), ((12, 7, 4, 2), true), ((19, 7, 6, 2), true), ((26, 7, 8, 2), true),
   ((33, 7, 10, 2), true)]

/-- The states reachable from the start states of the tail map of `T_3` (a closure computed
outside Lean; 47 entries; the list is checked by `certThree`, not trusted). -/
def statesThree : List (Q4 × Bool) :=
  [((0, 1, 9, 0), false), ((0, 1, 9, 0), true), ((0, 3, 3, 1), false), ((0, 3, 3, 1), true),
   ((0, 3, 3, 2), false), ((0, 3, 3, 2), true), ((0, 9, 1, 0), false), ((0, 9, 1, 0), true),
   ((0, 9, 1, 1), false), ((0, 9, 1, 2), false), ((0, 9, 1, 3), false), ((0, 9, 1, 4), false),
   ((0, 9, 1, 5), false), ((1, 1, 9, 0), true), ((1, 2, 5, 1), false), ((1, 2, 5, 1), true),
   ((1, 3, 3, 0), false), ((1, 3, 3, 0), true), ((1, 4, 3, 3), false), ((1, 5, 2, 1), false),
   ((1, 5, 2, 1), true), ((1, 6, 2, 3), false), ((1, 7, 2, 5), false), ((1, 8, 2, 7), false),
   ((2, 1, 9, 0), true), ((2, 3, 3, 0), false), ((2, 3, 3, 0), true), ((2, 5, 3, 3), false),
   ((2, 7, 3, 6), false), ((3, 1, 9, 0), true), ((3, 2, 6, 1), true), ((3, 3, 4, 1), true),
   ((3, 3, 5, 2), true), ((3, 6, 4, 5), false), ((4, 1, 9, 0), true), ((4, 5, 5, 4), false),
   ((4, 5, 5, 4), true), ((4, 7, 3, 3), true), ((5, 1, 9, 0), true), ((5, 2, 7, 1), true),
   ((5, 4, 6, 3), true), ((6, 3, 7, 2), true), ((7, 2, 8, 1), true), ((11, 7, 6, 3), true),
   ((18, 7, 9, 3), true), ((25, 7, 12, 3), true), ((32, 7, 15, 3), true)]

/-- The states reachable from the start states of the tail map of `T_4` (a closure computed
outside Lean; 99 entries; the list is checked by `certFour`, not trusted). -/
def statesFour : List (Q4 × Bool) :=
  [((0, 1, 16, 0), false), ((0, 1, 16, 0), true), ((0, 2, 8, 1), false), ((0, 2, 8, 1), true),
   ((0, 4, 4, 1), false), ((0, 4, 4, 1), true), ((0, 4, 4, 3), false), ((0, 4, 4, 3), true),
   ((0, 8, 2, 1), false), ((0, 8, 2, 1), true), ((0, 8, 2, 3), false), ((0, 8, 2, 5), false),
   ((0, 8, 2, 7), false), ((0, 16, 1, 0), false), ((0, 16, 1, 0), true), ((0, 16, 1, 1), false),
   ((0, 16, 1, 2), false), ((0, 16, 1, 3), false), ((0, 16, 1, 4), false), ((0, 16, 1, 5), false),
   ((1, 1, 16, 0), true), ((1, 2, 8, 0), false), ((1, 2, 8, 0), true), ((1, 3, 6, 2), false),
   ((1, 3, 6, 2), true), ((1, 4, 4, 0), false), ((1, 4, 4, 0), true), ((1, 5, 4, 4), false),
   ((1, 6, 3, 2), false), ((1, 6, 3, 2), true), ((1, 7, 3, 5), false), ((1, 8, 2, 0), false),
   ((1, 8, 2, 0), true), ((1, 9, 2, 2), false), ((1, 10, 2, 4), false), ((1, 11, 2, 6), false),
   ((1, 12, 2, 8), false), ((1, 13, 2, 10), false), ((2, 1, 16, 0), true), ((2, 2, 9, 1), true),
   ((2, 3, 6, 1), false), ((2, 3, 6, 1), true), ((2, 4, 5, 2), false), ((2, 4, 5, 2), true),
   ((2, 5, 4, 2), false), ((2, 5, 4, 2), true), ((2, 6, 3, 1), false), ((2, 6, 3, 1), true),
   ((2, 7, 4, 6), false), ((2, 8, 3, 4), false), ((2, 10, 3, 7), false), ((2, 12, 3, 10), false),
   ((2, 14, 3, 13), false), ((3, 1, 16, 0), true), ((3, 2, 8, 0), true), ((3, 4, 4, 0), false),
   ((3, 4, 4, 0), true), ((3, 5, 5, 3), false), ((3, 5, 5, 3), true), ((3, 7, 4, 4), false),
   ((3, 7, 4, 4), true), ((3, 10, 4, 8), false), ((3, 13, 4, 12), false), ((4, 1, 16, 0), true),
   ((4, 2, 10, 1), true), ((4, 3, 8, 2), true), ((4, 4, 5, 1), true), ((4, 4, 7, 3), true),
   ((4, 6, 6, 5), false), ((4, 6, 6, 5), true), ((4, 8, 5, 6), false), ((4, 12, 5, 11), false),
   ((5, 1, 16, 0), true), ((5, 2, 8, 0), true), ((5, 3, 7, 1), true), ((5, 6, 6, 4), false),
   ((5, 6, 6, 4), true), ((5, 11, 6, 10), false), ((6, 2, 11, 1), true), ((6, 4, 7, 2), true),
   ((6, 5, 8, 4), true), ((6, 10, 7, 9), false), ((7, 2, 8, 0), true), ((7, 3, 10, 2), true),
   ((7, 9, 8, 8), false), ((8, 2, 12, 1), true), ((8, 4, 10, 3), true), ((8, 8, 9, 7), true),
   ((9, 7, 10, 6), true), ((10, 2, 13, 1), true), ((10, 3, 12, 2), true), ((10, 6, 11, 5), true),
   ((10, 7, 8, 4), true), ((11, 5, 12, 4), true), ((12, 4, 13, 3), true), ((13, 3, 14, 2), true),
   ((17, 7, 12, 4), true), ((24, 7, 16, 4), true), ((31, 7, 20, 4), true)]

/-- The states reachable from the start states of the tail map of `T_5` (a closure computed
outside Lean; 136 entries; the list is checked by `certFive`, not trusted). -/
def statesFive : List (Q4 × Bool) :=
  [((0, 1, 25, 0), false), ((0, 1, 25, 0), true), ((0, 5, 5, 1), false), ((0, 5, 5, 1), true),
   ((0, 5, 5, 2), false), ((0, 5, 5, 2), true), ((0, 5, 5, 3), false), ((0, 5, 5, 3), true),
   ((0, 5, 5, 4), false), ((0, 5, 5, 4), true), ((0, 25, 1, 0), false), ((0, 25, 1, 0), true),
   ((0, 25, 1, 1), false), ((0, 25, 1, 2), false), ((0, 25, 1, 3), false), ((0, 25, 1, 4), false),
   ((0, 25, 1, 5), false), ((1, 1, 25, 0), true), ((1, 2, 13, 1), false), ((1, 2, 13, 1), true),
   ((1, 3, 9, 2), false), ((1, 3, 9, 2), true), ((1, 4, 7, 3), false), ((1, 4, 7, 3), true),
   ((1, 5, 5, 0), false), ((1, 5, 5, 0), true), ((1, 6, 5, 5), false), ((1, 7, 4, 3), false),
   ((1, 7, 4, 3), true), ((1, 8, 4, 7), false), ((1, 9, 3, 2), false), ((1, 9, 3, 2), true),
   ((1, 10, 3, 5), false), ((1, 11, 3, 8), false), ((1, 12, 3, 11), false), ((1, 13, 2, 1), false),
   ((1, 13, 2, 1), true), ((1, 14, 2, 3), false), ((1, 15, 2, 5), false), ((1, 16, 2, 7), false),
   ((1, 17, 2, 9), false), ((1, 18, 2, 11), false), ((2, 1, 25, 0), true), ((2, 3, 9, 1), false),
   ((2, 3, 9, 1), true), ((2, 5, 5, 0), false), ((2, 5, 5, 0), true), ((2, 7, 5, 5), false),
   ((2, 7, 5, 5), true), ((2, 9, 3, 1), false), ((2, 9, 3, 1), true), ((2, 11, 3, 4), false),
   ((2, 13, 3, 7), false), ((2, 15, 3, 10), false), ((2, 17, 3, 13), false),
   ((2, 19, 3, 16), false), ((3, 1, 25, 0), true), ((3, 2, 14, 1), true), ((3, 4, 7, 1), false),
   ((3, 4, 7, 1), true), ((3, 5, 5, 0), false), ((3, 5, 5, 0), true), ((3, 7, 4, 1), false),
   ((3, 7, 4, 1), true), ((3, 8, 5, 5), false), ((3, 10, 4, 5), false), ((3, 11, 5, 10), false),
   ((3, 13, 4, 9), false), ((3, 16, 4, 13), false), ((3, 19, 4, 17), false),
   ((3, 22, 4, 21), false), ((4, 1, 25, 0), true), ((4, 3, 11, 2), true), ((4, 5, 5, 0), false),
   ((4, 5, 5, 0), true), ((4, 7, 7, 6), false), ((4, 9, 5, 5), false), ((4, 13, 5, 10), false),
   ((4, 17, 5, 15), false), ((4, 21, 5, 20), false), ((5, 1, 25, 0), true), ((5, 2, 15, 1), true),
   ((5, 3, 10, 1), true), ((5, 4, 10, 3), true), ((5, 5, 6, 1), true), ((5, 5, 7, 2), true),
   ((5, 5, 8, 3), true), ((5, 5, 9, 4), true), ((5, 10, 6, 7), false), ((5, 10, 7, 9), false),
   ((5, 15, 6, 13), false), ((5, 20, 6, 19), false), ((6, 7, 7, 4), true), ((6, 13, 7, 11), false),
   ((6, 19, 7, 18), false), ((7, 2, 16, 1), true), ((7, 3, 13, 2), true), ((7, 4, 8, 1), true),
   ((7, 6, 10, 5), true), ((7, 9, 9, 8), false), ((7, 11, 8, 9), false), ((7, 18, 8, 17), false),
   ((8, 3, 11, 1), true), ((8, 9, 9, 7), true), ((8, 17, 9, 16), false), ((9, 2, 17, 1), true),
   ((9, 4, 13, 3), true), ((9, 7, 10, 5), true), ((9, 8, 11, 7), true), ((9, 16, 10, 15), false),
   ((10, 3, 15, 2), true), ((10, 5, 11, 3), true), ((10, 5, 13, 4), true),
   ((10, 15, 11, 14), false), ((11, 2, 18, 1), true), ((11, 3, 12, 1), true),
   ((11, 7, 13, 6), true), ((11, 14, 12, 13), false), ((13, 3, 17, 2), true),
   ((13, 4, 16, 3), true), ((13, 6, 15, 5), true), ((13, 12, 14, 11), true),
   ((14, 11, 15, 10), true), ((15, 5, 17, 4), true), ((15, 10, 16, 9), true),
   ((16, 3, 19, 2), true), ((16, 7, 15, 5), true), ((16, 9, 17, 8), true), ((17, 4, 19, 3), true),
   ((17, 8, 18, 7), true), ((18, 7, 19, 6), true), ((19, 6, 20, 5), true), ((20, 5, 21, 4), true),
   ((21, 4, 22, 3), true), ((23, 7, 20, 5), true), ((30, 7, 25, 5), true)]

/-- The certificate for `t = 2` (one fixed finite table, checked by `decide +kernel`). -/
theorem certTwo : certB statesTwo 2 = true := by
  decide +kernel

/-- The certificate for `t = 3` (one fixed finite table, checked by `decide +kernel`). -/
theorem certThree : certB statesThree 3 = true := by
  decide +kernel

/-- The certificate for `t = 4` (one fixed finite table, checked by `decide +kernel`). -/
theorem certFour : certB statesFour 4 = true := by
  decide +kernel

/-- The certificate for `t = 5` (one fixed finite table, checked by `decide +kernel`). -/
theorem certFive : certB statesFive 5 = true := by
  decide +kernel

end ZarembaSeven
