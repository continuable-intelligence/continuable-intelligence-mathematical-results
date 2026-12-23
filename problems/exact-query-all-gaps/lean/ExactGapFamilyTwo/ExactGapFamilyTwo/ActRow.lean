import ExactGapFamilyTwo.ActFast

/-!
# The action check by rows (K4p-c)

`actFB` of `ActFast.lean` reads the action identity entry by entry, which needs every row of `A`
to carry one entry. The actions of `E_2(5)` have rows with three entries (a monomial times a sign
reduced by the relations of the patterns). Here the identity is read row by row: `rowAux u 0 AT`
collects the entries `(x, a)` of row `u` from the columns, and `actRB` checks
`∑_{(x, a)} a Φ'(c, x) = s(c) Φ(c, u)` for every `u < d` and every pattern `c < P`. The cost is
the number of entries times the number of patterns, not the dense `d' · d` per pattern of `actB`.

Decide sites (each on one fixed certificate): `actRB_witness` (`decide` on the one fixed row of
three entries on the constant table; a regression guard).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-- The entries `(x, a)` of row `u` of an action given by its columns, from column `x₀` on. -/
def rowAux (u : ℕ) : ℕ → List (List (ℕ × ℤ)) → List (ℕ × ℤ)
  | _, [] => []
  | x, r :: AT => ((r.filter fun e => e.1 == u).map fun e => (x, e.2)) ++ rowAux u (x + 1) AT

theorem col_row (u x : ℕ) (F : ℕ → ℤ) : ∀ r : List (ℕ × ℤ),
    ((((r.filter fun e => e.1 == u).map fun e => (x, e.2)).map fun p => p.2 * F p.1).sum) =
      (r.map fun e => if e.1 = u then e.2 else 0).sum * F x
  | [] => by simp
  | e :: r => by
    by_cases hu : e.1 = u
    · rw [List.filter_cons_of_pos (by simpa using hu), List.map_cons, List.map_cons,
        List.sum_cons, col_row u x F r, List.map_cons, List.sum_cons, if_pos hu, add_mul]
    · rw [List.filter_cons_of_neg (by simpa using hu), col_row u x F r, List.map_cons,
        List.sum_cons, if_neg hu, zero_add]

theorem rowAux_sum (u : ℕ) (F : ℕ → ℤ) : ∀ (AT : List (List (ℕ × ℤ))) (x₀ : ℕ),
    ((rowAux u x₀ AT).map fun p => p.2 * F p.1).sum =
      ∑ x ∈ Finset.range AT.length, spA AT u x * F (x₀ + x)
  | [], _ => by simp [rowAux]
  | r :: AT, x₀ => by
    rw [rowAux, List.map_append, List.sum_append, col_row, rowAux_sum u F AT (x₀ + 1),
      List.length_cons, Finset.sum_range_succ']
    simp only [spA, List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.add_assoc, Nat.add_comm 1 x]

/-- The action check by rows: shape, bounds, and the identity of every row on every pattern. -/
def actRB (AT : List (List (ℕ × ℤ))) (Φ Φ' : ℕ → ℕ → ℤ) (sg : ℕ → ℤ) (P d d' : ℕ) : Bool :=
  AT.length == d' && (AT.all fun r => r.all fun e => decide (e.1 < d)) &&
    (List.range d).all fun u => (List.range P).all fun c =>
      ((rowAux u 0 AT).map fun p => p.2 * Φ' c p.1).sum == sg c * Φ c u

/-- **The action check by rows gives `actB`.** -/
theorem actB_of_actRB {AT : List (List (ℕ × ℤ))} {Φ Φ' : ℕ → ℕ → ℤ} {sg : ℕ → ℤ}
    {P d d' : ℕ} (h : actRB AT Φ Φ' sg P d d' = true) : actB AT Φ Φ' sg P d d' = true := by
  simp only [actRB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨hl, hb⟩, hid⟩ := h
  refine actB_of_spec hl hb fun c hc u hu => ?_
  rw [← hid u hu c hc, rowAux_sum, hl]
  simp only [zero_add]

/-- The action check by rows of a data step into the degree `d'` with the table `tab'`. -/
def actAllRB (sgz : ℕ → ℕ → ℤ) (P : ℕ) (s : DStep) (d' : ℕ) (tab' : List (List ℤ)) : Bool :=
  (List.range s.2.2.2.1.length).all fun j =>
    actRB (s.2.2.2.2.getD j []) (phiOf s.2.1) (phiOf tab') (fun c => sgz c j) P s.1 d'

/-- **The action check of a data step from the check by rows.** -/
theorem actAllB_of_rows {sgz : ℕ → ℕ → ℤ} {P : ℕ} {s : DStep} {d' : ℕ}
    {tab' : List (List ℤ)} (h : actAllRB sgz P s d' tab' = true) :
    actAllB sgz P s d' tab' = true := by
  unfold actAllRB at h
  unfold actAllB
  rw [List.all_eq_true] at h ⊢
  exact fun j hj => actB_of_actRB (h j hj)

/-- **Regression guard** (`decide` on one fixed action): the hypothesis of `actB_of_actRB` is
satisfiable with a row of three entries, `x₀ = x₁ + x₂ - x₃` on the constant table. -/
theorem actRB_witness :
    actRB [[(0, 1)], [(0, 1)], [(0, -1)]] (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1) 1 1 3 =
      true := by
  decide

end ExactGapFamilyTwo.Coef
