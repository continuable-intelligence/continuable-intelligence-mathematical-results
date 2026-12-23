import ExactGapFamilyTwo.Pack

/-!
# A cheaper action check (K4p-b)

`actB` of `CoefData.lean` checks the action identity `s(c) Φ(c) = A Φ'(c)` by building, for
every pattern `c`, the dense vector `A Φ'(c)` from the sparse columns of `A` (one zero-padded
vector per column). For the monomial actions of the bases every row of `A` has one entry, and the
identity can be read entry by entry: `actFB` checks that every index `u < d` occurs exactly once
among the entries of all columns, and that every entry `(u, a)` of a column `x` satisfies
`a Φ'(c, x) = s(c) Φ(c, u)` on all patterns. `actB_of_actFB` turns this into `actB`, and
`actAllB_of_fast` into the action check `actAllB` of a data step, so `chkB` is unchanged.

Decide sites (each on one fixed certificate): `actFB_witness` (`decide` on the one fixed
identity action on one pattern of degree 1; a regression guard).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-- Entrywise equality from equal entries (converse of `eqV_spec`). -/
theorem eqV_of_getD : ∀ (xs ys : List ℤ), (∀ b, xs.getD b 0 = ys.getD b 0) → eqV xs ys = true
  | [], ys, h => by
    simp only [eqV, List.all_eq_true, beq_iff_eq]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := h i
    rw [List.getD_eq_getElem _ _ hi] at this
    simpa using this.symm
  | x :: xs, [], h => by
    simp only [eqV, Bool.and_eq_true, beq_iff_eq]
    refine ⟨by simpa using h 0, eqV_of_getD xs [] fun b => by simpa using h (b + 1)⟩
  | x :: xs, y :: ys, h => by
    simp only [eqV, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by simpa using h 0, eqV_of_getD xs ys fun b => by simpa using h (b + 1)⟩

/-- `actB` from its specification. -/
theorem actB_of_spec {AT : List (List (ℕ × ℤ))} {Φ Φ' : ℕ → ℕ → ℤ} {sg : ℕ → ℤ} {P d d' : ℕ}
    (hl : AT.length = d') (hb : ∀ r ∈ AT, ∀ e ∈ r, e.1 < d)
    (hc : ∀ c < P, ∀ u < d, sg c * Φ c u = ∑ x ∈ Finset.range d', spA AT u x * Φ' c x) :
    actB AT Φ Φ' sg P d d' = true := by
  simp only [actB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range]
  refine ⟨⟨hl, hb⟩, fun c hcP => eqV_of_getD _ _ fun u => ?_⟩
  rw [actV, getD_sumV, hl]
  by_cases hu : u < d
  · rw [getD_range_map d _ hu, hc c hcP u hu]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [getD_scat, spA]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [getD_scat]
    have h0 : ((AT.getD x []).map fun e => if e.1 = u then e.2 else 0) =
        (AT.getD x []).map fun _ => (0 : ℤ) := by
      refine List.map_congr_left fun e he => ?_
      have hx : AT.getD x [] ∈ AT ∨ AT.getD x [] = [] := by
        by_cases h : x < AT.length
        · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
        · exact Or.inr (List.getD_eq_default _ _ (by omega))
      rcases hx with hx | hx
      · have := hb _ hx e he
        rw [if_neg (by omega)]
      · rw [hx] at he; simp at he
    rw [h0]
    simp

/-- The fast action check: shape, bounds, each index once, and the identity entry by entry. -/
def actFB (AT : List (List (ℕ × ℤ))) (Φ Φ' : ℕ → ℕ → ℤ) (sg : ℕ → ℤ) (P d d' : ℕ) : Bool :=
  AT.length == d' && (AT.all fun r => r.all fun e => decide (e.1 < d)) &&
    ((List.range d).all fun u =>
      (AT.map fun r => ((r.filter fun e => e.1 == u).length : ℤ)).sum == 1) &&
    (List.range d').all fun x => (AT.getD x []).all fun e =>
      (List.range P).all fun c => e.2 * Φ' c x == sg c * Φ c e.1

theorem sum_map_getD (F : List (ℕ × ℤ) → ℤ) : ∀ AT : List (List (ℕ × ℤ)),
    (AT.map F).sum = ∑ x ∈ Finset.range AT.length, F (AT.getD x [])
  | [] => by simp
  | r :: AT => by
    rw [List.map_cons, List.sum_cons, sum_map_getD F AT, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]

/-- One column: the entries with index `u` contribute their count times `s(c) Φ(c, u)`. -/
theorem col_sum (u : ℕ) (z K : ℤ) (Φc : ℕ → ℤ) (hK : ∀ v, v = u → Φc v = K) :
    ∀ r : List (ℕ × ℤ), (∀ e ∈ r, e.2 * z = Φc e.1) →
      ((r.map fun e => if e.1 = u then e.2 else 0).sum) * z =
        ((r.filter fun e => e.1 == u).length : ℤ) * K
  | [], _ => by simp
  | e :: r, h => by
    have ih := col_sum u z K Φc hK r fun f hf => h f (List.mem_cons_of_mem _ hf)
    have he := h e (List.mem_cons_self ..)
    by_cases hu : e.1 = u
    · rw [List.map_cons, List.sum_cons, if_pos hu, List.filter_cons_of_pos (by simpa using hu),
        List.length_cons, add_mul, ih, he, hK _ hu]
      push_cast; ring
    · rw [List.map_cons, List.sum_cons, if_neg hu,
        List.filter_cons_of_neg (by simpa using hu), zero_add, ih]

/-- **The fast action check gives `actB`.** -/
theorem actB_of_actFB {AT : List (List (ℕ × ℤ))} {Φ Φ' : ℕ → ℕ → ℤ} {sg : ℕ → ℤ}
    {P d d' : ℕ} (h : actFB AT Φ Φ' sg P d d' = true) : actB AT Φ Φ' sg P d d' = true := by
  simp only [actFB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨hl, hb⟩, hone⟩, hid⟩ := h
  refine actB_of_spec hl hb fun c hc u hu => ?_
  have hcol : ∀ x ∈ Finset.range d', spA AT u x * Φ' c x =
      (((AT.getD x []).filter fun e => e.1 == u).length : ℤ) * (sg c * Φ c u) := by
    intro x hx
    rw [spA]
    refine col_sum u (Φ' c x) (sg c * Φ c u) (fun v => sg c * Φ c v) (fun v hv => by rw [hv])
      _ fun e he => hid x (Finset.mem_range.1 hx) e he c hc
  rw [Finset.sum_congr rfl hcol, ← Finset.sum_mul, ← hl,
    ← sum_map_getD (fun r => ((r.filter fun e => e.1 == u).length : ℤ)) AT, hone u hu, one_mul]

/-- The fast action check of a data step into the degree `d'` with the table `tab'`. -/
def actAllFB (sgz : ℕ → ℕ → ℤ) (P : ℕ) (s : DStep) (d' : ℕ) (tab' : List (List ℤ)) : Bool :=
  (List.range s.2.2.2.1.length).all fun j =>
    actFB (s.2.2.2.2.getD j []) (phiOf s.2.1) (phiOf tab') (fun c => sgz c j) P s.1 d'

/-- **The action check of a data step from the fast one.** -/
theorem actAllB_of_fast {sgz : ℕ → ℕ → ℤ} {P : ℕ} {s : DStep} {d' : ℕ} {tab' : List (List ℤ)}
    (h : actAllFB sgz P s d' tab' = true) : actAllB sgz P s d' tab' = true := by
  unfold actAllFB at h
  unfold actAllB
  rw [List.all_eq_true] at h ⊢
  exact fun j hj => actB_of_actFB (h j hj)

/-- **Regression guard** (`decide` on one fixed action): the hypothesis of `actB_of_actFB` is
satisfiable - the identity action on one pattern of degree 1. -/
theorem actFB_witness :
    actFB [[(0, 1)]] (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1) 1 1 1 = true := by
  decide

end ExactGapFamilyTwo.Coef
