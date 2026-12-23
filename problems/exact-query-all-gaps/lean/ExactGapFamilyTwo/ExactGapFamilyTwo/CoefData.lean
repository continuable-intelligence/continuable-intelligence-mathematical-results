import ExactGapFamilyTwo.CoefCheck

/-!
# Integer data of the coefficient check (K1)

Integer matrices by rows (`ent`), the rank-one forming check of a block (`formB`: the rows of a
block form `L` times its matrix `Q` up to the denominator of the step), sparse actions by columns
(`actB`: the action identity of a queried sign on the patterns) and the pushed-forward matrices
`Aᵀ Q A` (`pushM`). Every check is a Boolean function proved to imply the matching hypothesis of
`CoefOK` (CoefCheck.lean).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-! ### K1: integer data and their Boolean checks -/

/-- The entry `(u, v)` of an integer matrix given by its rows. -/
def ent (M : List (List ℤ)) (u v : ℕ) : ℤ := (M.getD u []).getD v 0

/-- Row-wise sum of matrices, the shorter padded by zero rows. -/
def addM : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], N => N
  | r :: M, [] => r :: M
  | r :: M, s :: N => addV r s :: addM M N

theorem ent_addM : ∀ (M N : List (List ℤ)) (u v : ℕ), ent (addM M N) u v = ent M u v + ent N u v
  | [], N, u, v => by simp [addM, ent]
  | r :: M, [], u, v => by simp [addM, ent]
  | r :: M, s :: N, 0, v => by
    rw [ent, ent, ent]
    simp only [addM, List.getD_cons_zero]
    exact getD_addV r s v
  | r :: M, s :: N, u + 1, v => by simpa [addM, ent] using ent_addM M N u v

theorem addM_nil_right : ∀ M : List (List ℤ), addM M [] = M
  | [] => rfl
  | _ :: _ => rfl

/-- A multiple of a matrix. -/
def smulM (c : ℤ) (M : List (List ℤ)) : List (List ℤ) := M.map (smulV c)

theorem ent_smulM (c : ℤ) (M : List (List ℤ)) (u v : ℕ) : ent (smulM c M) u v = c * ent M u v := by
  rw [ent, smulM, getD_map_nil (smulV c) rfl, getD_smulV, ent]

/-- The sum of a list of matrices. -/
def sumM (Ms : List (List (List ℤ))) : List (List ℤ) := Ms.foldr addM []

theorem ent_sumM (n : ℕ) (F : ℕ → List (List ℤ)) (u v : ℕ) :
    ent (sumM ((List.range n).map F)) u v = ∑ j ∈ Finset.range n, ent (F j) u v := by
  induction n with
  | zero => simp [sumM, ent]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, List.range_succ, List.map_append, sumM, sumM,
      List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    generalize (List.map F (List.range n)) = Ms
    induction Ms with
    | nil => simp [addM_nil_right, ent]
    | cons M Ms ihM => simp only [List.foldr_cons, ent_addM, ihM]; ring

/-- Entrywise equality of matrices, the shorter padded by zero rows. -/
def eqM : List (List ℤ) → List (List ℤ) → Bool
  | [], N => N.all fun r => r.all (· == 0)
  | r :: M, [] => r.all (· == 0) && eqM M []
  | r :: M, s :: N => eqV r s && eqM M N

theorem allZeroM_spec : ∀ (N : List (List ℤ)), (N.all fun r => r.all (· == 0)) = true →
    ∀ u v, ent N u v = 0
  | [], _, u, v => by simp [ent]
  | r :: N, h, u, v => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases u with
    | zero => simpa [ent] using allZero_spec r h.1 v
    | succ u => simpa [ent] using allZeroM_spec N h.2 u v

theorem eqM_spec : ∀ (M N : List (List ℤ)), eqM M N = true → ∀ u v, ent M u v = ent N u v
  | [], N, h, u, v => by
    rw [allZeroM_spec N (by simpa [eqM] using h) u v]
    simp [ent]
  | r :: M, [], h, u, v => by
    simp only [eqM, Bool.and_eq_true] at h
    cases u with
    | zero => simpa [ent] using allZero_spec r h.1 v
    | succ u => simpa [ent] using eqM_spec M [] h.2 u v
  | r :: M, s :: N, h, u, v => by
    simp only [eqM, Bool.and_eq_true] at h
    cases u with
    | zero => simpa [ent] using eqV_spec r s h.1 v
    | succ u => simpa [ent] using eqM_spec M N h.2 u v

/-! #### Blocks: integer rows forming the matrix of the block -/

/-- The rank-one matrix of an integer row (zero rows of the matrix left empty). -/
def outerM (w : ℤ × List ℤ) : List (List ℤ) :=
  w.2.map fun x => if x = 0 then [] else smulV (w.1 * x) w.2

theorem ent_outerM (w : ℤ × List ℤ) (u v : ℕ) :
    ent (outerM w) u v = w.1 * w.2.getD u 0 * w.2.getD v 0 := by
  have h : (outerM w).getD u [] =
      (fun x : ℤ => if x = 0 then ([] : List ℤ) else smulV (w.1 * x) w.2) (w.2.getD u 0) := by
    rw [outerM, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w.2[u]? <;> simp
  rw [ent, h]
  by_cases hx : w.2.getD u 0 = 0
  · rw [hx]
    simp
  · simp only [hx, if_false, getD_smulV]

/-- The matrix formed by integer rows. -/
def gramM (W : ZBlock) : List (List ℤ) := W.foldr (fun w acc => addM (outerM w) acc) []

theorem ent_gramM (W : ZBlock) (u v : ℕ) : ent (gramM W) u v = kz W u v := by
  induction W with
  | nil => simp [gramM, kz, ent]
  | cons w W ih =>
    have e : kz (w :: W) u v = w.1 * w.2.getD u 0 * w.2.getD v 0 + kz W u v := by simp [kz]
    rw [e, ← ih, gramM, List.foldr_cons, ent_addM, ent_outerM]
    rfl

/-- A block of data: common denominator `L`, integer rows, integer matrix `Q` (scaled by the
denominator of its step). -/
abbrev CBlk := ℕ × ZBlock × List (List ℤ)

/-- The check of a block: `L > 0` and `qd * ∑ᵣ nᵣ vᵣ vᵣᵀ = L * Q`. -/
def formB (qd : ℕ) (b : CBlk) : Bool :=
  decide (0 < b.1) && eqM (smulM qd (gramM b.2.1)) (smulM b.1 b.2.2)

theorem kq_of_formB {qd : ℕ} (hq : 0 < qd) {b : CBlk} (h : formB qd b = true) (u v : ℕ) :
    kq (toBlock b.1 b.2.1) u v = (ent b.2.2 u v : ℚ) / qd := by
  simp only [formB, Bool.and_eq_true, decide_eq_true_eq] at h
  have e := eqM_spec _ _ h.2 u v
  rw [ent_smulM, ent_smulM, ent_gramM] at e
  rw [kq_toBlock]
  have hL : (b.1 : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hq' : (qd : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [div_eq_div_iff hL hq']
  have e' : ((qd : ℤ) * kz b.2.1 u v : ℚ) = ((b.1 : ℤ) * ent b.2.2 u v : ℚ) := by exact_mod_cast e
  push_cast at e'
  linarith

/-- The coefficient blocks of a step. -/
def wsOf (bs : List CBlk) : List Block := bs.map fun b => toBlock b.1 b.2.1

theorem getD_wsOf (bs : List CBlk) (j : ℕ) :
    (wsOf bs).getD j [] = toBlock (bs.getD j (0, [], [])).1 (bs.getD j (0, [], [])).2.1 := by
  have h0 : (fun b : CBlk => toBlock b.1 b.2.1) (0, [], []) = [] := rfl
  rw [wsOf, ← h0, List.getD_map]

/-- The sum of the matrices of a step. -/
def sumQ (bs : List CBlk) : List (List ℤ) :=
  sumM ((List.range bs.length).map fun j => (bs.getD j (0, [], [])).2.2)

theorem stQ_wsOf {qd : ℕ} (hq : 0 < qd) {bs : List CBlk}
    (h : ∀ j < bs.length, formB qd (bs.getD j (0, [], [])) = true) (u v : ℕ) :
    stQ (wsOf bs) u v = (ent (sumQ bs) u v : ℚ) / qd := by
  rw [stQ, sumQ, ent_sumM, wsOf, List.length_map, ← wsOf]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_wsOf, kq_of_formB hq (h j (Finset.mem_range.1 hj))]

/-! #### Sparse actions by columns -/

/-- The entry `A u x` of an action given by its columns `AT x = [(u, c), ...]`. -/
def spA (AT : List (List (ℕ × ℤ))) (u x : ℕ) : ℤ :=
  ((AT.getD x []).map fun e => if e.1 = u then e.2 else 0).sum

theorem sparse_dot (d : ℕ) (F : ℕ → ℚ) :
    ∀ r : List (ℕ × ℤ), (∀ e ∈ r, e.1 < d) →
      ∑ u ∈ Finset.range d, (((r.map fun e => if e.1 = u then e.2 else 0).sum : ℤ) : ℚ) * F u =
        (r.map fun e => (e.2 : ℚ) * F e.1).sum
  | [], _ => by simp
  | e :: r, hr => by
    have ih := sparse_dot d F r fun f hf => hr f (List.mem_cons_of_mem e hf)
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    have he := hr e List.mem_cons_self
    simp only [apply_ite (fun z : ℤ => (z : ℚ)), Int.cast_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.2 he]

/-- One coordinate vector: `z` at the place `u`. -/
def single : ℕ → ℤ → List ℤ
  | 0, z => [z]
  | u + 1, z => 0 :: single u z

theorem getD_single : ∀ (u : ℕ) (z : ℤ) (v : ℕ), (single u z).getD v 0 = if u = v then z else 0
  | 0, z, 0 => by simp [single]
  | 0, z, v + 1 => by simp [single]
  | u + 1, z, 0 => by simp [single]
  | u + 1, z, v + 1 => by
    simp only [single, List.getD_cons_succ]
    rw [getD_single u z v]
    simp

/-- A column scattered with the factor `z`. -/
def scat (r : List (ℕ × ℤ)) (z : ℤ) : List ℤ :=
  r.foldr (fun e acc => addV (single e.1 (e.2 * z)) acc) []

theorem getD_scat (r : List (ℕ × ℤ)) (z : ℤ) (v : ℕ) :
    (scat r z).getD v 0 = (r.map fun e => if e.1 = v then e.2 else 0).sum * z := by
  induction r with
  | nil => simp [scat]
  | cons e r ih =>
    rw [scat, List.foldr_cons, ← scat, getD_addV, ih, getD_single]
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> ring

/-- The vector `u ↦ ∑ₓ A u x Φ' c x`. -/
def actV (AT : List (List (ℕ × ℤ))) (Φ' : ℕ → ℕ → ℤ) (c : ℕ) : List ℤ :=
  sumV (fun x => scat (AT.getD x []) (Φ' c x)) AT.length

/-- The check of an action: shape, bounds and `s(c) Φ(c) = A Φ'(c)` on the patterns below `P`. -/
def actB (AT : List (List (ℕ × ℤ))) (Φ Φ' : ℕ → ℕ → ℤ) (sg : ℕ → ℤ) (P d d' : ℕ) : Bool :=
  AT.length == d' && (AT.all fun r => r.all fun e => decide (e.1 < d)) &&
    (List.range P).all fun c => eqV (actV AT Φ' c) ((List.range d).map fun u => sg c * Φ c u)

theorem actB_spec {AT : List (List (ℕ × ℤ))} {Φ Φ' : ℕ → ℕ → ℤ} {sg : ℕ → ℤ} {P d d' : ℕ}
    (h : actB AT Φ Φ' sg P d d' = true) :
    AT.length = d' ∧ (∀ r ∈ AT, ∀ e ∈ r, e.1 < d) ∧
      ∀ c < P, ∀ u < d, sg c * Φ c u = ∑ x ∈ Finset.range d', spA AT u x * Φ' c x := by
  simp only [actB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨hl, hb⟩, hc⟩ := h
  refine ⟨hl, hb, fun c hcP u hu => ?_⟩
  have e := eqV_spec _ _ (hc c hcP) u
  rw [getD_range_map d _ hu, actV, getD_sumV, hl] at e
  rw [← e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [getD_scat, spA]

/-! #### Pushed-forward matrices, gathered from the columns -/

/-- The entry `(Aᵀ Q A)(x, y)` from the columns `rx`, `ry`. -/
def pushE (Q : List (List ℤ)) (rx ry : List (ℕ × ℤ)) : ℤ :=
  (rx.map fun e => e.2 * (ry.map fun f => f.2 * ent Q e.1 f.1).sum).sum

/-- The matrix `Aᵀ Q A`. -/
def pushM (Q : List (List ℤ)) (AT : List (List (ℕ × ℤ))) : List (List ℤ) :=
  AT.map fun rx => AT.map fun ry => pushE Q rx ry

theorem ent_pushM (Q : List (List ℤ)) (AT : List (List (ℕ × ℤ))) {x y : ℕ}
    (hx : x < AT.length) (hy : y < AT.length) :
    ent (pushM Q AT) x y = pushE Q (AT.getD x []) (AT.getD y []) := by
  simp [ent, pushM, List.getD_eq_getElem?_getD, hx, hy]

theorem pushE_eq (Q : List (List ℤ)) (AT : List (List (ℕ × ℤ))) (d : ℕ)
    (hb : ∀ r ∈ AT, ∀ e ∈ r, e.1 < d) (x y : ℕ) :
    (pushE Q (AT.getD x []) (AT.getD y []) : ℚ) = ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d,
      (spA AT u x : ℚ) * (spA AT v y : ℚ) * (ent Q u v : ℚ) := by
  have hb' : ∀ z, ∀ e ∈ AT.getD z [], e.1 < d := by
    intro z e he
    by_cases hz : z < AT.length
    · rw [List.getD_eq_getElem _ _ hz] at he
      exact hb _ (List.getElem_mem hz) e he
    · rw [List.getD_eq_default _ _ (not_lt.1 hz)] at he
      simp at he
  have inner : ∀ u, ((AT.getD y []).map fun f => (f.2 : ℚ) * (ent Q u f.1 : ℚ)).sum =
      ∑ v ∈ Finset.range d, (spA AT v y : ℚ) * (ent Q u v : ℚ) :=
    fun u => (sparse_dot d (fun v => (ent Q u v : ℚ)) _ (hb' y)).symm
  have outer := sparse_dot d (fun u => ∑ v ∈ Finset.range d, (spA AT v y : ℚ) * (ent Q u v : ℚ))
    _ (hb' x)
  simp only [pushE, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul]
  simp only [← inner] at outer
  rw [← outer]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold spA
  ring

/-! ### Regression guards: satisfiability witnesses of the checks (fixed instances, not evidence) -/

/-- **Regression guard** (`decide` on one fixed block): the hypothesis of `kq_of_formB` holds. -/
theorem formB_witness : formB 1 (1, [(1, [1])], [[1]]) = true := by decide

/-- **Regression guard** (`decide` on one fixed action): the hypothesis of `actB_spec` holds. -/
theorem actB_witness :
    actB [[(0, 1)]] (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1) 1 1 1 = true := by decide

end ExactGapFamilyTwo.Coef
