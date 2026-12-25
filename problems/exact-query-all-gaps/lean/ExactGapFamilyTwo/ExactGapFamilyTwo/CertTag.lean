import ExactGapFamilyTwo.NestedTagGS

/-!
# Rational certificates of the tagged level calculus

A certificate of `GS(d)` in the tagged level calculus (`NestedTag.lean`, `NestedTagGS.lean`) is
given by numbers: the weight `a` of the start and, for every query, weighted integer tables over the
points `(θ, s)` of each level (`s = 2k - m`, `k ≤ m`, `m` the number of variables of the level).
The level functions of the calculus are built from these tables (`lookR`, zero off the grid); their
rational mirrors (`lookQ`, `preTQ`, `addLQ`, `mulTQ`, `swapTQ`) agree with them at rational points
(`RF`, `rf_preS`, `rf_postS`). Three Boolean checks over the finitely many admissible values
(`chainQ`, `endQ`, `validQ`) give the hypotheses `ChainOK`, `EndOK` and `TStep.Valid` of
`baseGSAll_of_tagCert`, hence `BaseGSAll d` (`baseGSAll_of_dataCert`).

Main results: `lookR_cast`, `rf_preS`, `rf_postS`, `agreeOn_of_agreeQ`, `chainOK_of_chainQ`,
`endOK_of_endQ`, `valid_of_validQ`, `baseGSAll_of_dataCert`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-! ### Tables on the grid of a level -/

/-- The value at `(θ, s)` of an integer table over the points `(θ, 2k - m)`, `k ≤ m` (index
`θ (m + 1) + k`); zero off the grid. -/
def lookQ (m : ℕ) (t : List ℤ) (θ : Fin 3) (s : ℚ) : ℚ :=
  ((List.range (m + 1)).map fun k : ℕ =>
    if s = 2 * (k : ℚ) - m then ((t.getD (θ.val * (m + 1) + k) 0 : ℤ) : ℚ) else 0).sum

/-- The same table read at a real value. -/
noncomputable def lookR (m : ℕ) (t : List ℤ) (θ : Fin 3) (s : ℝ) : ℝ :=
  ((List.range (m + 1)).map fun k : ℕ =>
    if s = 2 * (k : ℝ) - m then ((t.getD (θ.val * (m + 1) + k) 0 : ℤ) : ℝ) else 0).sum

theorem lookR_cast (m : ℕ) (t : List ℤ) (θ : Fin 3) (q : ℚ) :
    lookR m t θ q = (lookQ m t θ q : ℝ) := by
  unfold lookR lookQ
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  have e : ((q : ℝ) = 2 * (k : ℝ) - m) ↔ q = 2 * (k : ℚ) - m := by
    rw [← Rat.cast_inj (α := ℝ)]
    push_cast
    rfl
  by_cases h : q = 2 * (k : ℚ) - m
  · rw [if_pos (e.2 h), if_pos h, Rat.cast_intCast]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h, Rat.cast_zero]

/-! ### Rational mirrors of the calculus -/

/-- A rational level function. -/
abbrev QFun := Fin 3 → Fin 3 → ℚ → ℚ → ℚ

/-- The zero rational level function. -/
def qzero : QFun := fun _ _ _ _ => 0

/-- A rational tagged level. -/
abbrev QLevel := List (ℚ × (Fin 3 → ℚ → ℚ) × (Fin 3 → ℚ → ℚ))

/-- The mirror of `preT`. -/
def preTQ : ℕ → QFun → List QLevel → List QFun
  | _, κ, [] => [κ]
  | m, κ, W :: Ws => (fun θ θ' s s' => κ θ θ' s s' + 1 / (m : ℚ) * (W.map fun a =>
      a.1 * (m * a.2.1 θ s + s * a.2.2 θ s) * (m * a.2.1 θ' s' + s' * a.2.2 θ' s')).sum) ::
      preTQ (m - 2) (fun θ θ' s s' =>
        1 / (m : ℚ) * (W.map fun a => a.1 * a.2.2 θ s * a.2.2 θ' s').sum) Ws

/-- The mirror of `swapT`. -/
def swapTQ (W : QLevel) : QLevel := W.map fun a => (a.1, a.2.2, a.2.1)

/-- The mirror of `addL`. -/
def addLQ : List QFun → List QFun → List QFun
  | [], Qs => Qs
  | P :: Ps, [] => P :: Ps
  | P :: Ps, Q :: Qs => (fun θ θ' s s' => P θ θ' s s' + Q θ θ' s s') :: addLQ Ps Qs

/-- The mirror of `mulT`. -/
def mulTQ (c : Fin 3 → ℚ) (P : QFun) : QFun := fun θ θ' s s' => c θ * c θ' * P θ θ' s s'

/-! ### Data of a certificate -/

/-- Weighted integer tables of one level. -/
abbrev GLev := List (ℚ × List ℤ)

/-- Weighted pairs of integer tables `(c, U, V)` of the queries of `C` at one level. -/
abbrev CLev := List (ℚ × List ℤ × List ℤ)

/-- The data of one query: levels of the idle part, of the parts of `p` and `q`, and of `C`. -/
structure DStep where
  /-- the idle part -/
  N : List GLev
  /-- the part of `p` -/
  Pp : List GLev
  /-- the part of `q` -/
  Pq : List GLev
  /-- the levels of the queries of `C` -/
  W : List CLev

/-- The rational level function of weighted tables. -/
def gQ (m : ℕ) (L : GLev) : QFun := fun θ θ' s s' =>
  (L.map fun w => w.1 * lookQ m w.2 θ s * lookQ m w.2 θ' s').sum

/-- The level function of weighted tables. -/
noncomputable def gR (m : ℕ) (L : GLev) : TFun (Fin 3) := fun θ θ' s s' =>
  (L.map fun w => (w.1 : ℝ) * lookR m w.2 θ s * lookR m w.2 θ' s').sum

/-- Rational levels, `m` variables at the first. -/
def glQ : ℕ → List GLev → List QFun
  | _, [] => []
  | m, L :: Ls => gQ m L :: glQ (m - 2) Ls

/-- Levels, `m` variables at the first. -/
noncomputable def glR : ℕ → List GLev → List (TFun (Fin 3))
  | _, [] => []
  | m, L :: Ls => gR m L :: glR (m - 2) Ls

/-- A rational tagged level from tables. -/
def cQ (m : ℕ) (L : CLev) : QLevel :=
  L.map fun c => (c.1, fun θ s => lookQ m c.2.1 θ s, fun θ s => lookQ m c.2.2 θ s)

/-- A tagged level from tables. -/
noncomputable def cR (m : ℕ) (L : CLev) : TLevel (Fin 3) :=
  L.map fun c => ((c.1 : ℝ), fun θ s => lookR m c.2.1 θ s, fun θ s => lookR m c.2.2 θ s)

/-- Rational tagged levels. -/
def clQ : ℕ → List CLev → List QLevel
  | _, [] => []
  | m, L :: Ls => cQ m L :: clQ (m - 2) Ls

/-- Tagged levels. -/
noncomputable def clR : ℕ → List CLev → List (TLevel (Fin 3))
  | _, [] => []
  | m, L :: Ls => cR m L :: clR (m - 2) Ls

/-- The query of the calculus given by the data. -/
noncomputable def DStep.toT (n : ℕ) (D : DStep) : TStep (Fin 3) :=
  ⟨glR n D.N, glR n D.Pp, glR n D.Pq, clR n D.W⟩

/-- The rational sign of `p`. -/
def cpQ (θ : Fin 3) : ℚ := if θ = 2 then -1 else 1

/-- The rational sign of `q`. -/
def cqQ (θ : Fin 3) : ℚ := if θ = 1 then -1 else 1

/-- The mirror of `preS`. -/
def preSQ (n : ℕ) (D : DStep) : List QFun :=
  addLQ (glQ n D.N) (addLQ (glQ n D.Pp) (addLQ (glQ n D.Pq) (preTQ n qzero (clQ n D.W))))

/-- The mirror of `postS` with the signs `cp3`, `cq3`. -/
def postSQ (n : ℕ) (D : DStep) : List QFun :=
  addLQ (glQ n D.N) (addLQ ((glQ n D.Pp).map (mulTQ cpQ))
    (addLQ ((glQ n D.Pq).map (mulTQ cqQ)) (preTQ n qzero ((clQ n D.W).map swapTQ))))

/-! ### Agreement at rational points -/

/-- A level function and its rational mirror agree at rational points. -/
def RF (P : TFun (Fin 3)) (Q : QFun) : Prop := ∀ θ θ' (s s' : ℚ), P θ θ' s s' = Q θ θ' s s'

/-- A tagged term and its rational mirror agree at rational points. -/
def RT (a : ℝ × (Fin 3 → ℝ → ℝ) × (Fin 3 → ℝ → ℝ))
    (b : ℚ × (Fin 3 → ℚ → ℚ) × (Fin 3 → ℚ → ℚ)) : Prop :=
  a.1 = (b.1 : ℝ) ∧ (∀ θ (s : ℚ), a.2.1 θ s = b.2.1 θ s) ∧ ∀ θ (s : ℚ), a.2.2 θ s = b.2.2 θ s

theorem rf_zero : RF tzero qzero := fun _ _ _ _ => by simp [tzero, qzero]

theorem rf_addL {Ps Qs : List (TFun (Fin 3))} {Ps' Qs' : List QFun}
    (hP : List.Forall₂ RF Ps Ps') (hQ : List.Forall₂ RF Qs Qs') :
    List.Forall₂ RF (addL Ps Qs) (addLQ Ps' Qs') := by
  induction hP generalizing Qs Qs' with
  | nil => simpa only [addL, addLQ] using hQ
  | cons hp hs ih =>
    cases hQ with
    | nil => simpa only [addL, addLQ] using List.Forall₂.cons hp hs
    | cons hq hqs =>
      refine List.Forall₂.cons (fun θ θ' s s' => ?_) (ih hqs)
      simp only [hp θ θ' s s', hq θ θ' s s', Rat.cast_add]

theorem rf_mulT {c : Fin 3 → ℝ} {c' : Fin 3 → ℚ} (hc : ∀ θ, c θ = c' θ)
    {Ps : List (TFun (Fin 3))} {Ps' : List QFun} (hP : List.Forall₂ RF Ps Ps') :
    List.Forall₂ RF (Ps.map (mulT c)) (Ps'.map (mulTQ c')) := by
  induction hP with
  | nil => exact List.Forall₂.nil
  | cons hp _ ih =>
    refine List.Forall₂.cons (fun θ θ' s s' => ?_) ih
    simp only [mulT, mulTQ, hc, hp θ θ' s s', Rat.cast_mul]

theorem rt_sum {W : TLevel (Fin 3)} {W' : QLevel} (h : List.Forall₂ RT W W')
    (F : ℝ × (Fin 3 → ℝ → ℝ) × (Fin 3 → ℝ → ℝ) → ℝ)
    (F' : ℚ × (Fin 3 → ℚ → ℚ) × (Fin 3 → ℚ → ℚ) → ℚ) (hF : ∀ a b, RT a b → F a = F' b) :
    (W.map F).sum = ((W'.map F').sum : ℝ) := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, hF _ _ hab, ih]

theorem rt_swap {W : TLevel (Fin 3)} {W' : QLevel} (h : List.Forall₂ RT W W') :
    List.Forall₂ RT (swapT W) (swapTQ W') := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons ⟨hab.1, hab.2.2, hab.2.1⟩ ih

theorem rt_swaps {Ws : List (TLevel (Fin 3))} {Ws' : List QLevel}
    (h : List.Forall₂ (List.Forall₂ RT) Ws Ws') :
    List.Forall₂ (List.Forall₂ RT) (Ws.map swapT) (Ws'.map swapTQ) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (rt_swap hab) ih

theorem rf_preT {Ws : List (TLevel (Fin 3))} {Ws' : List QLevel}
    (h : List.Forall₂ (List.Forall₂ RT) Ws Ws') :
    ∀ (m : ℕ) {κ : TFun (Fin 3)} {κ' : QFun}, RF κ κ' →
      List.Forall₂ RF (preT m κ Ws) (preTQ m κ' Ws') := by
  induction h with
  | nil => intro m κ κ' hκ; exact List.Forall₂.cons hκ List.Forall₂.nil
  | @cons W W' Ws Ws' hW _ ih =>
    intro m κ κ' hκ
    refine List.Forall₂.cons (fun θ θ' s s' => ?_) (ih (m - 2) fun θ θ' s s' => ?_)
    · have e := rt_sum hW (fun a => a.1 * (m * a.2.1 θ s + s * a.2.2 θ s) *
        (m * a.2.1 θ' s' + s' * a.2.2 θ' s'))
        (fun b => b.1 * (m * b.2.1 θ s + s * b.2.2 θ s) * (m * b.2.1 θ' s' + s' * b.2.2 θ' s'))
        fun a b hab => by
          rw [hab.1, hab.2.1 θ s, hab.2.2 θ s, hab.2.1 θ' s', hab.2.2 θ' s']
          push_cast
          ring
      rw [hκ θ θ' s s', e]
      push_cast
      ring
    · have e := rt_sum hW (fun a => a.1 * a.2.2 θ s * a.2.2 θ' s')
        (fun b => b.1 * b.2.2 θ s * b.2.2 θ' s') fun a b hab => by
          rw [hab.1, hab.2.2 θ s, hab.2.2 θ' s']
          push_cast
          ring
      rw [e]
      push_cast
      ring

theorem rf_gR (m : ℕ) (L : GLev) : RF (gR m L) (gQ m L) := by
  intro θ θ' s s'
  simp only [gR, gQ]
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, lookR_cast, Rat.cast_mul]

theorem rf_glR : ∀ (m : ℕ) (Ls : List GLev), List.Forall₂ RF (glR m Ls) (glQ m Ls)
  | _, [] => List.Forall₂.nil
  | m, L :: Ls => List.Forall₂.cons (rf_gR m L) (rf_glR (m - 2) Ls)

theorem rt_cR (m : ℕ) : ∀ L : CLev, List.Forall₂ RT (cR m L) (cQ m L)
  | [] => List.Forall₂.nil
  | c :: L => List.Forall₂.cons ⟨rfl, fun θ s => lookR_cast m c.2.1 θ s,
      fun θ s => lookR_cast m c.2.2 θ s⟩ (rt_cR m L)

theorem rt_clR : ∀ (m : ℕ) (Ls : List CLev),
    List.Forall₂ (List.Forall₂ RT) (clR m Ls) (clQ m Ls)
  | _, [] => List.Forall₂.nil
  | m, L :: Ls => List.Forall₂.cons (rt_cR m L) (rt_clR (m - 2) Ls)

theorem cp3_cast (θ : Fin 3) : cp3 θ = (cpQ θ : ℝ) := by
  unfold cp3 cpQ
  split_ifs <;> norm_num

theorem cq3_cast (θ : Fin 3) : cq3 θ = (cqQ θ : ℝ) := by
  unfold cq3 cqQ
  split_ifs <;> norm_num

theorem rf_preS (n : ℕ) (D : DStep) : List.Forall₂ RF (preS n (D.toT n)) (preSQ n D) :=
  rf_addL (rf_glR n D.N) (rf_addL (rf_glR n D.Pp) (rf_addL (rf_glR n D.Pq)
    (rf_preT (rt_clR n D.W) n rf_zero)))

theorem rf_postS (n : ℕ) (D : DStep) :
    List.Forall₂ RF (postS n cp3 cq3 (D.toT n)) (postSQ n D) :=
  rf_addL (rf_glR n D.N) (rf_addL (rf_mulT cp3_cast (rf_glR n D.Pp))
    (rf_addL (rf_mulT cq3_cast (rf_glR n D.Pq)) (rf_preT (rt_swaps (rt_clR n D.W)) n rf_zero)))

theorem rf_getD {Ps : List (TFun (Fin 3))} {Ps' : List QFun} (h : List.Forall₂ RF Ps Ps')
    (j : ℕ) : RF (Ps.getD j tzero) (Ps'.getD j qzero) := by
  induction h generalizing j with
  | nil => simpa only [List.getD_nil] using rf_zero
  | cons hp _ ih =>
    cases j with
    | zero => simpa only [List.getD_cons_zero] using hp
    | succ j => simpa only [List.getD_cons_succ] using ih j

/-! ### Boolean checks on the admissible values -/

/-- A test at every admissible point of the levels `j < J` of `n` variables. -/
def ptsAll (n J : ℕ) (p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool) : Bool :=
  (List.range J).all fun j => (List.finRange 3).all fun θ => (List.finRange 3).all fun θ' =>
    (List.range (n - 2 * j + 1)).all fun k => (List.range (n - 2 * j + 1)).all fun k' =>
      p j θ θ' (2 * (k : ℚ) - ((n - 2 * j : ℕ) : ℚ)) (2 * (k' : ℚ) - ((n - 2 * j : ℕ) : ℚ))

theorem ptsAll_spec {n J : ℕ} {p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool} (h : ptsAll n J p = true)
    {j : ℕ} (hj : j < J) (θ θ' : Fin 3) {k k' : ℕ} (hk : k ≤ n - 2 * j) (hk' : k' ≤ n - 2 * j) :
    p j θ θ' (2 * (k : ℚ) - ((n - 2 * j : ℕ) : ℚ)) (2 * (k' : ℚ) - ((n - 2 * j : ℕ) : ℚ)) =
      true := by
  unfold ptsAll at h
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_range.2 hj)
  rw [List.all_eq_true] at h1
  have h2 := h1 θ (List.mem_finRange θ)
  rw [List.all_eq_true] at h2
  have h3 := h2 θ' (List.mem_finRange θ')
  rw [List.all_eq_true] at h3
  have h4 := h3 k (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h4
  exact h4 k' (List.mem_range.2 (by omega))

theorem adm_cast {m : ℕ} {s : ℝ} (h : Adm m s) :
    ∃ k : ℕ, k ≤ m ∧ s = ((2 * (k : ℚ) - (m : ℚ) : ℚ) : ℝ) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, by push_cast; ring⟩

/-- Agreement of two rational level lists on the admissible values. -/
def agreeQ (n J : ℕ) (Ps Qs : List QFun) : Bool :=
  decide (Ps.length ≤ J) && decide (Qs.length ≤ J) &&
    ptsAll n J fun j θ θ' s s' => Ps.getD j qzero θ θ' s s' == Qs.getD j qzero θ θ' s s'

theorem agreeOn_of_agreeQ {n J : ℕ} {Ps Qs : List (TFun (Fin 3))} {Ps' Qs' : List QFun}
    (hP : List.Forall₂ RF Ps Ps') (hQ : List.Forall₂ RF Qs Qs') (h : agreeQ n J Ps' Qs' = true) :
    AgreeOn n Ps Qs := by
  simp only [agreeQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl1, hl2⟩, h⟩ := h
  intro j θ θ' s s' hs hs'
  by_cases hj : j < J
  · obtain ⟨k, hk, rfl⟩ := adm_cast hs
    obtain ⟨k', hk', rfl⟩ := adm_cast hs'
    have e := ptsAll_spec h hj θ θ' hk hk'
    rw [beq_iff_eq] at e
    rw [rf_getD hP j θ θ', rf_getD hQ j θ θ', e]
  · have l1 := hP.length_eq
    have l2 := hQ.length_eq
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- The chain check. -/
def chainQ (n J : ℕ) : List QFun → List DStep → Bool
  | _, [] => true
  | Ps, D :: Ds => agreeQ n J Ps (preSQ n D) && chainQ n J (postSQ n D) Ds

theorem chainOK_of_chainQ (n J : ℕ) : ∀ (Ds : List DStep) {Ps : List (TFun (Fin 3))}
    {Ps' : List QFun}, List.Forall₂ RF Ps Ps' → chainQ n J Ps' Ds = true →
      ChainOK n cp3 cq3 Ps (Ds.map (DStep.toT n))
  | [], _, _, _, _ => trivial
  | D :: Ds, _, _, hP, h => by
    simp only [chainQ, Bool.and_eq_true] at h
    exact ⟨agreeOn_of_agreeQ hP (rf_preS n D) h.1, chainOK_of_chainQ n J Ds (rf_postS n D) h.2⟩

/-- The mirror of `finalS`. -/
def finalQ (n : ℕ) : List QFun → List DStep → List QFun
  | Ps, [] => Ps
  | _, D :: Ds => finalQ n (postSQ n D) Ds

theorem rf_final (n : ℕ) : ∀ (Ds : List DStep) {Ps : List (TFun (Fin 3))} {Ps' : List QFun},
    List.Forall₂ RF Ps Ps' →
      List.Forall₂ RF (finalS n cp3 cq3 Ps (Ds.map (DStep.toT n))) (finalQ n Ps' Ds)
  | [], _, _, hP => hP
  | D :: Ds, _, _, _ => rf_final n Ds (rf_postS n D)

/-- The rational accepting values of `GS(d)`. -/
def accQ (d : ℕ) (θ : Fin 3) (s : ℚ) : Bool := cpQ θ + cqQ θ + s == (d : ℚ) - 2

theorem accGS_cast (d : ℕ) (θ : Fin 3) (q : ℚ) : accGS d θ (q : ℝ) ↔ accQ d θ q = true := by
  rw [accGS, accQ, beq_iff_eq, cp3_cast, cq3_cast, ← Rat.cast_inj (α := ℝ)]
  push_cast
  rfl

/-- The end check. -/
def endQ (n J : ℕ) (Ps : List QFun) : Bool :=
  decide (Ps.length ≤ J) && ptsAll n J fun j θ θ' s s' =>
    accQ n θ s == accQ n θ' s' || Ps.getD j qzero θ θ' s s' == 0

theorem endOK_of_endQ {n J : ℕ} {Ps : List (TFun (Fin 3))} {Ps' : List QFun}
    (hP : List.Forall₂ RF Ps Ps') (h : endQ n J Ps' = true) : EndOK n (accGS n) Ps := by
  simp only [endQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  intro j θ θ' s s' hs hs' hne
  by_cases hj : j < J
  · obtain ⟨k, hk, rfl⟩ := adm_cast hs
    obtain ⟨k', hk', rfl⟩ := adm_cast hs'
    have e := ptsAll_spec h hj θ θ' hk hk'
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at e
    rcases e with e | e
    · exact absurd (by rw [accGS_cast, accGS_cast, e]) hne
    · rw [rf_getD hP j θ θ', e, Rat.cast_zero]
  · have l1 := hP.length_eq
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

/-- Nonnegative weights. -/
def validQ (D : DStep) : Bool :=
  (D.N.all fun L => L.all fun w => decide (0 ≤ w.1)) &&
    (D.Pp.all fun L => L.all fun w => decide (0 ≤ w.1)) &&
    (D.Pq.all fun L => L.all fun w => decide (0 ≤ w.1)) &&
    D.W.all fun L => L.all fun c => decide (0 ≤ c.1)

theorem levelGram_gR (m : ℕ) (L : GLev) (h : ∀ w ∈ L, 0 ≤ w.1) : LevelGram (gR m L) := by
  have := isGram_list (L.map fun x => fun z w : Fin 3 × ℝ =>
    (x.1 : ℝ) * lookR m x.2 z.1 z.2 * lookR m x.2 w.1 w.2) (by
    intro K hK
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hK
    have h0 : (0 : ℝ) ≤ x.1 := by exact_mod_cast h x hx
    have h1 := (isGram_rank_one fun z : Fin 3 × ℝ => lookR m x.2 z.1 z.2).smul h0
    simpa only [mul_assoc] using h1)
  simpa only [LevelGram, gR, List.map_map, Function.comp_def] using this

theorem levelGram_glR : ∀ (m : ℕ) (Ls : List GLev), (∀ L ∈ Ls, ∀ w ∈ L, 0 ≤ w.1) →
    ∀ P ∈ glR m Ls, LevelGram P
  | _, [], _, _, hP => by simp [glR] at hP
  | m, L :: Ls, h, P, hP => by
    rcases List.mem_cons.1 hP with rfl | hP
    · exact levelGram_gR m L (h L List.mem_cons_self)
    · exact levelGram_glR (m - 2) Ls (fun L' hL' => h L' (List.mem_cons_of_mem _ hL')) P hP

theorem nonneg_clR : ∀ (m : ℕ) (Ls : List CLev), (∀ L ∈ Ls, ∀ c ∈ L, 0 ≤ c.1) →
    ∀ W ∈ clR m Ls, ∀ a ∈ W, 0 ≤ a.1
  | _, [], _, _, hW => by simp [clR] at hW
  | m, L :: Ls, h, W, hW => by
    rcases List.mem_cons.1 hW with rfl | hW
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact Rat.cast_nonneg.2 (h L List.mem_cons_self c hc)
    · exact nonneg_clR (m - 2) Ls (fun L' hL' => h L' (List.mem_cons_of_mem _ hL')) W hW

theorem valid_of_validQ (n : ℕ) (D : DStep) (h : validQ D = true) : (D.toT n).Valid := by
  simp only [validQ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hN, hP⟩, hQ⟩, hW⟩ := h
  exact ⟨levelGram_glR n D.N hN, levelGram_glR n D.Pp hP, levelGram_glR n D.Pq hQ,
    nonneg_clR n D.W hW⟩

/-! ### `GS(d)` from a checked rational certificate -/

/-- The rational start `a + s s'`. -/
def startQ (a : ℚ) : QFun := fun _ _ s s' => a + s * s'

/-- **`GS(d)` from a checked rational certificate**: three Boolean checks on the data. -/
theorem baseGSAll_of_dataCert (d J : ℕ) (a : ℚ) (ha : 0 ≤ a) (Ds : List DStep)
    (hlen : Ds.length = d - 2) (hV : Ds.all validQ = true)
    (hC : chainQ d J [startQ a] Ds = true) (hE : endQ d J (finalQ d [startQ a] Ds) = true) :
    BaseGSAll d := by
  have hS : List.Forall₂ RF [startT (a : ℝ)] [startQ a] :=
    List.Forall₂.cons (fun _ _ s s' => by simp [startT, startQ]) List.Forall₂.nil
  refine baseGSAll_of_tagCert d a (by exact_mod_cast ha) (Ds.map (DStep.toT d))
    (by rw [List.length_map, hlen]) ?_ (chainOK_of_chainQ d J Ds hS hC)
    (endOK_of_endQ (rf_final d Ds hS) hE)
  intro st hst
  obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hst
  exact valid_of_validQ d D (List.all_eq_true.1 hV D hD)

/-! ### The checks split by level and by tags -/

/-- The points of `ptsAll` at the level `j` and the tags `θ`, `θ'`. -/
def ptsAt (n : ℕ) (p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool) (j : ℕ) (θ θ' : Fin 3) : Bool :=
  (List.range (n - 2 * j + 1)).all fun k => (List.range (n - 2 * j + 1)).all fun k' =>
    p j θ θ' (2 * (k : ℚ) - ((n - 2 * j : ℕ) : ℚ)) (2 * (k' : ℚ) - ((n - 2 * j : ℕ) : ℚ))

/-- The points of `ptsAll` at the level `j` and the first tag `θ`. -/
def ptsRow (n : ℕ) (p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool) (j : ℕ) (θ : Fin 3) : Bool :=
  (List.finRange 3).all fun θ' => ptsAt n p j θ θ'

/-- The points of `ptsAll` at the level `j`. -/
def ptsLev (n : ℕ) (p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool) (j : ℕ) : Bool :=
  (List.finRange 3).all fun θ => ptsRow n p j θ

/-- A test on the three tags from its three values. -/
theorem finRange_three_all {f : Fin 3 → Bool} (h0 : f 0 = true) (h1 : f 1 = true)
    (h2 : f 2 = true) : (List.finRange 3).all f = true := by
  rw [List.all_eq_true]
  intro θ _
  fin_cases θ
  · exact h0
  · exact h1
  · exact h2

/-- A level and a first tag from the three second tags. -/
theorem ptsRow_of_tags {n : ℕ} {p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool} {j : ℕ} {θ : Fin 3}
    (h0 : ptsAt n p j θ 0 = true) (h1 : ptsAt n p j θ 1 = true) (h2 : ptsAt n p j θ 2 = true) :
    ptsRow n p j θ = true :=
  finRange_three_all h0 h1 h2

/-- A level from its three first tags. -/
theorem ptsLev_of_rows {n : ℕ} {p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool} {j : ℕ}
    (h0 : ptsRow n p j 0 = true) (h1 : ptsRow n p j 1 = true) (h2 : ptsRow n p j 2 = true) :
    ptsLev n p j = true :=
  finRange_three_all h0 h1 h2

/-- A test on a range from the tests on its two consecutive parts. -/
theorem range'_all_join (f : ℕ → Bool) (s m n : ℕ) (h1 : (List.range' s m).all f = true)
    (h2 : (List.range' (s + m) n).all f = true) : (List.range' s (m + n)).all f = true := by
  rw [← List.range'_append_1, List.all_append, h1, h2, Bool.and_self]

/-- A test on a range of one element. -/
theorem range'_all_one {f : ℕ → Bool} {j : ℕ} (h : f j = true) :
    (List.range' j 1).all f = true := by
  simp only [List.range'_one, List.all_cons, h, List.all_nil, Bool.and_self]

/-- **`ptsAll` from its levels.** -/
theorem ptsAll_of_levels {n J : ℕ} {p : ℕ → Fin 3 → Fin 3 → ℚ → ℚ → Bool}
    (h : (List.range' 0 J).all (ptsLev n p) = true) : ptsAll n J p = true := by
  rw [← List.range_eq_range'] at h
  exact h

/-- The test of `agreeQ` at one point. -/
def agreeP (Ps Qs : List QFun) (j : ℕ) (θ θ' : Fin 3) (s s' : ℚ) : Bool :=
  Ps.getD j qzero θ θ' s s' == Qs.getD j qzero θ θ' s s'

/-- **`agreeQ` from the lengths and the levels.** -/
theorem agreeQ_of_levels {n J : ℕ} {Ps Qs : List QFun}
    (hl : (decide (Ps.length ≤ J) && decide (Qs.length ≤ J)) = true)
    (h : (List.range' 0 J).all (ptsLev n (agreeP Ps Qs)) = true) : agreeQ n J Ps Qs = true := by
  unfold agreeQ
  rw [hl, Bool.true_and]
  exact ptsAll_of_levels h

/-- The test of `endQ` at one point. -/
def endP (n : ℕ) (Ps : List QFun) (j : ℕ) (θ θ' : Fin 3) (s s' : ℚ) : Bool :=
  accQ n θ s == accQ n θ' s' || Ps.getD j qzero θ θ' s s' == 0

/-- **`endQ` from the length and the levels.** -/
theorem endQ_of_levels {n J : ℕ} {Ps : List QFun} (hl : decide (Ps.length ≤ J) = true)
    (h : (List.range' 0 J).all (ptsLev n (endP n Ps)) = true) : endQ n J Ps = true := by
  unfold endQ
  rw [hl, Bool.true_and]
  exact ptsAll_of_levels h

end ExactGapFamilyTwo
