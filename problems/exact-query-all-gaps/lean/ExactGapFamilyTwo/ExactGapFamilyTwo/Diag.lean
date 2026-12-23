import ExactGapFamilyTwo.CertTagESD

/-!
# The diagonal map of tagged certificates

The level `j + 1` of `ESD_{k+1}(m + 2)` carries the grid, the accepting values and, after one query,
the number of remaining queries of the level `j` of `ESD_k(m)`. Two generic constructions of the
tagged level calculus (`NestedTag.lean`) express this:

* `TStep.lift` (SHIFT): a step moved up by one level; a chain of `ESD_k(m)` lifts to a chain on the
  levels `≥ 1` of `ESD_{k+1}(m + 2)` (`chainOK_lift`, `finalS_lift`, `endOK_lift`);
* `TStep.add` (SUM): the componentwise sum of two steps; two chains of one length from two starts
  give a chain from the sum, and the end condition passes to the sum (`chainOK_add`,
  `finalS_add`, `endOK_add`).

`baseESDAll_diag` assembles `BaseESDAll (k + 1) (m + 2) a` from one first query, a level-0 column
chain and a tagged certificate of `ESD_k(m)` at the same weight `a`. The column and the certificate
are the subject of the implication. No data, no `decide`, no `fin_cases`.

Main results: `chainOK_lift`, `endOK_lift`, `chainOK_add`, `endOK_add`, `baseESDAll_diag`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {Θ : Type}

/-! ### Pointwise facts on level lists -/

theorem addL_getD : ∀ (Ps Qs : List (TFun Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ),
    (addL Ps Qs).getD j tzero θ θ' s s' =
      Ps.getD j tzero θ θ' s s' + Qs.getD j tzero θ θ' s s'
  | [], Qs, j, θ, θ', s, s' => by simp [addL, tzero]
  | P :: Ps, [], j, θ, θ', s, s' => by simp [addL, tzero]
  | P :: Ps, Q :: Qs, 0, θ, θ', s, s' => by simp [addL]
  | P :: Ps, Q :: Qs, j + 1, θ, θ', s, s' => by
    simp only [addL, List.getD_cons_succ]
    exact addL_getD Ps Qs j θ θ' s s'

theorem map_mulT_getD (c : Θ → ℝ) : ∀ (Ps : List (TFun Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ),
    (Ps.map (mulT c)).getD j tzero θ θ' s s' = c θ * c θ' * Ps.getD j tzero θ θ' s s'
  | [], j, θ, θ', s, s' => by simp [tzero]
  | P :: Ps, 0, θ, θ', s, s' => by simp [mulT]
  | P :: Ps, j + 1, θ, θ', s, s' => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact map_mulT_getD c Ps j θ θ' s s'

/-- The carry `κ` of `preT` enters only the level `0`. -/
theorem preT_getD_kappa : ∀ (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ)) (j : ℕ) (θ θ' : Θ)
    (s s' : ℝ), (preT n κ Ws).getD j tzero θ θ' s s' =
      (if j = 0 then κ θ θ' s s' else 0) + (preT n tzero Ws).getD j tzero θ θ' s s'
  | n, κ, [], 0, θ, θ', s, s' => by simp [preT, tzero]
  | n, κ, [], j + 1, θ, θ', s, s' => by simp [preT, tzero]
  | n, κ, W :: Ws, 0, θ, θ', s, s' => by simp [preT, tzero]
  | n, κ, W :: Ws, j + 1, θ, θ', s, s' => by simp [preT]

theorem preT_getD_zero_kappa (n : ℕ) (κ : TFun Θ) (hκ : ∀ θ θ' s s', κ θ θ' s s' = 0)
    (Ws : List (TLevel Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (preT n κ Ws).getD j tzero θ θ' s s' = (preT n tzero Ws).getD j tzero θ θ' s s' := by
  have e := preT_getD_kappa n κ Ws j θ θ' s s'
  rw [e, hκ]
  simp

theorem agreeOn_of_getD {n : ℕ} {Ps Qs : List (TFun Θ)}
    (h : ∀ j θ θ' s s', Ps.getD j tzero θ θ' s s' = Qs.getD j tzero θ θ' s s') :
    AgreeOn n Ps Qs :=
  fun j θ θ' s s' _ _ => h j θ θ' s s'

theorem agreeOn_trans {n : ℕ} {Ps Qs Rs : List (TFun Θ)} (h1 : AgreeOn n Ps Qs)
    (h2 : AgreeOn n Qs Rs) : AgreeOn n Ps Rs :=
  fun j θ θ' s s' hs hs' => (h1 j θ θ' s s' hs hs').trans (h2 j θ θ' s s' hs hs')

/-- Agreement moves up by one level and two variables. -/
theorem agreeOn_shift {n : ℕ} {Ps Qs : List (TFun Θ)} (h : AgreeOn n Ps Qs) :
    AgreeOn (n + 2) ((tzero : TFun Θ) :: Ps) (tzero :: Qs) := by
  intro j θ θ' s s' hs hs'
  rcases j with _ | j
  · rfl
  · have e : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    rw [e] at hs hs'
    simpa only [List.getD_cons_succ] using h j θ θ' s s' hs hs'

/-! ### SHIFT: a step moved up by one level -/

/-- A step moved up by one level: zero on the level `0`, no query between the levels `0` and `1`. -/
def TStep.lift (st : TStep Θ) : TStep Θ :=
  ⟨tzero :: st.N, tzero :: st.Pp, tzero :: st.Pq, [] :: st.W⟩

theorem preT_lift_getD (n : ℕ) (Ws : List (TLevel Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (preT (n + 2) tzero ([] :: Ws)).getD j tzero θ θ' s s' =
      ((tzero : TFun Θ) :: preT n tzero Ws).getD j tzero θ θ' s s' := by
  rcases j with _ | j
  · simp [preT, tzero]
  · simp only [preT, List.getD_cons_succ, Nat.add_sub_cancel]
    exact preT_getD_zero_kappa n _ (fun _ _ _ _ => by simp) Ws j θ θ' s s'

theorem preS_lift (n : ℕ) (st : TStep Θ) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (preS (n + 2) st.lift).getD j tzero θ θ' s s' =
      ((tzero : TFun Θ) :: preS n st).getD j tzero θ θ' s s' := by
  simp only [preS, TStep.lift, addL_getD, preT_lift_getD]
  rcases j with _ | j
  · simp [tzero]
  · simp only [List.getD_cons_succ, addL_getD]

theorem postS_lift (n : ℕ) (cp cq : Θ → ℝ) (st : TStep Θ) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (postS (n + 2) cp cq st.lift).getD j tzero θ θ' s s' =
      ((tzero : TFun Θ) :: postS n cp cq st).getD j tzero θ θ' s s' := by
  have hW : (([] : TLevel Θ) :: st.W).map swapT = [] :: st.W.map swapT := by simp [swapT]
  simp only [postS, TStep.lift, addL_getD, hW, preT_lift_getD]
  rcases j with _ | j
  · simp [tzero, mulT]
  · simp only [List.map_cons, List.getD_cons_succ, addL_getD]

theorem TStep.Valid.lift {st : TStep Θ} (h : st.Valid) : st.lift.Valid := by
  obtain ⟨hN, hPp, hPq, hW⟩ := h
  have h0 : LevelGram (tzero : TFun Θ) := isGram_zero
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun W hW' => ?_⟩
  · change P ∈ (tzero : TFun Θ) :: st.N at hP
    rcases List.mem_cons.1 hP with rfl | hP
    exacts [h0, hN P hP]
  · change P ∈ (tzero : TFun Θ) :: st.Pp at hP
    rcases List.mem_cons.1 hP with rfl | hP
    exacts [h0, hPp P hP]
  · change P ∈ (tzero : TFun Θ) :: st.Pq at hP
    rcases List.mem_cons.1 hP with rfl | hP
    exacts [h0, hPq P hP]
  · change W ∈ ([] : TLevel Θ) :: st.W at hW'
    rcases List.mem_cons.1 hW' with rfl | hW'
    · intro a ha
      simp at ha
    · exact hW W hW'

/-- **SHIFT.** A chain of `n` variables lifts to a chain of `n + 2` variables on the levels
`≥ 1`. -/
theorem chainOK_lift (n : ℕ) (cp cq : Θ → ℝ) :
    ∀ (sts : List (TStep Θ)) (Ps Qs : List (TFun Θ)), AgreeOn (n + 2) Qs (tzero :: Ps) →
      ChainOK n cp cq Ps sts → ChainOK (n + 2) cp cq Qs (sts.map TStep.lift)
  | [], _, _, _, _ => by simp [ChainOK]
  | st :: sts, Ps, Qs, hQ, h => by
    simp only [ChainOK] at h
    simp only [List.map_cons, ChainOK]
    exact ⟨agreeOn_trans hQ (agreeOn_trans (agreeOn_shift h.1)
        (agreeOn_of_getD fun j θ θ' s s' => (preS_lift n st j θ θ' s s').symm)),
      chainOK_lift n cp cq sts (postS n cp cq st) (postS (n + 2) cp cq st.lift)
        (agreeOn_of_getD fun j θ θ' s s' => postS_lift n cp cq st j θ θ' s s') h.2⟩

theorem finalS_lift (n : ℕ) (cp cq : Θ → ℝ) :
    ∀ (sts : List (TStep Θ)) (Ps Qs : List (TFun Θ)), AgreeOn (n + 2) Qs (tzero :: Ps) →
      AgreeOn (n + 2) (finalS (n + 2) cp cq Qs (sts.map TStep.lift))
        (tzero :: finalS n cp cq Ps sts)
  | [], _, _, h => by simpa only [List.map_nil, finalS] using h
  | st :: sts, _, _, _ => by
    simp only [List.map_cons, finalS]
    exact finalS_lift n cp cq sts _ _
      (agreeOn_of_getD fun j θ θ' s s' => postS_lift n cp cq st j θ θ' s s')

/-- The end condition of a lifted chain: the level `0` is zero, the level `j + 1` is the
level `j`. -/
theorem endOK_lift {n : ℕ} {acc acc' : Θ → ℝ → Prop} (hacc : ∀ θ s, acc' θ s ↔ acc θ s)
    {Ps Qs : List (TFun Θ)} (hQ : AgreeOn (n + 2) Qs (tzero :: Ps)) (h : EndOK n acc Ps) :
    EndOK (n + 2) acc' Qs := by
  intro j θ θ' s s' hs hs' hne
  rw [hQ j θ θ' s s' hs hs']
  rcases j with _ | j
  · simp [tzero]
  · have e : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    rw [e] at hs hs'
    rw [hacc, hacc] at hne
    simpa only [List.getD_cons_succ] using h j θ θ' s s' hs hs' hne

/-! ### SUM: the componentwise sum of two steps -/

/-- The levelwise concatenation of two lists of query levels (the shorter one padded). -/
def addW : List (TLevel Θ) → List (TLevel Θ) → List (TLevel Θ)
  | [], Vs => Vs
  | W :: Ws, [] => W :: Ws
  | W :: Ws, V :: Vs => (W ++ V) :: addW Ws Vs

/-- The componentwise sum of two steps. -/
def TStep.add (st st' : TStep Θ) : TStep Θ :=
  ⟨addL st.N st'.N, addL st.Pp st'.Pp, addL st.Pq st'.Pq, addW st.W st'.W⟩

theorem preT_addW : ∀ (n : ℕ) (κ κ₁ κ₂ : TFun Θ) (Ws Vs : List (TLevel Θ)),
    (∀ θ θ' s s', κ θ θ' s s' = κ₁ θ θ' s s' + κ₂ θ θ' s s') →
    ∀ (j : ℕ) (θ θ' : Θ) (s s' : ℝ), (preT n κ (addW Ws Vs)).getD j tzero θ θ' s s' =
      (preT n κ₁ Ws).getD j tzero θ θ' s s' + (preT n κ₂ Vs).getD j tzero θ θ' s s'
  | n, κ, κ₁, κ₂, [], Vs, hκ, j, θ, θ', s, s' => by
    have e1 := preT_getD_kappa n κ Vs j θ θ' s s'
    have e2 := preT_getD_kappa n κ₂ Vs j θ θ' s s'
    have e3 : (preT n κ₁ ([] : List (TLevel Θ))).getD j tzero θ θ' s s' =
        if j = 0 then κ₁ θ θ' s s' else 0 := by
      rcases j with _ | j <;> simp [preT, tzero]
    simp only [addW]
    rw [e1, e2, e3]
    rcases j with _ | j
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, hκ]
      ring
    · rw [if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j)]
      ring
  | n, κ, κ₁, κ₂, W :: Ws, [], hκ, j, θ, θ', s, s' => by
    have e1 := preT_getD_kappa n κ (W :: Ws) j θ θ' s s'
    have e2 := preT_getD_kappa n κ₁ (W :: Ws) j θ θ' s s'
    have e3 : (preT n κ₂ ([] : List (TLevel Θ))).getD j tzero θ θ' s s' =
        if j = 0 then κ₂ θ θ' s s' else 0 := by
      rcases j with _ | j <;> simp [preT, tzero]
    simp only [addW]
    rw [e1, e2, e3]
    rcases j with _ | j
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, hκ]
      ring
    · rw [if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j)]
      ring
  | n, κ, κ₁, κ₂, W :: Ws, V :: Vs, hκ, 0, θ, θ', s, s' => by
    simp only [addW, preT, List.getD_cons_zero, List.map_append, List.sum_append, hκ]
    ring
  | n, κ, κ₁, κ₂, W :: Ws, V :: Vs, hκ, j + 1, θ, θ', s, s' => by
    simp only [addW, preT, List.getD_cons_succ]
    exact preT_addW (n - 2) _ _ _ Ws Vs (fun θ θ' s s' => by
      simp only [List.map_append, List.sum_append]
      ring) j θ θ' s s'

theorem map_swapT_addW : ∀ (Ws Vs : List (TLevel Θ)),
    (addW Ws Vs).map swapT = addW (Ws.map swapT) (Vs.map swapT)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | W :: Ws, V :: Vs => by simp [addW, swapT, map_swapT_addW Ws Vs]

theorem preS_add (n : ℕ) (st st' : TStep Θ) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (preS n (st.add st')).getD j tzero θ θ' s s' =
      (preS n st).getD j tzero θ θ' s s' + (preS n st').getD j tzero θ θ' s s' := by
  simp only [preS, TStep.add, addL_getD,
    preT_addW n tzero tzero tzero st.W st'.W (fun _ _ _ _ => by simp [tzero])]
  ring

theorem postS_add (n : ℕ) (cp cq : Θ → ℝ) (st st' : TStep Θ) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (postS n cp cq (st.add st')).getD j tzero θ θ' s s' =
      (postS n cp cq st).getD j tzero θ θ' s s' + (postS n cp cq st').getD j tzero θ θ' s s' := by
  simp only [postS, TStep.add, addL_getD, map_mulT_getD, map_swapT_addW,
    preT_addW n tzero tzero tzero (st.W.map swapT) (st'.W.map swapT)
      (fun _ _ _ _ => by simp [tzero])]
  ring

theorem levelGram_addL : ∀ (Ps Qs : List (TFun Θ)), (∀ P ∈ Ps, LevelGram P) →
    (∀ Q ∈ Qs, LevelGram Q) → ∀ R ∈ addL Ps Qs, LevelGram R
  | [], _, _, hQ, R, hR => hQ R hR
  | _ :: _, [], hP, _, R, hR => hP R hR
  | P :: Ps, Q :: Qs, hP, hQ, R, hR => by
    rcases List.mem_cons.1 hR with rfl | hR
    · exact (hP P List.mem_cons_self).add (hQ Q List.mem_cons_self)
    · exact levelGram_addL Ps Qs (fun P' h => hP P' (List.mem_cons_of_mem _ h))
        (fun Q' h => hQ Q' (List.mem_cons_of_mem _ h)) R hR

theorem addW_nonneg : ∀ (Ws Vs : List (TLevel Θ)), (∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) →
    (∀ V ∈ Vs, ∀ a ∈ V, 0 ≤ a.1) → ∀ U ∈ addW Ws Vs, ∀ a ∈ U, 0 ≤ a.1
  | [], _, _, hV, U, hU => hV U hU
  | _ :: _, [], hW, _, U, hU => hW U hU
  | W :: Ws, V :: Vs, hW, hV, U, hU => by
    rcases List.mem_cons.1 hU with rfl | hU
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      exacts [hW W List.mem_cons_self a ha, hV V List.mem_cons_self a ha]
    · exact addW_nonneg Ws Vs (fun W' h => hW W' (List.mem_cons_of_mem _ h))
        (fun V' h => hV V' (List.mem_cons_of_mem _ h)) U hU

theorem TStep.Valid.add {st st' : TStep Θ} (h : st.Valid) (h' : st'.Valid) :
    (st.add st').Valid :=
  ⟨levelGram_addL _ _ h.1 h'.1, levelGram_addL _ _ h.2.1 h'.2.1,
    levelGram_addL _ _ h.2.2.1 h'.2.2.1, addW_nonneg _ _ h.2.2.2 h'.2.2.2⟩

theorem valid_zipWith_add : ∀ (sts sts' : List (TStep Θ)), (∀ st ∈ sts, st.Valid) →
    (∀ st ∈ sts', st.Valid) → ∀ st ∈ List.zipWith TStep.add sts sts', st.Valid
  | [], _, _, _, st, h => by simp at h
  | _ :: _, [], _, _, st, h => by simp at h
  | a :: as, b :: bs, ha, hb, st, h => by
    rw [List.zipWith_cons_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact (ha a List.mem_cons_self).add (hb b List.mem_cons_self)
    · exact valid_zipWith_add as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) st h

/-- **SUM.** Two chains of one length from two starts give a chain from the sum. -/
theorem chainOK_add (n : ℕ) (cp cq : Θ → ℝ) :
    ∀ (sts sts' : List (TStep Θ)) (Ps Ps' Qs : List (TFun Θ)), sts.length = sts'.length →
      AgreeOn n Qs (addL Ps Ps') → ChainOK n cp cq Ps sts → ChainOK n cp cq Ps' sts' →
      ChainOK n cp cq Qs (List.zipWith TStep.add sts sts')
  | [], _, _, _, _, _, _, _, _ => by simp [ChainOK]
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl
  | st :: sts, st' :: sts', Ps, Ps', Qs, hl, hQ, h, h' => by
    simp only [ChainOK] at h h'
    simp only [List.zipWith_cons_cons, ChainOK]
    refine ⟨fun j θ θ' s s' hs hs' => ?_, chainOK_add n cp cq sts sts' _ _ _ (by simpa using hl)
      (agreeOn_of_getD fun j θ θ' s s' => by rw [postS_add, addL_getD]) h.2 h'.2⟩
    rw [hQ j θ θ' s s' hs hs', addL_getD, preS_add, h.1 j θ θ' s s' hs hs',
      h'.1 j θ θ' s s' hs hs']

theorem finalS_add (n : ℕ) (cp cq : Θ → ℝ) :
    ∀ (sts sts' : List (TStep Θ)) (Ps Ps' Qs : List (TFun Θ)), sts.length = sts'.length →
      AgreeOn n Qs (addL Ps Ps') →
      AgreeOn n (finalS n cp cq Qs (List.zipWith TStep.add sts sts'))
        (addL (finalS n cp cq Ps sts) (finalS n cp cq Ps' sts'))
  | [], [], _, _, _, _, hQ => by simpa only [List.zipWith_nil_left, finalS] using hQ
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | st :: sts, st' :: sts', _, _, _, hl, _ => by
    simp only [List.zipWith_cons_cons, finalS]
    exact finalS_add n cp cq sts sts' _ _ _ (by simpa using hl)
      (agreeOn_of_getD fun j θ θ' s s' => by rw [postS_add, addL_getD])

theorem endOK_add {n : ℕ} {acc : Θ → ℝ → Prop} {Ps Ps' Qs : List (TFun Θ)}
    (hQ : AgreeOn n Qs (addL Ps Ps')) (h : EndOK n acc Ps) (h' : EndOK n acc Ps') :
    EndOK n acc Qs := by
  intro j θ θ' s s' hs hs' hne
  rw [hQ j θ θ' s s' hs hs', addL_getD, h j θ θ' s s' hs hs' hne, h' j θ θ' s s' hs hs' hne,
    add_zero]

/-! ### The diagonal assembly -/

/-- **DIAG.** `ESD_{k+1}(m + 2)` at the weight `a` from a first query that puts `startE m a α'` on
the level `1` and leaves `G1` on the levels of `m + 2` variables, a column chain deciding `G1`, and
a tagged certificate of `ESD_k(m)` at the same weight (lifted by SHIFT, added by SUM). -/
theorem baseESDAll_diag (k m : ℕ) (hkm : k + 1 ≤ m) (a α α' : ℝ) (ha : 0 ≤ a) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (st0 : TStep (Fin 3)) (hV0 : st0.Valid)
    (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0) (addL G1 [tzero, startE m a α']))
    (col : List (TStep (Fin 3))) (hlc : col.length = m - k - 1) (hVc : ∀ st ∈ col, st.Valid)
    (hCc : ChainOK (m + 2) cp3 cq3 G1 col)
    (hEc : EndOK (m + 2) (accE3 (k + 1) (m + 2)) (finalS (m + 2) cp3 cq3 G1 col))
    (sts : List (TStep (Fin 3))) (hls : sts.length = m - k - 1) (hVs : ∀ st ∈ sts, st.Valid)
    (hCs : ChainOK m cp3 cq3 [startE m a α'] sts)
    (hEs : EndOK m (accE3 k m) (finalS m cp3 cq3 [startE m a α'] sts)) :
    BaseESDAll (k + 1) (m + 2) a := by
  have hl : col.length = (sts.map TStep.lift).length := by rw [List.length_map, hlc, hls]
  have hT : AgreeOn (m + 2) ([tzero, startE m a α'] : List (TFun (Fin 3)))
      (tzero :: [startE m a α']) := fun _ _ _ _ _ _ _ => rfl
  refine baseESDAll_of_tagCert (k + 1) (m + 2) a α ha hα0 hα1
    (st0 :: List.zipWith TStep.add col (sts.map TStep.lift)) ?_ ?_ ?_ ?_
  · rw [List.length_cons, List.length_zipWith, ← hl, min_self, hlc]
    omega
  · intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact hV0
    · refine valid_zipWith_add col _ hVc (fun st h => ?_) st hst
      obtain ⟨st', h', rfl⟩ := List.mem_map.1 h
      exact (hVs st' h').lift
  · simp only [ChainOK]
    exact ⟨h0, chainOK_add (m + 2) cp3 cq3 col _ G1 _ _ hl h1 hCc
      (chainOK_lift m cp3 cq3 sts _ _ hT hCs)⟩
  · simp only [finalS]
    refine endOK_add (finalS_add (m + 2) cp3 cq3 col _ G1 _ _ hl h1) hEc
      (endOK_lift (fun θ s => ?_) (finalS_lift m cp3 cq3 sts _ _ hT) hEs)
    simp only [accE3]
    push_cast
    constructor <;> intro h <;> linarith

/-- Regression guard (satisfiability witness of the hypotheses of SHIFT and SUM): the empty
chains. -/
theorem diag_lift_add_witness :
    ChainOK (3 + 2) cp3 cq3 [tzero, startE 3 1 0] (([] : List (TStep (Fin 3))).map TStep.lift) ∧
      ChainOK 5 cp3 cq3 (addL [startE 5 1 0] [tzero, startE 3 1 0])
        (List.zipWith TStep.add ([] : List (TStep (Fin 3))) []) :=
  ⟨chainOK_lift 3 cp3 cq3 [] [startE 3 1 0] _ (fun _ _ _ _ _ _ _ => rfl) trivial,
    chainOK_add 5 cp3 cq3 [] [] [startE 5 1 0] [tzero, startE 3 1 0] _ rfl
      (fun _ _ _ _ _ _ _ => rfl) trivial trivial⟩

end ExactGapFamilyTwo
