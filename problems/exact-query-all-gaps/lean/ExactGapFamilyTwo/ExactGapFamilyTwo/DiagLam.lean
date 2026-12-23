import ExactGapFamilyTwo.DiagObs

/-!
# The diagonal map with a scaled moved certificate

`diag_column_false` (`DiagObs.lean`) shows that the moved certificate of `ESD_k(m)` cannot
sit at full scale on the level `1` after the first query of `ESD_{k+1}(m + 2)`: the carry of a
query divides the level `0` by `(m + 2) ^ 2`. Certificates are homogeneous: all weights of a
chain times `c ≥ 0` give a chain from the start times `c` (`chainOK_smul`, `finalS_smul`,
`endOK_smul`). So the diagonal assembly holds with the moved start `lam · startE m a α'`
(`baseESDAll_diag_lam`); `postS_one_le` forces `lam ≤ 1 / (m + 2) ^ 2`. The first query and
the column are the subject of the implication.

No data, no `decide`, no `fin_cases`, one `omega` (in `baseESDAll_diag_lam`, the length of
the chain, as in `baseESDAll_diag`).

Main results: `chainOK_smul`, `endOK_smul`, `baseESDAll_diag_lam`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {Θ : Type}

/-- A level function times a constant. -/
def smulT (c : ℝ) (P : TFun Θ) : TFun Θ := fun θ θ' s s' => c * P θ θ' s s'

/-- A tagged level with all weights times a constant. -/
def smulW (c : ℝ) (W : TLevel Θ) : TLevel Θ := W.map fun a => (c * a.1, a.2.1, a.2.2)

/-- A step with all weights times a constant. -/
def TStep.smul (c : ℝ) (st : TStep Θ) : TStep Θ :=
  ⟨st.N.map (smulT c), st.Pp.map (smulT c), st.Pq.map (smulT c), st.W.map (smulW c)⟩

theorem map_smulT_getD (c : ℝ) : ∀ (Ps : List (TFun Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ),
    (Ps.map (smulT c)).getD j tzero θ θ' s s' = c * Ps.getD j tzero θ θ' s s'
  | [], j, θ, θ', s, s' => by simp [tzero]
  | P :: Ps, 0, θ, θ', s, s' => by simp [smulT]
  | P :: Ps, j + 1, θ, θ', s, s' => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact map_smulT_getD c Ps j θ θ' s s'

theorem sum_smulW (c : ℝ) (W : TLevel Θ) (F : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → ℝ)
    (hF : ∀ a, F (c * a.1, a.2.1, a.2.2) = c * F a) :
    ((smulW c W).map F).sum = c * (W.map F).sum := by
  induction W with
  | nil => simp [smulW]
  | cons a W ih =>
    simp only [smulW, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hF]
    ring

theorem preT_smul (c : ℝ) : ∀ (n : ℕ) (κ κ' : TFun Θ) (Ws : List (TLevel Θ)),
    (∀ θ θ' s s', κ' θ θ' s s' = c * κ θ θ' s s') →
    ∀ (j : ℕ) (θ θ' : Θ) (s s' : ℝ),
      (preT n κ' (Ws.map (smulW c))).getD j tzero θ θ' s s' =
        c * (preT n κ Ws).getD j tzero θ θ' s s'
  | n, κ, κ', [], hκ, 0, θ, θ', s, s' => by simpa [preT] using hκ θ θ' s s'
  | n, κ, κ', [], _, j + 1, θ, θ', s, s' => by simp [preT, tzero]
  | n, κ, κ', W :: Ws, hκ, 0, θ, θ', s, s' => by
    simp only [List.map_cons, preT, List.getD_cons_zero]
    rw [hκ, sum_smulW c W _ fun a => by ring]
    ring
  | n, κ, κ', W :: Ws, _, j + 1, θ, θ', s, s' => by
    simp only [List.map_cons, preT, List.getD_cons_succ]
    refine preT_smul c (n - 2) _ _ Ws (fun θ θ' s s' => ?_) j θ θ' s s'
    rw [sum_smulW c W _ fun a => by ring]
    ring

theorem map_swapT_smulW (c : ℝ) (Ws : List (TLevel Θ)) :
    (Ws.map (smulW c)).map swapT = (Ws.map swapT).map (smulW c) := by
  simp [smulW, swapT]

theorem preS_smul (n : ℕ) (c : ℝ) (st : TStep Θ) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (preS n (st.smul c)).getD j tzero θ θ' s s' = c * (preS n st).getD j tzero θ θ' s s' := by
  simp only [preS, TStep.smul, addL_getD, map_smulT_getD,
    preT_smul c n tzero tzero st.W (fun _ _ _ _ => by simp [tzero])]
  ring

theorem postS_smul (n : ℕ) (cp cq : Θ → ℝ) (c : ℝ) (st : TStep Θ) (j : ℕ) (θ θ' : Θ)
    (s s' : ℝ) : (postS n cp cq (st.smul c)).getD j tzero θ θ' s s' =
      c * (postS n cp cq st).getD j tzero θ θ' s s' := by
  simp only [postS, TStep.smul, addL_getD, map_mulT_getD, map_smulT_getD, map_swapT_smulW,
    preT_smul c n tzero tzero (st.W.map swapT) (fun _ _ _ _ => by simp [tzero])]
  ring

theorem TStep.Valid.smul {c : ℝ} (hc : 0 ≤ c) {st : TStep Θ} (h : st.Valid) :
    (st.smul c).Valid := by
  obtain ⟨hN, hPp, hPq, hW⟩ := h
  have hG : ∀ Ps : List (TFun Θ), (∀ P ∈ Ps, LevelGram P) →
      ∀ P ∈ Ps.map (smulT c), LevelGram P := by
    intro Ps hP P hm
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hm
    exact (hP Q hQ).smul hc
  refine ⟨hG _ hN, hG _ hPp, hG _ hPq, fun W hm a ha => ?_⟩
  obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact mul_nonneg hc (hW V hV b hb)

theorem agreeOn_smul {n : ℕ} {Ps Qs : List (TFun Θ)} (c : ℝ) (h : AgreeOn n Ps Qs) :
    AgreeOn n (Ps.map (smulT c)) (Qs.map (smulT c)) := by
  intro j θ θ' s s' hs hs'
  rw [map_smulT_getD, map_smulT_getD, h j θ θ' s s' hs hs']

/-- **Homogeneity of chains.** -/
theorem chainOK_smul (n : ℕ) (cp cq : Θ → ℝ) (c : ℝ) :
    ∀ (sts : List (TStep Θ)) (Ps Qs : List (TFun Θ)), AgreeOn n Qs (Ps.map (smulT c)) →
      ChainOK n cp cq Ps sts → ChainOK n cp cq Qs (sts.map (TStep.smul c))
  | [], _, _, _, _ => by simp [ChainOK]
  | st :: sts, Ps, Qs, hQ, h => by
    simp only [ChainOK] at h
    simp only [List.map_cons, ChainOK]
    exact ⟨agreeOn_trans hQ (agreeOn_trans (agreeOn_smul c h.1)
        (agreeOn_of_getD fun j θ θ' s s' => by rw [map_smulT_getD, preS_smul])),
      chainOK_smul n cp cq c sts (postS n cp cq st) _
        (agreeOn_of_getD fun j θ θ' s s' => by rw [map_smulT_getD, postS_smul]) h.2⟩

theorem finalS_smul (n : ℕ) (cp cq : Θ → ℝ) (c : ℝ) :
    ∀ (sts : List (TStep Θ)) (Ps Qs : List (TFun Θ)), AgreeOn n Qs (Ps.map (smulT c)) →
      AgreeOn n (finalS n cp cq Qs (sts.map (TStep.smul c))) ((finalS n cp cq Ps sts).map (smulT c))
  | [], _, _, h => by simpa only [List.map_nil, finalS] using h
  | st :: sts, _, _, _ => by
    simp only [List.map_cons, finalS]
    exact finalS_smul n cp cq c sts _ _
      (agreeOn_of_getD fun j θ θ' s s' => by rw [map_smulT_getD, postS_smul])

theorem endOK_smul {n : ℕ} {acc : Θ → ℝ → Prop} {Ps Qs : List (TFun Θ)} (c : ℝ)
    (hQ : AgreeOn n Qs (Ps.map (smulT c))) (h : EndOK n acc Ps) : EndOK n acc Qs := by
  intro j θ θ' s s' hs hs' hne
  rw [hQ j θ θ' s s' hs hs', map_smulT_getD, h j θ θ' s s' hs hs' hne, mul_zero]

/-- **DIAG-lam.** `ESD_{k+1}(m + 2)` at the weight `a` from a first query that puts
`lam · startE m a α'` on the level `1` and leaves `G1`, a column chain deciding `G1`, and a
tagged certificate of `ESD_k(m)` at `(a, α')`, scaled by `lam ≥ 0`, lifted and added. -/
theorem baseESDAll_diag_lam (k m : ℕ) (hkm : k + 1 ≤ m) (a α α' lam : ℝ) (ha : 0 ≤ a)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (st0 : TStep (Fin 3)) (hV0 : st0.Valid)
    (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0)
      (addL G1 [tzero, smulT lam (startE m a α')]))
    (col : List (TStep (Fin 3))) (hlc : col.length = m - k - 1) (hVc : ∀ st ∈ col, st.Valid)
    (hCc : ChainOK (m + 2) cp3 cq3 G1 col)
    (hEc : EndOK (m + 2) (accE3 (k + 1) (m + 2)) (finalS (m + 2) cp3 cq3 G1 col))
    (sts : List (TStep (Fin 3))) (hls : sts.length = m - k - 1) (hVs : ∀ st ∈ sts, st.Valid)
    (hCs : ChainOK m cp3 cq3 [startE m a α'] sts)
    (hEs : EndOK m (accE3 k m) (finalS m cp3 cq3 [startE m a α'] sts)) :
    BaseESDAll (k + 1) (m + 2) a := by
  set S := smulT lam (startE m a α') with hS
  set sts' := sts.map (TStep.smul lam) with hsts'
  have hA : AgreeOn m [S] ([startE m a α'].map (smulT lam)) := fun _ _ _ _ _ _ _ => rfl
  have hCs' : ChainOK m cp3 cq3 [S] sts' := chainOK_smul m cp3 cq3 lam sts _ _ hA hCs
  have hEs' : EndOK m (accE3 k m) (finalS m cp3 cq3 [S] sts') :=
    endOK_smul lam (finalS_smul m cp3 cq3 lam sts _ _ hA) hEs
  have hls' : sts'.length = m - k - 1 := by rw [hsts', List.length_map, hls]
  have hVs' : ∀ st ∈ sts', st.Valid := by
    intro st hst
    obtain ⟨st', h', rfl⟩ := List.mem_map.1 hst
    exact (hVs st' h').smul hlam
  have hl : col.length = (sts'.map TStep.lift).length := by rw [List.length_map, hlc, hls']
  have hT : AgreeOn (m + 2) ([tzero, S] : List (TFun (Fin 3))) (tzero :: [S]) :=
    fun _ _ _ _ _ _ _ => rfl
  refine baseESDAll_of_tagCert (k + 1) (m + 2) a α ha hα0 hα1
    (st0 :: List.zipWith TStep.add col (sts'.map TStep.lift)) ?_ ?_ ?_ ?_
  · rw [List.length_cons, List.length_zipWith, ← hl, min_self, hlc]
    omega
  · intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact hV0
    · refine valid_zipWith_add col _ hVc (fun st h => ?_) st hst
      obtain ⟨st', h', rfl⟩ := List.mem_map.1 h
      exact (hVs' st' h').lift
  · simp only [ChainOK]
    exact ⟨h0, chainOK_add (m + 2) cp3 cq3 col _ G1 _ _ hl h1 hCc
      (chainOK_lift m cp3 cq3 sts' _ _ hT hCs')⟩
  · simp only [finalS]
    refine endOK_add (finalS_add (m + 2) cp3 cq3 col _ G1 _ _ hl h1) hEc
      (endOK_lift (fun θ s => ?_) (finalS_lift m cp3 cq3 sts' _ _ hT) hEs')
    simp only [accE3]
    push_cast
    constructor <;> intro h <;> linarith

end ExactGapFamilyTwo
