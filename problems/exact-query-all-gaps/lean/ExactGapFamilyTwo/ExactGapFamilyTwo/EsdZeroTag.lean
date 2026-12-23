import ExactGapFamilyTwo.RowOdd
import ExactGapFamilyTwo.DiagLam

/-!
# Tagged certificates of `ESD_0(m)` for every `m ≥ 6`

The chains of `AC(m)` (`RowExact.rowExact` at even `m`, `RowOdd.rowOdd` at odd `m`, from the
start `startE m 1 (alE0 m)`) end in levels `F` that vanish between `s = m` and every other
admissible sum. One more step queries the two signs `p, q` with half of `F` each
(`pqStep`): before the query it is `F` itself (`preS_pqStep`), after it the level `j` is
`(cp θ cp θ' + cq θ cq θ') / 2 · F_j` (`postS_pqStep`). The factor is `1` between two inputs
with `x_p = x_q = 1` and `0` between such an input and one with `x_p x_q = -1`, and the accepting
set `accE3 0 m` is empty on the tags with `x_p x_q = -1` (`s ≤ m < m + 2`), so the end condition of
`AC(m)` gives that of `ESD_0(m)` (`endOK_pqStep`). The step is valid because every level of a
chain of valid steps from Gram levels is a Gram level (`levelGram_preT`, `levelGram_postS`,
`levelGram_finalS`).

`esd0Tag` is the chain of `m - 1` steps; `esd1_of_col` puts it as the moved certificate into
`baseESDAll_diag_lam` at `k = 0`: `BaseESDAll 1 (m + 2) 1` then needs only the first query and
the column.

No data, no `decide`. One `fin_cases`, in `tag_cases`, on the fixed type `Fin 3` (three tags).
`omega` four times: three in `acChain` (the even `m = 2k + 2`, `2 ≤ k`, and `3 ≤ K` at the odd
`m = 2K + 1`), once in `esd0Tag` (the length `m - 2 + 1 = m - 1`).

Main results: `levelGram_finalS`, `endOK_pqStep`, `esd0Tag`, `esd0Tag_exists`, `esd1_of_col`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace EsdZeroTag

variable {Θ : Type}

/-! ### Gram levels of a chain -/

theorem levelGram_wsum (W : TLevel Θ) (hW : ∀ a ∈ W, 0 ≤ a.1)
    (g : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → Θ → ℝ → ℝ) :
    LevelGram (fun θ θ' s s' => (W.map fun a => a.1 * g a θ s * g a θ' s').sum) := by
  induction W with
  | nil =>
    simp only [LevelGram, List.map_nil, List.sum_nil]
    exact isGram_zero
  | cons a W ih =>
    have h1 := (isGram_rank_one fun z : Θ × ℝ => g a z.1 z.2).smul (hW a List.mem_cons_self)
    have h2 : LevelGram (fun θ θ' s s' => (W.map fun a => a.1 * g a θ s * g a θ' s').sum) :=
      ih fun b hb => hW b (List.mem_cons_of_mem _ hb)
    unfold LevelGram at h2 ⊢
    convert h1.add h2 using 1
    funext z w
    simp only [List.map_cons, List.sum_cons]
    ring

theorem levelGram_preT : ∀ (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ)), LevelGram κ →
    (∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) → ∀ P ∈ preT n κ Ws, LevelGram P
  | n, κ, [], hκ, _, P, hP => by
    simp only [preT, List.mem_singleton] at hP
    exact hP ▸ hκ
  | n, κ, W :: Ws, hκ, hW, P, hP => by
    have h2 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    simp only [preT, List.mem_cons] at hP
    rcases hP with rfl | hP
    · have h1 := levelGram_wsum W (hW W List.mem_cons_self)
        (fun a θ s => (n : ℝ) * a.2.1 θ s + s * a.2.2 θ s)
      exact hκ.add (h1.smul h2)
    · refine levelGram_preT (n - 2) _ Ws ?_ (fun V hV => hW V (List.mem_cons_of_mem _ hV)) P hP
      exact (levelGram_wsum W (hW W List.mem_cons_self) (fun a θ s => a.2.2 θ s)).smul h2

theorem levelGram_mulT (c : Θ → ℝ) {P : TFun Θ} (h : LevelGram P) : LevelGram (mulT c P) :=
  h.congr fun z => c z.1

theorem levelGram_postS (n : ℕ) (cp cq : Θ → ℝ) {st : TStep Θ} (h : st.Valid) :
    ∀ P ∈ postS n cp cq st, LevelGram P := by
  obtain ⟨hN, hPp, hPq, hW⟩ := h
  have hmap : ∀ (c : Θ → ℝ) (Ps : List (TFun Θ)), (∀ P ∈ Ps, LevelGram P) →
      ∀ P ∈ Ps.map (mulT c), LevelGram P := by
    intro c Ps hP P hm
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hm
    exact levelGram_mulT c (hP Q hQ)
  have hS : ∀ W ∈ st.W.map swapT, ∀ a ∈ W, 0 ≤ a.1 := by
    intro W hm a ha
    obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hW V hV b hb
  exact levelGram_addL _ _ hN (levelGram_addL _ _ (hmap cp _ hPp)
    (levelGram_addL _ _ (hmap cq _ hPq) (levelGram_preT n tzero _ isGram_zero hS)))

/-- **Every level of a chain of valid steps from Gram levels is a Gram level.** -/
theorem levelGram_finalS (n : ℕ) (cp cq : Θ → ℝ) :
    ∀ (sts : List (TStep Θ)) (Ps : List (TFun Θ)), (∀ P ∈ Ps, LevelGram P) →
      (∀ st ∈ sts, st.Valid) → ∀ P ∈ finalS n cp cq Ps sts, LevelGram P
  | [], _, hP, _ => by simpa only [finalS] using hP
  | st :: sts, _, _, hV => by
    simp only [finalS]
    exact levelGram_finalS n cp cq sts _ (levelGram_postS n cp cq (hV st List.mem_cons_self))
      (fun st' h => hV st' (List.mem_cons_of_mem _ h))

/-! ### A step appended to a chain -/

theorem chainOK_append (n : ℕ) (cp cq : Θ → ℝ) (st : TStep Θ) :
    ∀ (sts : List (TStep Θ)) (Ps : List (TFun Θ)), ChainOK n cp cq Ps sts →
      AgreeOn n (finalS n cp cq Ps sts) (preS n st) → ChainOK n cp cq Ps (sts ++ [st])
  | [], _, _, h => by simpa [ChainOK, finalS] using h
  | _ :: sts, _, hC, h => by
    simp only [ChainOK, List.cons_append] at hC ⊢
    simp only [finalS] at h
    exact ⟨hC.1, chainOK_append n cp cq st sts _ hC.2 h⟩

theorem finalS_append (n : ℕ) (cp cq : Θ → ℝ) (st : TStep Θ) :
    ∀ (sts : List (TStep Θ)) (Ps : List (TFun Θ)),
      finalS n cp cq Ps (sts ++ [st]) = postS n cp cq st
  | [], _ => by simp [finalS]
  | _ :: sts, _ => by
    simp only [List.cons_append, finalS]
    exact finalS_append n cp cq st sts _

/-! ### The closing query of `p` and `q` -/

/-- The closing step: both signs `p, q` queried, each with half of the levels `F`. -/
noncomputable def pqStep (F : List (TFun Θ)) : TStep Θ :=
  ⟨[], F.map (smulT (1 / 2)), F.map (smulT (1 / 2)), []⟩

theorem single_tzero_getD (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    ([tzero] : List (TFun Θ)).getD j tzero θ θ' s s' = 0 := by
  rcases j with _ | j <;> simp [tzero]

theorem preS_pqStep (n : ℕ) (F : List (TFun Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (preS n (pqStep F)).getD j tzero θ θ' s s' = F.getD j tzero θ θ' s s' := by
  simp only [preS, pqStep, preT, addL_getD, map_smulT_getD, single_tzero_getD, List.getD_nil,
    tzero]
  ring

theorem postS_pqStep (n : ℕ) (cp cq : Θ → ℝ) (F : List (TFun Θ)) (j : ℕ) (θ θ' : Θ) (s s' : ℝ) :
    (postS n cp cq (pqStep F)).getD j tzero θ θ' s s' =
      (cp θ * cp θ' + cq θ * cq θ') / 2 * F.getD j tzero θ θ' s s' := by
  simp only [postS, pqStep, List.map_nil, preT, addL_getD, map_mulT_getD, map_smulT_getD,
    single_tzero_getD, List.getD_nil, tzero]
  ring

theorem valid_pqStep {F : List (TFun Θ)} (hF : ∀ P ∈ F, LevelGram P) : (pqStep F).Valid := by
  have hG : ∀ P ∈ F.map (smulT (1 / 2)), LevelGram P := by
    intro P hm
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hm
    exact (hF Q hQ).smul (by norm_num)
  exact ⟨fun P hP => by simp [pqStep] at hP, hG, hG, fun W hW => by simp [pqStep] at hW⟩

/-! ### The end condition of `ESD_0(m)` -/

theorem adm_le {n : ℕ} {s : ℝ} (h : Adm n s) : s ≤ n := by
  obtain ⟨k, hk, rfl⟩ := h
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith

/-- The two kinds of tags: `x_p = x_q = 1`, or `x_p x_q = -1`. The one `fin_cases` of the
module, on the fixed type `Fin 3` (three cases). -/
theorem tag_cases (θ : Fin 3) : (cp3 θ = 1 ∧ cq3 θ = 1) ∨ cp3 θ + cq3 θ = 0 := by
  fin_cases θ <;> simp [cp3, cq3]

/-- **The end condition of `ESD_0(m)` from that of `AC(m)`.** -/
theorem endOK_pqStep (m : ℕ) {F : List (TFun (Fin 3))} (hF : EndOK m (accAC m) F) :
    EndOK m (accE3 0 m) (postS m cp3 cq3 (pqStep F)) := by
  intro j θ θ' s s' hs hs' hne
  rw [postS_pqStep]
  have hmj : (((m - 2 * j : ℕ)) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m (2 * j)
  have hsm : s ≤ m := (adm_le hs).trans hmj
  have hsm' : s' ≤ m := (adm_le hs').trans hmj
  have eA : ∀ (t : Fin 3) (u : ℝ), cp3 t = 1 → cq3 t = 1 → (accE3 0 m t u ↔ accAC m t u) := by
    intro t u h1 h2
    simp only [accE3, accAC, h1, h2, Nat.cast_zero]
    constructor <;> intro h <;> linarith
  have eB : ∀ (t : Fin 3) (u : ℝ), cp3 t + cq3 t = 0 → u ≤ m → ¬accE3 0 m t u := by
    intro t u h hu ha
    simp only [accE3, Nat.cast_zero] at ha
    linarith
  rcases tag_cases θ with ⟨h1, h2⟩ | h12 <;> rcases tag_cases θ' with ⟨h1', h2'⟩ | h12'
  · rw [hF j θ θ' s s' hs hs' (by rwa [eA θ s h1 h2, eA θ' s' h1' h2'] at hne)]
    ring
  · rw [h1, h2, one_mul, one_mul, h12', zero_div, zero_mul]
  · rw [h1', h2', mul_one, mul_one, h12, zero_div, zero_mul]
  · exact absurd ⟨fun h => absurd h (eB θ s h12 hsm), fun h => absurd h (eB θ' s' h12' hsm')⟩ hne

/-! ### ESD0-TAG -/

/-- The weight `α` of the chains of `AC(m)`: `0` at even `m`, `1 / (m + 1)` at odd `m`. -/
noncomputable def alE0 (m : ℕ) : ℝ := if Even m then 0 else 1 / ((m : ℝ) + 1)

theorem alE0_nonneg (m : ℕ) : 0 ≤ alE0 m := by
  unfold alE0
  split_ifs <;> positivity

theorem alE0_le_one (m : ℕ) : alE0 m ≤ 1 := by
  unfold alE0
  split_ifs
  · norm_num
  · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [div_le_one (by positivity)]
    linarith

theorem levelGram_startE (m : ℕ) {a α : ℝ} (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    LevelGram (startE m a α) := by
  have hc0 : 0 ≤ (1 - α) / (m : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have h0 := (((isGram_rank_one fun _ : Fin 3 × ℝ => (1 : ℝ)).smul (mul_nonneg ha hα0)).add
    ((isGram_rank_one fun z : Fin 3 × ℝ => z.2).smul (add_nonneg (mul_nonneg ha hc0) hα0))).add
    ((isGram_rank_one fun z : Fin 3 × ℝ => z.2 ^ 2).smul hc0)
  unfold LevelGram
  convert h0 using 1
  funext z w
  simp only [startE]
  ring

/-- The chains of `AC(m)` with the weight `alE0 m`, for every `m ≥ 6`. -/
theorem acChain (m : ℕ) (hm : 6 ≤ m) : ∃ sts : List (TStep (Fin 3)), sts.length = m - 2 ∧
    (∀ st ∈ sts, st.Valid) ∧ ChainOK m cp3 cq3 [startE m 1 (alE0 m)] sts ∧
      EndOK m (accAC m) (finalS m cp3 cq3 [startE m 1 (alE0 m)] sts) := by
  rcases Nat.even_or_odd m with ⟨c, hc⟩ | ⟨K, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨c - 1, by omega⟩
    have hα : alE0 (2 * k + 2) = 0 := by
      rw [alE0, if_pos ⟨k + 1, by ring⟩]
    rw [hα]
    exact RowExact.rowExact k (by omega)
  · have hα : alE0 (2 * K + 1) = RowOdd.alO K := by
      rw [alE0, if_neg (Nat.not_even_iff_odd.2 ⟨K, rfl⟩), RowOdd.alO, ContrOdd.mo]
      push_cast
      ring
    rw [hα]
    exact RowOdd.rowOdd K (by omega)

/-- **Tagged certificates of `ESD_0(m)`.** For every `m ≥ 6`, a chain of `m - 1` valid tagged queries from
`startE m 1 (alE0 m)` decides `ESD_0(m)`: the chain of `AC(m)` and the step `pqStep`. -/
theorem esd0Tag (m : ℕ) (hm : 6 ≤ m) : ∃ sts : List (TStep (Fin 3)), sts.length = m - 1 ∧
    (∀ st ∈ sts, st.Valid) ∧ ChainOK m cp3 cq3 [startE m 1 (alE0 m)] sts ∧
      EndOK m (accE3 0 m) (finalS m cp3 cq3 [startE m 1 (alE0 m)] sts) := by
  obtain ⟨sts, hl, hV, hC, hE⟩ := acChain m hm
  set F := finalS m cp3 cq3 [startE m 1 (alE0 m)] sts with hFdef
  have hS : ∀ P ∈ [startE m 1 (alE0 m)], LevelGram P := by
    intro P hP
    rw [List.mem_singleton.1 hP]
    exact levelGram_startE m zero_le_one (alE0_nonneg m) (alE0_le_one m)
  have hFG : ∀ P ∈ F, LevelGram P := levelGram_finalS m cp3 cq3 sts _ hS hV
  refine ⟨sts ++ [pqStep F], ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hl, List.length_singleton]
    omega
  · intro st hst
    rcases List.mem_append.1 hst with h | h
    · exact hV st h
    · rw [List.mem_singleton.1 h]
      exact valid_pqStep hFG
  · exact chainOK_append m cp3 cq3 _ sts _ hC
      (agreeOn_of_getD fun j θ θ' s s' => (preS_pqStep m F j θ θ' s s').symm)
  · rw [finalS_append]
    exact endOK_pqStep m hE

/-- The tagged certificates of `ESD_0(m)` in existential form. -/
theorem esd0Tag_exists : ∀ m, 6 ≤ m → ∃ α : ℝ, ∃ sts : List (TStep (Fin 3)), 0 ≤ α ∧ α ≤ 1 ∧
    sts.length = m - 1 ∧ (∀ st ∈ sts, st.Valid) ∧ ChainOK m cp3 cq3 [startE m 1 α] sts ∧
      EndOK m (accE3 0 m) (finalS m cp3 cq3 [startE m 1 α] sts) := by
  intro m hm
  obtain ⟨sts, hl, hV, hC, hE⟩ := esd0Tag m hm
  exact ⟨alE0 m, sts, alE0_nonneg m, alE0_le_one m, hl, hV, hC, hE⟩

/-- **Consumer: `ESD_1(m + 2)` from the first query and the column alone** (`baseESDAll_diag_lam`
at `k = 0` with the moved certificate `esd0Tag m`). The first query and the column are the subject of the implication. -/
theorem esd1_of_col (m : ℕ) (hm : 6 ≤ m) (α lam : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (st0 : TStep (Fin 3)) (hV0 : st0.Valid)
    (h0 : AgreeOn (m + 2) [startE (m + 2) 1 α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0)
      (addL G1 [tzero, smulT lam (startE m 1 (alE0 m))]))
    (col : List (TStep (Fin 3))) (hlc : col.length = m - 1) (hVc : ∀ st ∈ col, st.Valid)
    (hCc : ChainOK (m + 2) cp3 cq3 G1 col)
    (hEc : EndOK (m + 2) (accE3 1 (m + 2)) (finalS (m + 2) cp3 cq3 G1 col)) :
    BaseESDAll 1 (m + 2) 1 := by
  obtain ⟨sts, hl, hV, hC, hE⟩ := esd0Tag m hm
  exact baseESDAll_diag_lam 0 m (by simpa using le_trans (by norm_num) hm) 1 α (alE0 m) lam
    zero_le_one hα0 hα1 hlam st0 hV0 h0 G1 h1 col (by simpa using hlc) hVc hCc hEc sts
    (by simpa using hl) hV hC hE

/-- `ESD_0(m)` at `a = 1` from ESD0-TAG (agrees with `RowOdd.esd0_one`). -/
theorem esd0_one_of_tag (m : ℕ) (hm : 6 ≤ m) : BaseESDAll 0 m 1 := by
  obtain ⟨sts, hl, hV, hC, hE⟩ := esd0Tag m hm
  exact baseESDAll_of_tagCert 0 m 1 (alE0 m) zero_le_one (alE0_nonneg m) (alE0_le_one m) sts
    (by simpa using hl) hV hC hE

/-- Satisfiability witness of the side condition of `esd0Tag` (a regression guard on one fixed
instance, not evidence): `m = 6`. -/
theorem esd0Tag_witness : BaseESDAll 0 6 1 := esd0_one_of_tag 6 le_rfl

end EsdZeroTag

end ExactGapFamilyTwo
