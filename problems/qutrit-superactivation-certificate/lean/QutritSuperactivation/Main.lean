import QutritSuperactivation.Numbers
import QutritSuperactivation.Choi
import QutritSuperactivation.Ensemble

/-! The proof of the statement. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QutritSuperactivation

/-! ### The concrete data -/

theorem qutrit_eq : qutrit = labelled symbol cond := rfl

theorem input_eq : input = corrInput weight refSymbol inSymbol := rfl

theorem table_pos : ∀ a b, 0 < table a b := by decide

theorem cond_pos (a b : Fin 3) : 0 < cond a b :=
  div_pos (by exact_mod_cast table_pos a b)
    (Finset.sum_pos (fun b' _ => by exact_mod_cast table_pos a b') Finset.univ_nonempty)

theorem cond_nonneg (a b : Fin 3) : 0 ≤ cond a b := (cond_pos a b).le

theorem cond_sum (a : Fin 3) : ∑ b, cond a b = 1 := by
  simp only [cond]
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun b' _ => by exact_mod_cast table_pos a b')
    Finset.univ_nonempty).ne'

theorem symbol_row : ∀ a, Function.Injective (symbol a) := by decide

theorem symbol_column : ∀ b, Function.Injective fun a => symbol a b := by decide

theorem symbol_surj : ∀ e, ∃ a b, symbol a b = e := by decide

theorem symbol_cross : ∀ a b a' b', symbol a b = symbol a' b' → symbol a b' = symbol a' b := by
  decide

theorem table_cross : ∀ a b a' b', symbol a b = symbol a' b' →
    table a b * table a' b' = table a b' * table a' b := by
  decide

theorem cond_cross (a b a' b' : Fin 3) (h : symbol a b = symbol a' b') :
    cond a b * cond a' b' = cond a b' * cond a' b := by
  have h1 : (table a b : ℝ) * table a' b' = table a b' * table a' b := by
    exact_mod_cast table_cross a b a' b' h
  simp only [cond]
  rw [div_mul_div_comm, div_mul_div_comm, h1]

theorem weight_nonneg (c : Fin 4) : 0 ≤ weight c := by
  fin_cases c <;> simp [weight] <;> norm_num

theorem probXB_eq (x : Fin 2) (b : Fin 3) :
    probXB cond weight refSymbol inSymbol x b = (tableXB x b : ℝ) / 1143 := by
  fin_cases x <;> fin_cases b <;>
    simp [probXB, cond, weight, refSymbol, inSymbol, table, tableXB, Fin.sum_univ_succ] <;>
    norm_num

theorem probXE_eq (x : Fin 2) (e : Fin 4) :
    probXE symbol cond weight refSymbol inSymbol x e = (tableXE x e : ℝ) / 1143 := by
  fin_cases x <;> fin_cases e <;>
    simp [probXE, labelProb, symbol, cond, weight, refSymbol, inSymbol, table, tableXE,
      Fin.sum_univ_succ] <;>
    norm_num

/-! ### Mutual informations -/

theorem mutualInfo_sub : mutualInfo tableXB - mutualInfo tableXE =
    (∑ x, ∑ e, Real.negMulLog ((tableXE x e : ℝ) / 1143) +
        ∑ b, Real.negMulLog (∑ x, (tableXB x b : ℝ) / 1143)) -
      (∑ e, Real.negMulLog (∑ x, (tableXE x e : ℝ) / 1143) +
        ∑ x, ∑ b, Real.negMulLog ((tableXB x b : ℝ) / 1143)) := by
  have h1 : ∑ x, ∑ y, (tableXB x y : ℝ) = 1143 := by
    simp [tableXB, Fin.sum_univ_succ]
    norm_num
  have h2 : ∑ x, ∑ y, (tableXE x y : ℝ) = 1143 := by
    simp [tableXE, Fin.sum_univ_succ]
    norm_num
  have h3 : ∀ x, ∑ y, (tableXB x y : ℝ) = ∑ y, (tableXE x y : ℝ) := by
    intro x
    fin_cases x <;> simp [tableXB, tableXE, Fin.sum_univ_succ] <;> norm_num
  simp only [mutualInfo]
  rw [h1, h2]
  simp only [h3, ← Finset.sum_div]
  ring

theorem negMulLog_div (n : ℝ) :
    Real.negMulLog (n / 1143) = (n * Real.log 1143 - n * Real.log n) / 1143 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Real.negMulLog, Real.log_div hn (by norm_num)]
    ring

theorem mutualInfo_sub_eq : mutualInfo tableXB - mutualInfo tableXE =
    (logSum [330, 324, 54, 435, 504, 240, 7, 252, 120, 20] -
      logSum [756, 360, 27, 220, 216, 24, 291, 110, 108, 30, 144]) / 1143 := by
  rw [mutualInfo_sub]
  simp only [← Finset.sum_div]
  have e1 : ∑ x, ∑ e, Real.negMulLog ((tableXE x e : ℝ) / 1143) =
      (Real.negMulLog (220 / 1143) + Real.negMulLog (216 / 1143) + Real.negMulLog (24 / 1143) +
        Real.negMulLog (291 / 1143)) + (Real.negMulLog (110 / 1143) + Real.negMulLog (108 / 1143) +
        Real.negMulLog (30 / 1143) + Real.negMulLog (144 / 1143)) := by
    simp [tableXE, Fin.sum_univ_four, Fin.sum_univ_two]
  have e2 : ∑ x, ∑ b, Real.negMulLog ((tableXB x b : ℝ) / 1143) =
      (Real.negMulLog (504 / 1143) + Real.negMulLog (240 / 1143) + Real.negMulLog (7 / 1143)) +
        (Real.negMulLog (252 / 1143) + Real.negMulLog (120 / 1143) +
          Real.negMulLog (20 / 1143)) := by
    simp [tableXB, Fin.sum_univ_three, Fin.sum_univ_two]
  have e3 : ∑ b, Real.negMulLog ((∑ x, (tableXB x b : ℝ)) / 1143) =
      Real.negMulLog (756 / 1143) + Real.negMulLog (360 / 1143) + Real.negMulLog (27 / 1143) := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, tableXB, cons_val]
    norm_num
  have e4 : ∑ e, Real.negMulLog ((∑ x, (tableXE x e : ℝ)) / 1143) =
      Real.negMulLog (330 / 1143) + Real.negMulLog (324 / 1143) + Real.negMulLog (54 / 1143) +
        Real.negMulLog (435 / 1143) := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, tableXE, cons_val]
    norm_num
  rw [e1, e2, e3, e4]
  simp only [logSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_ofNat]
  simp only [negMulLog_div]
  ring

theorem mutualInfo_sub_ge : 3 / 1000 ≤ mutualInfo tableXB - mutualInfo tableXE := by
  rw [mutualInfo_sub_eq, le_div_iff₀ (by norm_num)]
  have h1 := log_ineq
  have h2 := Real.log_two_gt_d9
  linarith

/-! ### The coherent information -/

theorem coherentInfo_eq : coherentInfo (tensor qutrit erasure) input =
    (mutualInfo tableXB - mutualInfo tableXE) / 2 := by
  rw [qutrit_eq, input_eq, coherentInfo_labelled refSymbol inSymbol cond_nonneg weight_nonneg
    symbol_row, mutualInfo_sub]
  simp only [probXB_eq, probXE_eq]

theorem input_norm : ∑ s, ‖input s‖ ^ 2 = 1 := by
  have h : ∀ s, ‖input s‖ ^ 2 =
      if s.1 = refSymbol s.2.2 ∧ s.2.1 = inSymbol s.2.2 then weight s.2.2 else 0 := by
    intro s
    by_cases hs : s.1 = refSymbol s.2.2 ∧ s.2.1 = inSymbol s.2.2
    · rw [input, if_pos hs, if_pos hs, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (weight_nonneg _)]
    · rw [input, if_neg hs, if_neg hs]
      simp
  simp only [h, Fintype.sum_prod_type, ite_and]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  have e : ∀ a : Fin 3, ∑ x : Fin 2, ∑ c : Fin 4, (if x = refSymbol c then
      if a = inSymbol c then weight c else 0 else 0) =
      ∑ c : Fin 4, if a = inSymbol c then weight c else 0 := by
    intro a
    rw [Finset.sum_comm]
    simp
  simp only [e]
  rw [Finset.sum_comm]
  simp [weight, Fin.sum_univ_four]
  norm_num

/-! ### The private information -/

/-- The diagonals of the two states of the ensemble. -/
noncomputable def ensembleVec : Fin 2 → Fin 3 → ℝ :=
  ![![435 / 751, 0, 316 / 751], ![0, 234 / 392, 158 / 392]]

theorem ensembleState_eq : ensembleState = fun x => diagonal fun a => (ensembleVec x a : ℂ) := by
  funext x
  fin_cases x <;> refine congrArg diagonal (funext fun a => ?_) <;> fin_cases a <;>
    simp [ensembleVec]

theorem ensembleVec_sum (x : Fin 2) : ∑ a, ensembleVec x a = 1 := by
  fin_cases x <;> simp [ensembleVec, Fin.sum_univ_three] <;> norm_num

theorem ensembleVec_nonneg (x : Fin 2) (a : Fin 3) : 0 ≤ ensembleVec x a := by
  fin_cases x <;> fin_cases a <;> simp [ensembleVec] <;> norm_num

theorem jointB (x : Fin 2) (b : Fin 3) :
    ensembleProb x * ∑ a, ensembleVec x a * cond a b = (tableXB x b : ℝ) / 1143 := by
  fin_cases x <;> fin_cases b <;>
    simp [ensembleProb, ensembleVec, cond, table, tableXB, Fin.sum_univ_succ] <;> norm_num

theorem jointE (x : Fin 2) (e : Fin 4) :
    ensembleProb x * ∑ a, ensembleVec x a * labelProb symbol cond a e =
      (tableXE x e : ℝ) / 1143 := by
  fin_cases x <;> fin_cases e <;>
    simp [ensembleProb, ensembleVec, labelProb, symbol, cond, table, tableXE,
      Fin.sum_univ_succ] <;>
    norm_num

theorem privateInfo_eq : privateInfo qutrit ensembleProb ensembleState =
    mutualInfo tableXB - mutualInfo tableXE := by
  rw [privateInfo, qutrit_eq, ensembleState_eq,
    holevo_diagonal (krausMap_labelled_diagonal cond_nonneg symbol_row) cond_sum _ _
      ensembleVec_sum,
    holevo_diagonal (complement_labelled_diagonal cond_nonneg)
      (fun a => (sum_labelProb symbol cond a).trans (cond_sum a)) _ _ ensembleVec_sum,
    mutualInfo_sub]
  simp only [jointB, jointE]
  ring

theorem ensembleState_posSemidef (x : Fin 2) : (ensembleState x).PosSemidef := by
  rw [ensembleState_eq, posSemidef_diagonal_iff]
  intro a
  exact_mod_cast ensembleVec_nonneg x a

theorem ensembleState_trace (x : Fin 2) : (ensembleState x).trace = 1 := by
  rw [ensembleState_eq, trace_diagonal]
  exact_mod_cast ensembleVec_sum x

/-! ### The theorem -/

theorem main : Statement := by
  refine ⟨⟨?_, choi_posSemidef _, ?_, ?_⟩,
    ⟨erasure_tracePreserving, krausMap_erasure, complement_erasure⟩,
    ⟨input_norm, coherentInfo_eq, ?_⟩, ⟨?_, ?_, fun x => ⟨ensembleState_posSemidef x,
      ensembleState_trace x⟩, privateInfo_eq, ?_⟩⟩
  · exact labelled_tracePreserving cond_nonneg cond_sum symbol_column
  · exact partialTranspose_choi_labelled cond_nonneg symbol_cross cond_cross
  · exact (rank_choi_labelled cond_pos symbol_surj).trans (Fintype.card_fin 4)
  · rw [coherentInfo_eq]
    linarith [mutualInfo_sub_ge]
  · simp [ensembleProb, Fin.sum_univ_two]
    norm_num
  · intro x
    fin_cases x <;> simp [ensembleProb] <;> norm_num
  · rw [privateInfo_eq]
    exact mutualInfo_sub_ge

end QutritSuperactivation
