import ExactGapFamilyTwo.Assembly

/-!
# Assembly around `d = 6`: `Statement` from the base `GS(6)` and the three D-rows for `d ≥ 7`

The split of `GS(d)` into the three degree-two rows `ESD_2(d)`, `ESD_1(d - 2)`, `ESD_0(d - 4)` on
one weight (ESplit.lean) is not available at `d = 6`. Here `d = 6` enters as one base `GS(6)`, like `G(5)`, and the split is
used for `d ≥ 7` only.

The hypotheses of `statement_of_GS6_ESD_q` are the subjects of the implication, not premises of `Statement`; `esd7_hyp_witness_q` is a
regression guard on one fixed degenerate instance (`f` constant), with `gs_hyp_witness` for `GS(6)`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- **`Statement` from `GS(6)` and the three degree-two rows on one weight for every `d ≥ 7`.** -/
theorem statement_of_GS6_ESD_q (h6 : BaseGSAll 6) (hS : ∀ d, 7 ≤ d →
    ∃ a : ℝ, 0 ≤ a ∧ BaseESDAll 2 d a ∧ BaseESDAll 1 (d - 2) a ∧ BaseESDAll 0 (d - 4) a) :
    Statement :=
  statement_of_GS fun d hd => by
    rcases (by omega : d = 6 ∨ 7 ≤ d) with rfl | h7
    · exact h6
    · exact baseGSAll_of_D (by omega) (hS d h7)

/-- Regression guard (satisfiability witness of the per-model form of the hypothesis `hS` of
`statement_of_GS6_ESD_q` at `d = 7` on one fixed degenerate instance, one weight `a = 0`). -/
theorem esd7_hyp_witness_q :
    BaseESD (fun (_ : Unit) (_ : Fin 10) => (1 : ℝ)) (fun _ => true) 2 7 0 ∧
      BaseESD (fun (_ : Unit) (_ : Fin 10) => (1 : ℝ)) (fun _ => true) 1 5 0 ∧
      BaseESD (fun (_ : Unit) (_ : Fin 10) => (1 : ℝ)) (fun _ => true) 0 3 0 :=
  ⟨fun C _ _ r g _ _ _ _ _ _ _ _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      solv_of_const (fun _ _ => rfl) _
        (isGram_ESD (c := 0 / ((7 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 10) => (1 : ℝ)) C r g
          le_rfl zero_le_one (by norm_num))⟩,
    fun C _ _ r g _ _ _ _ _ _ _ _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      solv_of_const (fun _ _ => rfl) _
        (isGram_ESD (c := 0 / ((5 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 10) => (1 : ℝ)) C r g
          le_rfl zero_le_one (by norm_num))⟩,
    fun C _ _ r g _ _ _ _ _ _ _ _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      solv_of_const (fun _ _ => rfl) _
        (isGram_ESD (c := 0 / ((3 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 10) => (1 : ℝ)) C r g
          le_rfl zero_le_one (by norm_num))⟩⟩

end ExactGapFamilyTwo
