import ExactGapFamilyTwo.BaseH3
import ExactGapFamilyTwo.BaseH4
import ExactGapFamilyTwo.BasePackG5
import ExactGapFamilyTwo.ESplit

/-!
# Assembly: `Statement` from the bases `GS(d)` alone

The three bases are in the kernel: `G(5) = BaseEAll 2 5` (`baseEAll_two_five_coef`, read as
`BaseGAll 5` through `baseG_iff`), `H(3) = BaseEAll 1 3` (`baseEAll_one_three`) and
`H(4) = BaseEAll 1 4` (`baseEAll_one_four`). With them `statement_of_split` and
`statement_of_D` lose their base hypotheses:

* `statement_of_GS`: `(∀ d ≥ 6, GS(d)) → Statement`;
* `statement_of_ESD`: `(∀ d ≥ 6, ∃ a ≥ 0, ESD_2(d) ∧ ESD_1(d - 2) ∧ ESD_0(d - 4)) → Statement`.

The hypotheses are the subjects of these implications, not
premises of `Statement`; `gs_hyp_witness` and `esd_hyp_witness` are regression guards on one
fixed degenerate instance (`f` constant), witnessing the per-model forms only.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- `G(5)` in the form `BaseGAll 5`, from the kernel certificate `BaseEAll 2 5`. -/
theorem baseGAll_five : BaseGAll 5 := fun X ι _ χ f hχ =>
  (baseG_iff 5).2 (Coef.baseEAll_two_five_coef X ι χ f hχ)

/-- **`Statement` from `GS*` alone.** -/
theorem statement_of_GS (hS : ∀ d, 6 ≤ d → BaseGSAll d) : Statement :=
  statement_of_split baseGAll_five Cert.baseEAll_one_three Cert.baseEAll_one_four hS

/-- **`Statement` from the three degree-two rows on one weight, for every `d ≥ 6`.** -/
theorem statement_of_ESD (hS : ∀ d, 6 ≤ d →
    ∃ a : ℝ, 0 ≤ a ∧ BaseESDAll 2 d a ∧ BaseESDAll 1 (d - 2) a ∧ BaseESDAll 0 (d - 4) a) :
    Statement :=
  statement_of_D baseGAll_five Cert.baseEAll_one_three Cert.baseEAll_one_four hS

/-- Regression guard (satisfiability witness of the per-model form of the hypothesis of
`statement_of_GS` on one fixed degenerate instance): with `f` constant, `GS(6)` holds. -/
theorem gs_hyp_witness :
    BaseGS (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 6 :=
  fun C _ _ r g _ _ _ _ _ _ _ _ _ => ⟨0, le_rfl, solv_of_const (fun _ _ => rfl) _
    (isGram_ES (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) C r g le_rfl)⟩

/-- Regression guard (satisfiability witness of the per-model form of the hypothesis of
`statement_of_ESD` at `d = 6` on one fixed degenerate instance, one weight `a = 0`). -/
theorem esd_hyp_witness :
    BaseESD (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 2 6 0 ∧
      BaseESD (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 1 4 0 ∧
      BaseESD (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 0 2 0 :=
  ⟨es_split_hyps_witness.2.1,
    fun C _ _ r g _ _ _ _ _ _ _ _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      solv_of_const (fun _ _ => rfl) _
        (isGram_ESD (c := 0 / ((4 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) C r g
          le_rfl zero_le_one (by norm_num))⟩,
    es_split_hyps_witness.2.2⟩

end ExactGapFamilyTwo
