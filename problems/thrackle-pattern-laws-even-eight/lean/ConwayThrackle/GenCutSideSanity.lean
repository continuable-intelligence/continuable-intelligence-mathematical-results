import ConwayThrackle.GenCutSide
import ConwayThrackle.GenPinch
import ConwayThrackle.GenBridge

set_option autoImplicit false

/-!
# The cut-side law on a fixed (K)-pattern: two cuts on different sides

Along `e₀` the crossings come as `e₄, e₂, e₅, e₃`, along `e₂` as `e₆, e₄, e₀, e₅` (`hepta_sides`):
the two cuts lie on different sides of `c = e₂` along `a = e₀` and on different sides of `a` along
`c`, so the cut transfer `apl_cut_transfer` (GenBlock) does not apply, while the cut-side law
`cut_side_outside` (GenCutSide) does and gives `R = 0` at both cuts (`hepta_outside`).
`cutSide_witness` packs this: the different-sides case of CSL occurs in a (K)-pattern, and the law
links it there.
-/

namespace ConwayThrackle.Gen

/-- The heptagram pattern on the general graph `C₇`. -/
abbrev hepta : Pattern (cycleGraph 7 (by norm_num)) := ofN1 (by norm_num) RankParity.heptagram

/-- The heptagram satisfies (K2) on the general graph `C₇`. -/
theorem hepta_condK : CondK hepta :=
  (condK_ofN1 (hn := by norm_num) RankParity.heptagram).mpr Double.heptagram_condK

/-- The sides of the two cuts:
`e₄ <_{e₀} e₂`, `¬ e₅ <_{e₀} e₂`, `¬ e₀ <_{e₂} e₄`, `e₀ <_{e₂} e₅`. -/
theorem hepta_sides : hepta.lt 0 4 2 = true ∧ hepta.lt 0 5 2 = false ∧
    hepta.lt 2 0 4 = false ∧ hepta.lt 2 0 5 = true := by
  decide

/-- `e₀ → e₁ → e₂` is a directed path of `C₇`. -/
theorem hepta_path :
    (cycleGraph 7 (by norm_num)).hd 0 = 1 ∧ (cycleGraph 7 (by norm_num)).tl 1 = 1 ∧
    (cycleGraph 7 (by norm_num)).hd 1 = 2 ∧ (cycleGraph 7 (by norm_num)).tl 2 = 2 := by
  decide

/-- The cuts `e₄`, `e₅` are independent of the three edges of the path. -/
theorem hepta_indep : ∀ e ∈ ({0, 1, 2} : Finset (Fin 7)), ∀ r ∈ ({4, 5} : Finset (Fin 7)),
    (cycleGraph 7 (by norm_num)).Indep e r := by
  decide

/-- **CSL-0 on the heptagram**, from the law: both cuts give `R = 0`. -/
theorem hepta_outside : aplVal hepta 4 0 1 2 = aplVal hepta 5 0 1 2 ∧ aplVal hepta 5 0 1 2 = 0 :=
  cut_side_outside hepta hepta_condK.2 hepta_path.1 hepta_path.2.1 hepta_path.2.2.1
    hepta_path.2.2.2 (hepta_indep 0 (by simp) 4 (by simp)) (hepta_indep 1 (by simp) 4 (by simp))
    (hepta_indep 2 (by simp) 4 (by simp)) (hepta_indep 0 (by simp) 5 (by simp))
    (hepta_indep 1 (by simp) 5 (by simp)) (hepta_indep 2 (by simp) 5 (by simp)) (by decide)
    (Or.inr hepta_sides.2.2.1) (Or.inl hepta_sides.2.1)

/-- Check: the values of `R` at the two cuts, computed on the fixed object. -/
theorem hepta_values : aplVal hepta 4 0 1 2 = 0 ∧ aplVal hepta 5 0 1 2 = 0 := by
  decide

/-- **The different-sides case of CSL occurs in a (K)-pattern, and the law links it.** -/
theorem cutSide_witness : ∃ P : Pattern (cycleGraph 7 (by norm_num)), CondK P ∧
    P.lt 0 4 2 ≠ P.lt 0 5 2 ∧ P.lt 2 0 4 ≠ P.lt 2 0 5 ∧
    aplVal P 4 0 1 2 = aplVal P 5 0 1 2 := by
  refine ⟨hepta, hepta_condK, ?_, ?_, hepta_outside.1⟩
  · rw [hepta_sides.1, hepta_sides.2.1]; decide
  · rw [hepta_sides.2.2.1, hepta_sides.2.2.2]; decide

end ConwayThrackle.Gen
