import DepolarizingThreshold.JointLaw

/-! Monotonicity of the dual Bloch law.

`DualBlochLaw` is an up-set in the noise on `[0, 3/4]`: for `p ≤ p' ≤ 3/4` the Heisenberg map of
`D_{p'}^{⊗m}` is that of `D_p^{⊗m}` after `D_q^{⊗m}`, `η_q = η_{p'} / η_p`
(`adjointMap_krausPow_depolarizing_comp`), and `D_q^{⊗m}` sends a Hermitian contraction to a
Hermitian contraction (unital and positive). So the pairings of a code at `p'` are pairings of the
same code at `p` with other contractions (`dualBlochLaw_mono`). Contrapositive: one code
violating `DualBlochLaw` at `p` refutes it on `[0, p]` (`not_dualBlochLaw_of_le`). Satisfiability
witness of the hypotheses: `dualBlochLaw_mono_witness : DualBlochLaw (1/2)` from
`dualBlochLaw_quarter`.

Decide sites: none. `fin_cases` sites: none. `omega` sites: none. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- The dual Bloch law is monotone in the noise on `[0, 3/4]`. -/
theorem dualBlochLaw_mono {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : DualBlochLaw p) : DualBlochLaw p' := by
  rcases eq_or_lt_of_le (le_trans hpp' hp') with hp | hp
  · have : p' = p := by linarith
    rw [this]
    exact h
  · have hη : 0 < 1 - 4 * p / 3 := by linarith
    set q := 3 / 4 * (1 - (1 - 4 * p' / 3) / (1 - 4 * p / 3)) with hq
    have hρ0 : 0 ≤ (1 - 4 * p' / 3) / (1 - 4 * p / 3) := div_nonneg (by linarith) hη.le
    have hρ1 : (1 - 4 * p' / 3) / (1 - 4 * p / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
    have hq0 : 0 ≤ q := by rw [hq]; linarith
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    intro m r E hE Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab
    have hN := isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m
    set Q := krausPow (depolarizing q) m with hQ
    have hsite : ∀ X, adjointMap (comp (krausPow (depolarizing p') m) E) X =
        adjointMap (comp (krausPow (depolarizing p) m) E) (adjointMap Q X) := fun X => by
      rw [adjointMap_comp, adjointMap_comp,
        adjointMap_krausPow_depolarizing_comp (by linarith) (by linarith) h0 (by linarith)
          hq0 hq1 hrel]
    have c1 : ∀ M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, (1 - M).PosSemidef →
        (1 - adjointMap Q M).PosSemidef := fun M hM => by
      rw [← adjointMap_one hN, ← adjointMap_sub]
      exact posSemidef_adjointMap Q hM
    have c2 : ∀ M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, (1 + M).PosSemidef →
        (1 + adjointMap Q M).PosSemidef := fun M hM => by
      rw [← adjointMap_one hN, ← adjointMap_add]
      exact posSemidef_adjointMap Q hM
    rw [hsite, hsite]
    exact h m r E hE _ _ (c1 Ma ha1) (c2 Ma ha2) (c1 Mb hb1) (c2 Mb hb2) a b ha hb hab

/-- Satisfiability witness of the hypotheses of `dualBlochLaw_mono`: all four hold at
`p = 1/4`, `p' = 1/2`. -/
theorem dualBlochLaw_mono_witness : DualBlochLaw (1 / 2) :=
  dualBlochLaw_mono (p := 1 / 4) (by norm_num) (by norm_num) (by norm_num) dualBlochLaw_quarter

/-- Read through monotonicity: a violation of `DualBlochLaw` at `p` refutes it on `[0, p]`. -/
theorem not_dualBlochLaw_of_le {p p' : ℝ} (h0 : 0 ≤ p') (hle : p' ≤ p) (hp : p ≤ 3 / 4)
    (h : ¬ DualBlochLaw p) : ¬ DualBlochLaw p' := fun h' => h (dualBlochLaw_mono h0 hle hp h')

end DepolarizingThreshold
