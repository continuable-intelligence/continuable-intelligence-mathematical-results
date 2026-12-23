import MubTenMaximum.EtMixed

set_option autoImplicit false

/-!
# The split law: the equations of `V` in eigen coordinates

For a conference matrix `C` of order `n`, `a² = n - 1`, `p ∈ ker (C - a)`,
`m ∈ ker (C + a)`:

  `n |((turyn C)ᴴ (p + m))_j|² - n |(p + m)_j|² = -4a Re((a - i) p_j conj(m_j))`

(`turyn_split_defect`).

So at `d = 10` (`a = 3`) a vector `u = p + m` lies in the set `V` of vectors flat to `1` and to
`turynTen` exactly when it is unimodular and `Re((3 - i) p_j conj(m_j)) = 0` for every `j`
(`flatPair_split_iff`): ten real equations, of which one follows from `<m, p> = 0`. The eigen strata
are `m = 0` and `p = 0`; the stratum `p_j conj(m_j) ≡ 0` is the mixed law of `EtMixed`.

* `split_hyps_witness'`: the hypotheses of `flatPair_split_iff` hold at `p = 1_{0123}`,
  `m = m1 + ρ m2` (a check, not used in any proof).

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-- The algebraic core: for complex `x`, `y` and real `a`,
`|(a - i) x - (a + i) y|² - (a² + 1)|x + y|² = -4a Re((a - i) x conj y)`. -/
theorem split_defect_core (a : ℝ) (x y : ℂ) :
    ‖((a : ℂ) - I) * x + (((-a : ℝ) : ℂ) - I) * y‖ ^ 2 - (a ^ 2 + 1) * ‖x + y‖ ^ 2 =
      -4 * a * (((a : ℂ) - I) * x * conj y).re := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    conj_re, conj_im]
  ring

/-- The split law for any conference matrix. -/
theorem turyn_split_defect {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) {p m : Fin n → ℂ}
    (hp : confC C *ᵥ p = (a : ℂ) • p) (hm : confC C *ᵥ m = ((-a : ℝ) : ℂ) • m) (j : Fin n) :
    (n : ℝ) * ‖((turyn C)ᴴ *ᵥ (p + m)) j‖ ^ 2 - (n : ℝ) * ‖(p + m) j‖ ^ 2 =
      -4 * a * (((a : ℂ) - I) * p j * conj (m j)).re := by
  have hn : (0 : ℝ) < n := by nlinarith [sq_nonneg a]
  have e : ((turyn C)ᴴ *ᵥ (p + m)) j = ((Real.sqrt ((n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
      (((a : ℂ) - I) * p j + (((-a : ℝ) : ℂ) - I) * m j) := by
    rw [turynH_mulVec hC, mulVec_add, hp, hm]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc,
    mul_inv_cancel₀ hn.ne', one_mul, Pi.add_apply, ← split_defect_core a (p j) (m j)]
  rw [show (n : ℝ) = a ^ 2 + 1 by linarith]

/-- The equations of `V` in eigen coordinates (`d = 10`). -/
theorem flatPair_split_iff {p m : Fin 10 → ℂ}
    (hp : confC paley9 *ᵥ p = ((3 : ℝ) : ℂ) • p) (hm : confC paley9 *ᵥ m = ((-3 : ℝ) : ℂ) • m) :
    FlatPair (p + m) ↔
      (∀ x, ‖(p + m) x‖ = 1) ∧ ∀ j, ((((3 : ℝ) : ℂ) - I) * p j * conj (m j)).re = 0 := by
  have hd := fun j => turyn_split_defect paley9_isConference (a := 3) (by norm_num) hp hm j
  constructor
  · rintro ⟨hu, hT⟩
    refine ⟨hu, fun j => ?_⟩
    have h := hd j
    rw [← turynTen, hT j, hu j] at h
    set X := ((((3 : ℝ) : ℂ) - I) * p j * conj (m j)).re with hX
    have h' : -4 * 3 * X = 0 := by rw [← h]; norm_num
    linarith
  · rintro ⟨hu, hre⟩
    refine ⟨hu, fun j => ?_⟩
    have h := hd j
    rw [← turynTen, hu j, hre j] at h
    push_cast at h
    nlinarith [h]

/-- A check, not used in any proof: the hypotheses of `flatPair_split_iff` hold at the mixed circle
data `p = 1_{0123}`, `m = m1 + ρ m2`, and both sides are true there. -/
theorem split_hyps_witness' :
    confC paley9 *ᵥ mixP = ((3 : ℝ) : ℂ) • mixP ∧
      confC paley9 *ᵥ mixM = ((-3 : ℝ) : ℂ) • mixM ∧ FlatPair (mixP + mixM) := by
  refine ⟨paley9_mixP, paley9_mixM, ?_⟩
  have h := mixVec_flatPair (ω := 1) norm_one
  simpa [mixVec] using h

end MubTenMaximum
