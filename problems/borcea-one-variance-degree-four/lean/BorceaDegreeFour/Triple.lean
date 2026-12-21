import BorceaDegreeFour.Matching

set_option autoImplicit false

namespace BorceaDegreeFour

open Polynomial

/-- K4 on the stratum of zero pattern `(1, 3)` (the stratum of the equality object `z (z - 1)^3`):
if the zeros of a quartic are `a, b, b, b`, the critical point `(3a + b)/4` is at distance
`|a - b|/4 ≤ σ_1(F)` from `a` (Lemma 3(b) of the note with the pair `{a, b}`). -/
theorem simple_triple (F : ℂ[X]) (hF : F.natDegree = 4) (a b : ℂ)
    (hr : F.roots = a ::ₘ Multiset.replicate 3 b) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hr] at hfac
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
    Multiset.prod_replicate] at hfac
  set l := F.leadingCoeff
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hF0
  have hder : derivative F = C l * ((X - C b) ^ 2 * (C 4 * X - C (3 * a + b))) := by
    rw [← hfac]
    simp only [derivative_mul, derivative_C, derivative_pow, zero_mul,
      zero_add, mul_one, derivative_sub, derivative_X, sub_zero]
    simp only [map_add, map_mul, Nat.cast_ofNat, C_ofNat]
    ring
  have hd0 : derivative F ≠ 0 := by
    rw [hder]
    refine mul_ne_zero (C_ne_zero.mpr hl) (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero b)) ?_)
    intro h
    have := congrArg (fun p => p.coeff 1) h
    simp [coeff_C] at this
  refine ⟨(3 * a + b) / 4, ?_, ?_⟩
  · rw [mem_roots hd0, IsRoot, hder]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    ring
  · have hpair : ({a, b} : Multiset ℂ) ≤ F.roots := by
      rw [hr]
      exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr (Multiset.mem_replicate.mpr
        ⟨by norm_num, rfl⟩))
    have hL := pair_le_pVariance_one F a b hpair
    rw [hF] at hL
    have e : a - (3 * a + b) / 4 = (a - b) / 4 := by ring
    rw [e, norm_div]
    simpa using hL

end BorceaDegreeFour
