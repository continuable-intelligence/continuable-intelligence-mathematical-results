import PairMortalityFinite.Padic
import PairMortalityFinite.Arch

/-!
# Finiteness of the set of mortal bases

Let `H` have four nonzero entries and let `ρ` give a mortal pair.

* `den_dvd`: for every prime `p ∣ den ρ`, `v_p(ρ) = -v_p(den ρ) < 0` (`padicValRat_of_dvd_den`), so
  one of the two inequalities of `not_mortal_of_padic` fails:
  `v_p(den ρ) ≤ v_p(h₂₂² / (h₁₂ h₂₁))` or `v_p(den ρ) ≤ v_p(h₁₂ h₂₁ / h₁₁²)`; each is at most the
  valuation of the numerator (`padicValRat_le_num`). Hence `den ρ` divides
  `denBound H = |num(h₂₂² / (h₁₂ h₂₁))| · |num(h₁₂ h₂₁ / h₁₁²)|`.
* `not_mortal_of_large` gives `|ρ| < archBound H`, so `|num ρ| ≤ archBound H · denBound H`.
* `finite_mortal`: the mortal bases lie in the image of the finite set
  `[-M, M] × divisors(denBound H)` under `(n, q) ↦ n / q`, `M = ⌈archBound H · denBound H⌉`.
-/

set_option autoImplicit false

namespace PairMortalityFinite

open Matrix PairMortalityThree PairMortalityOrbit

/-- `N(H) = |num(h₂₂² / (h₁₂ h₂₁))| · |num(h₁₂ h₂₁ / h₁₁²)|`. -/
def denBound (H : Matrix (Fin 2) (Fin 2) ℚ) : ℕ :=
  (H 1 1 ^ 2 / (H 0 1 * H 1 0)).num.natAbs * ((H 0 1 * H 1 0) / H 0 0 ^ 2).num.natAbs

theorem padicValRat_le_num (p : ℕ) (x : ℚ) :
    padicValRat p x ≤ padicValNat p x.num.natAbs := by
  simp only [padicValRat, padicValInt]
  omega

theorem padicValRat_of_dvd_den (p : ℕ) [Fact p.Prime] (ρ : ℚ) (h : p ∣ ρ.den) :
    padicValRat p ρ = -(padicValNat p ρ.den : ℤ) := by
  have hnum : ¬ p ∣ ρ.num.natAbs := by
    intro hn
    have h1 : p ∣ Nat.gcd ρ.num.natAbs ρ.den := Nat.dvd_gcd hn h
    rw [ρ.reduced.gcd_eq_one] at h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h1)
  simp only [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnum]
  simp

theorem denBound_ne_zero (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : ∀ i j, H i j ≠ 0) :
    denBound H ≠ 0 := by
  have hbc : H 0 1 * H 1 0 ≠ 0 := mul_ne_zero (hH 0 1) (hH 1 0)
  exact mul_ne_zero
    (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (div_ne_zero (pow_ne_zero 2 (hH 1 1)) hbc)))
    (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (div_ne_zero hbc (pow_ne_zero 2 (hH 0 0)))))

theorem den_dvd (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : ∀ i j, H i j ≠ 0)
    (hm : Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ))) :
    ρ.den ∣ denBound H := by
  have hbc : H 0 1 * H 1 0 ≠ 0 := mul_ne_zero (hH 0 1) (hH 1 0)
  have hx : H 1 1 ^ 2 / (H 0 1 * H 1 0) ≠ 0 := div_ne_zero (pow_ne_zero 2 (hH 1 1)) hbc
  have hy : (H 0 1 * H 1 0) / H 0 0 ^ 2 ≠ 0 := div_ne_zero hbc (pow_ne_zero 2 (hH 0 0))
  have hN := denBound_ne_zero H hH
  refine (Nat.factorization_prime_le_iff_dvd ρ.den_nz hN).1 fun p hp => ?_
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  by_cases hd : p ∣ ρ.den
  · have hv := padicValRat_of_dvd_den p ρ hd
    have hpos : 1 ≤ padicValNat p ρ.den := one_le_padicValNat_of_dvd ρ.den_nz hd
    have hρ : padicValRat p ρ < 0 := by rw [hv]; omega
    have hNv : padicValNat p (denBound H) =
        padicValNat p (H 1 1 ^ 2 / (H 0 1 * H 1 0)).num.natAbs +
          padicValNat p ((H 0 1 * H 1 0) / H 0 0 ^ 2).num.natAbs :=
      padicValNat.mul (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx))
        (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hy))
    have ex := padicValRat_le_num p (H 1 1 ^ 2 / (H 0 1 * H 1 0))
    have ey := padicValRat_le_num p ((H 0 1 * H 1 0) / H 0 0 ^ 2)
    rw [padicValRat.div (pow_ne_zero 2 (hH 1 1)) hbc, padicValRat.pow] at ex
    rw [padicValRat.div hbc (pow_ne_zero 2 (hH 0 0)), padicValRat.pow] at ey
    rw [hNv]
    by_contra hlt
    refine not_mortal_of_padic p ρ H hp hH hρ ?_ ?_ hm <;> rw [hv] <;>
      simp only [Nat.cast_ofNat] at ex ey <;> omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

theorem finite_mortal (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : ∀ i j, H i j ≠ 0) :
    {ρ : ℚ | Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ))}.Finite := by
  set N := denBound H
  set M : ℤ := ⌈archBound H * N⌉
  refine ((Finset.finite_toSet (Finset.Icc (-M) M ×ˢ N.divisors)).image
    fun nd : ℤ × ℕ => (nd.1 : ℚ) / nd.2).subset ?_
  intro ρ hm
  have hdvd := den_dvd ρ H hH hm
  have hN : N ≠ 0 := denBound_ne_zero H hH
  have hlt : |ρ| < archBound H := lt_of_not_ge fun h => not_mortal_of_large ρ H hH h hm
  have hden : (ρ.den : ℚ) ≤ N := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  have hnum : |(ρ.num : ℚ)| ≤ archBound H * N := by
    rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
    exact mul_le_mul hlt.le hden (by positivity) ((abs_nonneg ρ).trans hlt.le)
  have hM : |(ρ.num : ℚ)| ≤ M := hnum.trans (Int.le_ceil _)
  rw [abs_le] at hM
  refine ⟨(ρ.num, ρ.den), ?_, Rat.num_div_den ρ⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
    Nat.mem_divisors]
  exact ⟨⟨by exact_mod_cast hM.1, by exact_mod_cast hM.2⟩, hdvd, hN⟩

end PairMortalityFinite
