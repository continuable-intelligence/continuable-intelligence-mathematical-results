import Mathlib

set_option autoImplicit false

/-!
Lemma 3 of the note: for `f` with odd coefficients and `N = deg f + 1`, the auxiliary factor
`φ_S(x ^ (2N))` is congruent modulo `f` to `16 ^ (deg S)` times an integer polynomial.
-/

open Polynomial

namespace OddCoeffLehmer

/-- Odd coefficients: `(X - 1) f - (X ^ (n + 1) - 1)` has even coefficients. -/
theorem exists_two_mul_of_odd (f : ℤ[X]) (hf : ∀ i ≤ f.natDegree, Odd (f.coeff i)) :
    ∃ s : ℤ[X], (X : ℤ[X]) ^ (f.natDegree + 1) = 1 + (X - 1) * f - C 2 * s := by
  set n := f.natDegree
  have hev : ∀ k, (2 : ℤ) ∣ ((X - 1) * f - ((X : ℤ[X]) ^ (n + 1) - 1)).coeff k := by
    intro k
    rw [coeff_sub, sub_mul, coeff_sub, one_mul, coeff_sub, coeff_X_pow, coeff_one]
    rcases k with _ | k
    · rw [if_neg (by omega), if_pos rfl, mul_coeff_zero, coeff_X_zero, zero_mul]
      obtain ⟨a, ha⟩ := hf 0 (Nat.zero_le _)
      exact ⟨-a, by rw [ha]; ring⟩
    · rw [coeff_X_mul, if_neg (Nat.succ_ne_zero k)]
      by_cases hk : k + 1 ≤ n
      · obtain ⟨a, ha⟩ := hf k (by omega)
        obtain ⟨b, hb⟩ := hf (k + 1) hk
        rw [if_neg (by omega)]
        exact ⟨a - b, by rw [ha, hb]; ring⟩
      · have h0 : f.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        by_cases hkn : k = n
        · obtain ⟨a, ha⟩ := hf k (by omega)
          rw [if_pos (by omega), h0]
          exact ⟨a, by rw [ha]; ring⟩
        · have h0' : f.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [if_neg (by omega), h0, h0']
          simp
  obtain ⟨s, hs⟩ := (C_dvd_iff_dvd_coeff 2 _).mpr hev
  exact ⟨s, by rw [map_ofNat] at hs ⊢; linear_combination (-1 : ℤ[X]) * hs⟩

/-- The auxiliary factor attached to `S ∈ ℤ[t]`: the homogenization of `S` at
`((z - 1) ^ 2, -16 z)`, i.e. `φ_S(z) = Σ_{i ≤ m} S_i (z - 1) ^ (2 i) (-16 z) ^ (m - i)`. -/
noncomputable def phi (S : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (S.natDegree + 1),
    C (S.coeff i) * (X - 1) ^ (2 * i) * (C (-16) * X) ^ (S.natDegree - i)

theorem aeval_phi {A : Type*} [CommRing A] (S : ℤ[X]) (z : A) :
    aeval z (phi S) = ∑ i ∈ Finset.range (S.natDegree + 1),
      (S.coeff i : A) * (z - 1) ^ (2 * i) * (-16 * z) ^ (S.natDegree - i) := by
  simp [phi, map_sum, map_ofNat]

/-- Lemma 3(b) for one factor: modulo `f`, `φ_S(x ^ (2N))` is `16 ^ m` times an integer
polynomial. -/
theorem phi_expand_congr (f : ℤ[X]) (hf : ∀ i ≤ f.natDegree, Odd (f.coeff i)) (S : ℤ[X]) :
    ∃ H : ℤ[X], f ∣ expand ℤ (2 * (f.natDegree + 1)) (phi S) - C (16 ^ S.natDegree) * H := by
  obtain ⟨s, hs⟩ := exists_two_mul_of_odd f hf
  set N := f.natDegree + 1
  set m := S.natDegree
  set Z : ℤ[X] := X ^ (2 * N)
  let u : ℤ[X] := s * (1 - s)
  refine ⟨∑ i ∈ Finset.range (m + 1), C (S.coeff i) * u ^ (2 * i) * (-Z) ^ (m - i), ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  set π := Ideal.Quotient.mk (Ideal.span {f})
  have hπf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hy : π (X ^ N) = 1 - 2 * π s := by
    rw [hs]; simp [map_sub, map_add, map_mul, hπf, map_ofNat]
  have hZ : π Z - 1 = -4 * (π s * (1 - π s)) := by
    have : π Z = π (X ^ N) ^ 2 := by rw [← map_pow, ← pow_mul, mul_comm]
    rw [this, hy]; ring
  have hexp : π (expand ℤ (2 * N) (phi S)) = aeval (π Z) (phi S) := by
    rw [coe_expand, Polynomial.hom_eval₂, aeval_def]
    congr 1
  rw [map_sub, hexp]
  erw [aeval_phi]
  rw [map_mul, map_sum]
  rw [sub_eq_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hZ]
  simp only [u, map_mul, map_sub, map_one, map_pow, map_ofNat, map_neg]
  have hc : π (C (S.coeff i)) = (S.coeff i : ℤ[X] ⧸ Ideal.span {f}) := by
    rw [← map_intCast π]
    congr 1
  rw [hc, show S.natDegree = m from rfl, show -16 * π Z = 16 * (-π Z) by ring,
    show ((16 : ℤ[X] ⧸ Ideal.span {f}) ^ m) = 16 ^ i * 16 ^ (m - i) by
      rw [← pow_add, Nat.add_sub_cancel' him], mul_pow, mul_pow (16 : ℤ[X] ⧸ Ideal.span {f}),
    pow_mul, show ((-4 : ℤ[X] ⧸ Ideal.span {f}) ^ 2) = 16 by norm_num]
  ring

end OddCoeffLehmer
