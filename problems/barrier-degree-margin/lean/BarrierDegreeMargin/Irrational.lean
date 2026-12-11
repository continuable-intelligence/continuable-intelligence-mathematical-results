import BarrierDegreeMargin.Flow
import BarrierDegreeMargin.Asymptotics

set_option autoImplicit false

/-!
# Irrational and rational `lam`
-/

namespace BarrierDegreeMargin

open Real MvPolynomial Filter Topology

theorem exists_gap {lam : ℝ} (hirr : Irrational lam) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j : ℤ, |i| ≤ d → |j| ≤ d → (i, j) ≠ (0, 0) → η ≤ |i + lam * j| := by
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ (Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d),
      x ≠ (0, 0) → η ≤ |x.1 + lam * x.2| := by
    rw [Filter.eventually_all_finset]
    rintro ⟨i, j⟩ _
    by_cases h : (i, j) = ((0, 0) : ℤ × ℤ)
    · exact Eventually.of_forall fun η hη => absurd h hη
    · have hpos : 0 < |(i : ℝ) + lam * j| := by
        rw [abs_pos]
        intro h0
        rcases eq_or_ne j 0 with hj | hj
        · subst hj
          have : i = 0 := by simpa using h0
          exact h (by rw [this])
        · exact (hirr.mul_intCast hj) ⟨-(i : ℚ), by push_cast; linarith⟩
      filter_upwards [Ioc_mem_nhdsGT hpos] with η hη _ using hη.2
  obtain ⟨η, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨η, h2, fun i j hi hj hne => h1 (i, j) ?_ hne⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨abs_le.1 hi, abs_le.1 hj⟩

/-- For irrational `lam` a polynomial of degree at most `d` does not separate at small margins. -/
theorem not_separates_of_irrational {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hirr : Irrational lam) (d : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ B : MvPolynomial (Fin 2) ℝ, B.totalDegree ≤ d → ¬ Separates lam a δ (polyFun B) := by
  obtain ⟨η, hη, hgap⟩ := exists_gap hirr d
  set D := (d + 1) ^ 2 with hD
  set K : ℝ := D * max 1
    (2 / (log (1 / a) / D * exp (-(log (1 / a) / D * ((1 + lam) * d))) * η)) ^ D with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 / (d * (K + 1) + 1), by positivity, fun δ hδ hδ0 B hB hsep => ?_⟩
  obtain ⟨h1, h2⟩ := hsep.arc ha
  have hcard : B.support.card ≤ D :=
    (card_support_le B).trans (Nat.pow_le_pow_left (by omega) 2)
  have hT : ∀ m ∈ B.support, expo lam m ≤ (1 + lam) * d := by
    intro m hm
    have h := add_le_totalDegree hm
    have e0 : (m 0 : ℝ) ≤ d := by exact_mod_cast (by omega : m 0 ≤ d)
    have e1 : (m 1 : ℝ) ≤ d := by exact_mod_cast (by omega : m 1 ≤ d)
    unfold expo
    nlinarith
  have key := one_le_of_separation hl.le ha ha1 hδ B h1 h2 (D := D) (by positivity) hcard hT hη ?_
  · have hq : (1 + δ) ^ B.totalDegree ≤ (1 + δ) ^ d := pow_le_pow_right₀ (by linarith) hB
    have h3 : 1 ≤ d * (K + 1) * δ :=
      one_le_degree_mul hK0 (key.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)) hδ
    rw [lt_div_iff₀ (by positivity)] at hδ0
    nlinarith
  · intro m hm m' hm' hne
    have h := add_le_totalDegree hm
    have h' := add_le_totalDegree hm'
    have e : expo lam m - expo lam m' =
        (((m 0 : ℤ) - m' 0 : ℤ) : ℝ) + lam * (((m 1 : ℤ) - m' 1 : ℤ) : ℝ) := by
      unfold expo; push_cast; ring
    rw [e]
    refine hgap _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) fun h0 => ?_
    rw [Prod.mk.injEq] at h0
    apply hne
    ext i
    fin_cases i
    · change m 0 = m' 0
      omega
    · change m 1 = m' 1
      omega

/-- The barrier for a rational exponent. -/
theorem rational_isBarrier {lam a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : lam = p / q) :
    IsBarrier lam a δ p (X 1 ^ q - C ((1 + δ / 2) ^ q) * X 0 ^ p) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : lam * q = p := by rw [hpq]; field_simp
  have hval : ∀ x y : ℝ, polyFun (X 1 ^ q - C ((1 + δ / 2) ^ q) * X 0 ^ p) (x, y) =
      y ^ q - (1 + δ / 2) ^ q * x ^ p := by
    intro x y
    simp [polyFun]
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, one_pow, one_pow, mul_one]
    linarith [one_le_pow₀ (n := q) (by linarith : (1 : ℝ) ≤ 1 + δ / 2)]
  · rintro ⟨x, y⟩ ⟨hx, hx1, hy⟩
    simp only at hx hx1 hy
    have hx0 : 0 < x := ha.trans_le hx
    have e : (x ^ lam) ^ q = x ^ p := by
      rw [← rpow_natCast (x ^ lam) q, ← rpow_mul hx0.le, hlq, rpow_natCast]
    rw [hval, hy, mul_pow, e, ← sub_mul]
    refine mul_pos (sub_pos.2 ?_) (pow_pos hx0 p)
    exact pow_lt_pow_left₀ (by linarith) (by linarith) hq.ne'
  · rintro ⟨x, y⟩ _
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have e0 : polyFun (pderiv 0 (X 1 ^ (q + 1) - C ((1 + δ / 2) ^ (q + 1)) * X 0 ^ (p + 1)))
        (x, y) = -((1 + δ / 2) ^ (q + 1) * ((p + 1) * x ^ p)) := by
      simp [polyFun, Derivation.leibniz_pow]
    have e1 : polyFun (pderiv 1 (X 1 ^ (q + 1) - C ((1 + δ / 2) ^ (q + 1)) * X 0 ^ (p + 1)))
        (x, y) = (q + 1) * y ^ q := by
      simp [polyFun, Derivation.leibniz_pow]
    rw [lieDerivative, e0, e1, hval]
    apply le_of_eq
    push_cast at hlq ⊢
    linear_combination (-(y ^ (q + 1))) * hlq

end BarrierDegreeMargin
