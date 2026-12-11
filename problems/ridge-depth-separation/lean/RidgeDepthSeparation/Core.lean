import Mathlib
import RidgeDepthSeparation.Christoffel

set_option autoImplicit false

/-!
# The ridge inequality for polynomials
-/

namespace RidgeDepthSeparation

open MvPolynomial MeasureTheory

variable {d : ℕ}

/-- The inner product of two combinations of Rodrigues polynomials. -/
theorem ballInt_sum_tOp {β : ℕ → ℝ} (hβ : ∀ k, ∀ A B : MvPolynomial (Fin d) ℝ,
      A.IsHomogeneous (2 * k) → B.IsHomogeneous (2 * k) →
        ballInt (tOp (2 * k) A * tOp (2 * k) B) = β k * ballInt (A * B))
    {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℝ) (A B : ℕ → MvPolynomial (Fin d) ℝ)
    (hA : ∀ k ∈ s, (A k).IsHomogeneous (2 * k)) (hB : ∀ k ∈ t, (B k).IsHomogeneous (2 * k)) :
    ballInt ((∑ k ∈ s, f k • tOp (2 * k) (A k)) * ∑ l ∈ t, f l • tOp (2 * l) (B l)) =
      ∑ k ∈ s, f k ^ 2 * β k * ballInt (A k * B k) := by
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single_of_mem k (hst hk)]
  · rw [smul_mul_smul_comm, map_smul, hβ k _ _ (hA k hk) (hB k (hst hk)), smul_eq_mul]; ring
  · intro l hl hlk
    rw [smul_mul_smul_comm, map_smul,
      ballInt_tOp_mul_of_ne (by omega) (hA k hk) (hB l hl), smul_zero]

/-- The ridge inequality for polynomials, in terms of the functional `ballInt`. -/
theorem ridge_ballInt (hd : 1 ≤ d) (m : ℕ) {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d))
    (p : Polynomial ℝ) (g : Fin r → Polynomial ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (h : ∀ q : Polynomial ℝ, q.degree < m → A₀ ≤ ballInt
      (Polynomial.aeval (rsq d) (p - q) * Polynomial.aeval (rsq d) (p - q))) :
    (1 - r / (d + m - 1).choose m : ℝ) * A₀ ≤ ballInt
      ((Polynomial.aeval (rsq d) p - ∑ j, Polynomial.aeval (lin (w j).ofLp) (g j)) *
        (Polynomial.aeval (rsq d) p - ∑ j, Polynomial.aeval (lin (w j).ofLp) (g j))) := by
  obtain ⟨Q, κ, s, hQ, hQw, hQ0, hQκ, hQI, hs, hκ⟩ := exists_christoffel hd m w
  choose β hβ0 hβ using fun k => exists_ballInt_tOp d (2 * k)
  set N := (d + m - 1).choose m with hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Nat.choose_pos (by omega)
    exact_mod_cast this
  set R := ∑ j, Polynomial.aeval (lin (w j).ofLp) (g j)
  set P := Polynomial.aeval (rsq d) p - R with hP
  set Y := ballInt (P * P)
  have hY : 0 ≤ Y := ballInt_mul_self_nonneg P
  have hsN : (N : ℝ) - r ≤ s := by
    have : (N : ℝ) ≤ s + r := by exact_mod_cast hs
    linarith
  suffices hmain : (s : ℝ) * A₀ ≤ N * Y by
    rw [one_sub_div hNpos.ne', div_mul_eq_mul_div, div_le_iff₀ hNpos]
    nlinarith
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · rw [hs0]; simp only [Nat.cast_zero, zero_mul]; positivity
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  rcases hA₀.eq_or_lt with hA0 | hA0
  · rw [← hA0, mul_zero]; positivity
  -- expansion of the radial polynomial
  set M := m + (p.natDegree + 1) with hM
  obtain ⟨f, hf⟩ := exists_radPoly_expansion hd M p
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega)))
  set T := Finset.Ico m M with hT
  have hTM : T ⊆ Finset.range M := fun k hk => by
    rw [hT, Finset.mem_Ico] at hk; exact Finset.mem_range.2 hk.2
  have hTm : ∀ k ∈ T, m ≤ k := fun k hk => by
    rw [hT, Finset.mem_Ico] at hk; exact hk.1
  set G : ℕ → MvPolynomial (Fin d) ℝ := fun k => rsq d ^ k
  set K : ℕ → MvPolynomial (Fin d) ℝ := fun k => Q * rsq d ^ (k - m)
  have hG : ∀ k, (G k).IsHomogeneous (2 * k) := rsq_pow_isHomogeneous
  have hK : ∀ k ∈ T, (K k).IsHomogeneous (2 * k) := fun k hk => by
    have h1 := hQ.mul (rsq_pow_isHomogeneous (d := d) (k - m))
    have h2 : 2 * m + 2 * (k - m) = 2 * k := by have := hTm k hk; omega
    rwa [h2] at h1
  set H := ∑ k ∈ T, f k • tOp (2 * k) (K k) with hH
  have hF : Polynomial.aeval (rsq d) p =
      ∑ k ∈ Finset.range M, f k • tOp (2 * k) (G k) := by
    conv_lhs => rw [hf]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, ← tOp_rsq_pow]
  -- the common factor
  set μ : ℕ → ℝ := fun k => (d + 4 * m : ℝ) / (d + 4 * k)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ0 : ∀ k, 0 < μ k := fun k => by positivity
  have hμ : ∀ k ∈ T, ∀ B : MvPolynomial (Fin d) ℝ, B.IsHomogeneous (4 * m) →
      ballInt (rsq d ^ (2 * (k - m)) * B) = μ k * ballInt B := by
    intro k hk B hB
    have h1 := ballInt_rsq_pow_mul hB (2 * (k - m))
    have h2 : ((k - m : ℕ) : ℝ) = k - m := by rw [Nat.cast_sub (hTm k hk)]
    push_cast at h1
    rw [h2] at h1
    have h3 : (d + 4 * k : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff h3]
    linarith
  set S := ∑ k ∈ T, f k ^ 2 * β k * μ k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by have := hβ0 k; have := hμ0 k; positivity
  set a := ballInt (Q * rsq d ^ m)
  set q₂ := ballInt (Q * Q)
  set c := ballInt (rsq d ^ m * rsq d ^ m)
  have hdeg1 : (Q * rsq d ^ m).IsHomogeneous (4 * m) := by
    have := hQ.mul (rsq_pow_isHomogeneous (d := d) m)
    rwa [← two_mul, ← mul_assoc] at this
  have hdeg2 : (Q * Q).IsHomogeneous (4 * m) := by
    have := hQ.mul hQ
    rwa [← two_mul, ← mul_assoc] at this
  have hdeg3 : (rsq d ^ m * rsq d ^ m).IsHomogeneous (4 * m) := by
    have := (rsq_pow_isHomogeneous (d := d) m).mul (rsq_pow_isHomogeneous (d := d) m)
    rwa [← two_mul, ← mul_assoc] at this
  have hHF : ballInt (H * Polynomial.aeval (rsq d) p) = a * S := by
    rw [hF, hH, ballInt_sum_tOp hβ hTM f K G hK fun k _ => hG k, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 : K k * G k = rsq d ^ (2 * (k - m)) * (Q * rsq d ^ m) := by
      obtain ⟨e, rfl⟩ := exists_add_of_le (hTm k hk)
      simp only [K, G, Nat.add_sub_cancel_left]; ring
    rw [h1, hμ k hk _ hdeg1]; ring
  have hHH : ballInt (H * H) = q₂ * S := by
    rw [hH, ballInt_sum_tOp hβ subset_rfl f K K hK hK, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 : K k * K k = rsq d ^ (2 * (k - m)) * (Q * Q) := by
      simp only [K]; ring
    rw [h1, hμ k hk _ hdeg2]; ring
  have hHR : ballInt (H * R) = 0 := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hH, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [smul_mul_assoc, map_smul, ballInt_tOp_mul_ridge hQ (hK k hk) (hQw j), smul_zero]
  have hcS : A₀ ≤ c * S := by
    set q := ∑ k ∈ Finset.range m, f k • radPoly d k with hq
    have hqd : q.degree < m := by
      rw [← Polynomial.mem_degreeLT]
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLT]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      rw [natDegree_radPoly hd]
      exact_mod_cast Finset.mem_range.1 hk
    refine (h q hqd).trans (le_of_eq ?_)
    have h1 : Polynomial.aeval (rsq d) (p - q) = ∑ k ∈ T, f k • tOp (2 * k) (G k) := by
      have h2 : p - q = ∑ k ∈ T, f k • radPoly d k := by
        rw [sub_eq_iff_eq_add', hq, hT, Finset.sum_range_add_sum_Ico _ (by omega)]
        exact hf
      rw [h2, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, ← tOp_rsq_pow]
    rw [h1, ballInt_sum_tOp hβ subset_rfl f G G (fun k _ => hG k) (fun k _ => hG k), hS,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 : G k * G k = rsq d ^ (2 * (k - m)) * (rsq d ^ m * rsq d ^ m) := by
      obtain ⟨e, rfl⟩ := exists_add_of_le (hTm k hk)
      simp only [G, Nat.add_sub_cancel_left]; ring
    rw [h1, hμ k hk _ hdeg3]; ring
  -- the Cauchy–Schwarz inequality against `H`
  have hCS : (a * S) ^ 2 ≤ q₂ * S * Y := by
    have h1 := ballInt_mul_sq_le H P
    rwa [hHH, hP, mul_sub, map_sub, hHF, hHR, sub_zero] at h1
  -- the constants
  set lam : ℝ := (d + 2 * m) / (d + 4 * m)
  have hlam : 0 < lam := by positivity
  have h4 : (d + 4 * m : ℝ) ≠ 0 := by positivity
  have ha : a = lam * s := by
    have h1 := ballInt_rsq_pow_mul hQ m
    rw [hQI, mul_comm (rsq d ^ m)] at h1
    rw [div_mul_eq_mul_div, eq_div_iff h4]
    push_cast at h1
    linarith
  have hc : c = lam * ballInt (rsq d ^ m) := by
    have h1 := ballInt_rsq_pow_mul (rsq_pow_isHomogeneous (d := d) m) m
    rw [div_mul_eq_mul_div, eq_div_iff h4]
    push_cast at h1
    linarith
  have hq₂ : q₂ ≤ κ * a := by
    have h1 : ballInt (Q * Q) ≤ ballInt (κ • (Q * rsq d ^ m)) := by
      refine ballInt_le_ballInt fun x _ => ?_
      rw [smul_eval, map_mul, map_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hQκ x) (hQ0 x)]
    rwa [map_smul, smul_eq_mul] at h1
  have hρ : 0 ≤ ballInt (rsq d ^ m) := ballInt_nonneg fun x _ => by
    rw [map_pow, eval_rsq]; positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hSpos : 0 < S := by
    refine hS0.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at hcS
    linarith
  have h5 : a * S ≤ κ * Y := by
    have h6 : (a * S) * (a * S) ≤ (a * S) * (κ * Y) := by
      have h7 : q₂ * (S * Y) ≤ κ * a * (S * Y) :=
        mul_le_mul_of_nonneg_right hq₂ (mul_nonneg hS0 hY)
      nlinarith
    exact le_of_mul_le_mul_left h6 (mul_pos ha0 hSpos)
  have h8 := mul_le_mul_of_nonneg_right h5 hρ
  have h9 : a * S * ballInt (rsq d ^ m) = s * (c * S) := by rw [ha, hc]; ring
  have h10 : κ * Y * ballInt (rsq d ^ m) = N * Y := by rw [← hκ]; ring
  rw [h9, h10] at h8
  exact (mul_le_mul_of_nonneg_left hcS hs0'.le).trans h8

theorem eval_aeval_rsq (p : Polynomial ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eval x.ofLp (Polynomial.aeval (rsq d) p) = p.eval (‖x‖ ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, eval_rsq, Polynomial.eval_monomial]
    simp [MvPolynomial.algebraMap_eq]

theorem eval_aeval_lin (p : Polynomial ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    eval x.ofLp (Polynomial.aeval (lin w.ofLp) p) = p.eval (inner ℝ w x) := by
  have h : eval x.ofLp (lin w.ofLp) = inner ℝ w x := by
    rw [eval_lin, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, h, Polynomial.eval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- The ridge inequality for polynomials: if a radial polynomial has squared distance at least `A₀`
from the radial polynomials of degree `< m` in `|x|²`, its squared distance from any sum of `r`
polynomial ridge functions is at least `(1 - r / N) A₀`, with `N` the dimension of the homogeneous
polynomials of degree `m`. -/
theorem ridge_polynomial (hd : 1 ≤ d) (m : ℕ) {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d))
    (p : Polynomial ℝ) (g : Fin r → Polynomial ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (h : ∀ q : Polynomial ℝ, q.degree < m → A₀ ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (p.eval (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) ^ 2) :
    (1 - r / (d + m - 1).choose m : ℝ) * A₀ ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (p.eval (‖x‖ ^ 2) - ∑ j, (g j).eval (inner ℝ (w j) x)) ^ 2 := by
  have h1 := ridge_ballInt hd m w p g hA₀ (fun q hq => by
    refine (h q hq).trans (le_of_eq ?_)
    rw [ballInt_apply]
    congr 1
    ext x
    rw [map_mul, eval_aeval_rsq, Polynomial.eval_sub, sq])
  refine h1.trans (le_of_eq ?_)
  rw [ballInt_apply]
  congr 1
  ext x
  rw [map_mul, map_sub, map_sum, eval_aeval_rsq, ← sq]
  simp only [eval_aeval_lin]

end RidgeDepthSeparation
