import BarrierDegreeMargin.Statement
import BarrierDegreeMargin.Interpolation

set_option autoImplicit false

/-!
# Lower bounds for the degree of a separating polynomial

On the trajectory a polynomial is an exponential sum with exponents `i + lam * j`. Its values on the
arc are at most `((1 + δ) ^ d - 1) * ∑ |coefficients|` in absolute value, while the interpolation
bound estimates the coefficients by the values.
-/

namespace BarrierDegreeMargin

open Real MvPolynomial

/-- The exponent of a monomial along the trajectory. -/
def expo (lam : ℝ) (m : Fin 2 →₀ ℕ) : ℝ := m 0 + lam * m 1

theorem expo_nonneg {lam : ℝ} (hl : 0 ≤ lam) (m : Fin 2 →₀ ℕ) : 0 ≤ expo lam m := by
  unfold expo; positivity

theorem polyFun_arc (B : MvPolynomial (Fin 2) ℝ) (lam s : ℝ) {x : ℝ} (hx : 0 < x) :
    polyFun B (x, s * x ^ lam) =
      ∑ m ∈ B.support, B.coeff m * s ^ (m 1) * x ^ expo lam m := by
  unfold polyFun
  rw [eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two, expo, rpow_add hx, rpow_natCast, rpow_mul hx.le, rpow_natCast]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  ring

theorem add_le_totalDegree {B : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ} (hm : m ∈ B.support) :
    m 0 + m 1 ≤ B.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem card_support_le (B : MvPolynomial (Fin 2) ℝ) :
    B.support.card ≤ (B.totalDegree + 1) ^ 2 := by
  have h : B.support.card ≤
      (Finset.range (B.totalDegree + 1) ×ˢ Finset.range (B.totalDegree + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) ?_ ?_
    · intro m hm
      have := add_le_totalDegree hm
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    · intro m _ m' _ h
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
  rwa [Finset.card_product, Finset.card_range, ← sq] at h

theorem mem_trajectory {lam x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (x, x ^ lam) ∈ trajectory lam := by
  refine ⟨-log x, by linarith [log_nonpos hx.le hx1], ?_⟩
  rw [neg_neg, exp_log hx, rpow_def_of_pos hx]
  congr 2
  ring

theorem one_le_degree_mul {K δ : ℝ} {d : ℕ} (hK : 0 ≤ K)
    (h : 1 ≤ K * ((1 + δ) ^ d - 1)) (hδ : 0 < δ) : 1 ≤ d * (K + 1) * δ := by
  by_contra hc
  push Not at hc
  have h1 : (1 + δ) ^ d ≤ exp (d * δ) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp δ]) d
  have h2 : K + 1 ≤ K * exp (d * δ) := by nlinarith
  have h3 := one_sub_le_exp_neg (d * δ)
  have h4 : exp (d * δ) * exp (-(d * δ)) = 1 := by rw [← exp_add]; simp
  have h5 : (K + 1) * exp (-(d * δ)) ≤ K := by
    have := mul_le_mul_of_nonneg_right h2 (exp_pos (-(d * δ))).le
    rwa [mul_assoc, h4, mul_one] at this
  nlinarith

/-- The inequality behind all lower bounds: `T` bounds the exponents, `η` is their separation. -/
theorem one_le_of_separation {lam a δ : ℝ} (hl : 0 ≤ lam) (ha : 0 < a) (ha1 : a < 1) (hδ : 0 < δ)
    (B : MvPolynomial (Fin 2) ℝ)
    (h1 : ∀ x, a ≤ x → x ≤ 1 → polyFun B (x, x ^ lam) ≤ 0)
    (h2 : ∀ x, a ≤ x → x ≤ 1 → 0 < polyFun B (x, (1 + δ) * x ^ lam))
    {D : ℕ} (hD : 0 < D) (hcard : B.support.card ≤ D) {T η : ℝ}
    (hT : ∀ m ∈ B.support, expo lam m ≤ T) (hη : 0 < η)
    (hgap : ∀ m ∈ B.support, ∀ m' ∈ B.support, m ≠ m' → η ≤ |expo lam m - expo lam m'|) :
    1 ≤ D * max 1 (2 / (log (1 / a) / D * exp (-(log (1 / a) / D * T)) * η)) ^ D *
      ((1 + δ) ^ B.totalDegree - 1) := by
  classical
  set d := B.totalDegree
  set A := log (1 / a) with hA
  set τ := A / D with hτ
  set γ := τ * exp (-(τ * T)) * η with hγdef
  set G := max 1 (2 / γ) with hG
  set S := ∑ m ∈ B.support, |B.coeff m| with hS
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hApos : 0 < A := log_pos (by rw [lt_div_iff₀ ha]; linarith)
  have hτpos : 0 < τ := div_pos hApos hDr
  have hγ : 0 < γ := by positivity
  have haA : exp (-A) = a := by rw [hA, log_div one_ne_zero ha.ne', log_one]; simp [exp_log ha]
  have hq : 0 ≤ (1 + δ) ^ d - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
  -- the values on the arc
  have hval : ∀ x, a ≤ x → x ≤ 1 → |polyFun B (x, x ^ lam)| ≤ ((1 + δ) ^ d - 1) * S := by
    intro x hx hx1
    have hx0 : 0 < x := ha.trans_le hx
    have hd : polyFun B (x, (1 + δ) * x ^ lam) - polyFun B (x, x ^ lam) ≤
        ((1 + δ) ^ d - 1) * S := by
      have e1 := polyFun_arc B lam 1 hx0
      rw [one_mul] at e1
      rw [polyFun_arc B lam (1 + δ) hx0, e1, ← Finset.sum_sub_distrib, hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : m 1 ≤ d := by have := add_le_totalDegree hm; omega
      have p1 : (1 + δ) ^ m 1 ≤ (1 + δ) ^ d := pow_le_pow_right₀ (by linarith) hm1
      have p0 : 0 ≤ (1 + δ) ^ m 1 - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
      have px : x ^ expo lam m ≤ 1 := rpow_le_one hx0.le hx1 (expo_nonneg hl m)
      have px0 : 0 ≤ x ^ expo lam m := rpow_nonneg hx0.le _
      calc B.coeff m * (1 + δ) ^ m 1 * x ^ expo lam m - B.coeff m * 1 ^ m 1 * x ^ expo lam m
          = B.coeff m * (((1 + δ) ^ m 1 - 1) * x ^ expo lam m) := by rw [one_pow]; ring
        _ ≤ |B.coeff m| * (((1 + δ) ^ m 1 - 1) * x ^ expo lam m) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg p0 px0)
        _ ≤ |B.coeff m| * (((1 + δ) ^ d - 1) * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul (by linarith) px px0 hq
        _ = _ := by ring
    rw [abs_of_nonpos (h1 x hx hx1)]
    linarith [h2 x hx hx1]
  -- the values on the progression
  have hM : ∀ n < B.support.card,
      |∑ m ∈ B.support, B.coeff m * exp (-(τ * expo lam m)) ^ n| ≤ ((1 + δ) ^ d - 1) * S := by
    intro n hn
    have hnD : (n : ℝ) ≤ D := by exact_mod_cast (hn.le.trans hcard)
    have hnτ : n * τ ≤ A := by
      rw [hτ, mul_div_assoc', div_le_iff₀ hDr, mul_comm]
      exact mul_le_mul_of_nonneg_left hnD hApos.le
    have hxa : a ≤ exp (-(n * τ)) := by
      rw [← haA]; exact exp_le_exp.2 (by linarith)
    have hx1 : exp (-(n * τ)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ n * τ := by positivity
      linarith)
    have h := hval _ hxa hx1
    have e1 := polyFun_arc B lam 1 (exp_pos (-(n * τ)))
    rw [one_mul] at e1
    rw [e1] at h
    convert h using 3 with m hm
    rw [one_pow, mul_one, ← exp_mul, ← exp_nat_mul]
    congr 2
    ring
  have hcoef : ∀ m ∈ B.support, |B.coeff m| ≤ G ^ D * (((1 + δ) ^ d - 1) * S) := by
    intro m hm
    have hz : ∀ i ∈ B.support, |exp (-(τ * expo lam i))| ≤ 1 := by
      intro i _
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by linarith [mul_nonneg hτpos.le (expo_nonneg hl i)])
    have hg : ∀ i ∈ B.support, ∀ j ∈ B.support, i ≠ j →
        γ ≤ |exp (-(τ * expo lam i)) - exp (-(τ * expo lam j))| := by
      intro i hi j hj hij
      refine le_trans ?_ (exp_gap hτpos.le (hT i hi) (hT j hj))
      exact mul_le_mul_of_nonneg_left (hgap i hi j hj hij) (by positivity)
    refine (abs_coeff_le B.support (fun m => B.coeff m) (fun m => exp (-(τ * expo lam m))) _ γ hγ
      hz hM hg m hm).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hq (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    calc (2 / γ) ^ (B.support.card - 1) ≤ G ^ (B.support.card - 1) :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      _ ≤ G ^ D := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have hne : B.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hB : B = 0 := support_eq_empty.1 h0
    have := h2 1 ha1.le le_rfl
    rw [hB] at this
    simp [polyFun] at this
  have hSpos : 0 < S := Finset.sum_pos (fun m hm => abs_pos.2 (mem_support_iff.1 hm)) hne
  have hsum : S ≤ D * (G ^ D * (((1 + δ) ^ d - 1) * S)) := by
    calc S ≤ ∑ _m ∈ B.support, G ^ D * (((1 + δ) ^ d - 1) * S) := Finset.sum_le_sum hcoef
      _ = B.support.card * (G ^ D * (((1 + δ) ^ d - 1) * S)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
          have : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
          positivity
  have : 1 * S ≤ (D * G ^ D * ((1 + δ) ^ d - 1)) * S := by linarith
  exact le_of_mul_le_mul_right this hSpos

end BarrierDegreeMargin
