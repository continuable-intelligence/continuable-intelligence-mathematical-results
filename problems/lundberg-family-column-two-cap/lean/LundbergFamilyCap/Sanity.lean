import LundbergFamilyCap.Statement
import HarmonicValenceTwo.Lines

set_option autoImplicit false

/-!
# Sanity of the statement

* `capValue_of_mod_four_eq_zero`, `capValue_of_mod_four_eq_two`: the cap is `3n` for
  `n ≡ 0 (mod 4)` and `3n + 2` for `n ≡ 2 (mod 4)`; `capValue_le_descartes`: it lies below the
  Descartes ceiling `n(m + 2) = 4n` of the source (Sec. 4.1), so that ceiling does not decide the
  statement.
* `natDegree_familyQ`, `natDegree_familyP`, `familyValence`: a member with `ε ≠ 0`, `α ≠ 0`,
  `n ≥ 3` is a pair `(p, q)` of degrees `(n, 2)` of the source's `N(n, 2)`, so its zero count is a
  value admitted by `HarmonicValenceTwo.ValenceAtLeast n 2`.
* `hyp_telescope`: all hypotheses of `Statement` hold together (`n = 4`, `ε = 1`, the quadratic
  `q = (w²/4)z² + wz + 1/2`, `w = exp(iπ/32)`, of our formalization of `N(n, 2) ≥ 3n`, whose zero
  set is finite by `HarmonicValenceTwo.zeroSet_eq`).
* `statement_not_slopeAboveThree`: the no-object excludes the yes-object.
* Degenerate objects: `zeroSet_eps_zero_infinite` (`ε = 0`: `z² + conj(z²)` vanishes on the line
  `ℝ(1 + i)`, so the finiteness clause is not void and `ε ≠ 0` is needed for the degree `n`);
  `natDegree_familyQ_alpha_zero` (`α = 0` leaves the column `m = 2`).
-/

namespace LundbergFamilyCap

open Polynomial ComplexConjugate

theorem capValue_of_mod_four_eq_zero (n : ℕ) (hn : 1 ≤ n) (h : n % 4 = 0) : capValue n = 3 * n := by
  unfold capValue HarmonicValenceTwo.wilmshurst
  rw [if_neg (by omega)]
  omega

theorem capValue_of_mod_four_eq_two (n : ℕ) (h : n % 4 = 2) : capValue n = 3 * n + 2 := by
  unfold capValue HarmonicValenceTwo.wilmshurst
  rw [if_pos h]
  omega

theorem capValue_le_descartes (n : ℕ) (hn : 3 ≤ n) : capValue n ≤ n * (2 + 2) := by
  unfold capValue HarmonicValenceTwo.wilmshurst
  split_ifs <;> omega

theorem natDegree_familyQ_le (α β γ : ℂ) : (familyQ α β γ).natDegree ≤ 2 := by
  unfold familyQ
  compute_degree

theorem natDegree_familyQ (α β γ : ℂ) (hα : α ≠ 0) : (familyQ α β γ).natDegree = 2 :=
  natDegree_quadratic hα

theorem natDegree_familyP (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0) (α β γ : ℂ) :
    (familyP n ε α β γ).natDegree = n := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  unfold familyP
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow n _ hε']
  rw [natDegree_C_mul_X_pow n _ hε']
  have := natDegree_familyQ_le α β γ
  omega

theorem familyValence (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (α β γ : ℂ) (hε : ε ≠ 0) (hα : α ≠ 0)
    (hfin : (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite) :
    HarmonicValenceTwo.ValenceAtLeast n 2
      (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard :=
  ⟨_, _, natDegree_familyP n hn ε hε α β γ, natDegree_familyQ α β γ hα, hfin, le_rfl⟩

theorem familyP_eq_pPoly (n : ℕ) (ε : ℝ) :
    familyP n ε (HarmonicValenceTwo.rot n ^ 2 / 4) (HarmonicValenceTwo.rot n) (1 / 2) =
      HarmonicValenceTwo.pPoly n ε := rfl

theorem familyQ_eq_qPoly (n : ℕ) :
    familyQ (HarmonicValenceTwo.rot n ^ 2 / 4) (HarmonicValenceTwo.rot n) (1 / 2) =
      HarmonicValenceTwo.qPoly n := rfl

theorem hyp_telescope : ∃ n : ℕ, ∃ (_ : 3 ≤ n), ∃ (_ : n % 2 = 0), ∃ ε : ℝ, ∃ α : ℂ, ∃ β : ℂ,
    ∃ γ : ℂ, ∃ (_ : ε ≠ 0), ∃ (_ : α ≠ 0),
      ∃ (_ : (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite), True := by
  refine ⟨4, by norm_num, by norm_num, 1, HarmonicValenceTwo.rot 4 ^ 2 / 4,
    HarmonicValenceTwo.rot 4, 1 / 2, one_ne_zero,
    div_ne_zero (pow_ne_zero 2 (HarmonicValenceTwo.rot_ne_zero 4)) (by norm_num), ?_, trivial⟩
  rw [familyP_eq_pPoly, familyQ_eq_qPoly,
    HarmonicValenceTwo.zeroSet_eq 4 (by norm_num) 1 one_ne_zero]
  exact Finset.finite_toSet _

theorem statement_not_slopeAboveThree : Statement → ¬ SlopeAboveThree := by
  rintro hS ⟨δ, hδ, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / δ)
  obtain ⟨n, hNn, h3, h2, ε, α, β, γ, hε, hα, hfin, hk⟩ := h N
  have hcap := hS n h3 h2 ε α β γ hε hα hfin
  have hc : capValue n ≤ 3 * n + 2 := by
    unfold capValue HarmonicValenceTwo.wilmshurst
    split_ifs <;> omega
  have hle : ((HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard : ℝ) ≤
      3 * (n : ℝ) + 2 := by
    exact_mod_cast hcap.trans hc
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have h1 : 3 < δ * N := by
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have h4 : δ * N ≤ δ * n := mul_le_mul_of_nonneg_left hnN hδ.le
  nlinarith

theorem zeroSet_eps_zero_infinite (n : ℕ) :
    (HarmonicValenceTwo.zeroSet (familyP n 0 1 0 0) (familyQ 1 0 0)).Infinite := by
  have hw : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hmem : ∀ t : ℝ, (t : ℂ) * (1 + Complex.I) ∈
      HarmonicValenceTwo.zeroSet (familyP n 0 1 0 0) (familyQ 1 0 0) := by
    intro t
    simp only [HarmonicValenceTwo.zeroSet, Set.mem_ofPred_eq, familyP, familyQ, eval_add, eval_mul,
      eval_C, eval_pow, eval_X, Complex.ofReal_zero, zero_mul, zero_add, one_mul, add_zero]
    apply Complex.ext <;> simp [sq]
  exact Set.infinite_of_injective_forall_mem
    (fun s t hst => Complex.ofReal_injective (mul_right_cancel₀ hw hst)) hmem

theorem natDegree_familyQ_alpha_zero (β γ : ℂ) : (familyQ 0 β γ).natDegree ≠ 2 := by
  have : (familyQ 0 β γ).natDegree ≤ 1 := by
    unfold familyQ
    simp only [map_zero, zero_mul, zero_add]
    exact natDegree_linear_le
  omega

end LundbergFamilyCap
