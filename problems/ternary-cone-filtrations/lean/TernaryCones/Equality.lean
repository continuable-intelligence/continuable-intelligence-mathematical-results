import TernaryCones.Chart
import TernaryCones.TwoByTwo

set_option autoImplicit false

/-!
# The cones that coincide with the sums of squares
-/

namespace TernaryCones

open Polynomial

variable {d : ℕ}

/-- The degrees of the summands of a sum of squares. -/
theorem natDegree_le_of_sum_sq {s : ℕ} (a : Fin s → ℝ[X]) {A : ℝ[X]} (hA : A = ∑ k, a k ^ 2)
    {E : ℕ} (h : ∀ n, 2 * E < n → A.coeff n = 0) (k : Fin s) : (a k).natDegree ≤ E := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  refine (coeff_of_sq_le (P := a k) (Q := A) (fun τ _ => ?_) E h).1 n hn
  rw [hA, eval_finsetSum]
  have := Finset.single_le_sum (f := fun k => ((a k) ^ 2).eval τ)
    (fun k _ => by rw [eval_pow]; exact sq_nonneg _) (Finset.mem_univ k)
  simpa using this

/-- The form of degree `d` with the rows `a` and `c`. -/
noncomputable def twoRows (d : ℕ) (a c : ℝ[X]) : MvPolynomial (Fin 3) ℝ :=
  ∑ i ∈ Finset.range (d + 1), MvPolynomial.monomial (mon (d - i) i 0) (a.coeff i) +
    ∑ i ∈ Finset.range d, MvPolynomial.monomial (mon (d - 1 - i) i 1) (c.coeff i)

theorem twoRows_isHomogeneous (d : ℕ) (a c : ℝ[X]) : (twoRows d a c).IsHomogeneous d := by
  refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_)
  · rw [Finset.mem_range] at hi
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [degree_mon]
    omega
  · rw [Finset.mem_range] at hi
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [degree_mon]
    omega

theorem chart_twoRows {d : ℕ} {a c : ℝ[X]} (ha : a.natDegree ≤ d) (hc : c = 0 ∨ c.natDegree < d) :
    chart (twoRows d a c) = C a + C c * X := by
  have h1 : a = ∑ i ∈ Finset.range (d + 1), C (a.coeff i) * X ^ i :=
    a.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha)
  have h2 : c = ∑ i ∈ Finset.range d, C (c.coeff i) * X ^ i := by
    rcases hc with rfl | hc
    · simp
    · exact c.as_sum_range_C_mul_X_pow' hc
  rw [twoRows, map_add, map_sum, map_sum]
  congr 1
  · conv_rhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [chart_monomial]; simp
  · conv_rhs => rw [h2]
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [chart_monomial]; simp

/-- If the exponent of the last variable is at most one on `M`, the cone consists of sums of
squares. -/
theorem cone_eq_sumsOfSquares {M : Set (Exponent d)} (hM : ∀ α ∈ M, α.1 2 ≤ 1) :
    cone M = sumsOfSquares d := by
  refine Set.Subset.antisymm ?_ (sumsOfSquares_subset M)
  intro f hf
  obtain ⟨s, h, A, hh, hA, hpos, rfl⟩ := exists_decomposition hf
  have hg : (gram A).IsHomogeneous (2 * d) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun β _ => ?_
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [map_add, degree_exponent, degree_exponent, two_mul]
  have hrow : ∀ b, 2 < b → (chart (gram A)).coeff b = 0 := by
    intro b hb
    ext a
    rw [coeff_zero]
    by_cases hab : a + b ≤ 2 * d
    · rw [coeff_chart hg hab]
      refine coeff_gram_eq_zero hA fun α hα β hβ e => ?_
      have h1 := DFunLike.congr_fun e 2
      rw [mon_two, Finsupp.add_apply] at h1
      have := hM α hα
      have := hM β hβ
      omega
    · exact coeff_chart_eq_zero hg (by omega)
  have hform : chart (gram A) = C ((chart (gram A)).coeff 2) * X ^ 2 +
      C ((chart (gram A)).coeff 1) * X + C ((chart (gram A)).coeff 0) := by
    ext1 n
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [hrow _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  have hsos : IsSOS ((chart (gram A)).coeff 0) ((chart (gram A)).coeff 1)
      ((chart (gram A)).coeff 2) := by
    refine isSOS_of_forall_nonneg fun y t => ?_
    have h1 := hpos ![1, y, t]
    rw [← evalEval_chart, hform] at h1
    refine h1.trans (le_of_eq ?_)
    simp [evalEval]
    ring
  obtain ⟨s', a, c, e0, e1, e2⟩ := hsos
  have hdega : ∀ k, (a k).natDegree ≤ d := natDegree_le_of_sum_sq a e0 fun n hn =>
    coeff_chart_eq_zero hg (by omega)
  have hdegc : ∀ k, c k = 0 ∨ (c k).natDegree < d := by
    intro k
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · left
      have h1 : (chart (gram A)).coeff 2 = 0 := by
        ext n
        rw [coeff_chart_eq_zero hg (by omega), coeff_zero]
      refine Polynomial.funext fun y => ?_
      rw [h1] at e2
      have h2 := congrArg (Polynomial.eval y) e2
      rw [eval_zero, eval_finsetSum] at h2
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
        rw [eval_pow]; exact sq_nonneg _).1 h2.symm k (Finset.mem_univ k)
      rw [eval_pow] at h3
      simpa using h3
    · right
      have := natDegree_le_of_sum_sq c e2 (E := d - 1) (fun n hn =>
        coeff_chart_eq_zero hg (by omega)) k
      omega
  have hgsum : gram A = ∑ k, twoRows d (a k) (c k) ^ 2 := by
    refine chart_injective hg (MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
      rw [mul_comm]
      exact (twoRows_isHomogeneous d (a k) (c k)).pow 2) ?_
    rw [hform, e0, e1, e2, map_sum]
    simp only [map_pow, chart_twoRows (hdega _) (hdegc _), map_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_ofNat]
    ring
  refine ⟨s + s', Fin.append h fun k => twoRows d (a k) (c k), fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
      exact hh i
    · rw [Fin.append_right]
      exact twoRows_isHomogeneous _ _ _
  · rw [hgsum]
    simp [Fin.sum_univ_add]

end TernaryCones
