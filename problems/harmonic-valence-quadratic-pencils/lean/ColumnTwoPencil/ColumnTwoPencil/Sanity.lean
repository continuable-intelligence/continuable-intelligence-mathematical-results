import ColumnTwoPencil.Statement
import ColumnTwoPencil.Objects

set_option autoImplicit false

/-!
# Sanity of the statements

* Degrees. `natDegree_Tn`, `natDegree_qY`, `natDegree_member`: for `ε ≠ 0` and `n ≥ 3` the member
  `p = εT_n + q` has degree `n` and `q = (i/2) z²` has degree `2`, so the member is a pair of the
  source's `N(n, 2)`.
* The member. `eval_qY_add_conj`: `q + conj q = −2 Re z Im z`; `natCast_succ_mem_zeroSet`: the `n`
  roots `1, …, n` of `T_n` are zeros of `εT_n + q + conj q` for every `ε`.
* Bridges. `statement_of_explicitStatement`: the explicit member gives `Statement` (the
  existential built from the explicit form); `statement_imp_valenceAtLeast`: `Statement` is the
  lower bound `N(n, 2) ≥ 3n − 2 + 2⌊(n − 1)/2⌋` in the copied predicate of our formalization of
  `N(n, 2) ≥ 3n`.
* The full question. `statement_imp_slopeHalf`, `slopeHalf_imp_constructionBranch`,
  `statement_imp_constructionBranch`: the construction branch with the fixed `δ = 1/2`;
  `statement_slope`: every `δ < 1`, with one `q`; `statement_not_upperBranch`: `Statement`
  refutes the branch `N(n, 2) ≤ 3n + C`; `statement_exceeds_wilmshurst`: above Wilmshurst's value
  `3n` for every `n ≥ 5`.
* The candidate upper bound in the separated regime. `regimeCap_iff_not_regimeExcess`,
  `regimeSlopeAboveThree_imp_regimeExcess`, `explicitStatement_imp_regimeSlopeAboveThree`,
  `explicitStatement_imp_regimeExcess`, `explicitStatement_not_regimeCap`: the explicit member
  refutes the bound `3n + 2` of the separated regime.
* The count `3n − 2 + 2⌊(n − 1)/2⌋`. `count_odd`, `count_even` (`4n − 3`, `4n − 4`),
  `count_ge`, `count_values` (regression guards at fixed `n`), and agreement with the read upper
  bounds `n²` (Wilmshurst; `count_le_sq`, equality at `n = 3`) and `9n − 10` (Lundberg–Rosen–Zhang;
  `count_le_lrz`), and with the conjectured `5n − 4` (Lee–Lerario–Lundberg; `count_le_lll`).
* Satisfiability (the existential-prefix rule). `main_telescope` (`Statement` begins with `∃ q`,
  telescope `True`) and `statement_hyp_witness` (`q = qY` of degree `2` and `n = 3` with `3 ≤ n`);
  `explicit_telescope` (`n = 3`) and `explicit_inner_witness` (`ε = ε₀/2` with `0 < ε < ε₀`).
* Degenerate objects. `zeroSet_eps_zero_infinite`: for `ε = 0` the member is `q` itself and the
  zero set contains the real axis, so finiteness is a genuine clause and `ε > 0` is needed;
  `natDegree_member_eps_zero`: at `ε = 0` the degree is `2`, not `n`.
-/

namespace ColumnTwoPencil

open Polynomial ComplexConjugate

theorem natDegree_Tn (n : ℕ) : (Tn n).natDegree = n := by
  rw [Tn, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem I_div_two_ne_zero : Complex.I / 2 ≠ 0 :=
  div_ne_zero Complex.I_ne_zero two_ne_zero

theorem natDegree_qY : qY.natDegree = 2 :=
  natDegree_C_mul_X_pow 2 _ I_div_two_ne_zero

theorem natDegree_member (n : ℕ) (hn : 3 ≤ n) (ε : ℂ) (hε : ε ≠ 0) :
    (C ε * Tn n + qY).natDegree = n := by
  have h1 : (C ε * Tn n).natDegree = n := by rw [natDegree_C_mul hε, natDegree_Tn]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_qY]; omega), h1]

theorem natDegree_member_eps_zero (n : ℕ) : (C 0 * Tn n + qY).natDegree = 2 := by
  simp [natDegree_qY]

theorem eval_qY_add_conj (z : ℂ) :
    qY.eval z + conj (qY.eval z) = ((-2 * z.re * z.im : ℝ) : ℂ) := by
  have h : qY.eval z = (((1 / 2 : ℝ)) : ℂ) * (Complex.I * (z * z)) := by
    simp only [qY, eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    ring
  rw [Complex.add_conj, h, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.mul_im]
  push_cast
  ring

theorem eval_Tn_natCast_succ {n k : ℕ} (hk : k < n) : (Tn n).eval ((k : ℂ) + 1) = 0 := by
  rw [Tn, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp)

theorem natCast_succ_mem_zeroSet (n : ℕ) (ε : ℂ) {k : ℕ} (hk : k < n) :
    ((k : ℂ) + 1) ∈ HarmonicValenceTwo.zeroSet (C ε * Tn n + qY) qY := by
  simp only [HarmonicValenceTwo.zeroSet, Set.mem_ofPred_eq, eval_add, eval_mul, eval_C]
  rw [add_assoc, eval_qY_add_conj, eval_Tn_natCast_succ hk]
  have h1 : ((k : ℂ) + 1).im = 0 := by simp
  rw [h1]
  simp

theorem zeroSet_eps_zero_infinite (n : ℕ) :
    (HarmonicValenceTwo.zeroSet (C 0 * Tn n + qY) qY).Infinite := by
  have hmem : ∀ t : ℝ, (t : ℂ) ∈ HarmonicValenceTwo.zeroSet (C 0 * Tn n + qY) qY := by
    intro t
    simp only [HarmonicValenceTwo.zeroSet, Set.mem_ofPred_eq, eval_add, eval_mul, eval_C,
      zero_mul, zero_add]
    rw [eval_qY_add_conj]
    simp
  exact Set.infinite_of_injective_forall_mem Complex.ofReal_injective hmem

theorem count_ge (n : ℕ) (hn : 3 ≤ n) : 4 * n - 4 ≤ 3 * n - 2 + 2 * ((n - 1) / 2) := by
  omega

theorem count_odd (k : ℕ) (hk : 1 ≤ k) :
    3 * (2 * k + 1) - 2 + 2 * ((2 * k + 1 - 1) / 2) = 4 * (2 * k + 1) - 3 := by
  omega

theorem count_even (k : ℕ) (hk : 2 ≤ k) :
    3 * (2 * k) - 2 + 2 * ((2 * k - 1) / 2) = 4 * (2 * k) - 4 := by
  omega

theorem count_values :
    3 * 3 - 2 + 2 * ((3 - 1) / 2) = 9 ∧ 3 * 4 - 2 + 2 * ((4 - 1) / 2) = 12 ∧
      3 * 5 - 2 + 2 * ((5 - 1) / 2) = 17 ∧ 3 * 7 - 2 + 2 * ((7 - 1) / 2) = 25 ∧
      3 * 8 - 2 + 2 * ((8 - 1) / 2) = 28 := by
  decide

theorem count_le_sq (n : ℕ) (hn : 3 ≤ n) : 3 * n - 2 + 2 * ((n - 1) / 2) ≤ n ^ 2 := by
  have h : 4 * n ≤ n ^ 2 + 3 := by nlinarith
  omega

theorem count_le_lll (n : ℕ) (hn : 3 ≤ n) : 3 * n - 2 + 2 * ((n - 1) / 2) ≤ 5 * n - 4 := by
  omega

theorem count_le_lrz (n : ℕ) (hn : 3 ≤ n) : 3 * n - 2 + 2 * ((n - 1) / 2) ≤ 9 * n - 10 := by
  omega

theorem count_half (n c : ℕ) (hn : 7 ≤ n) (hk : 3 * n - 2 + 2 * ((n - 1) / 2) ≤ c) :
    (3 + 1 / 2 : ℝ) * (n : ℝ) ≤ (c : ℝ) := by
  have h : 7 * n ≤ 2 * c := by omega
  have hr : ((7 * n : ℕ) : ℝ) ≤ ((2 * c : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr
  linarith

theorem main_telescope : True := trivial

theorem statement_hyp_witness : ∃ q : ℂ[X], q.natDegree = 2 ∧ ∃ n : ℕ, 3 ≤ n :=
  ⟨qY, natDegree_qY, 3, le_rfl⟩

theorem explicit_telescope : ∃ n : ℕ, ∃ (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem explicit_inner_witness (ε₀ : ℝ) (h0 : 0 < ε₀) : ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ :=
  ⟨ε₀ / 2, half_pos h0, half_lt_self h0⟩

theorem statement_of_explicitStatement : ExplicitStatement → Statement := by
  intro h
  refine ⟨qY, natDegree_qY, fun n hn => ?_⟩
  obtain ⟨ε₀, h0, hε⟩ := h n hn
  obtain ⟨hfin, hk⟩ := hε (ε₀ / 2) (half_pos h0) (half_lt_self h0)
  exact ⟨_, natDegree_member n hn _ (Complex.ofReal_ne_zero.mpr (half_pos h0).ne'), hfin, hk⟩

theorem statement_imp_valenceAtLeast : Statement →
    ∀ n : ℕ, 3 ≤ n → HarmonicValenceTwo.ValenceAtLeast n 2 (3 * n - 2 + 2 * ((n - 1) / 2)) := by
  rintro ⟨q, hq, h⟩ n hn
  obtain ⟨p, hp, hfin, hk⟩ := h n hn
  exact ⟨p, q, hp, hq, hfin, hk⟩

theorem statement_imp_slopeHalf : Statement → SlopeHalf := by
  rintro ⟨q, hq, h⟩
  refine ⟨q, hq, fun n hn => ?_⟩
  obtain ⟨p, hp, hfin, hk⟩ := h n (by omega)
  exact ⟨p, hp, hfin, count_half n _ hn hk⟩

theorem slopeHalf_imp_constructionBranch : SlopeHalf → ConstructionBranch := by
  rintro ⟨q, hq, h⟩
  exact ⟨q, hq, 1 / 2, by norm_num, 7, h⟩

theorem statement_imp_constructionBranch : Statement → ConstructionBranch :=
  fun hS => slopeHalf_imp_constructionBranch (statement_imp_slopeHalf hS)

theorem statement_slope : Statement → ∃ q : ℂ[X], q.natDegree = 2 ∧
    ∀ δ : ℝ, δ < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p : ℂ[X], p.natDegree = n ∧ (HarmonicValenceTwo.zeroSet p q).Finite ∧
        (3 + δ) * (n : ℝ) ≤ ((HarmonicValenceTwo.zeroSet p q).ncard : ℝ) := by
  rintro ⟨q, hq, h⟩
  refine ⟨q, hq, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (1 - δ))
  refine ⟨N + 3, fun n hn => ?_⟩
  obtain ⟨p, hp, hfin, hk⟩ := h n (by omega)
  refine ⟨p, hp, hfin, ?_⟩
  have h1 : 4 * n ≤ (HarmonicValenceTwo.zeroSet p q).ncard + 4 := by omega
  have h1r : (4 : ℝ) * n ≤ ((HarmonicValenceTwo.zeroSet p q).ncard : ℝ) + 4 := by
    exact_mod_cast h1
  have hpos : 0 < 1 - δ := by linarith
  have h2 : 4 < (1 - δ) * N := by
    rw [div_lt_iff₀ hpos] at hN
    linarith
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have h3 : (1 - δ) * N ≤ (1 - δ) * n := mul_le_mul_of_nonneg_left hnN hpos.le
  nlinarith

theorem statement_not_upperBranch : Statement → ¬ UpperBranch := by
  rintro ⟨q, hq, h⟩ ⟨c, hc⟩
  obtain ⟨p, hp, hfin, hk⟩ := h (c + 5) (by omega)
  have := hc (c + 5) (by omega) p q hp hq hfin
  omega

theorem statement_exceeds_wilmshurst : Statement → ∀ n : ℕ, 5 ≤ n →
    ∃ p q : ℂ[X], p.natDegree = n ∧ q.natDegree = 2 ∧ (HarmonicValenceTwo.zeroSet p q).Finite ∧
      HarmonicValenceTwo.wilmshurst n 2 < (HarmonicValenceTwo.zeroSet p q).ncard := by
  rintro ⟨q, hq, h⟩ n hn
  obtain ⟨p, hp, hfin, hk⟩ := h n (by omega)
  refine ⟨p, q, hp, hq, hfin, ?_⟩
  simp only [HarmonicValenceTwo.wilmshurst]
  omega

theorem regimeCap_iff_not_regimeExcess : RegimeCap ↔ ¬ RegimeExcess := by
  constructor
  · rintro hS ⟨n, hn, T, q, hT, hq, h⟩
    obtain ⟨ε₀, h0, hε₀⟩ := hS n hn T q hT hq
    obtain ⟨ε, hε, hlt, hfin, hgt⟩ := h ε₀ h0
    exact absurd (hε₀ ε hε hlt hfin) (not_le.mpr hgt)
  · intro hR n hn T q hT hq
    by_contra hneg
    apply hR
    refine ⟨n, hn, T, q, hT, hq, fun ε₀ h0 => ?_⟩
    by_contra hall
    apply hneg
    refine ⟨ε₀, h0, fun ε hε hlt hfin => ?_⟩
    by_contra hgt
    exact hall ⟨ε, hε, hlt, hfin, not_le.mp hgt⟩

theorem regimeSlopeAboveThree_imp_regimeExcess : RegimeSlopeAboveThree → RegimeExcess := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  obtain ⟨n, hNn, hn, T, q, hT, hq, hε⟩ := h N
  refine ⟨n, hn, T, q, hT, hq, fun ε₀ h0 => ?_⟩
  obtain ⟨ε, hne, hlt, hfin, hk⟩ := hε ε₀ h0
  refine ⟨ε, hne, hlt, hfin, ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have h1 : 2 < δ * N := by
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have h2 : δ * N ≤ δ * n := mul_le_mul_of_nonneg_left hnN hδ.le
  have h3 : ((3 * n + 2 : ℕ) : ℝ) < ((HarmonicValenceTwo.zeroSet (C ε * T + q) q).ncard : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h3

theorem explicitStatement_imp_regimeSlopeAboveThree :
    ExplicitStatement → RegimeSlopeAboveThree := by
  intro h
  refine ⟨1 / 2, by norm_num, fun N => ⟨N + 7, by omega, by omega, Tn (N + 7), qY,
    natDegree_Tn _, natDegree_qY, fun ε₀ h0 => ?_⟩⟩
  obtain ⟨ε₁, h1, hε⟩ := h (N + 7) (by omega)
  have hmin : 0 < min ε₀ ε₁ := lt_min h0 h1
  have he0 : min ε₀ ε₁ / 2 < ε₀ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have he1 : min ε₀ ε₁ / 2 < ε₁ := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
  obtain ⟨hfin, hk⟩ := hε (min ε₀ ε₁ / 2) (half_pos hmin) he1
  refine ⟨((min ε₀ ε₁ / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (half_pos hmin).ne', ?_, hfin,
    count_half _ _ (by omega) hk⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hmin).le]
  exact he0

theorem explicitStatement_imp_regimeExcess : ExplicitStatement → RegimeExcess :=
  fun h => regimeSlopeAboveThree_imp_regimeExcess (explicitStatement_imp_regimeSlopeAboveThree h)

theorem explicitStatement_not_regimeCap : ExplicitStatement → ¬ RegimeCap :=
  fun h hC => regimeCap_iff_not_regimeExcess.mp hC (explicitStatement_imp_regimeExcess h)

end ColumnTwoPencil
