import TernaryCones.Chart

set_option autoImplicit false

/-!
# The monomials with the exponent one of the last variable
-/

namespace TernaryCones

open Polynomial Filter Topology

variable {d : ℕ}

theorem moment_nonneg {a : ℕ} (ha : 2 ≤ a) {w : ℕ → ℝ}
    (hw : ∀ i j k l, i ≤ a → j ≤ a → k ≤ a → l ≤ a → i + j = k + l → w i * w j = w k * w l)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ 2 * a) (hlead : 0 ≤ Q.coeff (2 * a))
    (hpos : ∀ y, 0 ≤ Q.eval y + 2 * |y|) :
    0 ≤ ∑ i ∈ Finset.range (2 * a + 1), Q.coeff i * (w (i / 2) * w (i - i / 2)) +
      2 * |w 0 * w 1| := by
  by_cases h0 : w 0 = 0
  · have hz : ∀ i, i < a → w i = 0 := by
      intro i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih =>
        intro hi
        have h1 := hw (i + 1) (i + 1) i (i + 2) (by omega) (by omega) (by omega) (by omega)
          (by omega)
        rw [ih (by omega), zero_mul] at h1
        exact mul_self_eq_zero.1 h1
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, h0, zero_mul, abs_zero, mul_zero, add_zero,
      zero_add]
    · have e1 : 2 * a / 2 = a := by omega
      have e2 : 2 * a - a = a := by omega
      rw [e1, e2]
      exact mul_nonneg hlead (mul_self_nonneg _)
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hz (i / 2) (by omega), zero_mul, mul_zero]
  · set r := w 1 / w 0 with hr
    have hpow : ∀ i, i ≤ a → w i = w 0 * r ^ i := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := hw (i + 1) 0 i 1 hi (by omega) (by omega) (by omega) (by omega)
        rw [ih (by omega)] at h1
        refine mul_right_cancel₀ h0 (h1.trans ?_)
        rw [hr, pow_succ]
        field_simp
    have h1 : w 1 = w 0 * r := by rw [hpow 1 (by omega), pow_one]
    have hsum : ∑ i ∈ Finset.range (2 * a + 1), Q.coeff i * (w (i / 2) * w (i - i / 2)) =
        w 0 ^ 2 * Q.eval r := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hpow (i / 2) (by omega), hpow (i - i / 2) (by omega)]
      have e : r ^ i = r ^ (i / 2) * r ^ (i - i / 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e]
      ring
    rw [hsum, h1, show w 0 * (w 0 * r) = w 0 ^ 2 * r by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sq_nonneg (w 0)) (hpos r)]

/-- The shift `y₀ = cos (3 π / (2 (2 a - 1)))`. -/
noncomputable def shift (a : ℕ) : ℝ := Real.cos (3 * (Real.pi / (2 * (2 * a - 1 : ℕ))))

/-- `2 y T_{2 a - 1}(y + y₀)`. -/
noncomputable def cheb (a : ℕ) : ℝ[X] :=
  X * (C 2 * (Chebyshev.T ℝ (2 * a - 1 : ℕ)).comp (X + C (shift a)))

theorem eval_cheb (a : ℕ) (y : ℝ) :
    (cheb a).eval y = 2 * y * (Chebyshev.T ℝ (2 * a - 1 : ℕ)).eval (y + shift a) := by
  simp only [cheb, eval_mul, eval_X, eval_C, eval_comp, eval_add]
  ring

theorem natDegree_cheb {a : ℕ} (ha : 2 ≤ a) : (cheb a).natDegree ≤ 2 * a := by
  have h1 : ((Chebyshev.T ℝ (2 * a - 1 : ℕ)).comp (X + C (shift a))).natDegree = 2 * a - 1 := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, Chebyshev.natDegree_T]
    rfl
  rw [cheb]
  refine natDegree_mul_le.trans ?_
  have h2 := natDegree_C_mul_le (2 : ℝ)
    ((Chebyshev.T ℝ (2 * a - 1 : ℕ)).comp (X + C (shift a)))
  rw [natDegree_X]
  omega

theorem coeff_cheb {a : ℕ} (ha : 2 ≤ a) : 0 < (cheb a).coeff (2 * a) := by
  have h1 : ((Chebyshev.T ℝ (2 * a - 1 : ℕ)).comp (X + C (shift a))).natDegree = 2 * a - 1 := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, Chebyshev.natDegree_T]
    rfl
  have h2 : ((Chebyshev.T ℝ (2 * a - 1 : ℕ)).comp (X + C (shift a))).leadingCoeff =
      2 ^ (2 * a - 1 - 1) := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero), leadingCoeff_X_add_C,
      one_pow, mul_one, Chebyshev.leadingCoeff_T]
    rfl
  have e : 2 * a = (2 * a - 1) + 1 := by omega
  have h3 : ((Chebyshev.T ℝ (2 * a - 1 : ℕ)).comp (X + C (shift a))).coeff (2 * a - 1) =
      2 ^ (2 * a - 1 - 1) := by
    rw [← h2, leadingCoeff, h1]
  have h4 : (cheb a).coeff ((2 * a - 1) + 1) = 2 * 2 ^ (2 * a - 1 - 1) := by
    rw [cheb, coeff_X_mul, coeff_C_mul, h3]
  rw [← e] at h4
  rw [h4]
  positivity

theorem shift_mem {a : ℕ} (ha : 2 ≤ a) : 0 ≤ shift a ∧ shift a ≤ 1 := by
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, Real.cos_le_one _⟩
  · have : 0 ≤ 3 * (Real.pi / (2 * (2 * a - 1 : ℕ))) := by positivity
    linarith [Real.pi_pos]
  · have h3 : (3 : ℝ) ≤ (2 * a - 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * a - 1)
    have hp := Real.pi_pos
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

theorem cheb_nonneg {a : ℕ} (ha : 2 ≤ a) (y : ℝ) : 0 ≤ (cheb a).eval y + 2 * |y| := by
  rw [eval_cheb]
  obtain ⟨hs0, hs1⟩ := shift_mem ha
  set x := y + shift a with hx
  set T := (Chebyshev.T ℝ (2 * a - 1 : ℕ)).eval x with hT
  rcases le_total 0 y with hy | hy
  · have h1 : -1 ≤ T := by
      rcases le_total 1 x with h | h
      · linarith [Chebyshev.one_le_eval_T_real (2 * a - 1 : ℕ) h]
      · exact (abs_le.1 (Chebyshev.abs_eval_T_real_le_one (2 * a - 1 : ℕ)
          (abs_le.2 ⟨by linarith, h⟩))).1
    rw [abs_of_nonneg hy]
    nlinarith
  · have h1 : T ≤ 1 := by
      rcases le_total x (-1) with h | h
      · have h2 := Chebyshev.one_le_negOnePow_mul_eval_T_real (2 * a - 1 : ℕ) h
        have hodd : Odd (((2 * a - 1 : ℕ) : ℤ)) := by
          rw [Int.odd_coe_nat]
          exact ⟨a - 1, by omega⟩
        rw [Int.negOnePow_odd _ hodd] at h2
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
        linarith
      · exact (abs_le.1 (Chebyshev.abs_eval_T_real_le_one (2 * a - 1 : ℕ)
          (abs_le.2 ⟨h, by linarith⟩))).2
    rw [abs_of_nonpos hy]
    nlinarith

/-- The numbers of the nodes. -/
def node (i : ℕ) : ℕ := if i = 0 then 3 else if i = 1 then 2 else 4 * (i - 1)

/-- The zeros. -/
noncomputable def point (a : ℕ) (i : Fin (a + 1)) : ℝ :=
  Real.cos (node i * (Real.pi / (2 * (2 * a - 1 : ℕ)))) - shift a

theorem node_le {a i : ℕ} (ha : 2 ≤ a) (hi : i ≤ a) : node i ≤ 2 * (2 * a - 1) := by
  unfold node
  split_ifs <;> omega

theorem node_angle {a i : ℕ} (ha : 2 ≤ a) (hi : i ≤ a) :
    (node i * (Real.pi / (2 * (2 * a - 1 : ℕ))) : ℝ) ∈ Set.Icc 0 Real.pi := by
  have h3 : (0 : ℝ) < (2 * a - 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * a - 1)
  refine ⟨by positivity, ?_⟩
  have h1 : (node i : ℝ) ≤ 2 * (2 * a - 1 : ℕ) := by exact_mod_cast node_le ha hi
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le

theorem point_injective {a : ℕ} (ha : 2 ≤ a) : Function.Injective (point a) := by
  intro i j h
  have h1 := Real.injOn_cos (node_angle ha (Nat.lt_succ_iff.1 i.2))
    (node_angle ha (Nat.lt_succ_iff.1 j.2)) (sub_left_injective h)
  have h3 : (0 : ℝ) < (2 * a - 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * a - 1)
  have hp := Real.pi_pos
  have h2 : (node i : ℝ) = node j := mul_right_cancel₀ (by positivity) h1
  have h4 : node i = node j := by exact_mod_cast h2
  refine Fin.ext ?_
  unfold node at h4
  split_ifs at h4 <;> omega

theorem eval_T_node {a : ℕ} (ha : 2 ≤ a) (i : ℕ) :
    (Chebyshev.T ℝ (2 * a - 1 : ℕ)).eval
      (Real.cos (node i * (Real.pi / (2 * (2 * a - 1 : ℕ))))) =
        Real.cos (node i * (Real.pi / 2)) := by
  rw [Chebyshev.T_real_cos]
  congr 1
  have h3 : (0 : ℝ) < (2 * a - 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * a - 1)
  rw [Int.cast_natCast]
  field_simp

theorem point_zero (a : ℕ) : point a 0 = 0 := by
  simp [point, node, shift]

theorem cheb_point {a : ℕ} (ha : 2 ≤ a) (i : Fin (a + 1)) (hi : i ≠ 0) :
    (cheb a).eval (point a i) + 2 * |point a i| = 0 ∧ point a i ≠ 0 := by
  have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  have hne : point a i ≠ 0 := fun h => hi (point_injective ha (h.trans (point_zero a).symm))
  refine ⟨?_, hne⟩
  have hx : point a i + shift a = Real.cos (node i * (Real.pi / (2 * (2 * a - 1 : ℕ)))) := by
    rw [point, sub_add_cancel]
  rw [eval_cheb, hx, eval_T_node ha]
  have h3 : (0 : ℝ) < (2 * a - 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * a - 1)
  have hp := Real.pi_pos
  have hq : 0 < Real.pi / (2 * (2 * a - 1 : ℕ)) := by positivity
  have h0 : (3 * (Real.pi / (2 * (2 * a - 1 : ℕ))) : ℝ) ∈ Set.Icc 0 Real.pi := by
    have := node_angle (i := 0) ha (by omega)
    simpa [node] using this
  by_cases h1 : (i : ℕ) = 1
  · have hn : node i = 2 := by simp [node, h1]
    have hlt : 0 < point a i := by
      rw [point, hn, shift, sub_pos]
      refine Real.strictAntiOn_cos ?_ h0 ?_
      · have := node_angle (i := 1) ha (by omega)
        simpa [node] using this
      · push_cast
        linarith
    rw [abs_of_pos hlt, hn]
    have : Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 2)) = -1 := by
      rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.cos_pi]
    rw [this]
    ring
  · have hn : node i = 4 * (i - 1) := by simp [node, h1, hi0]
    have hlt : point a i < 0 := by
      rw [point, shift, sub_neg]
      refine Real.strictAntiOn_cos h0 (node_angle ha (Nat.lt_succ_iff.1 i.2)) ?_
      have : (3 : ℝ) < node i := by
        rw [hn]
        exact_mod_cast (by omega : 3 < 4 * ((i : ℕ) - 1))
      exact mul_lt_mul_of_pos_right this hq
    rw [abs_of_neg hlt, hn]
    have : Real.cos (((4 * ((i : ℕ) - 1) : ℕ) : ℝ) * (Real.pi / 2)) = 1 := by
      rw [show ((4 * ((i : ℕ) - 1) : ℕ) : ℝ) * (Real.pi / 2) =
        (((i : ℕ) - 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi]
    rw [this]
    ring

/-- The exponents `(i, 1)`. -/
noncomputable def rowEx {a : ℕ} (had : a + 1 ≤ d) (i : ℕ) : Exponent d :=
  ex d (min i a) 1 (by omega)

/-- The form of the row one. -/
noncomputable def rowForm {a : ℕ} (had : a + 1 ≤ d) (h2 : 2 ≤ d) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.monomial ((ex d 1 0 (by omega)).1 + (ex d 1 0 (by omega)).1) 1 +
    MvPolynomial.monomial ((ex d 0 2 (by omega)).1 + (ex d 0 2 (by omega)).1) 1 +
    ∑ i ∈ Finset.range (2 * a + 1), MvPolynomial.monomial
      ((rowEx had (i / 2)).1 + (rowEx had (i - i / 2)).1) ((cheb a).coeff i)

theorem isGram_rowForm {a : ℕ} (had : a + 1 ≤ d) (h2 : 2 ≤ d) :
    IsGram (rowForm had h2) fun z : Exponent d → ℝ =>
      1 * z (ex d 1 0 (by omega)) * z (ex d 1 0 (by omega)) +
        1 * z (ex d 0 2 (by omega)) * z (ex d 0 2 (by omega)) +
        ∑ i ∈ Finset.range (2 * a + 1),
          (cheb a).coeff i * z (rowEx had (i / 2)) * z (rowEx had (i - i / 2)) :=
  ((isGram_monomial _ _ _).add (isGram_monomial _ _ _)).add
    (IsGram.sum _ fun _ _ => isGram_monomial _ _ _)

theorem eval_rowForm {a : ℕ} (ha : 2 ≤ a) (had : a + 1 ≤ d) (h2 : 2 ≤ d) (y t : ℝ) :
    MvPolynomial.eval ![1, y, t] (rowForm had h2) =
      t ^ 4 + 0 * t ^ 3 + (cheb a).eval y * t ^ 2 + 0 * t + y ^ 2 := by
  rw [(isGram_rowForm had h2).eval, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_cheb ha)),
    Finset.sum_mul]
  beta_reduce
  have : ∀ i ∈ Finset.range (2 * a + 1),
      (cheb a).coeff i * value ![1, y, t] (rowEx had (i / 2)).1 *
        value ![1, y, t] (rowEx had (i - i / 2)).1 = (cheb a).coeff i * y ^ i * t ^ 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [rowEx, rowEx, value_ex, value_ex, min_eq_left (by omega), min_eq_left (by omega)]
    have e : y ^ i = y ^ (i / 2) * y ^ (i - i / 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    ring
  rw [Finset.sum_congr rfl this, value_ex, value_ex]
  ring

theorem rowForm_mem {M : Set (Exponent d)} {a : ℕ} (ha : 2 ≤ a) (had : a + 1 ≤ d) (h2 : 2 ≤ d)
    (h10 : ex d 1 0 (by omega) ∈ M) (h02 : ex d 0 2 (by omega) ∈ M)
    (hrow : ∀ i, rowEx had i ∈ M) : rowForm had h2 ∈ cone M := by
  refine (isGram_rowForm had h2).mem_cone fun z hz => ?_
  have hw : ∀ i j k l, i ≤ a → j ≤ a → k ≤ a → l ≤ a → i + j = k + l →
      z (rowEx had i) * z (rowEx had j) = z (rowEx had k) * z (rowEx had l) := by
    intro i j k l hi hj hk hl h
    refine realPoints_mul hz (hrow _) (hrow _) (hrow _) (hrow _) ?_
    rw [rowEx, rowEx, rowEx, rowEx, ex_add, ex_add, mon_inj, min_eq_left hi, min_eq_left hj,
      min_eq_left hk, min_eq_left hl, h]
    simp
  have h1 := moment_nonneg ha (w := fun i => z (rowEx had i)) hw (natDegree_cheb ha)
    (coeff_cheb ha).le (cheb_nonneg ha)
  have h3 : z (ex d 1 0 (by omega)) * z (ex d 0 2 (by omega)) =
      z (rowEx had 0) * z (rowEx had 1) := by
    refine realPoints_mul hz h10 h02 (hrow _) (hrow _) ?_
    rw [rowEx, rowEx, ex_add, ex_add, mon_inj, min_eq_left (by omega), min_eq_left (by omega)]
    omega
  simp only [← mul_assoc] at h1
  rw [← h3, abs_mul] at h1
  have e1 := sq_abs (z (ex d 1 0 (by omega)))
  have e2 := sq_abs (z (ex d 0 2 (by omega)))
  nlinarith [sq_nonneg (|z (ex d 1 0 (by omega))| - |z (ex d 0 2 (by omega))|)]

theorem rowForm_notMem {M : Set (Exponent d)} {a : ℕ} (ha : 2 ≤ a) (had : a + 1 ≤ d) (h2 : 2 ≤ d)
    (hM : ∀ α ∈ M, ∀ β ∈ M, α.1 + β.1 ≠ (ex d a 1 had).1 + (ex d a 1 had).1) :
    rowForm had h2 ∉ cone M := by
  classical
  refine notMem_cone_chart had hM ?_ fun H hH => ?_
  · simp only [rowForm, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      rowEx, ex_add, mon_inj]
    rw [if_neg (by omega), if_neg (by omega), Finset.sum_eq_single (2 * a)]
    · rw [if_pos]
      · rw [zero_add, zero_add]
        exact (coeff_cheb ha).ne'
      · have e1 : 2 * a / 2 = a := by omega
        have e2 : 2 * a - a = a := by omega
        rw [e1, e2, min_self]
        exact ⟨rfl, rfl, trivial⟩
    · intro i hi hne
      rw [Finset.mem_range] at hi
      refine if_neg fun h => hne ?_
      have := h.2.1
      rw [min_eq_left (by omega), min_eq_left (by omega)] at this
      omega
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  obtain ⟨e, P, R, rfl, -, hP, hR⟩ := rows (P3 := fun _ => 0) (P1 := fun _ => 0)
    (P2 := fun y => (cheb a).eval y) (P0 := fun y => y ^ 2) (H := H) fun y t => by
    rw [← eval_rowForm ha had h2]
    exact hH y t
  have hR' := (coeff_of_sq_le (P := R) (Q := X ^ 2) (fun τ _ => by simpa using hR τ) 1
    fun n hn => by rw [coeff_X_pow, if_neg (by omega)]).1
  have hb : ∀ y : ℝ, y ≠ 0 → P.eval y ^ 2 ≤ (cheb a).eval y + 2 * |y| := by
    intro y hy
    have hpos : 0 < |y| := abs_pos.2 hy
    have h1 := hP y (Real.sqrt |y|)
    have h4 : Real.sqrt |y| ^ 4 = |y| ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]
    rw [mul_pow, Real.sq_sqrt hpos.le, h4, ← sq_abs y] at h1
    refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hpos
    ring
  have hdeg : P.natDegree ≤ a := by
    have h1 := (coeff_of_sq_le (P := P) (Q := cheb a + C 2 * X) (fun τ hτ => by
      have := hb τ hτ.ne'
      rw [abs_of_pos hτ] at this
      simpa using this) a fun n hn => by
        rw [coeff_add, coeff_eq_zero_of_natDegree_lt ((natDegree_cheb ha).trans_lt hn),
          coeff_C_mul, coeff_X, if_neg (by omega), mul_zero, add_zero]).1
    exact natDegree_le_iff_coeff_eq_zero.2 fun n hn => h1 n hn
  have hzero : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (point_injective ha) (fun i => ?_)
      (by rw [Fintype.card_fin]; omega)
    by_cases hi : i = 0
    · rw [hi, point_zero]
      have h1 : Tendsto (fun y : ℝ => P.eval y ^ 2) (𝓝[≠] 0) (𝓝 (P.eval 0 ^ 2)) :=
        ((P.continuous.pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun y : ℝ => (cheb a).eval y + 2 * |y|) (𝓝[≠] 0)
          (𝓝 ((cheb a).eval 0 + 2 * |0|)) :=
        (((cheb a).continuous.add (continuous_const.mul continuous_abs)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h3 := le_of_tendsto_of_tendsto h1 h2 (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hb y hy)
      rw [eval_cheb] at h3
      norm_num at h3
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h3) (sq_nonneg _))
    · obtain ⟨h1, h2⟩ := cheb_point ha i hi
      have h3 := hb _ h2
      rw [h1] at h3
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  rw [show 1 + 1 = 2 by rfl, sq_coeff_two, hzero, zero_pow two_ne_zero, zero_add, mul_assoc,
    ← C_ofNat, coeff_C_mul, coeff_C_mul, hR' _ (by omega), mul_zero, mul_zero]

end TernaryCones
