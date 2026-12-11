import DualMeanValueTwo.MinPrinciple
import DualMeanValueTwo.RowTwoSmall

set_option autoImplicit false

/-!
# The closed unit disk for a nearer cluster

`F_{a,b}(w) = 1 + S_{a,b}(1 - w)` is the normalized value `(a+b+1) f(1)` for
`f' = (1-X)^a (1-wX)^b`.
For `b ≤ a + 1` and `|w| ≤ 1`: `Re F_{a,b}(w) ≥ 1`, strictly for `b ≥ 1`, `w ≠ 1`. Proof: Pascal
convexity `(A+B) F_{A,B} = A F_{A-1,B} + B F_{A,B-1}` (`pascal`), the diagonal on the unit circle
`2 Re F_{a,a+1}(w) = 2 + |1-w|^{2a+2}/C(2a+1,a)` (`re_diag_circle`, from integration by parts
`ibp_diag` and the key identity), induction on `a + b`, and the minimum principle on the disk.
The statement and the method (Pascal convexity, the monomial boundary identity) are read in
github.com/ivan-fr/dual-smale-pascal-hierarchy, commit e52ee9a1, the paper's labels
thm:identities, thm:monomial, cor:disk (claimed there with Lean, credited); the Lean proof here is
ours.
Consequences: the key inequality for `|k - m| ≤ 1` (`key_of_close`), and the boundary law is
needed only outside the unit disk (`boundary_of_far`, `statement_of_far_boundary`).
-/

namespace DualMeanValueTwo

open Polynomial Finset Metric

/-- The normalized value as a primitive evaluated at `1`. -/
lemma value_one (k m : ℕ) (w : ℂ) :
    ((k + m + 1 : ℕ) : ℂ) * (primOf k m w).eval 1 = 1 + shiftedS k m (1 - w) := by
  have h := value_eq (primOf k m w) k m 1 w one_ne_zero (primOf_eval_zero k m w) (by
    rw [derivative_primOf]; simp)
  rw [div_one] at h
  exact h

/-- Pascal convexity: `(A + B) F_{A,B} = A F_{A-1,B} + B F_{A,B-1}`, where
`F_{a,b}(w) = 1 + S_{a,b}(1-w)`. -/
theorem pascal (a b : ℕ) (w : ℂ) :
    ((a : ℂ) + b + 2) * (1 + shiftedS (a + 1) (b + 1) (1 - w))
      = ((a : ℂ) + 1) * (1 + shiftedS a (b + 1) (1 - w))
        + ((b : ℂ) + 1) * (1 + shiftedS (a + 1) b (1 - w)) := by
  have hd : derivative (C ((a : ℂ) + b + 3) * primOf (a + 1) (b + 1) w
        - C ((a : ℂ) + 1) * primOf a (b + 1) w - C ((b : ℂ) + 1) * primOf (a + 1) b w)
      = derivative (X * (1 - X) ^ (a + 1) * (1 - C w * X) ^ (b + 1)) := by
    rw [derivative_sub, derivative_sub, derivative_C_mul, derivative_C_mul, derivative_C_mul,
      derivative_primOf, derivative_primOf, derivative_primOf]
    simp only [derivative_mul, derivative_pow, derivative_X, derivative_sub, derivative_one,
      derivative_C, Nat.add_sub_cancel, map_add, map_natCast, map_one, C_ofNat]
    push_cast
    ring
  have hinc := increment_eq _ _ hd
  simp only [eval_sub, eval_mul, eval_C, primOf_eval_zero, eval_X, eval_pow, eval_one] at hinc
  have v11 := value_one (a + 1) (b + 1) w
  have v01 := value_one a (b + 1) w
  have v10 := value_one (a + 1) b w
  push_cast at v11 v01 v10
  rw [← v11, ← v01, ← v10]
  simp at hinc
  linear_combination ((a : ℂ) + b + 2) * hinc

/-- Integration by parts on the diagonal: `F_{a,a+1}(w) + w F_{a+1,a}(w) = 2`. -/
theorem ibp_diag (a : ℕ) (w : ℂ) :
    (1 + shiftedS a (a + 1) (1 - w)) + w * (1 + shiftedS (a + 1) a (1 - w)) = 2 := by
  have hd : derivative (C ((a : ℂ) + 1) * primOf a (a + 1) w
        + C (w * ((a : ℂ) + 1)) * primOf (a + 1) a w)
      = derivative (-((1 - X) ^ (a + 1) * (1 - C w * X) ^ (a + 1))) := by
    rw [derivative_add, derivative_C_mul, derivative_C_mul, derivative_primOf, derivative_primOf]
    simp only [derivative_neg, derivative_mul, derivative_pow, derivative_X, derivative_sub,
      derivative_one, derivative_C, Nat.add_sub_cancel, map_add, map_natCast, map_one, map_mul]
    push_cast
    ring
  have hinc := increment_eq _ _ hd
  simp only [eval_add, eval_mul, eval_C, primOf_eval_zero, eval_neg, eval_X, eval_pow, eval_one,
    eval_sub] at hinc
  have v1 := value_one a (a + 1) w
  have v2 := value_one (a + 1) a w
  push_cast at v1 v2
  rw [← v1, ← v2]
  simp at hinc
  linear_combination 2 * hinc

lemma conj_shiftedS (a b : ℕ) (ζ : ℂ) :
    (starRingEnd ℂ) (shiftedS a b ζ) = shiftedS a b ((starRingEnd ℂ) ζ) := by
  simp [shiftedS, map_sum, map_div₀, map_pow]

/-- The diagonal on the unit circle: `2 Re F_{a,a+1}(w) = 2 + |1 - w|^{2a+2} / C(2a+1, a)`. -/
theorem re_diag_circle (a : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    2 * (1 + shiftedS a (a + 1) (1 - w)).re
      = 2 + Complex.normSq (1 - w) ^ (a + 1) / ((a + (a + 1)).choose a : ℝ) := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  have hn : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hinv : w⁻¹ = (starRingEnd ℂ) w := by rw [Complex.inv_def, hn]; simp
  have KI := value_identity a (a + 1) w⁻¹ (inv_ne_zero hw0)
  rw [inv_inv] at KI
  have IB := ibp_diag a w⁻¹
  have hc : 1 + shiftedS a (a + 1) (1 - w⁻¹)
      = (starRingEnd ℂ) (1 + shiftedS a (a + 1) (1 - w)) := by
    rw [map_add, map_one, conj_shiftedS, map_sub, map_one, hinv]
  have hp : (w⁻¹ - 1) * (1 - w) = -((Complex.normSq (1 - w) : ℝ) : ℂ) := by
    rw [hinv, Complex.normSq_eq_conj_mul_self, map_sub, map_one]; ring
  have hs : ((-1 : ℂ) ^ a) * ((-1) ^ a) = 1 := by rw [← mul_pow]; norm_num
  have hT : (-1 : ℂ) ^ a * (w⁻¹ - 1) ^ (a + 1) * (1 - w⁻¹⁻¹) ^ (a + 1)
      = -((Complex.normSq (1 - w) : ℝ) : ℂ) ^ (a + 1) := by
    rw [inv_inv, mul_assoc, ← mul_pow, hp, neg_pow (((Complex.normSq (1 - w) : ℝ) : ℂ)),
      pow_succ (-1 : ℂ) a]
    linear_combination (-((Complex.normSq (1 - w) : ℝ) : ℂ) ^ (a + 1)) * hs
  have hCne : (((a + (a + 1)).choose a : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  set z := 1 + shiftedS a (a + 1) (1 - w) with hz
  have key : z + (starRingEnd ℂ) z
      = 2 + (((Complex.normSq (1 - w) ^ (a + 1) / ((a + (a + 1)).choose a : ℝ)) : ℝ) : ℂ) := by
    rw [← hc]
    rw [inv_inv] at hT
    have KI' : z = w⁻¹ * (1 + shiftedS (a + 1) a (1 - w⁻¹))
        - (-1 : ℂ) ^ a * (w⁻¹ - 1) ^ (a + 1) * (1 - w) ^ (a + 1)
          / (((a + (a + 1)).choose a : ℕ) : ℂ) := KI
    rw [KI', hT]
    push_cast
    linear_combination IB
  have := congrArg Complex.re key
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, Complex.re_ofNat] at this
  linarith

lemma re_shiftedS_zero_right (a : ℕ) (ζ : ℂ) : shiftedS a 0 ζ = 0 := by simp [shiftedS]

/-- `Re F_{a,b} ≥ 1` on the unit circle for `b ≤ a + 1` (induction by Pascal convexity). -/
theorem one_le_re_circle (s : ℕ) : ∀ a b : ℕ, a + b = s → b ≤ a + 1 → ∀ w : ℂ, ‖w‖ = 1 →
    1 ≤ (1 + shiftedS a b (1 - w)).re := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs hb w hw
    rcases Nat.eq_zero_or_pos b with h0 | hbpos
    · subst h0; simp [re_shiftedS_zero_right]
    rcases Nat.lt_or_ge b (a + 1) with hlt | hge
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have h01 := ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl (by omega) w hw
      have h10 := ih (a' + 1 + b') (by omega) (a' + 1) b' rfl (by omega) w hw
      have hP := congrArg Complex.re (pascal a' b' w)
      rw [show ((a' : ℂ) + b' + 2) = (((a' : ℝ) + b' + 2 : ℝ) : ℂ) by push_cast; ring,
        show ((a' : ℂ) + 1) = (((a' : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        show ((b' : ℂ) + 1) = (((b' : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul] at hP
      have ha : (0 : ℝ) ≤ (a' : ℝ) + 1 := by positivity
      have hb0 : (0 : ℝ) ≤ (b' : ℝ) + 1 := by positivity
      have hpos : (0 : ℝ) < (a' : ℝ) + b' + 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h01 ha, mul_le_mul_of_nonneg_left h10 hb0]
    · have hb' : b = a + 1 := le_antisymm hb hge
      subst hb'
      have h := re_diag_circle a w hw
      have : 0 ≤ Complex.normSq (1 - w) ^ (a + 1) / ((a + (a + 1)).choose a : ℝ) :=
        div_nonneg (pow_nonneg (Complex.normSq_nonneg _) _) (Nat.cast_nonneg _)
      linarith

/-- Strictness on the circle: `b ≥ 1`, `w ≠ 1` give `Re F_{a,b}(w) > 1`. -/
theorem one_lt_re_circle (s : ℕ) : ∀ a b : ℕ, a + b = s → 1 ≤ b → b ≤ a + 1 → ∀ w : ℂ,
    ‖w‖ = 1 → w ≠ 1 → 1 < (1 + shiftedS a b (1 - w)).re := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs hb1 hb w hw hw1
    rcases Nat.lt_or_ge b (a + 1) with hlt | hge
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have h01 := ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl (by omega) (by omega) w hw hw1
      have h10 := one_le_re_circle (a' + 1 + b') (a' + 1) b' rfl (by omega) w hw
      have hP := congrArg Complex.re (pascal a' b' w)
      rw [show ((a' : ℂ) + b' + 2) = (((a' : ℝ) + b' + 2 : ℝ) : ℂ) by push_cast; ring,
        show ((a' : ℂ) + 1) = (((a' : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        show ((b' : ℂ) + 1) = (((b' : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul] at hP
      have ha : (0 : ℝ) < (a' : ℝ) + 1 := by positivity
      have hb0 : (0 : ℝ) ≤ (b' : ℝ) + 1 := by positivity
      have hpos : (0 : ℝ) < (a' : ℝ) + b' + 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left h01 ha, mul_le_mul_of_nonneg_left h10 hb0]
    · have hb' : b = a + 1 := le_antisymm hb hge
      subst hb'
      have h := re_diag_circle a w hw
      have hN : 0 < Complex.normSq (1 - w) :=
        Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hw1))
      have hC : (0 : ℝ) < ((a + (a + 1)).choose a : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have : 0 < Complex.normSq (1 - w) ^ (a + 1) / ((a + (a + 1)).choose a : ℝ) :=
        div_pos (pow_pos hN _) hC
      linarith

/-- The unit disk: `b ≤ a + 1`, `|w| ≤ 1` give `Re F_{a,b}(w) ≥ 1`. -/
theorem one_le_re_disk (a b : ℕ) (hb : b ≤ a + 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 ≤ (1 + shiftedS a b (1 - w)).re := by
  have hd : Differentiable ℂ (fun z : ℂ => shiftedS a b (1 - z)) :=
    (differentiable_shiftedS a b).comp ((differentiable_const _).sub differentiable_id)
  have h := re_nonneg_of_sphere (fun z : ℂ => shiftedS a b (1 - z)) hd 0 1 one_pos (by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have := one_le_re_circle (a + b) a b rfl hb z hz
    rw [Complex.add_re, Complex.one_re] at this
    linarith) w (by rwa [mem_closedBall_zero_iff])
  rw [Complex.add_re, Complex.one_re]
  linarith

lemma re_shiftedS_one_pos (a b : ℕ) (hb : 1 ≤ b) : 0 < (shiftedS a b 1).re := by
  have e : shiftedS a b 1
      = ((∑ j ∈ Icc 1 b, ((b.choose j : ℝ) / ((a + b).choose j : ℝ)) : ℝ) : ℂ) := by
    simp [shiftedS]
  rw [e, Complex.ofReal_re]
  apply Finset.sum_pos'
  · intro j _; positivity
  · refine ⟨1, by simp [hb], ?_⟩
    have h1 : 0 < b.choose 1 := Nat.choose_pos hb
    have h2 : 0 < (a + b).choose 1 := Nat.choose_pos (by omega)
    positivity

/-- Strictness inside the disk (strong maximum principle for `exp(-S)`). -/
theorem one_lt_re_ball (a b : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ a + 1) (w : ℂ) (hw : ‖w‖ < 1) :
    1 < (1 + shiftedS a b (1 - w)).re := by
  have hle := one_le_re_disk a b hb w hw.le
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  exfalso
  have hgd : Differentiable ℂ (fun z : ℂ => Complex.exp (-shiftedS a b (1 - z))) :=
    ((differentiable_shiftedS a b).comp
      ((differentiable_const _).sub differentiable_id)).neg.cexp
  have hnorm : ∀ z : ℂ, ‖Complex.exp (-shiftedS a b (1 - z))‖
      = Real.exp (-(shiftedS a b (1 - z)).re) := fun z => by
    rw [Complex.norm_exp, Complex.neg_re]
  have hw0 : (shiftedS a b (1 - w)).re = 0 := by
    rw [Complex.add_re, Complex.one_re] at h; linarith
  have hmax : IsMaxOn (norm ∘ fun z : ℂ => Complex.exp (-shiftedS a b (1 - z))) (ball 0 1) w := by
    refine isMaxOn_iff.mpr fun z hz => ?_
    simp only [Function.comp_apply]
    rw [hnorm, hnorm, hw0]
    have := one_le_re_disk a b hb z (le_of_lt (mem_ball_zero_iff.mp hz))
    rw [Complex.add_re, Complex.one_re] at this
    exact Real.exp_le_exp.mpr (by linarith)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hgd.differentiableOn (mem_ball_zero_iff.mpr hw) hmax
  have h0 := congrArg norm (heq (mem_ball_self one_pos : (0 : ℂ) ∈ ball 0 1))
  simp only [Function.const_apply] at h0
  rw [hnorm, hnorm, hw0, sub_zero] at h0
  have hp := re_shiftedS_one_pos a b hb1
  have := Real.exp_injective h0
  linarith

/-- Near multiplicities: `|k - m| ≤ 1` gives the key inequality at every `v` (the critical point
nearer to `0` has `Re ≥ 1`). -/
theorem key_of_close (k m : ℕ) (hkm : k ≤ m + 1) (hmk : m ≤ k + 1) (v : ℂ) : KeyAt k m v := by
  rcases le_or_gt ‖v‖ 1 with h | h
  · exact Or.inr ((one_le_re_disk m k hkm v h).trans (Complex.re_le_norm _))
  · have hinv : ‖v⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    exact Or.inl ((one_le_re_disk k m hmk v⁻¹ hinv).trans (Complex.re_le_norm _))

/-- For `k ≤ m + 1` the boundary law is needed only outside the closed unit disk. -/
theorem boundary_of_far (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (hB : ∀ v : ℂ, 1 < ‖v‖ → v.re < 1 → ‖1 + shiftedS m k (1 - v)‖ = 1 →
      1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re) :
    ∀ v : ℂ, v.re < 1 → ‖1 + shiftedS m k (1 - v)‖ = 1 →
      1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re := by
  intro v hre hq
  rcases lt_or_ge 1 ‖v‖ with h | h
  · exact hB v h hre hq
  exfalso
  have hv1 : v ≠ 1 := by intro e; rw [e] at hre; simp at hre
  have hlt : 1 < (1 + shiftedS m k (1 - v)).re := by
    rcases lt_or_eq_of_le h with h' | h'
    · exact one_lt_re_ball m k hk hkm v h'
    · exact one_lt_re_circle (m + k) m k rfl hk hkm v h' hv1
  have := Complex.re_le_norm (1 + shiftedS m k (1 - v))
  linarith

/-- The reduction of `Statement` to the far boundary law: for every pair `3 ≤ k`, `k + 2 ≤ m`,
`Re p ≥ 1` on the arc `|q| = 1`, `Re v < 1`, `|v| > 1`. -/
theorem statement_of_far_boundary
    (H : ∀ k m : ℕ, 3 ≤ k → k + 2 ≤ m → ∀ v : ℂ, 1 < ‖v‖ → v.re < 1 →
      ‖1 + shiftedS m k (1 - v)‖ = 1 → 1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re) : Statement := by
  refine statement_of_key fun k m hk hm v _ _ => (?_ : KeyAt k m v)
  by_cases h2 : k ≤ 2 ∨ m ≤ 2
  · exact key_of_min_le_two k m hk hm h2 v
  by_cases hc : k ≤ m + 1 ∧ m ≤ k + 1
  · exact key_of_close k m hc.1 hc.2 v
  rcases Nat.lt_or_ge (k + 1) m with hkm | hkm
  · exact key_of_boundary k m hk (boundary_of_far k m hk (by omega) (H k m (by omega) hkm)) v
  · apply key_swap
    exact key_of_boundary m k hm
      (boundary_of_far m k hm (by omega) (H m k (by omega) (by omega))) v⁻¹

end DualMeanValueTwo
