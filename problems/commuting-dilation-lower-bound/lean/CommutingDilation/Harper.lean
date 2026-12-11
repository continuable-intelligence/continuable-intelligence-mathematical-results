import CommutingDilation.Statement

set_option autoImplicit false

/-!
# The Harper form of a pair of a shift and a clock

For a positive supersolution of the zero-phase Harper matrix the bound `t` holds at all phases: the
phase of the shift is removed by passing to absolute values, the phase of the clock by the Fourier
transform of `ℤ / r`, which exchanges the two unitaries.
-/

namespace CommutingDilation

open Matrix


variable {r : ℕ} [NeZero r]

/-- A positive supersolution bounds the form with an arbitrary phase of the shift. -/
theorem shift_form_le (c w : ZMod r → ℝ) (t : ℝ) (hw : ∀ j, 0 < w j)
    (h : ∀ j, w (j - 1) + w (j + 1) + c j * w j ≤ t * w j) (α : ℂ) (hα : ‖α‖ ≤ 1)
    (x : ZMod r → ℂ) :
    2 * (α * ∑ j, star (x j) * x (j + 1)).re + ∑ j, c j * ‖x j‖ ^ 2 ≤ t * ∑ j, ‖x j‖ ^ 2 := by
  have h1 : ∀ j, 2 * (α * (star (x j) * x (j + 1))).re ≤
      w (j + 1) / w j * ‖x j‖ ^ 2 + w j / w (j + 1) * ‖x (j + 1)‖ ^ 2 := by
    intro j
    have h2 : (α * (star (x j) * x (j + 1))).re ≤ ‖x j‖ * ‖x (j + 1)‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_of_le_one_left (by positivity) hα
    have hj := hw j
    have hj' := hw (j + 1)
    have h3 : w (j + 1) / w j * ‖x j‖ ^ 2 + w j / w (j + 1) * ‖x (j + 1)‖ ^ 2 -
        2 * (‖x j‖ * ‖x (j + 1)‖) =
        (w (j + 1) * ‖x j‖ - w j * ‖x (j + 1)‖) ^ 2 / (w j * w (j + 1)) := by
      field_simp
      ring
    have h4 : 0 ≤ (w (j + 1) * ‖x j‖ - w j * ‖x (j + 1)‖) ^ 2 / (w j * w (j + 1)) := by positivity
    linarith
  have h5 : ∑ j, w j / w (j + 1) * ‖x (j + 1)‖ ^ 2 = ∑ j, w (j - 1) / w j * ‖x j‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => by simp
  have h6 : 2 * (α * ∑ j, star (x j) * x (j + 1)).re ≤
      ∑ j, (w (j + 1) / w j + w (j - 1) / w j) * ‖x j‖ ^ 2 := by
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Finset.sum_add_distrib, h5, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h7 : ∑ j, (w (j + 1) / w j + w (j - 1) / w j) * ‖x j‖ ^ 2 ≤
      ∑ j, (t - c j) * ‖x j‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← add_div, div_le_iff₀ (hw j)]
    linarith [h j]
  have h8 : ∑ j, (t - c j) * ‖x j‖ ^ 2 = t * ∑ j, ‖x j‖ ^ 2 - ∑ j, c j * ‖x j‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- The Fourier transform with respect to the character `χ`. -/
noncomputable def fourier (χ : AddChar (ZMod r) ℂ) (y : ZMod r → ℂ) (k : ZMod r) : ℂ :=
  ∑ j, χ (k * j) * y j

theorem star_char (χ : AddChar (ZMod r) ℂ) (a : ZMod r) : star (χ a) = χ (-a) := by
  rw [AddChar.map_neg_eq_conj]
  rfl

theorem fourier_form (χ : AddChar (ZMod r) ℂ) (hχ : χ.IsPrimitive) (y : ZMod r → ℂ)
    (s u : ZMod r) :
    ∑ k, star (fourier χ y k) * (χ (k * s) * fourier χ y (k + u)) =
      r * ∑ j, χ (u * j) * (star (y (j + s)) * y j) := by
  have h1 : ∀ k, star (fourier χ y k) * (χ (k * s) * fourier χ y (k + u)) =
      ∑ l, ∑ j, χ (k * (j + s - l)) * (χ (u * j) * (star (y l) * y j)) := by
    intro k
    rw [fourier, fourier, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : χ (k * (j + s - l)) * χ (u * j) = χ (-(k * l)) * χ (k * s) * χ ((k + u) * j) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [star_mul', star_char]
    linear_combination (-(star (y l) * y j)) * e
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ l, ∑ k, ∑ j, χ (k * (j + s - l)) * (χ (u * j) * (star (y l) * y j)) =
      ∑ j, if l = j + s then (r : ℂ) * (χ (u * j) * (star (y l) * y j)) else 0 := by
    intro l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, AddChar.sum_mulShift _ hχ, ZMod.card]
    by_cases hl : l = j + s
    · rw [if_pos hl, if_pos (by rw [hl, sub_self])]
    · rw [if_neg hl, if_neg fun h => hl (sub_eq_zero.1 h).symm, Nat.cast_zero, zero_mul]
  simp only [h2]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (j + s), if_pos (Finset.mem_univ _)]

/-- The Harper form at all phases. -/
theorem harper_form_le (χ : AddChar (ZMod r) ℂ) (hχ : χ.IsPrimitive) (w : ZMod r → ℝ) (t : ℝ)
    (hw : ∀ j, 0 < w j) (h : ∀ j, w (j - 1) + w (j + 1) + 2 * (χ j).re * w j ≤ t * w j)
    (α β : ℂ) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (x : ZMod r → ℂ) :
    2 * (α * ∑ j, star (x j) * x (j + 1)).re + 2 * (β * ∑ j, χ j * (star (x j) * x j)).re ≤
      t * ∑ j, ‖x j‖ ^ 2 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  let y : ZMod r → ℂ := fun j => ((‖x j‖ : ℝ) : ℂ)
  have hy : ∀ a b, star (y a) * y b = ((‖x a‖ * ‖x b‖ : ℝ) : ℂ) := by
    intro a b
    simp only [y, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hxx : ∀ j, star (x j) * x j = ((‖x j‖ * ‖x j‖ : ℝ) : ℂ) := by
    intro j
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq]
  have F := shift_form_le (fun k => 2 * (χ k).re) w t hw h β hβ (fourier χ y)
  have n0 : ∀ k, star (fourier χ y k) * fourier χ y k = ((‖fourier χ y k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  -- the three identities
  have P0 : ∑ k, ‖fourier χ y k‖ ^ 2 = r * ∑ j, ‖x j‖ ^ 2 := by
    have := fourier_form χ hχ y 0 0
    simp only [mul_zero, zero_mul, add_zero, AddChar.map_zero_eq_one, one_mul, n0, hy] at this
    have h' : ((∑ k, ‖fourier χ y k‖ ^ 2 : ℝ) : ℂ) = ((r * ∑ j, ‖x j‖ * ‖x j‖ : ℝ) : ℂ) := by
      push_cast
      push_cast at this
      exact this
    rw [Complex.ofReal_inj] at h'
    rw [h']
    simp only [sq]
  have P1 : ∑ k, 2 * (χ k).re * ‖fourier χ y k‖ ^ 2 = r * ∑ j, 2 * (‖x j‖ * ‖x (j + 1)‖) := by
    have := fourier_form χ hχ y 1 0
    simp only [mul_one, zero_mul, add_zero, AddChar.map_zero_eq_one, one_mul, hy] at this
    have h' := congrArg Complex.re this
    rw [Complex.re_sum] at h'
    have e1 : ∀ k, (star (fourier χ y k) * (χ k * fourier χ y k)).re =
        (χ k).re * ‖fourier χ y k‖ ^ 2 := by
      intro k
      rw [mul_left_comm, n0, Complex.re_mul_ofReal]
    simp only [e1] at h'
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h'
    calc ∑ k, 2 * (χ k).re * ‖fourier χ y k‖ ^ 2
        = 2 * ∑ k, (χ k).re * ‖fourier χ y k‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = r * ∑ j, 2 * (‖x j‖ * ‖x (j + 1)‖) := by
          rw [h', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have P2 : ∑ k, star (fourier χ y k) * fourier χ y (k + 1) =
      r * ∑ j, χ j * (star (x j) * x j) := by
    have := fourier_form χ hχ y 0 1
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, add_zero, hy] at this
    simp only [this, hxx]
  rw [P0, P1, P2] at F
  have G : (α * ∑ j, star (x j) * x (j + 1)).re ≤ ∑ j, ‖x j‖ * ‖x (j + 1)‖ := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    exact mul_le_of_le_one_left (by positivity) hα
  have F2 : 2 * (β * (r * ∑ j, χ j * (star (x j) * x j))).re =
      r * (2 * (β * ∑ j, χ j * (star (x j) * x j)).re) := by
    rw [mul_left_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    ring
  rw [F2, ← Finset.mul_sum] at F
  have F3 : (r : ℝ) * (2 * (β * ∑ j, χ j * (star (x j) * x j)).re +
      2 * ∑ j, ‖x j‖ * ‖x (j + 1)‖) ≤ r * (t * ∑ j, ‖x j‖ ^ 2) := by
    calc _ = _ := by ring
      _ ≤ _ := F
      _ = _ := by ring
  have := le_of_mul_le_mul_left F3 hr
  linarith

end CommutingDilation
