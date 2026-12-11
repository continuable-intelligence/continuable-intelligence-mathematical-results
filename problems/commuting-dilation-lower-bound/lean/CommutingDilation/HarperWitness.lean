import CommutingDilation.Block
import CommutingDilation.Harper

set_option autoImplicit false

/-!
# The witness of a shift and a clock
-/

namespace CommutingDilation

open Matrix
open scoped ComplexOrder

theorem posSemidef_one_sub_rePart {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (h : ∀ x : n → ℂ, (star x ⬝ᵥ (M *ᵥ x)).re ≤ ∑ j, ‖x j‖ ^ 2) :
    (1 - rePart M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_one, (rePart_isHermitian M).eq]
  · have e1 : star x ⬝ᵥ (Mᴴ *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ x)) := by
      rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
    have e2 : star x ⬝ᵥ x = ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    have e3 : star x ⬝ᵥ ((1 - rePart M) *ᵥ x) =
        ((∑ j, ‖x j‖ ^ 2 - (star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, e2, rePart, smul_mulVec, add_mulVec,
        dotProduct_smul, dotProduct_add, e1, Complex.ofReal_sub, Complex.re_eq_add_conj,
        smul_eq_mul, Complex.star_def]
      ring
    rw [e3]
    exact_mod_cast sub_nonneg.2 (h x)

variable {r : ℕ} [NeZero r]

/-- The adjoint of the cyclic shift: `(S* x) j = x (j + 1)`. -/
def shiftAdj (r : ℕ) : Matrix (ZMod r) (ZMod r) ℂ :=
  Matrix.of fun j k => if k = j + 1 then 1 else 0

theorem shiftAdj_mulVec (x : ZMod r → ℂ) (j : ZMod r) : (shiftAdj r *ᵥ x) j = x (j + 1) := by
  rw [mulVec, dotProduct]
  simp [shiftAdj]

theorem shiftAdj_mul : shiftAdj r * (shiftAdj r)ᴴ = 1 := by
  ext j k
  rw [mul_apply]
  simp [shiftAdj, one_apply, eq_comm]

theorem shiftAdj_mul' : (shiftAdj r)ᴴ * shiftAdj r = 1 :=
  mul_eq_one_comm.1 shiftAdj_mul

theorem isPrimitive_mulShift (p : ZMod r) (hp : IsUnit p) :
    ((ZMod.stdAddChar (N := r)).mulShift p).IsPrimitive := by
  intro a ha
  have h := ZMod.isPrimitive_stdAddChar r (a := p * a) (fun h => ha (hp.mul_right_eq_zero.1 h))
  intro h'
  refine h ?_
  ext x
  have := DFunLike.congr_fun h' x
  simpa [AddChar.mulShift_apply, mul_assoc] using this

theorem re_stdAddChar (k : ZMod r) :
    (ZMod.stdAddChar k).re = Real.cos (2 * Real.pi * (k.val / r)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have : (2 * Real.pi * Complex.I * (k.val : ℂ) / r : ℂ) =
      ((2 * Real.pi * (k.val / r) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- A positive supersolution of a Harper matrix gives a witness of value `4 / t`. -/
theorem HarperSupersolution.hasWitness {p : ZMod r} {w : ZMod r → ℝ} {t : ℝ}
    (hp : IsUnit p) (h : HarperSupersolution r p w t) : 0 < t ∧ HasWitness 2 (4 / t) := by
  obtain ⟨hw, hsup⟩ := h
  have ht : 0 < t := by
    have h0 := hsup 0
    have h1 := hw (0 - 1)
    have h2 := hw (0 + 1)
    have h3 := hw 0
    simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one] at h0
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.2 h3.le)]
  refine ⟨ht, ?_⟩
  let χ : AddChar (ZMod r) ℂ := (ZMod.stdAddChar (N := r)).mulShift p
  have hχ : χ.IsPrimitive := isPrimitive_mulShift p hp
  have hre : ∀ j, (χ j).re = Real.cos (2 * Real.pi * ((p * j).val / r)) := fun j => by
    rw [← re_stdAddChar]
    rfl
  let D : Matrix (ZMod r) (ZMod r) ℂ := diagonal fun j => χ j
  have hD : D * Dᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    rw [Pi.star_apply, star_char, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  let a : ℂ := ((2 / t : ℝ) : ℂ)
  refine ⟨ZMod r, inferInstance, inferInstance, inferInstance, ![(shiftAdj r)ᴴ, Dᴴ],
    ![a • shiftAdj r, a • D], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using shiftAdj_mul
    · simpa using hD
  · intro z
    refine posSemidef_one_sub_rePart _ fun x => ?_
    have hq : star x ⬝ᵥ ((∑ i, (z i : ℂ) • (![a • shiftAdj r, a • D] : Fin 2 → _) i) *ᵥ x) =
        a * ((z 0 : ℂ) * ∑ j, star (x j) * x (j + 1) +
          (z 1 : ℂ) * ∑ j, χ j * (star (x j) * x j)) := by
      rw [Fin.sum_univ_two]
      simp only [cons_val_zero, cons_val_one, add_mulVec, smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have e1 : star x ⬝ᵥ (shiftAdj r *ᵥ x) = ∑ j, star (x j) * x (j + 1) := by
        simp only [dotProduct, shiftAdj_mulVec, Pi.star_apply]
      have e2 : star x ⬝ᵥ (D *ᵥ x) = ∑ j, χ j * (star (x j) * x j) := by
        simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2]
      ring
    have hf := harper_form_le χ hχ w t hw (fun j => by rw [hre]; exact hsup j) (z 0 : ℂ) (z 1 : ℂ)
      (Circle.norm_coe _).le (Circle.norm_coe _).le x
    rw [hq, Complex.re_ofReal_mul, Complex.add_re]
    have e : 2 / t * (((z 0 : ℂ) * ∑ j, star (x j) * x (j + 1)).re +
        ((z 1 : ℂ) * ∑ j, χ j * (star (x j) * x j)).re) =
        (2 * ((z 0 : ℂ) * ∑ j, star (x j) * x (j + 1)).re +
          2 * ((z 1 : ℂ) * ∑ j, χ j * (star (x j) * x j)).re) / t := by ring
    rw [e, div_le_iff₀ ht]
    exact hf.trans_eq (mul_comm _ _)
  · rw [Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, smul_mul_assoc, shiftAdj_mul, hD, trace_smul,
      trace_one, smul_eq_mul]
    have e : a * (Fintype.card (ZMod r) : ℂ) + a * (Fintype.card (ZMod r) : ℂ) =
        ((4 / t * Fintype.card (ZMod r) : ℝ) : ℂ) := by
      simp only [a]
      push_cast
      ring
    rw [e, Complex.ofReal_re]

end CommutingDilation
