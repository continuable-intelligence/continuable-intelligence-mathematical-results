import BorceaDegreeFour.Corner

set_option autoImplicit false

/-!
# The slice inequality in real coordinates (Proposition 18 of the note)

In the normal form of `ConvexBox.lean` and `Corner.lean` write `b = (s - u₁) - i u₂`,
`d = (s + v₁) + i v₂` (in `CornerSplit`, `u = t y`, `v = (1 - t) y`, so `b = s - u`,
`d = s + v`) and `N = ‖y‖`. For a real pole `H` the slice inequality `SliceIneq H b d (1 + N)`
reads `0 < sliceQ H s u₁ u₂ v₁ v₂ N`, where `sliceQ = 8 ‖B‖² T² - ‖A‖² T⁴ - 256 ‖C‖²`
(`T = 1 + N`, `A, B, C` the slice coefficients, written through their real and imaginary parts;
`sliceIneq_of_sliceQ`). The two pieces of `CornerSplit`
are then real polynomial inequalities (`pieceL_real`, `pieceU_real`, generated certificates).
-/

namespace BorceaDegreeFour

/-- `8 ‖B‖² T² - ‖A‖² T⁴ - 256 ‖C‖²` for the slice coefficients with real pole `H`, in the real
coordinates `b = (s - u₁) - i u₂`, `d = (s + v₁) + i v₂`, `T = 1 + N`. -/
def sliceQ (H s u₁ u₂ v₁ v₂ N : ℝ) : ℝ :=
  8 * ((4 * ((s - u₁) + (s + v₁) + ((s - u₁) * (s + v₁) + u₂ * v₂)) -
          6 * H * (1 + (s - u₁) + (s + v₁))) ^ 2 +
        (4 * ((-u₂ + v₂) + ((s - u₁) * v₂ - u₂ * (s + v₁))) - 6 * H * (-u₂ + v₂)) ^ 2) *
      (1 + N) ^ 2 -
    ((12 * H - 3 * (1 + (s - u₁) + (s + v₁))) ^ 2 + (3 * (-u₂ + v₂)) ^ 2) * (1 + N) ^ 4 -
    256 * ((2 * H * ((s - u₁) + (s + v₁) + ((s - u₁) * (s + v₁) + u₂ * v₂)) -
          3 * ((s - u₁) * (s + v₁) + u₂ * v₂)) ^ 2 +
        (2 * H * ((-u₂ + v₂) + ((s - u₁) * v₂ - u₂ * (s + v₁))) -
          3 * ((s - u₁) * v₂ - u₂ * (s + v₁))) ^ 2)

/-- The slice inequality from its real form. -/
theorem sliceIneq_of_sliceQ (H s u₁ u₂ v₁ v₂ N : ℝ) (b d : ℂ) (hb : b = ⟨s - u₁, -u₂⟩)
    (hd : d = ⟨s + v₁, v₂⟩) (h : 0 < sliceQ H s u₁ u₂ v₁ v₂ N) :
    SliceIneq (H : ℂ) b d (1 + N) := by
  have nA : ‖sliceA (H : ℂ) b d‖ ^ 2 =
      (12 * H - 3 * (1 + (s - u₁) + (s + v₁))) ^ 2 + (3 * (-u₂ + v₂)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hb, hd]
    simp only [sliceA, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have nB : ‖sliceB (H : ℂ) b d‖ ^ 2 =
      (4 * ((s - u₁) + (s + v₁) + ((s - u₁) * (s + v₁) + u₂ * v₂)) -
          6 * H * (1 + (s - u₁) + (s + v₁))) ^ 2 +
        (4 * ((-u₂ + v₂) + ((s - u₁) * v₂ - u₂ * (s + v₁))) - 6 * H * (-u₂ + v₂)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hb, hd]
    simp only [sliceB, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have nC : ‖sliceC (H : ℂ) b d‖ ^ 2 =
      (2 * H * ((s - u₁) + (s + v₁) + ((s - u₁) * (s + v₁) + u₂ * v₂)) -
          3 * ((s - u₁) * (s + v₁) + u₂ * v₂)) ^ 2 +
        (2 * H * ((-u₂ + v₂) + ((s - u₁) * v₂ - u₂ * (s + v₁))) -
          3 * ((s - u₁) * v₂ - u₂ * (s + v₁))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hb, hd]
    simp only [sliceC, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  unfold SliceIneq
  rw [nA, nB, nC]
  unfold sliceQ at h
  linarith

end BorceaDegreeFour
