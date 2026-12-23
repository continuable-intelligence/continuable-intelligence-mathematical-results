import ColumnTwoPencil.Axis

set_option autoImplicit false

/-!
# The real and imaginary parts of a real polynomial at `x + iy`

For a real polynomial `P` and real `x, y`, Taylor's formula at `x` gives
`P(x + iy) = Σ_k H_k(x) (iy)^k` with `H_k = hasseDeriv k P`. Hence
`Re P(x + iy) = reT P x y := Σ_k Re(i^k) H_k(x) y^k` and `Im P(x + iy) = y · imQ P x y` with
`imQ P x y := Σ_k Im(i^k) H_k(x) y^(k−1)`, a polynomial in `(x, y)` with `imQ P x 0 = P'(x)`.
These are the smooth equations of the curve `Im P = 0` off the real axis, used at the critical
points and on the vertical asymptote.
-/

open Polynomial ComplexConjugate Filter Topology

namespace ColumnTwoPencil

/-- `T_n` over `ℝ`. -/
noncomputable def Tr (n : ℕ) : ℝ[X] := ∏ k ∈ Finset.range n, (X - C ((k : ℝ) + 1))

theorem Tn_eq_map (n : ℕ) : Tn n = (Tr n).map Complex.ofRealHom := by
  simp [Tn, Tr, Polynomial.map_prod]

theorem hasseDeriv_map_ofReal (k : ℕ) (P : ℝ[X]) :
    hasseDeriv k (P.map Complex.ofRealHom) = (hasseDeriv k P).map Complex.ofRealHom := by
  ext m
  simp [hasseDeriv_coeff]

/-- Taylor's formula at a real point in the imaginary direction. -/
theorem eval_map_ofReal_add (P : ℝ[X]) (x y : ℝ) :
    (P.map Complex.ofRealHom).eval ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∑ k ∈ Finset.range (P.natDegree + 2),
        (((hasseDeriv k P).eval x : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range' (n := P.natDegree + 2)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylor_coeff, hasseDeriv_map_ofReal, eval_map, ← Complex.ofRealHom_eq_coe,
      eval₂_at_apply]
    rfl
  · rw [natDegree_taylor, natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    omega

/-- `Re P(x + iy)`. -/
noncomputable def reT (P : ℝ[X]) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 2), (Complex.I ^ k).re * (hasseDeriv k P).eval x * y ^ k

/-- `Im P(x + iy) / y`, extended to `y = 0` by `P'(x)`. -/
noncomputable def imQ (P : ℝ[X]) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 2),
    (Complex.I ^ k).im * (hasseDeriv k P).eval x * y ^ (k - 1)

theorem re_eval_map_ofReal (P : ℝ[X]) (x y : ℝ) :
    ((P.map Complex.ofRealHom).eval ((x : ℂ) + (y : ℂ) * Complex.I)).re = reT P x y := by
  rw [eval_map_ofReal_add, Complex.re_sum, reT]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem im_eval_map_ofReal (P : ℝ[X]) (x y : ℝ) :
    ((P.map Complex.ofRealHom).eval ((x : ℂ) + (y : ℂ) * Complex.I)).im = y * imQ P x y := by
  rw [eval_map_ofReal_add, Complex.im_sum, imQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem contDiff_eval_real (P : ℝ[X]) : ContDiff ℝ 1 (fun x : ℝ => P.eval x) := by
  simpa [Polynomial.aeval_def] using (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1)

theorem contDiff_reT (P : ℝ[X]) : ContDiff ℝ 1 (fun p : ℝ × ℝ => reT P p.1 p.2) := by
  unfold reT
  refine ContDiff.sum fun k _ => ?_
  exact (contDiff_const.mul ((contDiff_eval_real _).comp contDiff_fst)).mul
    (contDiff_snd.pow k)

theorem contDiff_imQ (P : ℝ[X]) : ContDiff ℝ 1 (fun p : ℝ × ℝ => imQ P p.1 p.2) := by
  unfold imQ
  refine ContDiff.sum fun k _ => ?_
  exact (contDiff_const.mul ((contDiff_eval_real _).comp contDiff_fst)).mul
    (contDiff_snd.pow (k - 1))

theorem imQ_zero (P : ℝ[X]) (x : ℝ) : imQ P x 0 = P.derivative.eval x := by
  rw [imQ, Finset.sum_eq_single 1]
  · simp [hasseDeriv_one]
  · intro k _ hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · simp
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The derivative of `imQ` along a line through `(x, 0)`: only the term `P'` survives. -/
theorem hasDerivAt_imQ_line (P : ℝ[X]) (x : ℝ) (v : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => imQ P (x + s * v.1) (s * v.2))
      (P.derivative.derivative.eval x * v.1) 0 := by
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 2),
      HasDerivAt (fun s : ℝ => (Complex.I ^ k).im * (hasseDeriv k P).eval (x + s * v.1) *
        (s * v.2) ^ (k - 1))
        ((Complex.I ^ k).im * ((hasseDeriv k P).derivative.eval (x + 0 * v.1) * v.1) *
            (0 * v.2) ^ (k - 1) +
          (Complex.I ^ k).im * (hasseDeriv k P).eval (x + 0 * v.1) *
            ((k - 1 : ℕ) * (0 * v.2) ^ (k - 1 - 1) * v.2)) 0 := by
    intro k _
    have h1 : HasDerivAt (fun s : ℝ => x + s * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x
    have h2' := ((hasseDeriv k P).hasDerivAt (x + 0 * v.1)).comp
      (h := fun s : ℝ => x + s * v.1) 0 h1
    have h2 : HasDerivAt (fun s : ℝ => (hasseDeriv k P).eval (x + s * v.1))
        ((hasseDeriv k P).derivative.eval (x + 0 * v.1) * v.1) 0 := h2'
    have h3 : HasDerivAt (fun s : ℝ => s * v.2) v.2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.2
    exact (h2.const_mul _).mul (h3.fun_pow (k - 1))
  have hsum := HasDerivAt.fun_sum hterm
  unfold imQ
  refine hsum.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp [hasseDeriv_one]
  · intro k _ hk
    rcases k with _ | _ | _ | k
    · simp
    · exact absurd rfl hk
    · simp
    · simp
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end ColumnTwoPencil
