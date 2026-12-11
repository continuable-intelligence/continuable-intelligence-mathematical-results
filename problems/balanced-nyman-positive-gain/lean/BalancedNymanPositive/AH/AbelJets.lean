import BalancedNymanPositive.AH.AbelPacket

/-! Fourier transforms of all the actual unilateral polynomially weighted
Abel packets, with their exact factorials and frequency normalizations. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Set Filter Complex FourierTransform Topology
noncomputable section

def pexp (k : ℕ) (z : ℂ) (y : ℝ) : ℂ := (y:ℂ)^k * exp (z*y)

theorem norm_pexp (k : ℕ) (z : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ‖pexp k z y‖ = y^k * Real.exp (z.re*y) := by
  simp [pexp,norm_pow,norm_exp,mul_re,Real.norm_eq_abs,abs_of_nonneg hy]

theorem pexp_integrable (k : ℕ) (z : ℂ) (hz : z.re < 0) :
    IntegrableOn (pexp k z) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(k:ℝ)) (p:=1) (b:= -z.re)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) (by linarith)
  simp only [Real.rpow_natCast,Real.rpow_one,neg_neg] at h
  refine h.mono' (by unfold pexp; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with y hy
  exact (norm_pexp k z (le_of_lt hy)).le

private theorem pexp_tendsto (k : ℕ) (z : ℂ) (hz : z.re < 0) :
    Tendsto (pexp k z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (-z.re) (by linarith)
  simp only [Real.rpow_natCast,neg_neg] at h
  apply h.congr'; filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  exact (norm_pexp k z hy).symm

/-- Complex Laplace integral with an integer moment and a genuine
right-half-plane parameter. -/
theorem laplace_jet (k : ℕ) (z : ℂ) (hz : z.re < 0) :
    (∫ y : ℝ in Ioi 0, (y:ℂ)^k * exp (z*y)) = (k.factorial : ℂ) / (-z)^(k+1) := by
  have hn : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  induction k with
  | zero => simp [integral_exp_mul_complex_Ioi hz,div_eq_mul_inv]
  | succ k ih =>
    let u := fun y : ℝ => (y:ℂ)^(k+1)
    let v := fun y : ℝ => exp (z*(y:ℂ))
    let up := fun y : ℝ => ((k+1:ℕ):ℂ)*(y:ℂ)^k
    let vp := fun y : ℝ => z*exp (z*(y:ℂ))
    have hu (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt u (up x) x := by
      simpa [u,up] using (hasDerivAt_pow (k+1) (x:ℂ)).comp_ofReal
    have hv (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt v (vp x) x := by
      have h := ((Complex.hasDerivAt_exp (z*(x:ℂ))).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).const_mul
          z)).comp_ofReal
      simpa [v,vp,mul_comm] using h
    have hs : IntegrableOn (u*vp) (Ioi 0) := by
      apply ((pexp_integrable (k+1) z hz).const_mul z).congr
      apply ae_of_all; intro y; dsimp [u,vp,pexp]; ring
    have ht : IntegrableOn (up*v) (Ioi 0) := by
      apply ((pexp_integrable k z hz).const_mul ((k+1:ℕ):ℂ)).congr
      apply ae_of_all; intro y; dsimp [up,v,pexp]; ring
    have h0 : Tendsto (u*v) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (u*v) := by dsimp [u,v]; fun_prop
      simpa [u,v] using (hcont.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi 0)
    have htop : Tendsto (u*v) atTop (𝓝 0) := pexp_tendsto (k+1) z hz
    have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hs ht h0 htop
    change (∫ x : ℝ in Ioi 0, (x:ℂ)^(k+1) * (z * exp (z*x))) =
        0 - 0 - ∫ x : ℝ in Ioi 0, (((k+1:ℕ):ℂ)*(x:ℂ)^k) * exp (z*x) at h
    simp_rw [show ∀ x : ℝ, (x:ℂ)^(k+1) * (z * exp (z*x)) =
        z*((x:ℂ)^(k+1)* exp (z*x)) by intro x; ring,
      show ∀ x : ℝ, (((k+1:ℕ):ℂ)*(x:ℂ)^k) * exp (z*x) = ((k+1:ℕ):ℂ)*((x:ℂ)^k * exp (z*x))
          by intro x; ring] at h
    rw [integral_const_mul,integral_const_mul,ih] at h
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn] at h ⊢
    linear_combination -h

def jet (k : ℕ) (ν δ y : ℝ) : ℂ := (y:ℂ)^k * initial ν δ y

theorem fourier_jet (k : ℕ) (ν δ : ℝ) (hd : 0 < δ) (ξ : ℝ) :
    𝓕 (jet k ν δ) ξ = (k.factorial:ℂ) / ((δ:ℂ)+↑(2*Real.pi*(ξ-ν))*I)^(k+1) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let z : ℂ := -((δ:ℂ)+↑(2*Real.pi*(ξ-ν))*I)
  have h : (fun y : ℝ => exp (↑(-2*Real.pi*y*ξ)*I) • jet k ν δ y) =
      (Ioi (0:ℝ)).indicator (pexp k z) := by
    funext y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp only [jet,initial,indicator_of_mem hy,smul_eq_mul,pexp]
      rw [mul_left_comm,←exp_add]
      congr 2; dsimp [z]; push_cast; ring
    · simp [jet,initial,hy]
  rw [h,integral_indicator measurableSet_Ioi]
  have hζ : z.re < 0 := by simpa [z]
  simpa [pexp,z] using laplace_jet k z hζ

end
end ArithmeticHeight.AbelPacket
