import BalancedNymanPositive.AH.Multiplier

/-! The two multipliers in NBS4 and NBS9 on the critical line, with the
gamma quotient defined directly even at a zeta zero. -/
namespace ArithmeticHeight.CriticalSymbols
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section

/-- The frequency argument uses the cycles convention of Mathlib's Fourier
transform. Thus t^{-ρ} has carrier ν when Im ρ = 2πν. -/
def coordinate (ν : ℝ) : ℂ := 1/2 + ↑(2*Real.pi*ν) * I

@[simp] theorem coordinate_re (ν : ℝ) : (coordinate ν).re = 1/2 := by simp [coordinate]

theorem reflected (ν : ℝ) : 1 - coordinate ν = conj (coordinate ν) := by
  apply Complex.ext <;> norm_num [coordinate]

theorem coordinate_continuous : Continuous coordinate := by unfold coordinate; fun_prop

private theorem coordinate_nonzero (ν : ℝ) : coordinate ν ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

private theorem gamma_nonzero (ν : ℝ) : Gammaℝ (coordinate ν) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp)

private theorem reflected_nonzero (ν : ℝ) : 1-coordinate ν ≠ 0 := by
  rw [reflected]; exact (map_ne_zero _).mpr (coordinate_nonzero ν)

private theorem gamma_conjugation (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : (↑Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_nonneg]; exact Real.pi_ne_zero.symm
  have htwo : conj (2:ℂ) = 2 := by exact Complex.conj_ofReal (2:ℝ)
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  congr 1
  · rw [show -(conj s)/2 = conj (-s/2) by simp [htwo], Complex.cpow_conj _ _ harg,
      Complex.conj_ofReal]
  · rw [show (conj s)/2 = conj (s/2) by simp [htwo], Complex.Gamma_conj]

private theorem gamma_continuous : Continuous (fun ν => Gammaℝ (coordinate ν)) := by
  have h := differentiable_Gammaℝ_inv.continuous.comp coordinate_continuous
  have hh : Continuous (fun ν => ((Gammaℝ (coordinate ν))⁻¹)⁻¹) := h.inv₀ (fun ν => inv_ne_zero
      (gamma_nonzero ν))
  simpa only [inv_inv] using hh

def w (ν : ℝ) : ℂ := coordinate ν / (coordinate ν - 1)

def v (ν : ℝ) : ℂ := (coordinate ν / (1-coordinate ν))^3 *
    (Gammaℝ (coordinate ν) / Gammaℝ (1-coordinate ν))

theorem w_norm (ν : ℝ) : ‖w ν‖ = 1 := by
  rw [w, norm_div, ← norm_neg (coordinate ν - 1), neg_sub, reflected, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (coordinate_nonzero ν))]

theorem v_norm (ν : ℝ) : ‖v ν‖ = 1 := by
  simp [v, reflected, gamma_conjugation, norm_pow, gamma_nonzero, coordinate_nonzero]

theorem w_continuous : Continuous w :=
  coordinate_continuous.div (coordinate_continuous.sub continuous_const) fun ν => by
    simpa [sub_eq_zero] using (sub_ne_zero.mp (reflected_nonzero ν)).symm

theorem v_continuous : Continuous v := by
  unfold v
  simp only [reflected,gamma_conjugation]
  exact ((coordinate_continuous.div (Complex.continuous_conj.comp coordinate_continuous)
    (fun ν => (map_ne_zero _).mpr (coordinate_nonzero ν))).pow 3).mul
    (gamma_continuous.div (Complex.continuous_conj.comp gamma_continuous)
      (fun ν => (map_ne_zero _).mpr (gamma_nonzero ν)))

/-- The reflected generator identity holds even at zeta zeros. No division
by ζ occurs in this form of the functional equation. -/
theorem reflection_symbol (ν : ℝ) :
    v ν * ((coordinate ν - 1) * riemannZeta (coordinate ν) / coordinate ν ^ 2) =
      ((1 - coordinate ν) - 1) * riemannZeta (1-coordinate ν) / (1-coordinate ν)^2 := by
  let s := coordinate ν
  have hs : s ≠ 0 := coordinate_nonzero ν
  have hr : 1-s ≠ 0 := reflected_nonzero ν
  have hg : Gammaℝ (1-s) ≠ 0 := by
    dsimp [s]; rw [reflected, gamma_conjugation]; exact (map_ne_zero _).mpr (gamma_nonzero ν)
  have he : Gammaℝ s * riemannZeta s = Gammaℝ (1-s) * riemannZeta (1-s) := by
    rw [riemannZeta_def_of_ne_zero hs, riemannZeta_def_of_ne_zero hr, completedRiemannZeta_one_sub]
    field_simp [hg, show Gammaℝ s ≠ 0 from gamma_nonzero ν]
  change ((s / (1-s))^3 * (Gammaℝ s / Gammaℝ (1-s))) * ((s-1)*riemannZeta s / s^2) =
    ((1-s)-1)*riemannZeta (1-s)/(1-s)^2
  calc
    _ = ((-s/(1-s)^2) / Gammaℝ (1-s)) * (Gammaℝ s * riemannZeta s) := by field_simp [hs,hr,hg]; ring
    _ = _ := by rw [he]; field_simp [hs,hr,hg]; ring

/-- The localization lemma applied to W with its actual symbol. -/
theorem w_localizes (q : ℝ → ℂ) (hi : Integrable q) (h₂ : MemLp q 2)
    (ν ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ hT : 0 < T,
      let g := (PacketLocalization.wave_memLp ν T hT q hi h₂).toLp (PacketLocalization.wave ν T q)
      ‖PacketLocalization.multiplier w w_continuous.measurable 1 (fun ξ => (w_norm ξ).le) g -
        w ν • g‖^2 < ε*T :=
  PacketLocalization.physical_packet_localizes q hi h₂ w w_continuous.measurable ν
    w_continuous.continuousAt 1 (fun ξ => (w_norm ξ).le) ε hε

/-- The symbol of V* is the complex conjugate of the V-symbol. -/
theorem conjugate_v_localizes (q : ℝ → ℂ) (hi : Integrable q) (h₂ : MemLp q 2)
    (ν ε : ℝ) (hε : 0 < ε) :
    let v' := fun ξ => conj (v ξ)
    let hm := (Complex.continuous_conj.comp v_continuous).measurable
    let hb := fun ξ => (Complex.norm_conj _).trans_le (v_norm ξ).le
    ∀ᶠ T : ℝ in atTop, ∀ hT : 0 < T,
      let g := (PacketLocalization.wave_memLp ν T hT q hi h₂).toLp (PacketLocalization.wave ν T q)
      ‖PacketLocalization.multiplier v' hm 1 hb g - v' ν • g‖^2 < ε*T := by
  apply PacketLocalization.physical_packet_localizes q hi h₂ _ _ ν _ 1 _ ε hε
  exact (Complex.continuous_conj.comp v_continuous).continuousAt

end
end ArithmeticHeight.CriticalSymbols
