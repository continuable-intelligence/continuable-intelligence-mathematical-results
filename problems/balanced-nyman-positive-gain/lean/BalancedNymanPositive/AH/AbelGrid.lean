import BalancedNymanPositive.AH.AbelAnnihilator
import BalancedNymanPositive.AH.AbelWave

/-! The phase-normalized simple-pole test annihilates the original reciprocal
grid and approximates its explicit wave in squared energy o(T). -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols CompactGenerator
    LogCoordinate
open scoped ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

theorem W_shift_logA (h : ℝ) : W (shift h logA) = -shift h logFr := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  apply FT.injective; rw [map_neg]; apply Lp.ext
  have hi : Integrable (lg rawA) := integrable_lg_of_mellinConvergent
    (show MellinConvergent rawA (1/2) from (mellin_generator (by norm_num) (by norm_num)).1)
  have hf : Integrable (lg rawFr) := integrable_lg_of_mellinConvergent
    (show MellinConvergent rawFr (1/2) from Cutoff.mellinConvergent_fr (by norm_num) (by norm_num))
  filter_upwards [fourier_unitaryMultiplier w w_continuous.measurable w_norm (shift h logA),
    CompactGenerator.fourier_shift h (lg rawA) hi (memLp_lg rawA_memLp),
    CompactGenerator.fourier_shift h (lg rawFr) hf (memLp_lg rawFr_memLp),Lp.coeFn_neg (FT (shift
        h logFr))]
    with ν hu ha hb hn
  change FT (W (shift h logA)) ν = _ at hu
  change FT (shift h logA) ν = _ at ha; change FT (shift h logFr) ν = _ at hb
  rw [hu,ha,hn]; change _ = - FT (shift h logFr) ν
  rw [hb,fourier_lg,fourier_lg]
  have hA : mellin rawA (coordinate ν) = (coordinate ν-1)*riemannZeta (coordinate ν)/(coordinate
      ν)^2 :=
    (mellin_generator (by norm_num) (by norm_num)).2
  have hF : mellin rawFr (coordinate ν) = -(riemannZeta (coordinate ν)/coordinate ν) :=
    Cutoff.mellin_fr (by norm_num) (by norm_num)
  have h0 : coordinate ν ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h1 : coordinate ν - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  simp only [hA,hF,w,Circle.smul_def,smul_eq_mul]
  field_simp

def test (T ν : ℝ) : LogSpace := conj (w ν) • W (limitPacket T ν)

def gridRaw (n : ℕ) (t : ℝ) : ℂ := Cutoff.generatorFn n t

theorem gridMem (n : ℕ) : MemLp (gridRaw n) 2 Cutoff.μ :=
  Complex.ofRealCLM.comp_memLp' (Cutoff.generator_memLp n)

theorem grid_shift (n : ℕ) :
    logarithmic (gridMem n) = (Real.exp (Real.log (Cutoff.scale n) / 2) : ℂ) •
      shift (Real.log (Cutoff.scale n)) logFr := by
  let θ := Cutoff.scale n
  have hpos : 0 < θ := by dsimp [θ,Cutoff.scale]; positivity
  let h := Real.log θ
  have hs : ((memLp_lg rawFr_memLp).comp_measurePreserving (measurePreserving_add_right volume
      h)).toLp _ =
      shift h logFr := Lp.toLp_compMeasurePreserving (memLp_lg rawFr_memLp)
          (measurePreserving_add_right volume h)
  rw [←hs]
  apply Lp.ext
  filter_upwards [(memLp_lg (gridMem n)).coeFn_toLp,
    Lp.coeFn_smul (↑(Real.exp (h/2)):ℂ) (((memLp_lg rawFr_memLp).comp_measurePreserving
      (measurePreserving_add_right volume h)).toLp _),
    ((memLp_lg rawFr_memLp).comp_measurePreserving (measurePreserving_add_right volume
        h)).coeFn_toLp] with y ha hb hc
  change logarithmic (gridMem n) y = _ at ha
  rw [ha,hb]
  change lg (gridRaw n) y = (Real.exp (h/2):ℂ) * _
  rw [hc]
  have e : Real.exp (-(y+h)) = Real.exp (-y)/θ := by
    rw [neg_add,Real.exp_add,Real.exp_neg h,Real.exp_log hpos,div_eq_mul_inv]
  have eg : (Real.exp (-(y+h)))⁻¹ = θ / Real.exp (-y) := by rw [e,inv_div]
  have eq : rawFr (Real.exp (-(y+h))) = gridRaw n (Real.exp (-y)) := by
    change ((Int.fract ((Real.exp (-(y+h)))⁻¹) : ℝ):ℂ) = ((Int.fract (θ/Real.exp (-y)) : ℝ):ℂ)
    rw [eg]
  simp only [Function.comp_apply,lg,eq,Complex.real_smul]
  rw [←mul_assoc,← Complex.ofReal_mul,←Real.exp_add]
  congr 3; ring

/-- Actual reciprocal-integer generator, with unitary coordinate scaling
included. There is no free test and no assumed annihilation property. -/
theorem test_annihilates_grid (T ν : ℝ) (n : ℕ) (hT : -Real.log (Cutoff.scale n) ≤ T)
    (hz : riemannZeta (coordinate ν) = 0) : ⟪test T ν,logarithmic (gridMem n)⟫ = 0 := by
  have hp : 0 < Cutoff.scale n := by unfold Cutoff.scale; positivity
  have hle : Cutoff.scale n ≤ 1 := by
    unfold Cutoff.scale
    exact (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h := annihilates_dilate T ν (Cutoff.scale n) hp hle hT hz
  have e := W.inner_map_map (limitPacket T ν) (shift (Real.log (Cutoff.scale n)) logA)
  rw [W_shift_logA,inner_neg_right,h] at e
  rw [test,grid_shift,inner_smul_left,inner_smul_right,neg_eq_zero.mp e]
  simp

theorem test_wave (ν ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖test T ν-window T ν 0 le_rfl‖^2 < ε*T := by
  filter_upwards [order_zero_wave ν ε hε] with T h
  have hu : conj (w ν) * w ν = 1 := by rw [Complex.conj_mul',w_norm]; norm_num
  have ha : conj (w ν) • (W (limitPacket T ν)-w ν • window T ν 0 le_rfl) =
      test T ν-window T ν 0 le_rfl := by rw [smul_sub,smul_smul,hu,one_smul]; rfl
  rw [←ha,norm_smul,Complex.norm_conj,w_norm,one_mul]
  exact h

end
end ArithmeticHeight.AbelPacket
