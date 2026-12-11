import BalancedNymanPositive.AH.GeneratorL2
import BalancedNymanPositive.AH.GeneratorTransform
import BalancedNymanPositive.AH.UnitarySymbols
import BalancedNymanPositive.AH.LogCoordinate

/-! The two actual generator identities WA = −ρ₁ and VA = JA in
logarithmic Hilbert coordinates. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Complex Filter FourierTransform Set
open CriticalSymbols LogCoordinate
open PacketLocalization (LogSpace)
noncomputable section

def rawA (t : ℝ) : ℂ := generator t
def rawFr (t : ℝ) : ℂ := Cutoff.fr t

theorem rawA_memLp : MemLp rawA 2 Cutoff.μ := Complex.ofRealCLM.comp_memLp' generator_memLp
theorem rawFr_memLp : MemLp rawFr 2 Cutoff.μ := by
  have eq : Cutoff.generatorFn 0 = Cutoff.fr := by
    funext t; simp [Cutoff.fr, Cutoff.generatorFn, Cutoff.scale]
  have hf := eq ▸ Cutoff.generator_memLp 0
  exact Complex.ofRealCLM.comp_memLp' hf

def logA : LogSpace := logarithmic rawA_memLp
def logFr : LogSpace := logarithmic rawFr_memLp

private theorem rawA_conv : MellinConvergent rawA (1/2) :=
  (mellin_generator (by norm_num) (by norm_num)).1
private theorem rawFr_conv : MellinConvergent rawFr (1/2) :=
  Cutoff.mellinConvergent_fr (by norm_num) (by norm_num)

private theorem mellin_A (ν : ℝ) : mellin rawA (coordinate ν) =
    (coordinate ν - 1) * riemannZeta (coordinate ν) / coordinate ν ^ 2 :=
  (mellin_generator (by norm_num) (by norm_num)).2

private theorem mellin_Fr (ν : ℝ) : mellin rawFr (coordinate ν) =
    -(riemannZeta (coordinate ν) / coordinate ν) :=
  Cutoff.mellin_fr (by norm_num) (by norm_num)

/-- W sends the concrete generator from NBS10 to the negative fractional part. -/
theorem W_logA : W logA = -logFr := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  apply FT.injective
  have en : FT (-logFr) = -(FT logFr) := map_neg FT.toLinearEquiv logFr
  rw [en]; apply Lp.ext
  filter_upwards [fourier_unitaryMultiplier w w_continuous.measurable w_norm logA,
    fourier_logarithmic rawA_memLp rawA_conv, fourier_logarithmic rawFr_memLp rawFr_conv,
    Lp.coeFn_neg (FT logFr)] with ν hW hA hF hneg
  change FT (W logA) ν = w ν * FT logA ν at hW
  change FT logA ν = _ at hA
  change FT logFr ν = _ at hF
  rw [hW,hneg]
  change w ν * FT logA ν = -FT logFr ν
  rw [hA,hF,mellin_A,mellin_Fr]
  have h0 : coordinate ν ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h1 : coordinate ν - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold w
  field_simp

/-- Reflection in logarithmic time is reciprocal reflection in the original
half-line with its unitary factor. -/
def reflectedFn (u : ℝ) : ℂ := lg rawA (-u)

theorem reflected_mem : MemLp reflectedFn 2 volume :=
  (memLp_lg rawA_memLp).comp_measurePreserving (Measure.measurePreserving_neg _)

def reflectedA : LogSpace := reflected_mem.toLp reflectedFn

theorem reflectedA_rep : ⇑reflectedA =ᵐ[volume] reflectedFn := MemLp.coeFn_toLp _

theorem reflected_A_support : ∀ᵐ u ∂volume, 0 < u → reflectedA u = 0 := by
  filter_upwards [reflectedA_rep] with u hr hu
  rw [hr]; simp [reflectedFn,lg,rawA,vanishes (Real.one_lt_exp_iff.mpr hu)]

private theorem coordinate_neg (ν : ℝ) : coordinate (-ν) = 1 - coordinate ν := by
  apply Complex.ext <;> norm_num [coordinate]

/-- The multiplier defined via Γ reflects the very same concrete compact
generator in the actual logarithmic L² space. -/
theorem V_logA : V logA = reflectedA := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  apply FT.injective; apply Lp.ext
  have hJ : (𝓕 reflectedFn : ℝ → ℂ) =ᵐ[volume] ⇑(FT reflectedA) :=
    FourierBridge.fourier_ae_eq_toLp (integrable_lg_of_mellinConvergent rawA_conv).comp_neg
        reflected_mem
  filter_upwards [fourier_unitaryMultiplier v v_continuous.measurable v_norm logA,
    fourier_logarithmic rawA_memLp rawA_conv, hJ] with ν hV hA hR
  change FT (V logA) ν = v ν * FT logA ν at hV
  change FT logA ν = _ at hA
  rw [hV,hA,mellin_A,reflection_symbol,← hR]
  have href : 𝓕 reflectedFn ν = 𝓕 (lg rawA) (-ν) :=
    Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (lg rawA) ν
  rw [href,fourier_lg,mellin_A,coordinate_neg]

end
end ArithmeticHeight.CompactGenerator
