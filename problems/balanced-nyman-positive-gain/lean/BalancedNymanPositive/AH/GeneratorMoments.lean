import BalancedNymanPositive.AH.GeneratorReflection
import BalancedNymanPositive.AH.MellinJets

/-! All integrated logarithmic moments of the actual compact generator,
with the true multiplicity of each critical zero. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Set Filter Complex FourierTransform Topology Asymptotics LogCoordinate
    CriticalSymbols
noncomputable section

def logPower (f : ℝ → ℂ) : ℕ → ℝ → ℂ :=
  Nat.rec f (fun _ prev t => Real.log t • prev t)

private theorem local_moment (f : ℝ → ℂ) (hl : LocallyIntegrableOn f (Ioi 0)) (k : ℕ) :
    LocallyIntegrableOn (logPower f k) (Ioi 0) := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    exact LocallyIntegrableOn.continuousOn_smul (g:=Real.log) isOpen_Ioi.isLocallyClosed ih
      (Real.continuousOn_log.mono (fun _ h => ne_of_gt h))

private theorem tail_moment (f : ℝ → ℂ) (hv : ∀ t > 1, f t = 0) (k : ℕ) (a : ℝ) :
    (logPower f k) =O[atTop] (fun t : ℝ => t ^ (-a)) := by
  have he (t : ℝ) (ht : 1 < t) (j : ℕ) : logPower f j t = 0 := by
    induction j with
    | zero => exact hv t ht
    | succ j ih =>
      change Real.log t • logPower f j t = 0
      rw [ih, smul_zero]
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [he t ht]; simp

private theorem small_moment (f : ℝ → ℂ)
    (hf : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(1/4):ℝ))) (k : ℕ) :
    ∀ b : ℝ, 1/4 < b → logPower f k =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  induction k with
  | zero =>
    intro b hb
    apply hf.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t
          ht hu
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _),one_mul]
    apply Real.rpow_le_rpow_of_exponent_ge (show 0<t from ht) hu.le; linarith
  | succ k ih =>
    intro b hb
    obtain ⟨c,hc,hb'⟩ := exists_between hb
    exact isBigO_rpow_zero_log_smul hb' (ih c hc)

theorem iterated_mellin_moment (f : ℝ → ℂ) (hl : LocallyIntegrableOn f (Ioi 0))
    (hv : ∀ t > 1, f t = 0) (hf : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(1/4):ℝ))) (k : ℕ) :
    ∀ s : ℂ, 1/4 < s.re → s.re < 1 →
      iteratedDeriv k (mellin f) s = mellin (logPower f k) s := by
  induction k with
  | zero => simp [logPower]
  | succ k ih =>
    intro s hb ha
    have he : iteratedDeriv k (mellin f) =ᶠ[𝓝 s] mellin (logPower f k) := by
      filter_upwards [continuous_re.continuousAt.eventually (Ioo_mem_nhds hb ha)] with x hx
      exact ih x hx.1 hx.2
    obtain ⟨c,hc₁,hc₂⟩ := exists_between hb
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (mellin_hasDerivAt_of_isBigO_rpow (local_moment f hl k) (tail_moment f hv k 1) ha
      (small_moment f hf k c hc₁) hc₂).2.deriv

theorem raw_small : rawA =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(1/4):ℝ)) := by
  apply IsBigO.of_bound 5
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  change ‖(generator t : ℂ)‖ ≤ _
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
    using raw_bound ht

private theorem raw_local : LocallyIntegrableOn rawA (Ioi 0) :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (rawA_memLp.locallyIntegrable (by norm_num))

theorem generator_log_mellin {ρ : ℂ} (hρ : ρ.re = 1 / 2) {m k : ℕ}
    (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) (hk : k < m) :
    mellin (logPower rawA k) ρ = 0 := by
  have h₀ : 0 < ρ.re := by rw [hρ]; norm_num
  have h₁ : ρ.re < 1 := by rw [hρ]; norm_num
  have hn : ρ ≠ 0 := by rintro rfl; norm_num at h₀
  have h1 : ρ ≠ 1 := by rintro rfl; norm_num at h₁
  let a := fun s : ℂ => (s-1)/s^2
  have ha : AnalyticAt ℂ a ρ := by dsimp [a]; fun_prop (disch:=exact pow_ne_zero 2 hn)
  have hu : a ρ ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1) (pow_ne_zero 2 hn)
  have he : mellin rawA =ᶠ[𝓝 ρ] a * riemannZeta := by
    filter_upwards [continuous_re.continuousAt.eventually (Ioo_mem_nhds h₀ h₁)] with s hs
    change mellin (fun t => (generator t:ℂ)) s = _
    rw [(mellin_generator (s:=s) hs.1 hs.2).2]; dsimp [a]; ring
  have hz := analyticOn_riemannZeta ρ h1
  have horder : analyticOrderAt (mellin rawA) ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hz,ha.analyticOrderAt_eq_zero.mpr hu,
        zero_add]
  rw [← iterated_mellin_moment rawA raw_local (fun t ht => by simp [rawA,vanishes ht]) raw_small k ρ
    (by rw [hρ]; norm_num) h₁]
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((analyticAt_congr he).mpr (ha.mul
      hz))).mp
    (horder.symm ▸ hm) _ hk

/-- Integrability and the actual real-frequency Fourier moment at every
polynomial order, from integration against log^k and Mellin differentiation. -/
theorem lg_moment_integrable (k : ℕ) : Integrable (lg (logPower rawA k)) := by
  apply integrable_lg_of_mellinConvergent
  apply mellinConvergent_of_isBigO_rpow (local_moment rawA raw_local k)
    (tail_moment rawA (fun t ht => by simp [rawA,vanishes ht]) k 1) (by norm_num)
    (small_moment rawA raw_small k (1/3) (by norm_num))
  norm_num

theorem lg_moment (k : ℕ) (y : ℝ) : lg (logPower rawA k) y = ((-y:ℝ):ℂ)^k * lg rawA y := by
  induction k with
  | zero => simp [logPower]
  | succ k ih =>
    change Real.exp _ • (Real.log (Real.exp (-y)) • logPower rawA k (Real.exp (-y))) = _
    rw [Real.log_exp, smul_comm]
    change -y • lg (logPower rawA k) y = _
    rw [ih,Complex.real_smul,pow_succ]
    ring

theorem critical_frequency_moment (ν : ℝ) {m k : ℕ}
    (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta (coordinate ν)) (hk : k < m) :
    𝓕 (fun y : ℝ => ((-y:ℝ):ℂ)^k * lg rawA y) ν = 0 := by
  simp_rw [← lg_moment]
  rw [fourier_lg]; exact generator_log_mellin (coordinate_re _) hm hk

end
end ArithmeticHeight.CompactGenerator
