import CurveIndex.KTwoCorner

/-!
# Order constancy of the corner angles

Three `C¹` arcs `ρ`, `α`, `β` that end at one corner `y` (at the parameter `1`, regular there, off
`y` before) and meet pairwise only at `y` cross every small circle about `y` once each
(`exists_circle_once`). Measured clockwise from the point of `ρ` (`circ`, angles in `(-2π, 0)`), the
angles of `α` and `β` keep their order on all circles of radius `r ∈ (0, r₀)`
(`corner_order_const`). This is what reads the rotation at a corner of `patternOf` off one circle
and identifies `cycInd` at corner positions with `between P r` of the pattern.

* `continuousOn_of_unique_level`: a parameter in `[0, 1]` that is the unique solution of `g t = r`
  depends continuously on `r` (compactness, `IsCompact.tendsto_nhds_of_unique_mapClusterPt`);
* `exists_circle_param`: the circle parameter of `exists_circle_once` as a continuous function;
* `cang`: the clockwise angle `arg (-((z - y) / (q - y))) - π`; `cang_circ`, `circ_cang`,
  `continuousOn_cang` (the quotient never lies in `[0, ∞)`);
* `corner_order_const`: the angles differ pointwise and are continuous, so the intermediate value
  theorem on `(0, r₀)` fixes their order.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- **Continuity of a unique level parameter.** If for every `r` in an open set `U` the
equation `g t = r` has exactly one solution `T r` in `[0, 1]`, then `T` is continuous on `U`. -/
theorem continuousOn_of_unique_level {g : ℝ → ℝ} (hg : Continuous g) {U : Set ℝ}
    (hU : IsOpen U) {T : ℝ → ℝ} (hT : ∀ r ∈ U, T r ∈ Icc (0 : ℝ) 1 ∧ g (T r) = r)
    (huniq : ∀ r ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, g t = r → t = T r) : ContinuousOn T U := by
  intro r hr
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.2 (hU.mem_nhds hr)]
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hU.mem_nhds hr] with r' hr' using (hT r' hr').1
  · intro x hx hcl
    apply huniq r hr x hx
    have h1 : MapClusterPt (g x) (𝓝 r) (g ∘ T) := hcl.continuousAt_comp hg.continuousAt
    have h2 : (g ∘ T) =ᶠ[𝓝 r] id := by
      filter_upwards [hU.mem_nhds hr] with r' hr' using (hT r' hr').2
    rw [h2.mapClusterPt_iff, mapClusterPt_id_iff] at h1
    by_contra hne
    exact h1.neBot.ne (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))

/-- **The circle parameter as a continuous function** of the radius. -/
theorem exists_circle_param {α : ℝ → ℂ} (hα : ContDiff ℝ 1 α) {y : ℂ} (hend : α 1 = y)
    (hmiss : ∀ t ∈ Ico (0 : ℝ) 1, α t ≠ y) (hreg : deriv α 1 ≠ 0) :
    ∃ r₀ > 0, ∃ T : ℝ → ℝ, ContinuousOn T (Ioo 0 r₀) ∧ ∀ r ∈ Ioo 0 r₀,
      T r ∈ Ioo (0 : ℝ) 1 ∧ ‖α (T r) - y‖ = r ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖α t - y‖ = r → t = T r := by
  obtain ⟨r₀, hr₀, h⟩ := exists_circle_once hα hend hmiss hreg
  choose! T hT using h
  refine ⟨r₀, hr₀, T, ?_, fun r hr => ⟨(hT r hr).1, (hT r hr).2.1,
    fun t ht htr => (hT r hr).2.2.1 t ht htr⟩⟩
  exact continuousOn_of_unique_level (g := fun t => ‖α t - y‖)
    (hα.continuous.sub continuous_const).norm isOpen_Ioo
    (fun r hr => ⟨Ioo_subset_Icc_self (hT r hr).1, (hT r hr).2.1⟩)
    (fun r hr t ht htr => (hT r hr).2.2.1 t ht htr)

/-- The clockwise angle of `z` about `y`, measured from `q`, in `(-2π, 0)` when `z ≠ q` lies on
the circle about `y` through `q`. -/
def cang (y q z : ℂ) : ℝ := arg (-((z - y) / (q - y))) - π

/-- `cang` inverts `circ` on `(-2π, 0)`. -/
theorem cang_circ {y q : ℂ} (hq : q - y ≠ 0) {φ : ℝ} (hφ : φ ∈ Ioo (-(2 * π)) 0) :
    cang y q (circ y q φ) = φ := by
  have h1 : (circ y q φ - y) / (q - y) = exp (φ * I) := by
    rw [circ, add_sub_cancel_left]
    field_simp
  have h2 : -exp (φ * I) = cos ((φ + π : ℝ) : ℂ) + sin ((φ + π : ℝ) : ℂ) * I := by
    rw [← exp_mul_I]
    push_cast
    rw [add_mul, exp_add, exp_pi_mul_I]
    ring
  unfold cang
  rw [h1, h2, arg_cos_add_sin_mul_I ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
  ring

/-- `circ` inverts `cang` on the circle about `y` through `q`. -/
theorem circ_cang {y q z : ℂ} (hq : q - y ≠ 0) (hn : ‖z - y‖ = ‖q - y‖) :
    circ y q (cang y q z) = z := by
  set u := -((z - y) / (q - y)) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_neg, norm_div, hn, div_self (norm_ne_zero_iff.2 hq)]
  have hexp : exp ((arg u : ℂ) * I) = u := by
    have := norm_mul_exp_arg_mul_I u
    rwa [hun, ofReal_one, one_mul] at this
  have he : exp (((arg u - π : ℝ) : ℂ) * I) = -u := by
    rw [ofReal_sub, sub_mul, exp_sub, hexp, exp_pi_mul_I]
    ring
  have key : (q - y) * ((z - y) / (q - y)) = z - y := by field_simp
  unfold circ cang
  rw [← hu, he, hu, neg_neg, key]
  ring

/-- **Continuity of the angle** along two continuous points on one circle that never meet. -/
theorem continuousOn_cang {U : Set ℝ} {a p : ℝ → ℂ} {y : ℂ} (ha : ContinuousOn a U)
    (hp : ContinuousOn p U) (hpy : ∀ r ∈ U, p r ≠ y) (hn : ∀ r ∈ U, ‖a r - y‖ = ‖p r - y‖)
    (hne : ∀ r ∈ U, a r ≠ p r) : ContinuousOn (fun r => cang y (p r) (a r)) U := by
  intro r hr
  have hq : p r - y ≠ 0 := sub_ne_zero.2 (hpy r hr)
  set z := (a r - y) / (p r - y) with hz
  have hzn : ‖z‖ = 1 := by rw [hz, norm_div, hn r hr, div_self (norm_ne_zero_iff.2 hq)]
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, div_eq_one_iff_eq hq] at h
    exact hne r hr (by linear_combination h)
  have hslit : -z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_cases him : z.im = 0
    · left
      have hsq : z.re * z.re = 1 := by
        have h := Complex.sq_norm z
        rw [hzn, normSq_apply, him] at h
        linarith
      have hre1 : z.re ≠ 1 := by
        intro h
        exact hz1 (Complex.ext (by simpa using h) (by simpa using him))
      have hre : z.re = -1 := by
        have h0 : (z.re - 1) * (z.re + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd (by linarith) hre1
        · linarith
      simp [hre]
    · right
      simpa using him
  have hw : ContinuousWithinAt (fun r => -((a r - y) / (p r - y))) U r :=
    (((ha r hr).sub continuousWithinAt_const).div ((hp r hr).sub continuousWithinAt_const) hq).neg
  exact ((continuousAt_arg hslit).comp_continuousWithinAt
    (f := fun r => -((a r - y) / (p r - y))) hw).sub continuousWithinAt_const

/-- **Order constancy of the corner angles.** Three `C¹` arcs `ρ`, `α`, `β` ending at the corner `y`
 (regular there, off `y` before), pairwise meeting only at `y`: on all small circles about `y` the
 clockwise angles of `α` and `β` from the point of `ρ` keep their order. -/
theorem corner_order_const {ρ α β : ℝ → ℂ} {y : ℂ}
    (hρ : ContDiff ℝ 1 ρ) (hρy : ρ 1 = y) (hρm : ∀ t ∈ Ico (0 : ℝ) 1, ρ t ≠ y)
    (hρr : deriv ρ 1 ≠ 0)
    (hα : ContDiff ℝ 1 α) (hαy : α 1 = y) (hαm : ∀ t ∈ Ico (0 : ℝ) 1, α t ≠ y)
    (hαr : deriv α 1 ≠ 0)
    (hβ : ContDiff ℝ 1 β) (hβy : β 1 = y) (hβm : ∀ t ∈ Ico (0 : ℝ) 1, β t ≠ y)
    (hβr : deriv β 1 ≠ 0)
    (hαβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, α t = β u → t = 1 ∧ u = 1)
    (hαρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, α t = ρ s → t = 1 ∧ s = 1)
    (hβρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, β t = ρ s → t = 1 ∧ s = 1) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ r' ∈ Ioo 0 r₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖ρ s - y‖ = r → ‖ρ s' - y‖ = r' →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ φ ∈ Ioo (-(2 * π)) 0, ∀ χ ∈ Ioo (-(2 * π)) 0, ∀ φ' ∈ Ioo (-(2 * π)) 0,
      ∀ χ' ∈ Ioo (-(2 * π)) 0,
      α t = circ y (ρ s) φ → β u = circ y (ρ s) χ → α t' = circ y (ρ s') φ' →
      β u' = circ y (ρ s') χ' → (φ < χ ↔ φ' < χ') := by
  obtain ⟨r₁, hr₁, S, hSc, hS⟩ := exists_circle_param hρ hρy hρm hρr
  obtain ⟨r₂, hr₂, Tα, hTαc, hTα⟩ := exists_circle_param hα hαy hαm hαr
  obtain ⟨r₃, hr₃, Tβ, hTβc, hTβ⟩ := exists_circle_param hβ hβy hβm hβr
  set r₀ := min r₁ (min r₂ r₃) with hr₀
  have h01 : Ioo 0 r₀ ⊆ Ioo 0 r₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have h02 : Ioo 0 r₀ ⊆ Ioo 0 r₂ :=
    Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_left _ _))
  have h03 : Ioo 0 r₀ ⊆ Ioo 0 r₃ :=
    Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_right _ _))
  have hP : ContinuousOn (fun r => ρ (S r)) (Ioo 0 r₀) :=
    hρ.continuous.comp_continuousOn (hSc.mono h01)
  have hA : ContinuousOn (fun r => α (Tα r)) (Ioo 0 r₀) :=
    hα.continuous.comp_continuousOn (hTαc.mono h02)
  have hB : ContinuousOn (fun r => β (Tβ r)) (Ioo 0 r₀) :=
    hβ.continuous.comp_continuousOn (hTβc.mono h03)
  have hPy : ∀ r ∈ Ioo 0 r₀, ρ (S r) ≠ y := fun r hr h => by
    have := (hS r (h01 hr)).2.1
    rw [h, sub_self, norm_zero] at this
    exact hr.1.ne this
  have hAn : ∀ r ∈ Ioo 0 r₀, ‖α (Tα r) - y‖ = ‖ρ (S r) - y‖ := fun r hr => by
    rw [(hTα r (h02 hr)).2.1, (hS r (h01 hr)).2.1]
  have hBn : ∀ r ∈ Ioo 0 r₀, ‖β (Tβ r) - y‖ = ‖ρ (S r) - y‖ := fun r hr => by
    rw [(hTβ r (h03 hr)).2.1, (hS r (h01 hr)).2.1]
  have hAP : ∀ r ∈ Ioo 0 r₀, α (Tα r) ≠ ρ (S r) := fun r hr h =>
    ((hTα r (h02 hr)).1.2.ne (hαρ _ (Ioo_subset_Icc_self (hTα r (h02 hr)).1) _
      (Ioo_subset_Icc_self (hS r (h01 hr)).1) h).1)
  have hBP : ∀ r ∈ Ioo 0 r₀, β (Tβ r) ≠ ρ (S r) := fun r hr h =>
    ((hTβ r (h03 hr)).1.2.ne (hβρ _ (Ioo_subset_Icc_self (hTβ r (h03 hr)).1) _
      (Ioo_subset_Icc_self (hS r (h01 hr)).1) h).1)
  set Ψα := fun r => cang y (ρ (S r)) (α (Tα r)) with hΨα
  set Ψβ := fun r => cang y (ρ (S r)) (β (Tβ r)) with hΨβ
  have hΨαc : ContinuousOn Ψα (Ioo 0 r₀) := continuousOn_cang hA hP hPy hAn hAP
  have hΨβc : ContinuousOn Ψβ (Ioo 0 r₀) := continuousOn_cang hB hP hPy hBn hBP
  have hne : ∀ r ∈ Ioo 0 r₀, Ψα r ≠ Ψβ r := fun r hr h => by
    have hq : ρ (S r) - y ≠ 0 := sub_ne_zero.2 (hPy r hr)
    have h' : α (Tα r) = β (Tβ r) := by
      rw [← circ_cang hq (hAn r hr), ← circ_cang hq (hBn r hr)]
      exact congrArg (circ y (ρ (S r))) h
    exact (hTα r (h02 hr)).1.2.ne (hαβ _ (Ioo_subset_Icc_self (hTα r (h02 hr)).1) _
      (Ioo_subset_Icc_self (hTβ r (h03 hr)).1) h').1
  have hkeep : ∀ r ∈ Ioo 0 r₀, ∀ r' ∈ Ioo 0 r₀, Ψα r < Ψβ r → Ψα r' < Ψβ r' := by
    intro r hr r' hr' hlt
    by_contra hge
    obtain ⟨x, hx, hxe⟩ := isPreconnected_Ioo.intermediate_value₂ hr hr' hΨαc hΨβc hlt.le
      (not_lt.1 hge)
    exact hne x hx hxe
  have hread : ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Icc (0 : ℝ) 1, ‖ρ s - y‖ = r →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ ∈ Ioo (-(2 * π)) 0, α t = circ y (ρ s) φ → φ = Ψα r) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ χ ∈ Ioo (-(2 * π)) 0, β u = circ y (ρ s) χ → χ = Ψβ r) := by
    intro r hr s hs hsr
    have hsS : s = S r := (hS r (h01 hr)).2.2 s hs hsr
    have hq : ρ s - y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hsr
      exact hr.1.ne hsr
    refine ⟨fun t ht φ hφ h => ?_, fun u hu χ hχ h => ?_⟩
    · have htr : ‖α t - y‖ = r := by rw [h, norm_circ_sub, hsr]
      have htT : t = Tα r := (hTα r (h02 hr)).2.2 t ht htr
      rw [hΨα]
      dsimp only
      rw [← hsS, ← htT, h, cang_circ hq hφ]
    · have hur : ‖β u - y‖ = r := by rw [h, norm_circ_sub, hsr]
      have huT : u = Tβ r := (hTβ r (h03 hr)).2.2 u hu hur
      rw [hΨβ]
      dsimp only
      rw [← hsS, ← huT, h, cang_circ hq hχ]
  refine ⟨r₀, lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro r hr r' hr' s hs s' hs' hsr hsr' t ht u hu t' ht' u' hu' φ hφ χ hχ φ' hφ' χ' hχ'
    hαt hβu hαt' hβu'
  rw [(hread r hr s hs hsr).1 t ht φ hφ hαt, (hread r hr s hs hsr).2 u hu χ hχ hβu,
    (hread r' hr' s' hs' hsr').1 t' ht' φ' hφ' hαt',
    (hread r' hr' s' hs' hsr').2 u' hu' χ' hχ' hβu']
  exact ⟨hkeep r hr r' hr', hkeep r' hr' r hr⟩

end

end CurveIndex
