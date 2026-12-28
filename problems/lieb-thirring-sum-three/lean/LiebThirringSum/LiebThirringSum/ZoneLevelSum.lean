import LiebThirringSum.WellLevelRemainder

set_option autoImplicit false

/-!
# The level sum of one zone cut at a Fermi momentum

For `l, v > 0` the square well `-d² - v² 1_[0, l]` has the negative levels `-v² + k_n²`, where
`k_n` solves `k l + 2 arcsin (k / v) = n π`. By the dilation `x ↦ l x` these roots are
`k_n = wellRoot ((l v)²) n / l`. For `0 ≤ a ≤ v` the levels below `-v² + a²` give

  `∑_{k_n ≤ a} (a² - k_n²) = (2 l / (3 π)) a³ + B(a, v) - R`,
  `R = ∫₀^a 2k ψ((k l + 2 arcsin (k / v)) / π) dk`,

with the edge term `B(a, v) = ((2 a² - v²) arcsin (a / v) + a √(v² - a²)) / π - a² / 2`.

* `sum_cut_wellDepth_eq`: the unit well cut at `A ≤ √t`;
* `zoneRoot`, `zoneRoot_phase`: the roots of the zone of length `l`;
* `zoneEdge`, `sum_zoneLevel_eq`: the level sum of the zone;
* `hasDerivAt_zoneEdge`: `∂_a B = (4 a / π) arcsin (a / v) - a`;
* `zoneEdge_mul`, `zoneRoot_dilate`, `sum_zoneLevel_dilate`: the dilation
  `(a, l, v) ↦ (a / c, c l, v / c)` divides the level sum by `c²`;
* `zoneEdge_zero`, `zoneEdge_self`, `zoneEdge_weyl`: `B(0, v) = B(v, v) = 0`, and at
  `3 v² = 5 a²` the value `a² (arcsin √(3/5) / (3 π) + √(2/3) / π - 1/2)`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The primitive of `2 k φ_t(k)` on `(0, √t)`. -/
theorem hasDerivAt_wellPhase_primitive {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    HasDerivAt (fun k : ℝ => 2 / 3 * k ^ 3 + (2 * k ^ 2 - t) * arcsin (k / √t) +
      k * √(t - k ^ 2)) (2 * k * wellPhase t k) k := by
  have hk' : k ∈ Ioo (-√t) √t := ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩
  have hkt := sq_lt_of_mem_Ioo ht hk'
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
  have h1 : HasDerivAt (fun k : ℝ => 2 / 3 * k ^ 3) (2 / 3 * (3 * k ^ 2)) k := by
    simpa using (hasDerivAt_pow 3 k).const_mul (2 / 3 : ℝ)
  have h2 : HasDerivAt (fun k : ℝ => 2 * k ^ 2 - t) (2 * (2 * k)) k := by
    simpa using ((hasDerivAt_pow 2 k).const_mul (2 : ℝ)).sub_const t
  have h3 := hasDerivAt_arcsin_div_sqrt ht hk'
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have h := (h1.add (h2.mul h3)).add ((hasDerivAt_id' k).mul h4)
  refine h.congr_deriv ?_
  rw [wellPhase]
  field_simp
  linear_combination hsq

/-- The main term cut at `A ≤ √t`:
`∫₀^A 2k φ_t(k) dk = (2/3) A³ + (2 A² - t) arcsin (A / √t) + A √(t - A²)`. -/
theorem integral_mul_wellPhase_cut {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A) (hA : A ≤ √t) :
    ∫ k in (0 : ℝ)..A, 2 * k * wellPhase t k =
      2 / 3 * A ^ 3 + (2 * A ^ 2 - t) * arcsin (A / √t) + A * √(t - A ^ 2) := by
  have hGc : Continuous fun k : ℝ => 2 / 3 * k ^ 3 + (2 * k ^ 2 - t) * arcsin (k / √t) +
      k * √(t - k ^ 2) :=
    ((continuous_const.mul (continuous_pow 3)).add
      (((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul
        (continuous_arcsin.comp (continuous_id.div_const _)))).add
      (continuous_id.mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
  have hint : IntervalIntegrable (fun k => 2 * k * wellPhase t k) volume 0 A :=
    ((continuous_const.mul continuous_id).mul (continuous_wellPhase t)).intervalIntegrable 0 A
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hA0 hGc.continuousOn
    (fun k hk => hasDerivAt_wellPhase_primitive ht ⟨hk.1, hk.2.trans_le hA⟩) hint]
  simp

/-- The unit well cut at `A ∈ [0, √t]`: the levels `k_n ≤ A` give
`∑ (A² - k_n²) = (2/(3π)) A³ + ((2A² - t) arcsin (A/√t) + A √(t - A²))/π - A²/2 - R`
with `R = ∫₀^A 2k ψ(φ_t(k)/π) dk`. -/
theorem sum_cut_wellDepth_eq {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A) (hA : A ≤ √t) :
    ∑ n ∈ (Finset.Icc 1 (wellCount t)).filter (fun n => wellRoot t n ≤ A),
        (A ^ 2 - wellRoot t n ^ 2) =
      2 / (3 * π) * A ^ 3 + ((2 * A ^ 2 - t) * arcsin (A / √t) + A * √(t - A ^ 2)) / π -
        A ^ 2 / 2 - ∫ k in (0 : ℝ)..A, 2 * k * sawtooth (wellPhase t k / π) := by
  set s := (Finset.Icc 1 (wellCount t)).filter (fun n => wellRoot t n ≤ A) with hs
  have hp : ∀ n ∈ s, wellRoot t n ∈ Icc 0 A := by
    intro n hn
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨(wellRoot_spec ht hn.1.1 hn.1.2).2.1.le, hn.2⟩
  have hF : ∀ x ∈ Icc 0 A, HasDerivAt (fun k : ℝ => A ^ 2 - k ^ 2) (-(2 * x)) x := by
    intro x _
    simpa using (hasDerivAt_pow 2 x).const_sub (A ^ 2)
  have hF' : IntervalIntegrable (fun x : ℝ => -(2 * x)) volume 0 A :=
    (continuous_const.mul continuous_id).neg.intervalIntegrable 0 A
  have key := sum_eq_card_mul_sub_integral hp hF hF'
  rw [key]
  have hcongr : ∫ x in (0 : ℝ)..A,
      -(2 * x) * ∑ n ∈ s, (if wellRoot t n ≤ x then (1 : ℝ) else 0) =
      ∫ x in (0 : ℝ)..A, (x + 2 * x * sawtooth (wellPhase t x / π) -
        2 * x * wellPhase t x / π) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume A] with x hx hxI
    rw [uIoc_of_le hA0] at hxI
    have hxA : x < A := lt_of_le_of_ne hxI.2 hx
    have hxt : x ∈ Ico 0 √t := ⟨hxI.1.le, hxA.trans_le hA⟩
    have hsum : ∑ n ∈ s, (if wellRoot t n ≤ x then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 1 (wellCount t), (if wellRoot t n ≤ x then (1 : ℝ) else 0) := by
      rw [hs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : wellRoot t n ≤ x
      · simp [h, h.trans hxA.le]
      · simp [h]
    have hφ0 : 0 ≤ wellPhase t x / π := by
      refine div_nonneg ?_ pi_pos.le
      rw [← wellPhase_zero t]; exact (wellPhase_strictMono t).monotone hxt.1
    rw [hsum, card_wellRoot_le_eq_floor ht hxt, natCast_floor_eq_sub_sawtooth hφ0]
    ring
  rw [hcongr]
  have hcont : Continuous (wellPhase t) := continuous_wellPhase t
  have h2 : IntervalIntegrable (fun x : ℝ => 2 * x) volume 0 A :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 A
  have hI0 : IntervalIntegrable (fun x : ℝ => x) volume 0 A :=
    continuous_id.intervalIntegrable 0 A
  have hI1 : IntervalIntegrable (fun x => 2 * x * wellPhase t x / π) volume 0 A :=
    (((continuous_const.mul continuous_id).mul hcont).div_const π).intervalIntegrable 0 A
  have hI3 : IntervalIntegrable (fun x => 2 * x * sawtooth (wellPhase t x / π)) volume 0 A := by
    rw [intervalIntegrable_iff] at h2 ⊢
    exact Integrable.mul_bdd (c := 1 / 2) h2
      ((measurable_sawtooth.comp (hcont.measurable.div_const π)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_sawtooth_le _)
  rw [intervalIntegral.integral_sub (hI0.add hI3) hI1, intervalIntegral.integral_add hI0 hI3,
    intervalIntegral.integral_div, integral_id, integral_mul_wellPhase_cut ht hA0 hA]
  simp only [sub_self, mul_zero, zero_sub]
  ring

/-- The roots of the zone of length `l` and depth `v²`: `k_n = wellRoot ((l v)²) n / l`. -/
noncomputable def zoneRoot (l v : ℝ) (n : ℕ) : ℝ := wellRoot ((l * v) ^ 2) n / l

/-- The zone roots solve `k l + 2 arcsin (k / v) = n π` and lie in `(0, v)`. -/
theorem zoneRoot_phase {l v : ℝ} (hl : 0 < l) (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount ((l * v) ^ 2)) :
    zoneRoot l v n * l + 2 * arcsin (zoneRoot l v n / v) = n * π ∧
      0 < zoneRoot l v n ∧ zoneRoot l v n < v := by
  have ht : 0 < (l * v) ^ 2 := by positivity
  have hst : √((l * v) ^ 2) = l * v := sqrt_sq (mul_pos hl hv).le
  obtain ⟨h1, h0, h2⟩ := wellRoot_spec ht hn hN
  rw [hst] at h2
  rw [wellPhase, hst] at h1
  have e1 : zoneRoot l v n * l = wellRoot ((l * v) ^ 2) n := by
    rw [zoneRoot]; field_simp
  have e2 : zoneRoot l v n / v = wellRoot ((l * v) ^ 2) n / (l * v) := by
    rw [zoneRoot, div_div]
  refine ⟨by rw [e1, e2]; exact h1, div_pos h0 hl, ?_⟩
  rw [zoneRoot, div_lt_iff₀ hl]
  linarith

/-- The edge term `B(a, v) = ((2 a² - v²) arcsin (a / v) + a √(v² - a²)) / π - a² / 2`. -/
noncomputable def zoneEdge (a v : ℝ) : ℝ :=
  ((2 * a ^ 2 - v ^ 2) * arcsin (a / v) + a * √(v ^ 2 - a ^ 2)) / π - a ^ 2 / 2

/-- The level sum of the zone of length `l` cut at `a ∈ [0, v]`:
`∑_{k_n ≤ a} (a² - k_n²) = (2 l / (3 π)) a³ + B(a, v) - R`,
`R = ∫₀^a 2k ψ((k l + 2 arcsin (k / v)) / π) dk`. -/
theorem sum_zoneLevel_eq {l v a : ℝ} (hl : 0 < l) (hv : 0 < v) (ha0 : 0 ≤ a) (ha : a ≤ v) :
    ∑ n ∈ (Finset.Icc 1 (wellCount ((l * v) ^ 2))).filter (fun n => zoneRoot l v n ≤ a),
        (a ^ 2 - zoneRoot l v n ^ 2) =
      2 * l / (3 * π) * a ^ 3 + zoneEdge a v -
        ∫ k in (0 : ℝ)..a, 2 * k * sawtooth ((k * l + 2 * arcsin (k / v)) / π) := by
  have ht : 0 < (l * v) ^ 2 := by positivity
  have hst : √((l * v) ^ 2) = l * v := sqrt_sq (mul_pos hl hv).le
  have hA0 : 0 ≤ l * a := mul_nonneg hl.le ha0
  have hA : l * a ≤ √((l * v) ^ 2) := by
    rw [hst]; exact mul_le_mul_of_nonneg_left ha hl.le
  have hunit := sum_cut_wellDepth_eq ht hA0 hA
  have hfilt : (Finset.Icc 1 (wellCount ((l * v) ^ 2))).filter (fun n => zoneRoot l v n ≤ a) =
      (Finset.Icc 1 (wellCount ((l * v) ^ 2))).filter
        (fun n => wellRoot ((l * v) ^ 2) n ≤ l * a) := by
    refine Finset.filter_congr fun n _ => ?_
    rw [zoneRoot, div_le_iff₀ hl, mul_comm a l]
  have hterm : ∀ n, a ^ 2 - zoneRoot l v n ^ 2 =
      ((l * a) ^ 2 - wellRoot ((l * v) ^ 2) n ^ 2) / l ^ 2 := by
    intro n; rw [zoneRoot]; field_simp
  rw [hfilt, Finset.sum_congr rfl fun n _ => hterm n, ← Finset.sum_div, hunit]
  have hph : ∀ x, wellPhase ((l * v) ^ 2) (l * x) = x * l + 2 * arcsin (x / v) := by
    intro x
    rw [wellPhase, hst, mul_div_mul_left x v hl.ne', mul_comm]
  have hsub : ∫ x in (0 : ℝ)..l * a, 2 * x * sawtooth (wellPhase ((l * v) ^ 2) x / π) =
      l ^ 2 * ∫ x in (0 : ℝ)..a, 2 * x * sawtooth ((x * l + 2 * arcsin (x / v)) / π) := by
    have hm := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := a)
      (f := fun k => 2 * k * sawtooth (wellPhase ((l * v) ^ 2) k / π)) l
    simp only [mul_zero] at hm
    rw [← hm]
    have hJ : ∫ x in (0 : ℝ)..a, 2 * (l * x) * sawtooth (wellPhase ((l * v) ^ 2) (l * x) / π) =
        l * ∫ x in (0 : ℝ)..a, 2 * x * sawtooth ((x * l + 2 * arcsin (x / v)) / π) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hph]
      ring
    rw [hJ]
    ring
  have hsq : √((l * v) ^ 2 - (l * a) ^ 2) = l * √(v ^ 2 - a ^ 2) := by
    rw [show (l * v) ^ 2 - (l * a) ^ 2 = l ^ 2 * (v ^ 2 - a ^ 2) by ring,
      sqrt_mul (sq_nonneg l), sqrt_sq hl.le]
  rw [hsub, hsq, hst, mul_div_mul_left a v hl.ne', zoneEdge]
  field_simp
  ring

/-- `∂_a B(a, v) = (4 a / π) arcsin (a / v) - a` on `0 < a < v`: the coefficient of
`(v² - a²)^(-1/2)` cancels. -/
theorem hasDerivAt_zoneEdge {a v : ℝ} (ha : 0 < a) (hav : a < v) :
    HasDerivAt (fun a => zoneEdge a v) (4 * a / π * arcsin (a / v) - a) a := by
  have hv : 0 < v := ha.trans hav
  have ht : 0 < v ^ 2 := by positivity
  have hsv : √(v ^ 2) = v := sqrt_sq hv.le
  have hk : a ∈ Ioo (-√(v ^ 2)) √(v ^ 2) := by
    rw [hsv]; constructor <;> linarith
  have hpos : 0 < v ^ 2 - a ^ 2 := by nlinarith
  have hκ : 0 < √(v ^ 2 - a ^ 2) := sqrt_pos.2 hpos
  have hsq : √(v ^ 2 - a ^ 2) ^ 2 = v ^ 2 - a ^ 2 := sq_sqrt hpos.le
  have h2 : HasDerivAt (fun a : ℝ => 2 * a ^ 2 - v ^ 2) (2 * (2 * a)) a := by
    simpa using ((hasDerivAt_pow 2 a).const_mul (2 : ℝ)).sub_const (v ^ 2)
  have h3 := hasDerivAt_arcsin_div_sqrt ht hk
  rw [hsv] at h3
  have h4 : HasDerivAt (fun a : ℝ => √(v ^ 2 - a ^ 2))
      (-(2 * a) / (2 * √(v ^ 2 - a ^ 2))) a := by
    have h := ((hasDerivAt_pow 2 a).const_sub (v ^ 2)).sqrt hpos.ne'
    simpa using h
  have h5 : HasDerivAt (fun a : ℝ => a ^ 2 / 2) (2 * a / 2) a := by
    simpa using (hasDerivAt_pow 2 a).div_const (2 : ℝ)
  have h := (((h2.mul h3).add ((hasDerivAt_id' a).mul h4)).div_const π).sub h5
  change HasDerivAt (fun a => ((2 * a ^ 2 - v ^ 2) * arcsin (a / v) +
    a * √(v ^ 2 - a ^ 2)) / π - a ^ 2 / 2) _ a
  refine h.congr_deriv ?_
  set κ := √(v ^ 2 - a ^ 2) with hκdef
  have hv2 : v ^ 2 = κ ^ 2 + a ^ 2 := by rw [hsq]; ring
  rw [hv2]
  field_simp
  ring

theorem zoneEdge_zero (v : ℝ) : zoneEdge 0 v = 0 := by
  simp [zoneEdge]

theorem zoneEdge_self {v : ℝ} (hv : 0 < v) : zoneEdge v v = 0 := by
  rw [zoneEdge, div_self hv.ne', arcsin_one, sub_self, sqrt_zero]
  field_simp
  ring

/-- The dilation law of the edge term: `B(c a, c v) = c² B(a, v)`. -/
theorem zoneEdge_mul {c a v : ℝ} (hc : 0 < c) :
    zoneEdge (c * a) (c * v) = c ^ 2 * zoneEdge a v := by
  unfold zoneEdge
  rw [mul_div_mul_left a v hc.ne',
    show (c * v) ^ 2 - (c * a) ^ 2 = c ^ 2 * (v ^ 2 - a ^ 2) by ring,
    sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  ring

/-- The dilation law of the zone roots: `k_n(c l, v / c) = k_n(l, v) / c`. -/
theorem zoneRoot_dilate {c l v : ℝ} (hc : 0 < c) (n : ℕ) :
    zoneRoot (c * l) (v / c) n = zoneRoot l v n / c := by
  have hlv : c * l * (v / c) = l * v := by field_simp
  rw [zoneRoot, zoneRoot, hlv, div_div, mul_comm l c]

/-- The dilation law of the level sum: `S(a / c, c l, v / c) = S(a, l, v) / c²`. -/
theorem sum_zoneLevel_dilate {c l v a : ℝ} (hc : 0 < c) :
    ∑ n ∈ (Finset.Icc 1 (wellCount ((c * l * (v / c)) ^ 2))).filter
        (fun n => zoneRoot (c * l) (v / c) n ≤ a / c),
        ((a / c) ^ 2 - zoneRoot (c * l) (v / c) n ^ 2) =
      (∑ n ∈ (Finset.Icc 1 (wellCount ((l * v) ^ 2))).filter (fun n => zoneRoot l v n ≤ a),
        (a ^ 2 - zoneRoot l v n ^ 2)) / c ^ 2 := by
  have hlv : c * l * (v / c) = l * v := by field_simp
  rw [hlv, Finset.sum_div]
  simp_rw [zoneRoot_dilate hc]
  have hf : (Finset.Icc 1 (wellCount ((l * v) ^ 2))).filter
      (fun n => zoneRoot l v n / c ≤ a / c) =
      (Finset.Icc 1 (wellCount ((l * v) ^ 2))).filter (fun n => zoneRoot l v n ≤ a) :=
    Finset.filter_congr fun n _ => div_le_div_iff_of_pos_right hc
  rw [hf]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp

/-- The ratio at the Weyl point: `3 v² = 5 a²` gives `a / v = √(3/5)`. -/
theorem zoneWeyl_ratio {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hw : 3 * v ^ 2 = 5 * a ^ 2) :
    a / v = √(3 / 5) := by
  have h : (a / v) ^ 2 = 3 / 5 := by
    rw [div_pow]; field_simp; linarith
  rw [← h, sqrt_sq (div_pos ha hv).le]

/-- The edge term at the Weyl point `3 v² = 5 a²`:
`B(a, v) = a² (arcsin √(3/5) / (3 π) + √(2/3) / π - 1/2)`. -/
theorem zoneEdge_weyl {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hw : 3 * v ^ 2 = 5 * a ^ 2) :
    zoneEdge a v = a ^ 2 * (arcsin √(3 / 5) / (3 * π) + √(2 / 3) / π - 1 / 2) := by
  have h1 : 2 * a ^ 2 - v ^ 2 = a ^ 2 / 3 := by linarith
  have h2 : √(v ^ 2 - a ^ 2) = a * √(2 / 3) := by
    rw [show v ^ 2 - a ^ 2 = a ^ 2 * (2 / 3) by linarith, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  rw [zoneEdge, h1, h2, zoneWeyl_ratio ha hv hw]
  field_simp

end LiebThirringSum
