import LiebThirringSum.UnitWellLevels

set_option autoImplicit false

/-!
# The first-order Euler–Maclaurin identity with the sawtooth

With the sawtooth `ψ(y) = fract y - 1/2` and its primitive `Ψ(y) = (fract y² - fract y) / 2`,
for `b ≥ 0` and `f` differentiable on `[0, b]` with integrable derivative,

  `∑_{k=1}^{⌊b⌋} f k = ∫₀^b f - f 0 / 2 - ψ(b) f(b) + ∫₀^b ψ f'`,

which is Abel's summation formula with the counting function `⌊t⌋ + 1 = t - ψ(t) + 1/2`. The
primitive lies in `[-1/8, 0]`, vanishes at the integers and has derivative `ψ` off them, so on a
piece where `g` is monotone the remainder `∫ ψ g` is fixed by the end values up to `1/8` of the
variation of `g`.

* `sawtoothPrimitive_mem`: `-1/8 ≤ Ψ ≤ 0`; `sawtoothPrimitive_intCast`: `Ψ(n) = 0`;
* `continuous_sawtoothPrimitive`, `hasDerivAt_sawtoothPrimitive`: `Ψ' = ψ` off the integers;
* `sum_eq_integral_sawtooth`: the identity above;
* `integral_sawtooth_mul_eq`: `∫ₐᵇ ψ g = Ψ(b) g(b) - Ψ(a) g(a) - ∫ₐᵇ Ψ g'`;
* `integral_sawtooth_mul_mem_of_monotone`, `integral_sawtooth_mul_mem_of_antitone`: the remainder
  on a monotone piece lies within `1/8` of the variation of `g` from the boundary term;
* `sum_mem_of_convex`: the identity with the remainder of a convex `f` in
  `[Ψ(b) f'(b), Ψ(b) f'(b) + (f'(b) - f'(0)) / 8]`.
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- The sawtooth `ψ(y) = fract y - 1/2`. -/
noncomputable def sawtooth (y : ℝ) : ℝ := Int.fract y - 1 / 2

/-- The primitive `Ψ(y) = (fract y² - fract y) / 2` of the sawtooth. -/
noncomputable def sawtoothPrimitive (y : ℝ) : ℝ := (Int.fract y ^ 2 - Int.fract y) / 2

theorem abs_sawtooth_le (y : ℝ) : |sawtooth y| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [abs_le]
  unfold sawtooth
  constructor <;> linarith

theorem measurable_sawtooth : Measurable sawtooth :=
  measurable_fract.sub_const _

theorem sawtoothPrimitive_mem (y : ℝ) : sawtoothPrimitive y ∈ Icc (-1 / 8 : ℝ) 0 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  unfold sawtoothPrimitive
  constructor <;> nlinarith [sq_nonneg (Int.fract y - 1 / 2)]

theorem sawtoothPrimitive_intCast (z : ℤ) : sawtoothPrimitive z = 0 := by
  simp [sawtoothPrimitive]

theorem continuous_sawtoothPrimitive : Continuous sawtoothPrimitive := by
  have h : ContinuousOn (fun x : ℝ => (x ^ 2 - x) / 2) (Icc 0 1) := by fun_prop
  exact h.comp_fract'' (by norm_num)

/-- Off the integers the primitive has derivative `ψ`. -/
theorem hasDerivAt_sawtoothPrimitive {y : ℝ} (hy : y ∉ range ((↑) : ℤ → ℝ)) :
    HasDerivAt sawtoothPrimitive (sawtooth y) y := by
  have hne : y ≠ ⌊y⌋ := fun h => hy ⟨⌊y⌋, h.symm⟩
  have hlo : (⌊y⌋ : ℝ) < y := lt_of_le_of_ne (Int.floor_le y) (Ne.symm hne)
  have hhi : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  have hev : sawtoothPrimitive =ᶠ[nhds y]
      fun x => ((x - ⌊y⌋) ^ 2 - (x - ⌊y⌋)) / 2 := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    have hfx : Int.fract x = x - ⌊y⌋ := by
      rw [← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩]
    simp [sawtoothPrimitive, hfx]
  have hlin := (hasDerivAt_id y).sub_const (⌊y⌋ : ℝ)
  have hd := ((hlin.pow 2).sub hlin).div_const 2
  have hsaw : sawtooth y = ((2 : ℕ) * (id y - ⌊y⌋) ^ (2 - 1) * 1 - 1) / 2 := by
    rw [sawtooth, ← Int.self_sub_floor]
    simp
    ring
  rw [hsaw]
  exact hd.congr_of_eventuallyEq hev

theorem intervalIntegrable_sawtooth_mul {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => sawtooth x * g x) volume a b := by
  rw [intervalIntegrable_iff] at hg ⊢
  exact Integrable.bdd_mul (c := 1 / 2) hg measurable_sawtooth.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_sawtooth_le x)

/-- The first-order Euler–Maclaurin identity with the sawtooth. -/
theorem sum_eq_integral_sawtooth {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ t ∈ Icc 0 b, DifferentiableAt ℝ f t) (hf' : IntegrableOn (deriv f) (Icc 0 b)) :
    ∑ k ∈ Finset.Icc 1 ⌊b⌋₊, f k =
      (∫ x in (0 : ℝ)..b, f x) - f 0 / 2 - sawtooth b * f b +
        ∫ x in (0 : ℝ)..b, sawtooth x * deriv f x := by
  have habel := sum_mul_eq_sub_integral_mul (fun _ : ℕ => (1 : ℝ)) hb hf hf'
  simp only [mul_one, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at habel
  have hint : IntervalIntegrable (deriv f) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).2 hf'
  have hfloor : ∀ t ∈ uIcc 0 b, deriv f t * ((⌊t⌋₊ : ℝ) + 1) =
      t * deriv f t - sawtooth t * deriv f t + deriv f t / 2 := by
    intro t ht
    rw [uIcc_of_le hb] at ht
    have h1 : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      rw [natCast_floor_eq_intCast_floor ht.1, Int.self_sub_fract]
    rw [h1, sawtooth]
    ring
  rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_congr hfloor] at habel
  have hI1 : IntervalIntegrable (fun t => t * deriv f t) volume 0 b :=
    hint.continuousOn_mul continuousOn_id
  have hI2 : IntervalIntegrable (fun t => sawtooth t * deriv f t) volume 0 b :=
    intervalIntegrable_sawtooth_mul hint
  have hI3 : IntervalIntegrable (fun t => deriv f t / 2) volume 0 b := hint.div_const 2
  rw [intervalIntegral.integral_add (hI1.sub hI2) hI3,
    intervalIntegral.integral_sub hI1 hI2] at habel
  have hfd : ∀ x ∈ uIcc 0 b, DifferentiableAt ℝ f x := fun x hx =>
    hf x (by rwa [uIcc_of_le hb] at hx)
  have hparts : ∫ t in (0 : ℝ)..b, t * deriv f t =
      b * f b - 0 * f 0 - ∫ t in (0 : ℝ)..b, 1 * f t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hasDerivAt_id' x)
      (fun x hx => (hfd x hx).hasDerivAt) intervalIntegrable_const hint
  have hftc : ∫ t in (0 : ℝ)..b, deriv f t / 2 = (f b - f 0) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_deriv_eq_sub hfd hint]
  rw [hparts, hftc] at habel
  simp only [one_mul, zero_mul, sub_zero] at habel
  have hsplit : ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, f k = f 0 + ∑ k ∈ Finset.Icc 1 ⌊b⌋₊, f k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
      ← Finset.Icc_add_one_left_eq_Ioc]
    simp
  have hfl : (⌊b⌋₊ : ℝ) = b - Int.fract b := by
    rw [natCast_floor_eq_intCast_floor hb, Int.self_sub_fract]
  rw [hsplit, hfl] at habel
  rw [sawtooth]
  linarith

/-- Integration by parts against the primitive: `∫ₐᵇ ψ g = Ψ(b) g(b) - Ψ(a) g(a) - ∫ₐᵇ Ψ g'`. -/
theorem integral_sawtooth_mul_eq {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : IntervalIntegrable g' volume a b) :
    ∫ x in a..b, sawtooth x * g x =
      sawtoothPrimitive b * g b - sawtoothPrimitive a * g a -
        ∫ x in a..b, sawtoothPrimitive x * g' x := by
  have hgc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hgi : IntervalIntegrable g volume a b :=
    (hgc.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hI1 : IntervalIntegrable (fun x => sawtooth x * g x) volume a b :=
    intervalIntegrable_sawtooth_mul hgi
  have hI2 : IntervalIntegrable (fun x => sawtoothPrimitive x * g' x) volume a b :=
    hg'.continuousOn_mul continuous_sawtoothPrimitive.continuousOn
  have hF := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => sawtoothPrimitive x * g x)
    (fun x => sawtooth x * g x + sawtoothPrimitive x * g' x) hab
    (Set.countable_range ((↑) : ℤ → ℝ)) (continuous_sawtoothPrimitive.continuousOn.mul hgc)
    (fun x hx => (hasDerivAt_sawtoothPrimitive hx.2).mul (hg x (Ioo_subset_Icc_self hx.1)))
    (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2] at hF
  linarith

/-- On a piece where `g` is nondecreasing the remainder `∫ ψ g` exceeds the boundary term
`Ψ(b) g(b) - Ψ(a) g(a)` by at least `0` and at most `(g(b) - g(a)) / 8`. -/
theorem integral_sawtooth_mul_mem_of_monotone {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : IntervalIntegrable g' volume a b)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ g' x) :
    (∫ x in a..b, sawtooth x * g x) - (sawtoothPrimitive b * g b - sawtoothPrimitive a * g a) ∈
      Icc 0 ((g b - g a) / 8) := by
  rw [integral_sawtooth_mul_eq hab hg hg']
  have hI2 : IntervalIntegrable (fun x => sawtoothPrimitive x * g' x) volume a b :=
    hg'.continuousOn_mul continuous_sawtoothPrimitive.continuousOn
  have hup : 0 ≤ ∫ x in a..b, -(sawtoothPrimitive x * g' x) :=
    intervalIntegral.integral_nonneg hab fun x hx => by
      have h1 := (sawtoothPrimitive_mem x).2
      have h2 := hpos x hx
      nlinarith
  rw [intervalIntegral.integral_neg] at hup
  have hlow : ∫ x in a..b, -(g' x / 8) ≤ ∫ x in a..b, sawtoothPrimitive x * g' x :=
    intervalIntegral.integral_mono_on hab (hg'.div_const 8).neg hI2 fun x hx => by
      have h1 := (sawtoothPrimitive_mem x).1
      have h2 := hpos x hx
      nlinarith
  have hftc : ∫ x in a..b, g' x = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg x (by rwa [uIcc_of_le hab] at hx)) hg'
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_div, hftc] at hlow
  constructor <;> linarith

/-- On a piece where `g` is nonincreasing the remainder `∫ ψ g` falls below the boundary term
`Ψ(b) g(b) - Ψ(a) g(a)` by at most `(g(a) - g(b)) / 8`. -/
theorem integral_sawtooth_mul_mem_of_antitone {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : IntervalIntegrable g' volume a b)
    (hneg : ∀ x ∈ Icc a b, g' x ≤ 0) :
    (∫ x in a..b, sawtooth x * g x) - (sawtoothPrimitive b * g b - sawtoothPrimitive a * g a) ∈
      Icc ((g b - g a) / 8) 0 := by
  have h := integral_sawtooth_mul_mem_of_monotone (g := fun x => -g x) (g' := fun x => -g' x)
    hab (fun x hx => (hg x hx).neg) hg'.neg (fun x hx => neg_nonneg.2 (hneg x hx))
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

/-- The identity for a convex `f`: the sum equals `∫₀^b f - f(0)/2 - ψ(b) f(b) + Ψ(b) f'(b)` up to
a remainder in `[0, (f'(b) - f'(0)) / 8]`. -/
theorem sum_mem_of_convex {f f2 : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ t ∈ Icc 0 b, DifferentiableAt ℝ f t)
    (hf2 : ∀ t ∈ Icc 0 b, HasDerivAt (deriv f) (f2 t) t)
    (hf2i : IntervalIntegrable f2 volume 0 b) (hf2p : ∀ t ∈ Icc 0 b, 0 ≤ f2 t) :
    ∑ k ∈ Finset.Icc 1 ⌊b⌋₊, f k - ((∫ x in (0 : ℝ)..b, f x) - f 0 / 2 - sawtooth b * f b +
        sawtoothPrimitive b * deriv f b) ∈ Icc 0 ((deriv f b - deriv f 0) / 8) := by
  have hcont : ContinuousOn (deriv f) (Icc 0 b) := fun x hx =>
    (hf2 x hx).continuousAt.continuousWithinAt
  have hf' : IntegrableOn (deriv f) (Icc 0 b) := hcont.integrableOn_compact isCompact_Icc
  rw [sum_eq_integral_sawtooth hb hf hf']
  have h := integral_sawtooth_mul_mem_of_monotone hb hf2 hf2i hf2p
  have h0 : sawtoothPrimitive 0 = 0 := by simp [sawtoothPrimitive]
  rw [h0, zero_mul, sub_zero] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

end LiebThirringSum


set_option autoImplicit false

/-!
# The level sum of the unit well with the sawtooth remainder

For `t > 0` the roots `k_n` of `wellPhase t k = n π`, `n = 1, …, N(t)`, are counted below `k`
by `⌊φ_t(k) / π⌋`, and `⌊y⌋ = y - 1/2 - ψ(y)` turns the level sum into a main term, a boundary
term and a sawtooth remainder:

  `∑_n F(k_n) = N F(√t) + (F(√t) - F(0)) / 2 - (1/π) ∫₀^√t F' φ_t + ∫₀^√t F' ψ(φ_t / π)`.

For `F(k) = f(t - k²)` this is the level sum `∑_n f(d_n(t))`.

* `sum_eq_card_mul_sub_integral`: `∑_{n ∈ s} F(p_n) = |s| F(K) - ∫₀^K F' · #{n : p_n ≤ x}`;
* `natCast_floor_eq_sub_sawtooth`: `⌊y⌋ = y - 1/2 - ψ(y)` for `y ≥ 0`;
* `card_wellRoot_le_eq_floor`: `#{n ≤ N(t) : k_n ≤ x} = ⌊φ_t(x) / π⌋` for `x ∈ [0, √t)`;
* `sum_wellRoot_eq`: the identity above;
* `sum_wellDepth_eq`: the level sum `∑_n f(d_n(t))` in the same form.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

theorem intervalIntegrable_mul_indicator {F' : ℝ → ℝ} {a b p : ℝ}
    (hF' : IntervalIntegrable F' volume a b) :
    IntervalIntegrable (fun x => F' x * (if p ≤ x then (1 : ℝ) else 0)) volume a b := by
  rw [intervalIntegrable_iff] at hF' ⊢
  refine Integrable.mul_bdd (c := 1) hF' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
  · split_ifs <;> simp

/-- Summation against the counting function of finitely many points of `[0, K]`. -/
theorem sum_eq_card_mul_sub_integral {s : Finset ℕ} {p : ℕ → ℝ} {F F' : ℝ → ℝ} {K : ℝ}
    (hp : ∀ n ∈ s, p n ∈ Icc 0 K) (hF : ∀ x ∈ Icc 0 K, HasDerivAt F (F' x) x)
    (hF' : IntervalIntegrable F' volume 0 K) :
    ∑ n ∈ s, F (p n) = s.card * F K -
      ∫ x in (0 : ℝ)..K, F' x * ∑ n ∈ s, (if p n ≤ x then (1 : ℝ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun n _ => intervalIntegrable_mul_indicator hF']
  have key : ∀ n ∈ s, ∫ x in (0 : ℝ)..K, F' x * (if p n ≤ x then (1 : ℝ) else 0) =
      F K - F (p n) := by
    intro n hn
    obtain ⟨h0, hK⟩ := hp n hn
    have hsub1 : uIcc (0 : ℝ) (p n) ⊆ uIcc 0 K := by
      rw [uIcc_of_le h0, uIcc_of_le (h0.trans hK)]; exact Icc_subset_Icc le_rfl hK
    have hsub2 : uIcc (p n) K ⊆ uIcc 0 K := by
      rw [uIcc_of_le hK, uIcc_of_le (h0.trans hK)]; exact Icc_subset_Icc h0 le_rfl
    have hI := intervalIntegrable_mul_indicator (p := p n) hF'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI.mono_set hsub1)
      (hI.mono_set hsub2)]
    have e1 : ∫ x in (0 : ℝ)..p n, F' x * (if p n ≤ x then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [Measure.ae_ne volume (p n)] with x hx hxI
        rw [uIoc_of_le h0] at hxI
        have : ¬ p n ≤ x := fun h => hx (le_antisymm hxI.2 h)
        simp [this]
    have e2 : ∫ x in p n..K, F' x * (if p n ≤ x then (1 : ℝ) else 0) = ∫ x in p n..K, F' x := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hxI => ?_)
      rw [uIoc_of_le hK] at hxI
      simp [hxI.1.le]
    rw [e1, e2, zero_add]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF x (by
        rw [uIcc_of_le hK] at hx; exact ⟨h0.trans hx.1, hx.2⟩)) (hF'.mono_set hsub2)
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- `⌊y⌋ = y - 1/2 - ψ(y)` for `y ≥ 0`. -/
theorem natCast_floor_eq_sub_sawtooth {y : ℝ} (hy : 0 ≤ y) :
    (⌊y⌋₊ : ℝ) = y - 1 / 2 - sawtooth y := by
  rw [natCast_floor_eq_intCast_floor hy, ← Int.self_sub_fract, sawtooth]
  ring

/-- The counting law of the levels: for `x ∈ [0, √t)` the number of roots `k_n ≤ x`,
`1 ≤ n ≤ N(t)`, is `⌊φ_t(x) / π⌋`. -/
theorem card_wellRoot_le_eq_floor {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ico 0 √t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), (if wellRoot t n ≤ x then (1 : ℝ) else 0) =
      ⌊wellPhase t x / π⌋₊ := by
  rw [Finset.sum_boole]
  have hφ0 : 0 ≤ wellPhase t x := by
    rw [← wellPhase_zero t]; exact (wellPhase_strictMono t).monotone hx.1
  have hφ1 : wellPhase t x < √t + π := by
    rw [← wellPhase_sqrt ht]; exact wellPhase_strictMono t hx.2
  set m := ⌊wellPhase t x / π⌋₊ with hm
  have hmπ : (m : ℝ) * π ≤ wellPhase t x := by
    have := Nat.floor_le (div_nonneg hφ0 pi_pos.le)
    rw [← hm] at this
    rwa [le_div_iff₀ pi_pos] at this
  have hmN : m ≤ wellCount t := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; exact Nat.zero_le _
    · rw [le_wellCount_iff h]; linarith
  have hset : (Finset.Icc 1 (wellCount t)).filter (fun n => wellRoot t n ≤ x) =
      Finset.Icc 1 m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, hN⟩, hk⟩
      refine ⟨h1, ?_⟩
      have h := (wellPhase_strictMono t).monotone hk
      rw [(wellRoot_spec ht h1 hN).1] at h
      rw [hm, Nat.le_floor_iff (div_nonneg hφ0 pi_pos.le), le_div_iff₀ pi_pos]
      exact h
    · rintro ⟨h1, hnm⟩
      refine ⟨⟨h1, hnm.trans hmN⟩, ?_⟩
      have hspec := (wellRoot_spec ht h1 (hnm.trans hmN)).1
      have hnm' : (n : ℝ) * π ≤ m * π :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) pi_pos.le
      exact (wellPhase_strictMono t).le_iff_le.1 (by rw [hspec]; linarith)
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

/-- The level sum with the sawtooth remainder, for any `F` with integrable derivative on
`[0, √t]`. -/
theorem sum_wellRoot_eq {t : ℝ} (ht : 0 < t) {F F' : ℝ → ℝ}
    (hF : ∀ k ∈ Icc 0 √t, HasDerivAt F (F' k) k) (hF' : IntervalIntegrable F' volume 0 √t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), F (wellRoot t n) =
      wellCount t * F √t + (F √t - F 0) / 2 -
        (∫ k in (0 : ℝ)..√t, F' k * wellPhase t k) / π +
        ∫ k in (0 : ℝ)..√t, F' k * sawtooth (wellPhase t k / π) := by
  have hs : 0 ≤ √t := sqrt_nonneg t
  have hp : ∀ n ∈ Finset.Icc 1 (wellCount t), wellRoot t n ∈ Icc 0 √t := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨_, h0, h1⟩ := wellRoot_spec ht hn.1 hn.2
    exact ⟨h0.le, h1.le⟩
  rw [sum_eq_card_mul_sub_integral hp hF hF', Nat.card_Icc, Nat.add_sub_cancel]
  have hcont : Continuous (wellPhase t) := continuous_wellPhase t
  have hcongr : ∫ x in (0 : ℝ)..√t,
      F' x * ∑ n ∈ Finset.Icc 1 (wellCount t), (if wellRoot t n ≤ x then (1 : ℝ) else 0) =
      ∫ x in (0 : ℝ)..√t, ((F' x * wellPhase t x) / π - F' x / 2 -
        F' x * sawtooth (wellPhase t x / π)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume √t] with x hx hxI
    rw [uIoc_of_le hs] at hxI
    have hxt : x ∈ Ico 0 √t := ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩
    rw [card_wellRoot_le_eq_floor ht hxt]
    have hφ0 : 0 ≤ wellPhase t x / π := by
      refine div_nonneg ?_ pi_pos.le
      rw [← wellPhase_zero t]; exact (wellPhase_strictMono t).monotone hxt.1
    rw [natCast_floor_eq_sub_sawtooth hφ0]
    ring
  rw [hcongr]
  have hI1 : IntervalIntegrable (fun x => (F' x * wellPhase t x) / π) volume 0 √t :=
    (hF'.mul_continuousOn hcont.continuousOn).div_const π
  have hI2 : IntervalIntegrable (fun x => F' x / 2) volume 0 √t := hF'.div_const 2
  have hI3 : IntervalIntegrable (fun x => F' x * sawtooth (wellPhase t x / π)) volume 0 √t := by
    rw [intervalIntegrable_iff] at hF' ⊢
    exact Integrable.mul_bdd (c := 1 / 2) hF'
      ((measurable_sawtooth.comp (hcont.measurable.div_const π)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_sawtooth_le _)
  rw [intervalIntegral.integral_sub (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF x (by rwa [uIcc_of_le hs] at hx)) hF']
  ring

/-- The level sum `∑_n f(d_n(t))` for `f` with continuous derivative on `[0, t]`:
`N f(0) + (f(0) - f(t)) / 2 + (1/π) ∫₀^√t 2k f'(t - k²) φ_t(k) dk - R` with the sawtooth
remainder `R = ∫₀^√t 2k f'(t - k²) ψ(φ_t(k) / π) dk`. -/
theorem sum_wellDepth_eq {t : ℝ} (ht : 0 < t) {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Icc 0 t)) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), f (wellDepth t n) =
      wellCount t * f 0 + (f 0 - f t) / 2 +
        (∫ k in (0 : ℝ)..√t, 2 * k * f' (t - k ^ 2) * wellPhase t k) / π -
        ∫ k in (0 : ℝ)..√t, 2 * k * f' (t - k ^ 2) * sawtooth (wellPhase t k / π) := by
  have hs : 0 ≤ √t := sqrt_nonneg t
  have hmaps : ∀ k ∈ Icc 0 √t, t - k ^ 2 ∈ Icc 0 t := by
    intro k hk
    have h2 : k ^ 2 ≤ t := by
      have := pow_le_pow_left₀ hk.1 hk.2 2
      rwa [sq_sqrt ht.le] at this
    exact ⟨by linarith, by nlinarith [hk.1]⟩
  have hF : ∀ k ∈ Icc 0 √t, HasDerivAt (fun k => f (t - k ^ 2))
      (-(2 * k * f' (t - k ^ 2))) k := by
    intro k hk
    have hin : HasDerivAt (fun k : ℝ => t - k ^ 2) (-(2 * k)) k := by
      simpa using (hasDerivAt_pow 2 k).const_sub t
    have := (hf (t - k ^ 2) (hmaps k hk)).comp k hin
    rw [show -(2 * k * f' (t - k ^ 2)) = f' (t - k ^ 2) * -(2 * k) by ring]
    exact this
  have hcont : ContinuousOn (fun k => -(2 * k * f' (t - k ^ 2))) (Icc 0 √t) := by
    refine ((continuousOn_const.mul continuousOn_id).mul
      (hf'.comp (by fun_prop) hmaps)).neg
  have hF' : IntervalIntegrable (fun k => -(2 * k * f' (t - k ^ 2))) volume 0 √t :=
    (hcont.mono (by rw [uIcc_of_le hs])).intervalIntegrable
  have h := sum_wellRoot_eq ht hF hF'
  have hdepth : ∀ n ∈ Finset.Icc 1 (wellCount t), f (wellDepth t n) =
      f (t - wellRoot t n ^ 2) := fun n _ => rfl
  rw [Finset.sum_congr rfl hdepth, h, sq_sqrt ht.le, sub_self]
  simp only [neg_mul, intervalIntegral.integral_neg]
  ring_nf

end LiebThirringSum
