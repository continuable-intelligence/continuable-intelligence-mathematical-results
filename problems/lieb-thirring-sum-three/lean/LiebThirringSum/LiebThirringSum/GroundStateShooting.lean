import Mathlib
import LiebThirringSum.CommutationIdentity

set_option autoImplicit false

/-!
# The ground state of a compactly supported well by shooting

For a continuous `V` vanishing for `R ≤ |x|` and a test function `u` on `[-L, L]` with
`u(±L) = 0` and `∫ (u'² - V u²) < 0`, there are `κ > 0` and a solution `F` of the Riccati
equation `F' = V - κ² + F²` on `[-L, L]` with `F(-R) = -κ` and `F(R) = κ`.

The solution `ψ_κ` of `ψ'' = (κ² - V) ψ` with `ψ(a) = 1`, `ψ'(a) = κ`, `a = -L - 1`, is shot
across `[a, L]`, and `W(κ) = ψ_κ'(L) + κ ψ_κ(L)`. The good set
`{κ : ψ_κ > 0 on [a, L], W(κ) > 0}` is open (Grönwall), contains every large `κ`, and misses a
small `κ₀` (the factorization bound `form_lower_bound_of_riccati`). At the supremum `κ*` of the
bad set in `[κ₀, K]` the solution is positive with `W(κ*) = 0`, and `F = -ψ'/ψ` has the
required ends, since `ψ' = κ ψ` left of `-R` and `ψ' = -κ ψ` right of `R`.

* `exists_linear_solution`: `x' = A(t) x` with a continuous bounded coefficient has a solution
  on `[0, T]`;
* `exists_shootingSolution`: the shooting problem has a solution on `[a, b]`;
* `eventually_dist_shooting_lt`: the solutions depend on `κ` continuously, uniformly on `[a, L]`;
* `isOpen_goodShooting`, `goodShooting_of_large`, `form_lower_bound_of_shooting`;
* `shooting_tail_left`, `shooting_tail_right`: the tails where `V = 0`;
* `exists_shooting_ground_state`: a positive solution with `W(κ) = 0`;
* `exists_riccati_of_negative_form`, `exists_ground_state_riccati`: the Riccati solution;
* `ground_state_class_nonempty`: the hypotheses hold for `V = 3 max(0, 1 - x²)`, `u = 1 - x²`;
* `one_level_form_bound`: `∫ (u'² - V u²) ≥ -((3/16) ∫ V²)^(2/3) ∫ u²`.
-/

noncomputable section

open Set Metric Filter
open scoped Topology NNReal

namespace LiebThirringSum

section LinearEquation

variable {J : Type*} [Fintype J]

/-- Coordinate clipping in the native finite-product norm. -/
def clip (R : ℝ) (x : J → ℝ) : J → ℝ := fun j => max (-R) (min R (x j))

lemma clip_lipschitz (R : ℝ) : LipschitzWith 1 (clip (J := J) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro j
  have h : LipschitzWith 1 (fun z : J → ℝ => max (-R) (min R (z j))) :=
    ((LipschitzWith.eval j).const_min R).const_max (-R)
  simpa only [clip, NNReal.coe_one, one_mul] using h.dist_le_mul x y

omit [Fintype J] in
lemma clip_zero {R : ℝ} (hR : 0 ≤ R) : clip (J := J) R 0 = 0 := by
  ext j
  simp [clip, hR, neg_nonpos.mpr hR]

lemma norm_clip_le {R : ℝ} (hR : 0 ≤ R) (x : J → ℝ) : ‖clip R x‖ ≤ ‖x‖ := by
  have h := (clip_lipschitz R).dist_le_mul x 0
  simpa [clip_zero hR] using h

lemma norm_clip_le_radius {R : ℝ} (hR : 0 ≤ R) (x : J → ℝ) : ‖clip R x‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro j
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_eq_self {R : ℝ} (x : J → ℝ) (hx : ‖x‖ ≤ R) : clip R x = x := by
  ext j
  have hj : |x j| ≤ R := (norm_le_pi_norm x j).trans hx
  simp only [clip, min_eq_right (abs_le.mp hj).2, max_eq_right (abs_le.mp hj).1]

lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hf : HasDerivWithinAt f f' (Icc a b) t) : HasDerivWithinAt f f' (Ici t) t := by
  apply hf.mono_of_mem_nhdsWithin
  apply Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
  intro x hx
  exact ⟨ht.1.trans hx.1, hx.2.le⟩

/-- A globally bounded, Lipschitz truncation and Gronwall give existence on any
finite interval. No global ODE solution is supplied as a premise. -/
theorem exists_linear_solution {T : ℝ} (hT : 0 ≤ T)
    (A : ℝ → (J → ℝ) →L[ℝ] (J → ℝ)) (x₀ : J → ℝ) (K : ℝ≥0)
    (hA : ∀ x, ContinuousOn (fun t => A t x) (Icc 0 T))
    (hK : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K) :
    ∃ x : ℝ → J → ℝ, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t (x t)) (Icc 0 T) t := by
  let R : ℝ≥0 := ⟨‖x₀‖ * Real.exp ((K : ℝ) * T) + 1, by positivity⟩
  let L : ℝ≥0 := K * R
  let a : ℝ≥0 := L * ⟨T, hT⟩
  let f : ℝ → (J → ℝ) → (J → ℝ) := fun t x => A t (clip R x)
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 T) (x : J → ℝ) :
      ‖A t x‖ ≤ K * ‖x‖ :=
    (A t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg x))
  have hf : IsPicardLindelof f ⟨0, ⟨le_rfl, hT⟩⟩ x₀ a 0 L K := by
    constructor
    · intro t ht
      have hLip : LipschitzWith K (A t) := (A t).lipschitz.weaken (by exact_mod_cast hK t ht)
      have hcomp : LipschitzWith K (f t) := by
        simpa only [f, Function.comp_def, mul_one] using hLip.comp (clip_lipschitz (R : ℝ))
      exact hcomp.lipschitzOnWith
    · intro x _
      exact hA (clip R x)
    · intro t ht x _
      exact (hnorm t ht _).trans (mul_le_mul_of_nonneg_left (norm_clip_le_radius R.2 x) K.2)
    · dsimp [a]
      change (L : ℝ) * max (T - 0) (0 - 0) ≤ (L : ℝ) * T - 0
      simp only [sub_zero, max_eq_left hT, le_refl]
  obtain ⟨x, hx₀, hx⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hbound : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ ‖x₀‖ * Real.exp ((K : ℝ) * t) := by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
      (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hx t ⟨ht.1, ht.2.le⟩))
      (by rw [hx₀] : ‖x 0‖ ≤ ‖x₀‖)
      (fun t ht => show ‖f t (x t)‖ ≤ (K : ℝ) * ‖x t‖ + 0 from by
        change ‖A t (clip R (x t))‖ ≤ (K : ℝ) * ‖x t‖ + 0
        rw [add_zero]
        exact (hnorm t ⟨ht.1, ht.2.le⟩ _).trans
          (mul_le_mul_of_nonneg_left (norm_clip_le R.2 _) K.2))
    simpa only [gronwallBound_ε0, sub_zero] using hg
  refine ⟨x, hx₀, fun t ht => ?_⟩
  have hr : ‖x t‖ ≤ R := (hbound t ht).trans <|
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2))
      (norm_nonneg x₀)).trans (by
        change _ ≤ ‖x₀‖ * Real.exp ((K : ℝ) * T) + 1
        exact le_add_of_nonneg_right zero_le_one)
  simpa only [f, clip_eq_self _ hr] using hx t ht

end LinearEquation

/-- The field of `ψ'' = (κ² - V) ψ` on the pair `(ψ, ψ')`: `(p, q) ↦ (q, (κ² - V t) p)`. -/
def shootingField (V : ℝ → ℝ) (κ t : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    (![ContinuousLinearMap.proj 1, (κ ^ 2 - V t) • ContinuousLinearMap.proj 0] :
      Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ)

/-- The first component of the field. -/
theorem shootingField_apply_zero (V : ℝ → ℝ) (κ t : ℝ) (x : Fin 2 → ℝ) :
    shootingField V κ t x 0 = x 1 := by
  simp [shootingField]

/-- The second component of the field. -/
theorem shootingField_apply_one (V : ℝ → ℝ) (κ t : ℝ) (x : Fin 2 → ℝ) :
    shootingField V κ t x 1 = (κ ^ 2 - V t) * x 0 := by
  simp [shootingField]

/-- The norm of the field: `‖A_κ(t)‖ ≤ 1 + κ² + M` for `|V| ≤ M`. -/
theorem norm_shootingField_le {V : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |V t| ≤ M) (κ t : ℝ) :
    ‖shootingField V κ t‖ ≤ 1 + κ ^ 2 + M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t)
  have hK : 0 ≤ 1 + κ ^ 2 + M := by nlinarith [sq_nonneg κ]
  have hVt := abs_le.1 (hM t)
  have hc : |κ ^ 2 - V t| ≤ 1 + κ ^ 2 + M :=
    abs_le.2 ⟨by nlinarith [sq_nonneg κ], by linarith⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg x))).2
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [shootingField_apply_zero]
    calc ‖x 1‖ ≤ ‖x‖ := norm_le_pi_norm x 1
      _ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ (1 + κ ^ 2 + M) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ]) (norm_nonneg x)
  · rw [shootingField_apply_one, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hc (norm_le_pi_norm x 0) (norm_nonneg _) hK

/-- The field is Lipschitz with any constant above `1 + κ² + M`. -/
theorem lipschitzWith_shootingField {V : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |V t| ≤ M) {κ c : ℝ}
    (hc : 1 + κ ^ 2 + M ≤ c) (t : ℝ) :
    LipschitzWith (Real.toNNReal c) (shootingField V κ t) := by
  refine (shootingField V κ t).lipschitz.weaken ?_
  have h0 : 0 ≤ c := (norm_nonneg _).trans ((norm_shootingField_le hM κ t).trans hc)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ h0]
  exact (norm_shootingField_le hM κ t).trans hc

/-- The field is continuous in time. -/
theorem continuous_shootingField_apply {V : ℝ → ℝ} (hV : Continuous V) (κ : ℝ)
    (x : Fin 2 → ℝ) : Continuous fun t => shootingField V κ t x := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [shootingField_apply_zero]
    exact continuous_const
  · simp only [shootingField_apply_one]
    exact (continuous_const.sub hV).mul continuous_const

/-- A continuous function vanishing for `R ≤ |x|` is bounded. -/
theorem exists_abs_le_of_support {V : ℝ → ℝ} (hV : Continuous V) {R : ℝ}
    (hsupp : ∀ x, R ≤ |x| → V x = 0) : ∃ M, ∀ t, |V t| ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : R ≤ |t|
  · rw [hsupp t ht, abs_zero]
    exact le_max_right _ _
  · push Not at ht
    have h := hC t ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)

/-- `Ψ = (ψ, ψ')` solves `ψ'' = (κ² - V) ψ` on `[a, b]` with `ψ(a) = 1`, `ψ'(a) = κ`. -/
def IsShootingSolution (V : ℝ → ℝ) (κ a b : ℝ) (Ψ : ℝ → Fin 2 → ℝ) : Prop :=
  Ψ a = ![1, κ] ∧ ∀ t ∈ Icc a b, HasDerivWithinAt Ψ (shootingField V κ t (Ψ t)) (Icc a b) t

/-- The shooting problem has a solution on `[a, b]`. -/
theorem exists_shootingSolution {V : ℝ → ℝ} (hV : Continuous V) {M : ℝ} (hM : ∀ t, |V t| ≤ M)
    (κ : ℝ) {a b : ℝ} (hab : a ≤ b) : ∃ Ψ : ℝ → Fin 2 → ℝ, IsShootingSolution V κ a b Ψ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨y, hy0, hy⟩ := exists_linear_solution (J := Fin 2) (sub_nonneg.2 hab)
    (fun s => shootingField V κ (s + a)) ![1, κ] (Real.toNNReal (1 + κ ^ 2 + M))
    (fun x => ((continuous_shootingField_apply hV κ x).comp
      (continuous_id.add continuous_const)).continuousOn)
    (fun s _ => by
      rw [Real.coe_toNNReal _ (by nlinarith [sq_nonneg κ])]
      exact norm_shootingField_le hM κ (s + a))
  refine ⟨fun t => y (t - a), by simp [hy0], fun t ht => ?_⟩
  have hs : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.2 ht.1, sub_le_sub_right ht.2 a⟩
  have hmaps : MapsTo (fun t => t - a) (Icc a b) (Icc 0 (b - a)) :=
    fun x hx => ⟨sub_nonneg.2 hx.1, sub_le_sub_right hx.2 a⟩
  have h := (hy (t - a) hs).scomp t ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt hmaps
  simpa [Function.comp_def, sub_add_cancel] using h

namespace IsShootingSolution

variable {V : ℝ → ℝ} {κ a b : ℝ} {Ψ : ℝ → Fin 2 → ℝ}

/-- The initial value `ψ(a) = 1`. -/
theorem apply_zero (h : IsShootingSolution V κ a b Ψ) : Ψ a 0 = 1 := by
  rw [h.1]
  simp

/-- The initial slope `ψ'(a) = κ`. -/
theorem apply_one (h : IsShootingSolution V κ a b Ψ) : Ψ a 1 = κ := by
  rw [h.1]
  simp

/-- A shooting solution is continuous on `[a, b]`. -/
theorem continuousOn (h : IsShootingSolution V κ a b Ψ) : ContinuousOn Ψ (Icc a b) :=
  fun t ht => (h.2 t ht).continuousWithinAt

/-- The equation holds at the interior points. -/
theorem hasDerivAt (h : IsShootingSolution V κ a b Ψ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt Ψ (shootingField V κ t (Ψ t)) t :=
  (h.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- `ψ' = ψ'` at the interior points. -/
theorem hasDerivAt_zero (h : IsShootingSolution V κ a b Ψ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => Ψ s 0) (Ψ t 1) t := by
  have h0 := hasDerivAt_pi.1 (h.hasDerivAt ht) 0
  rwa [shootingField_apply_zero] at h0

/-- `(ψ')' = (κ² - V) ψ` at the interior points. -/
theorem hasDerivAt_one (h : IsShootingSolution V κ a b Ψ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => Ψ s 1) ((κ ^ 2 - V t) * Ψ t 0) t := by
  have h1 := hasDerivAt_pi.1 (h.hasDerivAt ht) 1
  rwa [shootingField_apply_one] at h1

/-- `ψ' = ψ'` within `[a, b]`. -/
theorem hasDerivWithinAt_zero (h : IsShootingSolution V κ a b Ψ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => Ψ s 0) (Ψ t 1) (Icc a b) t := by
  have h0 := hasDerivWithinAt_pi.1 (h.2 t ht) 0
  rwa [shootingField_apply_zero] at h0

/-- `(ψ')' = (κ² - V) ψ` within `[a, b]`. -/
theorem hasDerivWithinAt_one (h : IsShootingSolution V κ a b Ψ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => Ψ s 1) ((κ ^ 2 - V t) * Ψ t 0) (Icc a b) t := by
  have h1 := hasDerivWithinAt_pi.1 (h.2 t ht) 1
  rwa [shootingField_apply_one] at h1

end IsShootingSolution

/-- Grönwall in the parameter: the shooting solutions depend on `κ` continuously, uniformly on
`[a, L]`. -/
theorem eventually_dist_shooting_lt {V : ℝ → ℝ} {M a b L : ℝ} (hM : ∀ t, |V t| ≤ M)
    (hLb : L < b) {Ψ : ℝ → ℝ → Fin 2 → ℝ} (hΨ : ∀ κ, IsShootingSolution V κ a b (Ψ κ))
    (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, ∀ t ∈ Icc a L, dist (Ψ κ' t) (Ψ κ t) < ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsub : Icc a L ⊆ Icc a b := Icc_subset_Icc_right hLb.le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hΨ κ).continuousOn.mono hsub)
  have hB0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  have hB : ∀ t ∈ Icc a L, |Ψ κ t 0| ≤ max C 0 := fun t ht =>
    ((norm_le_pi_norm (Ψ κ t) 0).trans (hC t ht)).trans (le_max_left _ _)
  have hc1 : 1 ≤ 1 + (|κ| + 1) ^ 2 + M := by nlinarith [sq_nonneg (|κ| + 1)]
  have hKc : ((Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ≥0) : ℝ) = 1 + (|κ| + 1) ^ 2 + M :=
    Real.coe_toNNReal _ (by linarith)
  have hK0 : ((Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ≥0) : ℝ) ≠ 0 := by
    rw [hKc]
    linarith
  have hφ : Tendsto (fun κ' => |κ' - κ| *
      Real.exp ((Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ) * (L - a)) +
      (0 + |κ' ^ 2 - κ ^ 2| * max C 0) / (Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ) *
        (Real.exp ((Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ) * (L - a)) - 1))
      (𝓝 κ) (𝓝 0) := by
    have hcont : Continuous fun κ' : ℝ => |κ' - κ| *
        Real.exp ((Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ) * (L - a)) +
        (0 + |κ' ^ 2 - κ ^ 2| * max C 0) / (Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ) *
          (Real.exp ((Real.toNNReal (1 + (|κ| + 1) ^ 2 + M) : ℝ) * (L - a)) - 1) := by
      fun_prop
    simpa using hcont.tendsto κ
  filter_upwards [hφ.eventually (gt_mem_nhds hε), Metric.ball_mem_nhds κ one_pos]
    with κ' hκ'ε hκ'1
  have hdist1 : |κ' - κ| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hκ'1
  have hcκ' : 1 + κ' ^ 2 + M ≤ 1 + (|κ| + 1) ^ 2 + M := by
    have h1 : |κ'| ≤ |κ| + 1 := by
      have := abs_sub_abs_le_abs_sub κ' κ
      linarith
    have h2 : κ' ^ 2 ≤ (|κ| + 1) ^ 2 := by
      rw [← sq_abs κ']
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hgb : ∀ s ∈ Ico a L, dist (shootingField V κ s (Ψ κ s))
      (shootingField V κ' s (Ψ κ s)) ≤ |κ' ^ 2 - κ ^ 2| * max C 0 := by
    intro s hs
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) hB0)).2
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [Pi.sub_apply, shootingField_apply_zero, shootingField_apply_zero, sub_self, norm_zero]
      exact mul_nonneg (abs_nonneg _) hB0
    · rw [Pi.sub_apply, shootingField_apply_one, shootingField_apply_one, Real.norm_eq_abs]
      have e : (κ ^ 2 - V s) * Ψ κ s 0 - (κ' ^ 2 - V s) * Ψ κ s 0 =
          -((κ' ^ 2 - κ ^ 2) * Ψ κ s 0) := by ring
      rw [e, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB s (Ico_subset_Icc_self hs)) (abs_nonneg _)
  have hda : dist (Ψ κ' a) (Ψ κ a) ≤ |κ' - κ| := by
    rw [(hΨ κ').1, (hΨ κ).1]
    refine (dist_pi_le_iff (abs_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp
    · simp [Real.dist_eq]
  intro t ht
  have hg := dist_le_of_approx_trajectories_ODE (v := fun t => shootingField V κ' t)
    (f := Ψ κ') (g := Ψ κ) (f' := fun t => shootingField V κ' t (Ψ κ' t))
    (g' := fun t => shootingField V κ t (Ψ κ t)) (εf := 0)
    (εg := |κ' ^ 2 - κ ^ 2| * max C 0) (δ := |κ' - κ|)
    (lipschitzWith_shootingField hM hcκ') ((hΨ κ').continuousOn.mono hsub)
    (fun s hs => hasDerivWithinAt_Ici_of_Icc ⟨hs.1, hs.2.trans hLb⟩
      ((hΨ κ').2 s ⟨hs.1, (hs.2.trans hLb).le⟩))
    (fun s _ => (dist_self _).le) ((hΨ κ).continuousOn.mono hsub)
    (fun s hs => hasDerivWithinAt_Ici_of_Icc ⟨hs.1, hs.2.trans hLb⟩
      ((hΨ κ).2 s ⟨hs.1, (hs.2.trans hLb).le⟩))
    hgb hda t ht
  refine lt_of_le_of_lt (hg.trans ?_) hκ'ε
  refine (gronwallBound_mono (abs_nonneg _) (by positivity) (NNReal.coe_nonneg _)
    (sub_le_sub_right ht.2 a)).trans (le_of_eq ?_)
  rw [gronwallBound_of_K_ne_0 hK0]

/-- The shooting solutions converge pointwise as `κ' → κ`. -/
theorem tendsto_shooting {V : ℝ → ℝ} {M a b L : ℝ} (hM : ∀ t, |V t| ≤ M) (hLb : L < b)
    {Ψ : ℝ → ℝ → Fin 2 → ℝ} (hΨ : ∀ κ, IsShootingSolution V κ a b (Ψ κ)) (κ : ℝ) {t : ℝ}
    (ht : t ∈ Icc a L) : Tendsto (fun κ' => Ψ κ' t) (𝓝 κ) (𝓝 (Ψ κ t)) :=
  Metric.tendsto_nhds.2 fun _ hε =>
    (eventually_dist_shooting_lt hM hLb hΨ κ hε).mono fun _ h => h t ht

/-- The good set of the shooting: `ψ_κ > 0` on `[a, L]` and `ψ_κ'(L) + κ ψ_κ(L) > 0`. -/
def GoodShooting (Ψ : ℝ → ℝ → Fin 2 → ℝ) (a L κ : ℝ) : Prop :=
  (∀ t ∈ Icc a L, 0 < Ψ κ t 0) ∧ 0 < Ψ κ L 1 + κ * Ψ κ L 0

/-- The good set is open. -/
theorem isOpen_goodShooting {V : ℝ → ℝ} {M a b L : ℝ} (hM : ∀ t, |V t| ≤ M) (haL : a ≤ L)
    (hLb : L < b) {Ψ : ℝ → ℝ → Fin 2 → ℝ} (hΨ : ∀ κ, IsShootingSolution V κ a b (Ψ κ)) :
    IsOpen {κ | GoodShooting Ψ a L κ} := by
  refine isOpen_iff_mem_nhds.2 fun κ hκ => ?_
  obtain ⟨hpos, hW⟩ := hκ
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 haL)
    ((continuous_apply 0).comp_continuousOn
      ((hΨ κ).continuousOn.mono (Icc_subset_Icc_right hLb.le)))
  have hm : 0 < Ψ κ t0 0 := hpos t0 ht0
  have hL : L ∈ Icc a L := right_mem_Icc.2 haL
  have hlim := tendsto_shooting hM hLb hΨ κ hL
  have hWt : Tendsto (fun κ' => Ψ κ' L 1 + κ' * Ψ κ' L 0) (𝓝 κ)
      (𝓝 (Ψ κ L 1 + κ * Ψ κ L 0)) :=
    (tendsto_pi_nhds.1 hlim 1).add (tendsto_id.mul (tendsto_pi_nhds.1 hlim 0))
  filter_upwards [eventually_dist_shooting_lt hM hLb hΨ κ hm, hWt.eventually (lt_mem_nhds hW)]
    with κ' h1 h2
  refine ⟨fun t ht => ?_, h2⟩
  have e1 := (dist_le_pi_dist (Ψ κ' t) (Ψ κ t) 0).trans_lt (h1 t ht)
  rw [Real.dist_eq] at e1
  have e2 : Ψ κ t0 0 ≤ Ψ κ t 0 := isMinOn_iff.1 hmin t ht
  have e3 := (abs_lt.1 e1).1
  linarith

/-- Large `κ` is good: for `κ² ≥ V` the product `ψ ψ'` grows from `κ`, so `ψ > 0`, `ψ' > 0`. -/
theorem goodShooting_of_large {V : ℝ → ℝ} {M a b L κ : ℝ} (hM : ∀ t, V t ≤ M) (haL : a ≤ L)
    (hLb : L < b) {Ψ : ℝ → ℝ → Fin 2 → ℝ} (hΨ : IsShootingSolution V κ a b (Ψ κ))
    (hκ : 0 < κ) (hκM : M ≤ κ ^ 2) : GoodShooting Ψ a L κ := by
  have hsub : Icc a L ⊆ Icc a b := Icc_subset_Icc_right hLb.le
  have hc0 : ContinuousOn (fun s => Ψ κ s 0) (Icc a L) :=
    (continuous_apply 0).comp_continuousOn (hΨ.continuousOn.mono hsub)
  have hc1 : ContinuousOn (fun s => Ψ κ s 1) (Icc a L) :=
    (continuous_apply 1).comp_continuousOn (hΨ.continuousOn.mono hsub)
  have hmono : MonotoneOn (fun s => Ψ κ s 0 * Ψ κ s 1) (Icc a L) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a L) (hc0.mul hc1)
      (f' := fun s => Ψ κ s 1 * Ψ κ s 1 + Ψ κ s 0 * ((κ ^ 2 - V s) * Ψ κ s 0))
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans hLb⟩
      exact ((hΨ.hasDerivAt_zero hs').mul (hΨ.hasDerivAt_one hs')).hasDerivWithinAt
    · have h0 : 0 ≤ κ ^ 2 - V s := by linarith [hM s]
      nlinarith [mul_nonneg h0 (sq_nonneg (Ψ κ s 0)), sq_nonneg (Ψ κ s 1)]
  have hm : ∀ t ∈ Icc a L, κ ≤ Ψ κ t 0 * Ψ κ t 1 := fun t ht => by
    have h := hmono (left_mem_Icc.2 haL) ht ht.1
    beta_reduce at h
    rw [hΨ.apply_zero, hΨ.apply_one, one_mul] at h
    exact h
  have hne : ∀ t ∈ Icc a L, Ψ κ t 0 ≠ 0 := fun t ht h0 => by
    have h := hm t ht
    rw [h0, zero_mul] at h
    linarith
  have hpos : ∀ t ∈ Icc a L, 0 < Ψ κ t 0 := by
    intro t ht
    by_contra hneg
    push Not at hneg
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hc0.mono (Icc_subset_Icc_right ht.2))
      ⟨hneg, by rw [hΨ.apply_zero]; norm_num⟩
    exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  refine ⟨hpos, ?_⟩
  have hL : L ∈ Icc a L := right_mem_Icc.2 haL
  have h1 := hm L hL
  have h2 := hpos L hL
  have h3 : 0 < Ψ κ L 1 := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith [mul_pos hκ h2]

/-- A positive shooting solution on `[-L, L]` bounds the form below by `-κ²`. -/
theorem form_lower_bound_of_shooting {V : ℝ → ℝ} (hV : Continuous V) {κ L : ℝ} (hL : 0 ≤ L)
    {Ψ : ℝ → Fin 2 → ℝ} (hΨ : IsShootingSolution V κ (-L - 1) (L + 1) Ψ)
    (hpos : ∀ t ∈ Icc (-L) L, 0 < Ψ t 0) {u du : ℝ → ℝ} (hdu : ContinuousOn du (uIcc (-L) L))
    (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x) (hua : u (-L) = 0) (hub : u L = 0) :
    -κ ^ 2 * ∫ x in (-L)..L, u x ^ 2 ≤ ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) := by
  have hLL : -L ≤ L := by linarith
  have hmem : ∀ x ∈ uIcc (-L) L, x ∈ Icc (-L) L := fun x hx => by rwa [uIcc_of_le hLL] at hx
  have hmem' : ∀ x ∈ uIcc (-L) L, x ∈ Ioo (-L - 1) (L + 1) := fun x hx =>
    ⟨by linarith [(hmem x hx).1], by linarith [(hmem x hx).2]⟩
  have hF : ∀ x ∈ uIcc (-L) L, HasDerivAt (fun y => -(Ψ y 1 / Ψ y 0))
      (V x - κ ^ 2 + (-(Ψ x 1 / Ψ x 0)) ^ 2) x := fun x hx =>
    riccati_of_ground_state (ψ := fun y => Ψ y 0) (dψ := fun y => Ψ y 1)
      (hpos x (hmem x hx)).ne' (hΨ.hasDerivAt_zero (hmem' x hx)) (hΨ.hasDerivAt_one (hmem' x hx))
  exact form_lower_bound_of_riccati hLL hV.continuousOn hdu hF hu hua hub

/-- The left tail: where `V = 0` on `[a, c]`, `ψ' = κ ψ` persists from `ψ'(a) = κ ψ(a)`. -/
theorem shooting_tail_left {V : ℝ → ℝ} {κ a b c : ℝ} (hac : a ≤ c) (hcb : c < b)
    (hV0 : ∀ t ∈ Icc a c, V t = 0) {Ψ : ℝ → Fin 2 → ℝ}
    (hΨ : IsShootingSolution V κ a b Ψ) : Ψ c 1 = κ * Ψ c 0 := by
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
  have hlip : ∀ _ : ℝ, LipschitzWith (Real.toNNReal |κ|) (fun y : ℝ => -κ * y) := fun _ =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg κ), ← mul_sub, abs_mul,
        abs_neg]
  have hcont : ContinuousOn (fun t => Ψ t 1 - κ * Ψ t 0) (Icc a c) :=
    ((continuous_apply 1).comp_continuousOn (hΨ.continuousOn.mono hsub)).sub
      (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn
        (hΨ.continuousOn.mono hsub)))
  have hder : ∀ t ∈ Ico a c, HasDerivWithinAt (fun t => Ψ t 1 - κ * Ψ t 0)
      (-κ * (Ψ t 1 - κ * Ψ t 0)) (Ici t) t := by
    intro t ht
    have htb : t ∈ Ico a b := ⟨ht.1, ht.2.trans hcb⟩
    have ht' : t ∈ Icc a b := Ico_subset_Icc_self htb
    have h := hasDerivWithinAt_Ici_of_Icc htb
      ((hΨ.hasDerivWithinAt_one ht').sub ((hΨ.hasDerivWithinAt_zero ht').const_mul κ))
    rw [hV0 t (Ico_subset_Icc_self ht)] at h
    exact h.congr_deriv (by ring)
  have heq := ODE_solution_unique (v := fun _ y => -κ * y) hlip hcont hder continuousOn_const
    (fun t _ => (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_deriv (by ring))
    (by simp [hΨ.apply_zero, hΨ.apply_one]) (right_mem_Icc.2 hac)
  simp only at heq
  linarith

/-- The right tail: where `V = 0` on `[c, d]`, `ψ' = -κ ψ` at `d` persists back to `c`. -/
theorem shooting_tail_right {V : ℝ → ℝ} {κ a b c d : ℝ} (hac : a < c) (hcd : c ≤ d)
    (hdb : d < b) (hV0 : ∀ t ∈ Icc c d, V t = 0) {Ψ : ℝ → Fin 2 → ℝ}
    (hΨ : IsShootingSolution V κ a b Ψ) (hW : Ψ d 1 + κ * Ψ d 0 = 0) :
    Ψ c 1 = -(κ * Ψ c 0) := by
  have hmem : ∀ t ∈ Icc c d, t ∈ Ioo a b := fun t ht =>
    ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hlip : ∀ t ∈ Ioc c d, LipschitzOnWith (Real.toNNReal |κ|) (fun y : ℝ => κ * y) univ :=
    fun _ _ => (LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg κ), ← mul_sub,
        abs_mul]).lipschitzOnWith
  have hd : ∀ t ∈ Icc c d, HasDerivAt (fun t => Ψ t 1 + κ * Ψ t 0)
      (κ * (Ψ t 1 + κ * Ψ t 0)) t := by
    intro t ht
    have h := (hΨ.hasDerivAt_one (hmem t ht)).add
      ((hΨ.hasDerivAt_zero (hmem t ht)).const_mul κ)
    rw [hV0 t ht] at h
    exact h.congr_deriv (by ring)
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ y => κ * y) (s := fun _ => univ)
    hlip (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    continuousOn_const
    (fun t _ => (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_deriv (by ring))
    (fun _ _ => mem_univ _) (by simpa using hW) (left_mem_Icc.2 hcd)
  simp only at heq
  linarith

/-- The shooting gives a positive solution with `ψ'(L) + κ ψ(L) = 0` when the form is negative
for some `u` on `[-L, L]`. -/
theorem exists_shooting_ground_state {V : ℝ → ℝ} (hV : Continuous V) {M L : ℝ}
    (hM : ∀ t, |V t| ≤ M) (hL : 0 ≤ L) {u du : ℝ → ℝ} (hdu : ContinuousOn du (uIcc (-L) L))
    (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x) (hua : u (-L) = 0) (hub : u L = 0)
    (hneg : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ κ > 0, ∃ Ψ : ℝ → Fin 2 → ℝ, IsShootingSolution V κ (-L - 1) (L + 1) Ψ ∧
      (∀ t ∈ Icc (-L - 1) L, 0 < Ψ t 0) ∧ Ψ L 1 + κ * Ψ L 0 = 0 := by
  have haL : -L - 1 ≤ L := by linarith
  have hLb : L < L + 1 := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  choose Ψ hΨ using fun κ => exists_shootingSolution hV hM κ (show -L - 1 ≤ L + 1 by linarith)
  have hGo := isOpen_goodShooting hM haL hLb hΨ
  have hKG : M + 2 ∈ {κ | GoodShooting Ψ (-L - 1) L κ} :=
    goodShooting_of_large (M := M) (fun t => (le_abs_self _).trans (hM t)) haL hLb (hΨ (M + 2))
      (by linarith) (by nlinarith)
  have hN0 : 0 ≤ ∫ x in (-L)..L, u x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hκ0pos : 0 < min 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
      ((∫ x in (-L)..L, u x ^ 2) + 1)) :=
    lt_min one_pos (div_pos (by linarith) (by linarith))
  have hκ0G : min 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
      ((∫ x in (-L)..L, u x ^ 2) + 1)) ∉ {κ | GoodShooting Ψ (-L - 1) L κ} := by
    intro h
    have hb := form_lower_bound_of_shooting hV hL (hΨ _)
      (fun t ht => h.1 t ⟨by linarith [ht.1], ht.2⟩) hdu hu hua hub
    have h1 := min_le_left 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
      ((∫ x in (-L)..L, u x ^ 2) + 1))
    have h2 := (le_div_iff₀ (by linarith)).1 (min_le_right 1
      (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) / ((∫ x in (-L)..L, u x ^ 2) + 1)))
    have h3 := mul_le_mul_of_nonneg_right
      (show (min 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
        ((∫ x in (-L)..L, u x ^ 2) + 1))) ^ 2 ≤ min 1 (-(∫ x in (-L)..L,
          (du x ^ 2 - V x * u x ^ 2)) / ((∫ x in (-L)..L, u x ^ 2) + 1)) by nlinarith) hN0
    nlinarith
  have hκ0K : min 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
      ((∫ x in (-L)..L, u x ^ 2) + 1)) < M + 2 := by
    have := min_le_left 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
      ((∫ x in (-L)..L, u x ^ 2) + 1))
    linarith
  obtain ⟨κ0, hκ0def⟩ : ∃ κ0, κ0 = min 1 (-(∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) /
      ((∫ x in (-L)..L, u x ^ 2) + 1)) := ⟨_, rfl⟩
  rw [← hκ0def] at hκ0pos hκ0G hκ0K
  have hBc : IsClosed (Icc κ0 (M + 2) ∩ {κ | GoodShooting Ψ (-L - 1) L κ}ᶜ) :=
    isClosed_Icc.inter hGo.isClosed_compl
  have hBne : (Icc κ0 (M + 2) ∩ {κ | GoodShooting Ψ (-L - 1) L κ}ᶜ).Nonempty :=
    ⟨κ0, ⟨le_rfl, hκ0K.le⟩, hκ0G⟩
  have hBbdd : BddAbove (Icc κ0 (M + 2) ∩ {κ | GoodShooting Ψ (-L - 1) L κ}ᶜ) :=
    ⟨M + 2, fun x hx => hx.1.2⟩
  have hκsB := hBc.csSup_mem hBne hBbdd
  obtain ⟨κs, hκsdef⟩ : ∃ κs, κs = sSup (Icc κ0 (M + 2) ∩ {κ | GoodShooting Ψ (-L - 1) L κ}ᶜ) :=
    ⟨_, rfl⟩
  rw [← hκsdef] at hκsB
  have hκsK : κs < M + 2 := lt_of_le_of_ne hκsB.1.2 fun h => hκsB.2 (by rw [h]; exact hKG)
  have hright : ∀ κ' ∈ Ioo κs (M + 2), κ' ∈ {κ | GoodShooting Ψ (-L - 1) L κ} := by
    intro κ' hκ'
    by_contra h
    have : κ' ≤ κs := hκsdef ▸ le_csSup hBbdd ⟨⟨hκsB.1.1.trans hκ'.1.le, hκ'.2.le⟩, h⟩
    linarith [hκ'.1]
  have hev : ∀ᶠ κ' in 𝓝[>] κs, κ' ∈ {κ | GoodShooting Ψ (-L - 1) L κ} :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hκsK) hright
  have hnn : ∀ t ∈ Icc (-L - 1) L, 0 ≤ Ψ κs t 0 := fun t ht =>
    ge_of_tendsto ((tendsto_pi_nhds.1 (tendsto_shooting hM hLb hΨ κs ht) 0).mono_left
      nhdsWithin_le_nhds) (hev.mono fun _ h => (h.1 t ht).le)
  have hWnn : 0 ≤ Ψ κs L 1 + κs * Ψ κs L 0 := by
    have hlim := tendsto_shooting hM hLb hΨ κs (right_mem_Icc.2 haL)
    have hW := ((tendsto_pi_nhds.1 hlim 1).add
      (tendsto_id.mul (tendsto_pi_nhds.1 hlim 0))).mono_left (nhdsWithin_le_nhds (s := Ioi κs))
    exact ge_of_tendsto hW (hev.mono fun _ h => h.2.le)
  have hposs : ∀ t ∈ Icc (-L - 1) L, 0 < Ψ κs t 0 := by
    intro x0 hx0
    by_contra hneg
    have hz : Ψ κs x0 0 = 0 := le_antisymm (not_lt.1 hneg) (hnn x0 hx0)
    have hx0a : -L - 1 < x0 := by
      rcases eq_or_lt_of_le hx0.1 with h | h
      · rw [← h, (hΨ κs).apply_zero] at hz
        norm_num at hz
      · exact h
    have hx0ab : x0 ∈ Ioo (-L - 1) (L + 1) := ⟨hx0a, hx0.2.trans_lt hLb⟩
    have hd : Ψ κs x0 1 = 0 := by
      have hD := (hΨ κs).hasDerivAt_zero hx0ab
      rcases eq_or_lt_of_le hx0.2 with h | h
      · rw [h] at hz hD ⊢
        have hW0 : 0 ≤ Ψ κs L 1 := by
          have := hWnn
          rw [hz, mul_zero, add_zero] at this
          exact this
        have hle : Ψ κs L 1 ≤ 0 := by
          refine le_of_tendsto hD.tendsto_slope_zero_left ?_
          filter_upwards [Ioo_mem_nhdsLT (show -L - 1 - L < 0 by linarith)] with s hs
          change s⁻¹ * (Ψ κs (L + s) 0 - Ψ κs L 0) ≤ 0
          rw [hz, sub_zero]
          have hi : s⁻¹ ≤ 0 := inv_nonpos.2 hs.2.le
          have hp : 0 ≤ Ψ κs (L + s) 0 :=
            hnn (L + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          nlinarith [mul_nonneg (neg_nonneg.2 hi) hp]
        linarith
      · have hmin : IsLocalMin (fun s => Ψ κs s 0) x0 :=
          Filter.mem_of_superset (Icc_mem_nhds hx0a h) fun y hy => by
            change Ψ κs x0 0 ≤ Ψ κs y 0
            rw [hz]
            exact hnn y hy
        exact hmin.hasDerivAt_eq_zero hD
    have hzero : Ψ κs x0 = 0 := funext fun i => by
      fin_cases i
      · exact hz
      · exact hd
    have heq := ODE_solution_unique_of_mem_Icc_left (v := fun t => shootingField V κs t)
      (s := fun _ => univ) (K := Real.toNNReal (1 + κs ^ 2 + M))
      (fun t _ => (lipschitzWith_shootingField hM le_rfl t).lipschitzOnWith)
      ((hΨ κs).continuousOn.mono (Icc_subset_Icc_right hx0ab.2.le))
      (fun t ht => ((hΨ κs).hasDerivAt ⟨ht.1, ht.2.trans_lt hx0ab.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => by simpa using hasDerivWithinAt_const t (Iic t) (0 : Fin 2 → ℝ))
      (fun _ _ => mem_univ _) hzero (left_mem_Icc.2 hx0a.le)
    have h0 := congrFun heq 0
    rw [(hΨ κs).apply_zero] at h0
    simp at h0
  have hW0 : Ψ κs L 1 + κs * Ψ κs L 0 = 0 := by
    by_contra hne
    exact hκsB.2 ⟨hposs, lt_of_le_of_ne hWnn (Ne.symm hne)⟩
  exact ⟨κs, hκ0pos.trans_le hκsB.1.1, Ψ κs, hΨ κs, hposs, hW0⟩

/-- **The ground state** with the Riccati solution on `[-L, L]`: a negative form gives `κ > 0` and
`F` with `F' = V - κ² + F²` on `[-L, L]`, `F(-R) = -κ`, `F(R) = κ`. -/
theorem exists_riccati_of_negative_form {V : ℝ → ℝ} (hV : Continuous V) {R L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) {u du : ℝ → ℝ}
    (hdu : ContinuousOn du (uIcc (-L) L)) (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x)
    (hua : u (-L) = 0) (hub : u L = 0)
    (hneg : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ κ > 0, ∃ F : ℝ → ℝ, (∀ x ∈ uIcc (-L) L, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) ∧
      F (-R) = -κ ∧ F R = κ := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_support hV hsupp
  have hL : 0 ≤ L := hR.le.trans hRL
  obtain ⟨κ, hκ, Ψ, hΨ, hpos, hW⟩ := exists_shooting_ground_state hV hM hL hdu hu hua hub hneg
  have hLL : -L ≤ L := by linarith
  have hmem : ∀ x ∈ uIcc (-L) L, x ∈ Icc (-L) L := fun x hx => by rwa [uIcc_of_le hLL] at hx
  refine ⟨κ, hκ, fun y => -(Ψ y 1 / Ψ y 0), fun x hx => ?_, ?_, ?_⟩
  · have hx' : x ∈ Ioo (-L - 1) (L + 1) :=
      ⟨by linarith [(hmem x hx).1], by linarith [(hmem x hx).2]⟩
    exact riccati_of_ground_state (ψ := fun y => Ψ y 0) (dψ := fun y => Ψ y 1)
      (hpos x ⟨by linarith [(hmem x hx).1], (hmem x hx).2⟩).ne' (hΨ.hasDerivAt_zero hx')
      (hΨ.hasDerivAt_one hx')
  · have h := shooting_tail_left (c := -R) (by linarith) (by linarith)
      (fun t ht => hsupp t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])) hΨ
    have hp : Ψ (-R) 0 ≠ 0 := (hpos (-R) ⟨by linarith, by linarith⟩).ne'
    change -(Ψ (-R) 1 / Ψ (-R) 0) = -κ
    rw [h, mul_div_assoc, div_self hp, mul_one]
  · have h := shooting_tail_right (c := R) (d := L) (by linarith) hRL (by linarith)
      (fun t ht => hsupp t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)) hΨ hW
    have hp : Ψ R 0 ≠ 0 := (hpos R ⟨by linarith, hRL⟩).ne'
    change -(Ψ R 1 / Ψ R 0) = κ
    rw [h, neg_div, neg_neg, mul_div_assoc, div_self hp, mul_one]

/-- **The ground state**: for `V` continuous with `V x = 0` for `R ≤ |x|` and `u` on `[-L, L]` with
`u(±L) = 0` and `∫ (u'² - V u²) < 0`, there are `κ > 0` and a solution `F` of
`F' = V - κ² + F²` on `[-R, R]` with `F(-R) = -κ`, `F(R) = κ`. -/
theorem exists_ground_state_riccati {V : ℝ → ℝ} (hV : Continuous V) {R L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) {u du : ℝ → ℝ}
    (hdu : ContinuousOn du (uIcc (-L) L)) (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x)
    (hua : u (-L) = 0) (hub : u L = 0)
    (hneg : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ κ > 0, ∃ F : ℝ → ℝ, (∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) ∧
      F (-R) = -κ ∧ F R = κ := by
  obtain ⟨κ, hκ, F, hF, h1, h2⟩ :=
    exists_riccati_of_negative_form hV hR hRL hsupp hdu hu hua hub hneg
  refine ⟨κ, hκ, F, fun x hx => hF x ?_, h1, h2⟩
  rw [uIcc_of_le (by linarith)] at hx
  rw [uIcc_of_le (by linarith)]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The class of the ground-state theorem is not empty: `V = 3 max(0, 1 - x²)`, `R = L = 1`,
`u = 1 - x²`, with `∫ (u'² - V u²) = 8/3 - 96/35 = -8/105`. -/
theorem ground_state_class_nonempty :
    ∃ V : ℝ → ℝ, Continuous V ∧ (∀ x, 1 ≤ |x| → V x = 0) ∧
      ∃ u du : ℝ → ℝ, ContinuousOn du (uIcc (-1) 1) ∧
        (∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt u (du x) x) ∧ u (-1) = 0 ∧ u 1 = 0 ∧
        ∫ x in (-1 : ℝ)..1, (du x ^ 2 - V x * u x ^ 2) < 0 := by
  refine ⟨fun x => 3 * max 0 (1 - x ^ 2), by fun_prop, fun x hx => ?_,
    fun x => 1 - x ^ 2, fun x => -2 * x, by fun_prop, fun x _ => ?_, by norm_num, by norm_num, ?_⟩
  · have h : 1 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x, abs_nonneg x]
    simp [max_eq_left h]
  · exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv
      (by simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
  · have e : ∫ x in (-1 : ℝ)..1, ((-2 * x) ^ 2 - 3 * max 0 (1 - x ^ 2) * (1 - x ^ 2) ^ 2) =
        ∫ x in (-1 : ℝ)..1, (-3 + 13 * x ^ 2 - 9 * x ^ 4 + 3 * x ^ 6) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      simp only [max_eq_right h]
      ring
    have hG : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt
        (fun x : ℝ => -3 * x + 13 / 3 * x ^ 3 - 9 / 5 * x ^ 5 + 3 / 7 * x ^ 7)
        (-3 + 13 * x ^ 2 - 9 * x ^ 4 + 3 * x ^ 6) x := fun x _ =>
      ((((hasDerivAt_id' x).const_mul (-3)).add ((hasDerivAt_pow 3 x).const_mul (13 / 3))).sub
        ((hasDerivAt_pow 5 x).const_mul (9 / 5))).add
        ((hasDerivAt_pow 7 x).const_mul (3 / 7)) |>.congr_deriv
          (by simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
    change ∫ x in (-1 : ℝ)..1, ((-2 * x) ^ 2 - 3 * max 0 (1 - x ^ 2) * (1 - x ^ 2) ^ 2) < 0
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((by fun_prop : Continuous fun x : ℝ =>
        -3 + 13 * x ^ 2 - 9 * x ^ 4 + 3 * x ^ 6).intervalIntegrable _ _)]
    norm_num

/-- **one level**: the rank-one exponent-`3/2` bound with the sharp constant,
`∫ (u'² - V u²) ≥ -((3/16) ∫ V²)^(2/3) ∫ u²` for `u` vanishing at `±L`. -/
theorem one_level_form_bound {V : ℝ → ℝ} (hV : Continuous V) {R L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) {u du : ℝ → ℝ}
    (hdu : ContinuousOn du (uIcc (-L) L)) (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x)
    (hua : u (-L) = 0) (hub : u L = 0) :
    -(3 / 16 * ∫ x in (-R)..R, V x ^ 2) ^ ((2 : ℝ) / 3) * ∫ x in (-L)..L, u x ^ 2 ≤
      ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) := by
  have hN0 : 0 ≤ ∫ x in (-L)..L, u x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hI0 : 0 ≤ ∫ x in (-R)..R, V x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hP : 0 ≤ (3 / 16 * ∫ x in (-R)..R, V x ^ 2) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) hI0) _
  by_cases hq : 0 ≤ ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)
  · nlinarith [mul_nonneg hP hN0]
  push Not at hq
  obtain ⟨κ, hκ, F, hF, h1, h2⟩ :=
    exists_riccati_of_negative_form hV hR hRL hsupp hdu hu hua hub hq
  have hLL : -L ≤ L := by linarith
  have hform := form_lower_bound_of_riccati hLL hV.continuousOn hdu hF hu hua hub
  have hsubRL : uIcc (-R) R ⊆ uIcc (-L) L := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hLL]
    exact Icc_subset_Icc (by linarith) hRL
  have hcomm := commutation_identity (a := -R) (b := R) hV.continuousOn
    (fun x hx => hF x (hsubRL hx)) h1 h2
  have hW0 : 0 ≤ ∫ x in (-R)..R, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hκ3 : κ ^ 3 ≤ 3 / 16 * ∫ x in (-R)..R, V x ^ 2 := by linarith
  have hκ2 : κ ^ 2 ≤ (3 / 16 * ∫ x in (-R)..R, V x ^ 2) ^ ((2 : ℝ) / 3) := by
    have e : κ ^ 2 = (κ ^ 3) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast κ 3, ← Real.rpow_mul hκ.le,
        show ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e]
    exact Real.rpow_le_rpow (pow_pos hκ 3).le hκ3 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hκ2 hN0]

end LiebThirringSum
