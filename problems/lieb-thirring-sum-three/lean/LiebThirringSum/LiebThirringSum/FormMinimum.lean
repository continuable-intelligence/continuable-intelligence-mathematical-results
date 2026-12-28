import LiebThirringSum.WeakLimit

set_option autoImplicit false

/-!
# The negative infimum of the form on the constraint set is attained

For `0 ≤ V ≤ M` measurable, `V = 0` outside the ball `‖x‖ ≤ R`, and a finite family `e_j ∈ L²(ℝ³)`,
let `μ` be the infimum of `q(u, G) = Σ_i ∫ |G_i|² - ∫ V |u|²` over the constraint set
`{(u, G) : u ∈ H¹ with weak gradient G, ∫ |u|² = 1, ⟨e_j, u⟩ = 0}`. If `μ < 0`, the infimum is
attained (`exists_formValue_eq_sInf`).

The law: a minimising sequence has bounded kinetic energy; compactness on the support of `V`
(`exists_strictMono_lintegral_potential_sub_lt`) gives a subsequence along which
`∫ V |uₘ - uₙ|² → 0`; the form `b = q - μ ∫ |·|²` is nonnegative on the `H¹` functions orthogonal
to the family (`sInf_mul_le_formValue`), and the parallelogram identity
(`formValue_parallelogram`) gives `Σ_i ∫ |Gₘ,i - Gₙ,i|² + |μ| ∫ |uₘ - uₙ|² → 0` along it. The
classes converge in the complete space `L²(ℝ³)`; the limit lies in the constraint set
(`isWeakPartialDeriv_of_tendsto`, continuity of the norm and of the pairing) and `q` passes to the
limit (`tendsto_integral_weight_sq`).
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringSum

/-- `⟨a, f + g⟩ = ⟨a, f⟩ + ⟨a, g⟩` on `L²(ℝ³)`. -/
theorem l2Inner_add_right {a f g : E3 → ℂ} (ha : MemLp a 2) (hf : MemLp f 2) (hg : MemLp g 2) :
    l2Inner a (fun x ↦ f x + g x) = l2Inner a f + l2Inner a g := by
  unfold l2Inner
  simp only [mul_add]
  exact integral_add (integrable_conj_mul ha hf) (integrable_conj_mul ha hg)

/-- `⟨a, c f⟩ = c ⟨a, f⟩`. -/
theorem l2Inner_const_mul_right (a f : E3 → ℂ) (c : ℂ) :
    l2Inner a (fun x ↦ c * f x) = c * l2Inner a f := by
  unfold l2Inner
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change starRingEnd ℂ (a x) * (c * f x) = c * (starRingEnd ℂ (a x) * f x)
  ring

/-- The sum of two `H¹` functions, with the sum of the weak gradients. -/
theorem isH1_add {u v : E3 → ℂ} {G H : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (hv : IsH1WithGradient v H) :
    IsH1WithGradient (fun x ↦ u x + v x) (fun i x ↦ G i x + H i x) :=
  ⟨hu.1.add hv.1, fun i ↦ ⟨(hu.2 i).1.add (hv.2 i).1,
    isWeakPartialDeriv_add hu.1 hv.1 (hu.2 i).1 (hv.2 i).1 (hu.2 i).2 (hv.2 i).2⟩⟩

/-- The parallelogram identity of `∫ |·|²` on `L²(ℝ³)`. -/
theorem integral_sq_parallelogram {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, ‖f x + g x‖ ^ 2) + ∫ x, ‖f x - g x‖ ^ 2 =
      2 * ((∫ x, ‖f x‖ ^ 2) + ∫ x, ‖g x‖ ^ 2) := by
  have hi : ∀ {a : E3 → ℂ}, MemLp a 2 → Integrable (fun x ↦ ‖a x‖ ^ 2) := fun ha ↦
    (memLp_two_iff_integrable_sq_norm ha.1).1 ha
  rw [← integral_add (hi (a := fun x ↦ f x + g x) (hf.add hg))
      (hi (a := fun x ↦ f x - g x) (hf.sub hg)), ← integral_add (hi hf) (hi hg),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact parallelogram_law_with_norm ℂ (f x) (g x)

/-- The parallelogram identity of `∫ w |·|²` for a measurable weight `0 ≤ w ≤ M`. -/
theorem integral_weight_parallelogram {w : E3 → ℝ} {M : ℝ} (hwm : AEStronglyMeasurable w volume)
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, w x * ‖f x + g x‖ ^ 2) + ∫ x, w x * ‖f x - g x‖ ^ 2 =
      2 * ((∫ x, w x * ‖f x‖ ^ 2) + ∫ x, w x * ‖g x‖ ^ 2) := by
  have hi : ∀ {a : E3 → ℂ}, MemLp a 2 → Integrable (fun x ↦ w x * ‖a x‖ ^ 2) := fun ha ↦
    ((memLp_two_iff_integrable_sq_norm ha.1).1 ha).bdd_mul hwm (c := M)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hw0 x)]; exact hwM x)
  rw [← integral_add (hi (a := fun x ↦ f x + g x) (hf.add hg))
      (hi (a := fun x ↦ f x - g x) (hf.sub hg)), ← integral_add (hi hf) (hi hg),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change w x * ‖f x + g x‖ ^ 2 + w x * ‖f x - g x‖ ^ 2 =
    2 * (w x * ‖f x‖ ^ 2 + w x * ‖g x‖ ^ 2)
  linear_combination (w x) * parallelogram_law_with_norm ℂ (f x) (g x)

/-- The parallelogram identity of the form `q`. -/
theorem formValue_parallelogram {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {p q : (E3 → ℂ) × (Fin 3 → E3 → ℂ)}
    (hp : IsH1WithGradient p.1 p.2) (hq : IsH1WithGradient q.1 q.2) :
    formValue V (fun x ↦ p.1 x + q.1 x, fun i x ↦ p.2 i x + q.2 i x) +
        formValue V (fun x ↦ p.1 x - q.1 x, fun i x ↦ p.2 i x - q.2 i x) =
      2 * (formValue V p + formValue V q) := by
  have hP := integral_weight_parallelogram hVm hV0 hVM hp.1 hq.1
  have hsum : (∑ i : Fin 3, ∫ x, ‖p.2 i x + q.2 i x‖ ^ 2) +
      ∑ i : Fin 3, ∫ x, ‖p.2 i x - q.2 i x‖ ^ 2 =
      2 * ((∑ i : Fin 3, ∫ x, ‖p.2 i x‖ ^ 2) + ∑ i : Fin 3, ∫ x, ‖q.2 i x‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ integral_sq_parallelogram (hp.2 i).1 (hq.2 i).1
  have e1 : formValue V (fun x ↦ p.1 x + q.1 x, fun i x ↦ p.2 i x + q.2 i x) =
      (∑ i : Fin 3, ∫ x, ‖p.2 i x + q.2 i x‖ ^ 2) - ∫ x, V x * ‖p.1 x + q.1 x‖ ^ 2 := rfl
  have e2 : formValue V (fun x ↦ p.1 x - q.1 x, fun i x ↦ p.2 i x - q.2 i x) =
      (∑ i : Fin 3, ∫ x, ‖p.2 i x - q.2 i x‖ ^ 2) - ∫ x, V x * ‖p.1 x - q.1 x‖ ^ 2 := rfl
  have e3 : formValue V p = (∑ i : Fin 3, ∫ x, ‖p.2 i x‖ ^ 2) - ∫ x, V x * ‖p.1 x‖ ^ 2 := rfl
  have e4 : formValue V q = (∑ i : Fin 3, ∫ x, ‖q.2 i x‖ ^ 2) - ∫ x, V x * ‖q.1 x‖ ^ 2 := rfl
  rw [e1, e2, e3, e4]
  linarith

/-- **Homogeneity.** With `μ` the infimum of `q` over the constraint set, `μ ∫ |w|² ≤ q(w, H)`
for every `w ∈ H¹(ℝ³)` with weak gradient `H` orthogonal to the family. -/
theorem sInf_mul_le_formValue {V : E3 → ℝ} {M : ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    {k : ℕ} (e : Fin k → E3 → ℂ) {w : E3 → ℂ} {H : Fin 3 → E3 → ℂ} (hw : IsH1WithGradient w H)
    (he : ∀ j, l2Inner (e j) w = 0) :
    sInf (formValue V '' unitConstraintSet e) * ∫ x, ‖w x‖ ^ 2 ≤ formValue V (w, H) := by
  have hN0 : 0 ≤ ∫ x, ‖w x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have hT0 : 0 ≤ ∑ i : Fin 3, ∫ x, ‖H i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hP := integral_potential_le hV0 hVM hw.1
  have ef : formValue V (w, H) = (∑ i : Fin 3, ∫ x, ‖H i x‖ ^ 2) - ∫ x, V x * ‖w x‖ ^ 2 := rfl
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at hP ⊢
    rw [ef]
    linarith
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt (∫ x, ‖w x‖ ^ 2))⁻¹ := ⟨_, rfl⟩
    have hc2 : c ^ 2 * ∫ x, ‖w x‖ ^ 2 = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hsq : ∀ z : ℂ, ‖(c : ℂ) * z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hmem : ((fun x ↦ (c : ℂ) * w x), (fun i x ↦ (c : ℂ) * H i x)) ∈
        unitConstraintSet e := by
      refine ⟨isH1_const_mul (c : ℂ) hw, ?_, fun j ↦ ?_⟩
      · change ∫ x, ‖(c : ℂ) * w x‖ ^ 2 = 1
        simp only [hsq]
        rw [integral_const_mul, hc2]
      · change l2Inner (e j) (fun x ↦ (c : ℂ) * w x) = 0
        rw [l2Inner_const_mul_right, he j, mul_zero]
    have hq : formValue V ((fun x ↦ (c : ℂ) * w x), (fun i x ↦ (c : ℂ) * H i x)) =
        c ^ 2 * formValue V (w, H) := by
      have e1 : ∀ x, V x * (c ^ 2 * ‖w x‖ ^ 2) = c ^ 2 * (V x * ‖w x‖ ^ 2) := fun x ↦ by ring
      change (∑ i : Fin 3, ∫ x, ‖(c : ℂ) * H i x‖ ^ 2) - ∫ x, V x * ‖(c : ℂ) * w x‖ ^ 2 = _
      simp only [hsq, e1, integral_const_mul, ← Finset.mul_sum, ef]
      ring
    have hle : sInf (formValue V '' unitConstraintSet e) ≤ c ^ 2 * formValue V (w, H) := by
      rw [← hq]
      exact csInf_le (bddBelow_formValue hV0 hVM e) ⟨_, hmem, rfl⟩
    calc sInf (formValue V '' unitConstraintSet e) * ∫ x, ‖w x‖ ^ 2
        ≤ (c ^ 2 * formValue V (w, H)) * ∫ x, ‖w x‖ ^ 2 := mul_le_mul_of_nonneg_right hle hN0
      _ = formValue V (w, H) := by rw [mul_comm (c ^ 2), mul_assoc, hc2, mul_one]

/-- `∫⁻ V |f|² = ∫ V |f|²` for `0 ≤ V ≤ M` measurable and `f ∈ L²(ℝ³)`. -/
theorem lintegral_potential_eq_ofReal {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {f : E3 → ℂ} (hf : MemLp f 2) :
    ∫⁻ x, ENNReal.ofReal (V x) * ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, V x * ‖f x‖ ^ 2) := by
  have hi : Integrable (fun x ↦ V x * ‖f x‖ ^ 2) :=
    ((memLp_two_iff_integrable_sq_norm hf.1).1 hf).bdd_mul hVm (c := M)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hV0 x)]; exact hVM x)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x ↦ mul_nonneg (hV0 x) (sq_nonneg _))]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (hV0 x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Convergence of the classes in `L²(ℝ³)` gives `∫ |fₙ - L|² → 0`. -/
theorem tendsto_integral_sub_sq_of_tendsto {f : ℕ → E3 → ℂ} (hf : ∀ n, MemLp (f n) 2)
    {L : Lp ℂ 2 (volume : Measure E3)} (h : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∫ x, ‖f n x - L x‖ ^ 2) atTop (𝓝 0) := by
  have e : (fun n ↦ ∫ x, ‖f n x - L x‖ ^ 2) = fun n ↦ dist ((hf n).toLp (f n)) L ^ 2 := by
    funext n
    rw [← dist_toLp_sq (hf n) (Lp.memLp L), Lp.toLp_coeFn]
  rw [e]
  have h2 := (tendsto_iff_dist_tendsto_zero.1 h).pow 2
  rwa [zero_pow two_ne_zero] at h2

/-- **The negative infimum is attained.** For `V` measurable with `0 ≤ V ≤ M`, `V = 0` outside the
ball `‖x‖ ≤ R`, and `e_j ∈ L²(ℝ³)`: if the infimum of `q` over the constraint set is negative,
some `(u, G)` of the constraint set has `q(u, G)` equal to it. -/
theorem exists_formValue_eq_sInf {V : E3 → ℝ} {M R : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) (hVR : ∀ x, R < ‖x‖ → V x = 0)
    {k : ℕ} (e : Fin k → E3 → ℂ) (he : ∀ j, MemLp (e j) 2)
    (hμ : sInf (formValue V '' unitConstraintSet e) < 0) :
    ∃ p ∈ unitConstraintSet e, formValue V p = sInf (formValue V '' unitConstraintSet e) := by
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = sInf (formValue V '' unitConstraintSet e) := ⟨_, rfl⟩
  rw [← hμdef] at hμ ⊢
  have hbdd := bddBelow_formValue hV0 hVM e
  have hne : (formValue V '' unitConstraintSet e).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [hμdef, h, Real.sInf_empty] at hμ
    exact lt_irrefl _ hμ
  have hseq : ∀ n : ℕ, ∃ p ∈ unitConstraintSet e, formValue V p < μ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf (formValue V '' unitConstraintSet e) < μ + 1 / ((n : ℝ) + 1) := by
      rw [← hμdef]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨p, hp, hq⟩
  choose p hpD hpq using hseq
  have hpH : ∀ n, IsH1WithGradient (p n).1 (p n).2 := fun n ↦ (hpD n).1
  have hpN : ∀ n, ∫ x, ‖(p n).1 x‖ ^ 2 = 1 := fun n ↦ (hpD n).2.1
  have hP : ∀ n, ∫ x, V x * ‖(p n).1 x‖ ^ 2 ≤ M := fun n ↦ by
    have h := integral_potential_le hV0 hVM (hpH n).1
    rwa [hpN n, mul_one] at h
  have hT : ∀ n, ∑ i : Fin 3, ∫ x, ‖(p n).2 i x‖ ^ 2 ≤ μ + 1 + M := fun n ↦ by
    have h1 := hpq n
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have ef : formValue V (p n) =
        (∑ i : Fin 3, ∫ x, ‖(p n).2 i x‖ ^ 2) - ∫ x, V x * ‖(p n).1 x‖ ^ 2 := rfl
    linarith [hP n]
  have hK : ∀ n, kinetic (p n).2 ≤ ENNReal.ofReal (μ + 1 + M) := fun n ↦ by
    rw [kinetic_eq_ofReal (hpH n)]
    exact ENNReal.ofReal_le_ofReal (hT n)
  have hA : ∀ n, ∫⁻ x, ‖(p n).1 x‖ₑ ^ 2 ≤ ENNReal.ofReal 1 := fun n ↦
    le_of_eq (by rw [lintegral_enorm_sq_eq_ofReal (hpH n).1, hpN n])
  obtain ⟨ψ, hψ, hc⟩ :=
    exists_strictMono_lintegral_potential_sub_lt hV0 hVM hVR (fun n ↦ hpH n) hA hK
  have hb : ∀ {w : E3 → ℂ} {H : Fin 3 → E3 → ℂ}, IsH1WithGradient w H →
      (∀ j, l2Inner (e j) w = 0) → μ * ∫ x, ‖w x‖ ^ 2 ≤ formValue V (w, H) := by
    intro w H hw hwe
    rw [hμdef]
    exact sInf_mul_le_formValue hV0 hVM e hw hwe
  have hcau : ∀ m n : ℕ, (∑ i : Fin 3, ∫ x, ‖(p m).2 i x - (p n).2 i x‖ ^ 2) +
      (-μ) * ∫ x, ‖(p m).1 x - (p n).1 x‖ ^ 2 ≤
      2 * (1 / ((m : ℝ) + 1)) + 2 * (1 / ((n : ℝ) + 1)) +
        ∫ x, V x * ‖(p m).1 x - (p n).1 x‖ ^ 2 := by
    intro m n
    have hs := hb (isH1_add (hpH m) (hpH n)) fun j ↦ by
      rw [l2Inner_add_right (he j) (hpH m).1 (hpH n).1, (hpD m).2.2 j, (hpD n).2.2 j, add_zero]
    have hpar := formValue_parallelogram hVm hV0 hVM (hpH m) (hpH n)
    have hNpar := integral_sq_parallelogram (hpH m).1 (hpH n).1
    rw [hpN m, hpN n] at hNpar
    have hd : formValue V ((fun x ↦ (p m).1 x - (p n).1 x), fun i x ↦ (p m).2 i x - (p n).2 i x) =
        (∑ i : Fin 3, ∫ x, ‖(p m).2 i x - (p n).2 i x‖ ^ 2) -
          ∫ x, V x * ‖(p m).1 x - (p n).1 x‖ ^ 2 := rfl
    have hNs : μ * ∫ x, ‖(p m).1 x + (p n).1 x‖ ^ 2 =
        4 * μ - μ * ∫ x, ‖(p m).1 x - (p n).1 x‖ ^ 2 := by
      rw [show ∫ x, ‖(p m).1 x + (p n).1 x‖ ^ 2 = 4 - ∫ x, ‖(p m).1 x - (p n).1 x‖ ^ 2 by
        linarith]
      ring
    have hqm := hpq m
    have hqn := hpq n
    linarith
  have hsmall : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (∑ i : Fin 3, ∫ x, ‖(p (ψ m)).2 i x - (p (ψ n)).2 i x‖ ^ 2) +
        (-μ) * ∫ x, ‖(p (ψ m)).1 x - (p (ψ n)).1 x‖ ^ 2 < δ := by
    intro δ hδ
    obtain ⟨N0, hN0⟩ := hc (δ / 2) (by positivity)
    obtain ⟨N1, hN1⟩ := exists_nat_gt (8 / δ)
    refine ⟨max N0 N1, fun m hm n hn ↦ ?_⟩
    have hPd : ∫ x, V x * ‖(p (ψ m)).1 x - (p (ψ n)).1 x‖ ^ 2 < δ / 2 := by
      have h := hN0 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
      have h' := (lintegral_potential_eq_ofReal hVm hV0 hVM
        ((hpH (ψ m)).1.sub (hpH (ψ n)).1)).symm.trans_lt h
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h'
    have hm1 : 1 / ((ψ m : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) := by
      gcongr
      exact_mod_cast (le_of_max_le_right hm).trans (hψ.id_le m)
    have hn1 : 1 / ((ψ n : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) := by
      gcongr
      exact_mod_cast (le_of_max_le_right hn).trans (hψ.id_le n)
    have hN1' : 4 * (1 / ((N1 : ℝ) + 1)) < δ / 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hN1
      nlinarith
    linarith [hcau (ψ m) (ψ n)]
  have hUc : CauchySeq (fun n ↦ (hpH (ψ n)).1.toLp ((p (ψ n)).1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hμ' : 0 < -μ := neg_pos.2 hμ
    obtain ⟨N, hN⟩ := hsmall ((-μ) * ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    have hT0 : 0 ≤ ∑ i : Fin 3, ∫ x, ‖(p (ψ m)).2 i x - (p (ψ n)).2 i x‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
    have h2 : dist ((hpH (ψ m)).1.toLp ((p (ψ m)).1)) ((hpH (ψ n)).1.toLp ((p (ψ n)).1)) ^ 2 <
        ε ^ 2 := by
      rw [dist_toLp_sq]
      have h3 : (-μ) * ∫ x, ‖(p (ψ m)).1 x - (p (ψ n)).1 x‖ ^ 2 < (-μ) * ε ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left h3 hμ'.le
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 h2
  have hGc : ∀ i, CauchySeq (fun n ↦ ((hpH (ψ n)).2 i).1.toLp ((p (ψ n)).2 i)) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    have hN0 : 0 ≤ (-μ) * ∫ x, ‖(p (ψ m)).1 x - (p (ψ n)).1 x‖ ^ 2 :=
      mul_nonneg (neg_pos.2 hμ).le (integral_nonneg fun x ↦ sq_nonneg _)
    have hi : ∫ x, ‖(p (ψ m)).2 i x - (p (ψ n)).2 i x‖ ^ 2 ≤
        ∑ j : Fin 3, ∫ x, ‖(p (ψ m)).2 j x - (p (ψ n)).2 j x‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ∫ x, ‖(p (ψ m)).2 j x - (p (ψ n)).2 j x‖ ^ 2)
        (fun j _ ↦ integral_nonneg fun x ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 : dist (((hpH (ψ m)).2 i).1.toLp ((p (ψ m)).2 i))
        (((hpH (ψ n)).2 i).1.toLp ((p (ψ n)).2 i)) ^ 2 < ε ^ 2 := by
      rw [dist_toLp_sq]
      linarith
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 h2
  obtain ⟨Ulim, hUlim⟩ := cauchySeq_tendsto_of_complete hUc
  choose Glim hGlim using fun i ↦ cauchySeq_tendsto_of_complete (hGc i)
  have hUconv := tendsto_integral_sub_sq_of_tendsto (fun n ↦ (hpH (ψ n)).1) hUlim
  have hGconv : ∀ i, Tendsto (fun n ↦ ∫ x, ‖(p (ψ n)).2 i x - Glim i x‖ ^ 2) atTop (𝓝 0) :=
    fun i ↦ tendsto_integral_sub_sq_of_tendsto (fun n ↦ ((hpH (ψ n)).2 i).1) (hGlim i)
  have hH : IsH1WithGradient (⇑Ulim) (fun i ↦ ⇑(Glim i)) :=
    ⟨Lp.memLp Ulim, fun i ↦ ⟨Lp.memLp (Glim i), isWeakPartialDeriv_of_tendsto
      (fun n ↦ (hpH (ψ n)).1) (fun n ↦ ((hpH (ψ n)).2 i).1) (Lp.memLp Ulim) (Lp.memLp (Glim i))
      (fun n ↦ ((hpH (ψ n)).2 i).2) hUconv (hGconv i)⟩⟩
  have hnorm : ∫ x, ‖Ulim x‖ ^ 2 = 1 := by
    have h := tendsto_integral_weight_sq (w := fun _ ↦ (1 : ℝ)) (M := 1) aestronglyMeasurable_const
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun n ↦ (hpH (ψ n)).1) (Lp.memLp Ulim) hUconv
    simp only [one_mul, hpN] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have horth : ∀ j, l2Inner (e j) ⇑Ulim = 0 := by
    intro j
    have h := tendsto_l2Inner_right (he j) (fun n ↦ (hpH (ψ n)).1) (Lp.memLp Ulim) hUconv
    have h0 : ∀ n, l2Inner (e j) (p (ψ n)).1 = 0 := fun n ↦ (hpD (ψ n)).2.2 j
    simp only [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hqconv : Tendsto (fun n ↦ formValue V (p (ψ n))) atTop
      (𝓝 (formValue V (⇑Ulim, fun i ↦ ⇑(Glim i)))) := by
    simp only [formValue]
    refine Tendsto.sub (tendsto_finsetSum _ fun i _ ↦ ?_) ?_
    · have h := tendsto_integral_weight_sq (w := fun _ ↦ (1 : ℝ)) (M := 1)
        aestronglyMeasurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (fun n ↦ ((hpH (ψ n)).2 i).1) (Lp.memLp (Glim i)) (hGconv i)
      simpa only [one_mul] using h
    · exact tendsto_integral_weight_sq hVm hV0 hVM (fun n ↦ (hpH (ψ n)).1) (Lp.memLp Ulim) hUconv
  have hqμ : Tendsto (fun n ↦ formValue V (p (ψ n))) atTop (𝓝 μ) := by
    have hup : Tendsto (fun n ↦ μ + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 μ) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hψ.tendsto_atTop).const_add μ
      rw [add_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n ↦ ?_)
      (fun n ↦ (hpq (ψ n)).le)
    change μ ≤ formValue V (p (ψ n))
    rw [hμdef]
    exact csInf_le hbdd ⟨p (ψ n), hpD (ψ n), rfl⟩
  exact ⟨(⇑Ulim, fun i ↦ ⇑(Glim i)), ⟨hH, hnorm, horth⟩, tendsto_nhds_unique hqconv hqμ⟩

end LiebThirringSum
