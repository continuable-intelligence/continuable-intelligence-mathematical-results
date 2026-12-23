import CurveIndex.Lift

/-!
# The index of a closed curve about a point and its local constancy

A closed curve is a map `γ : ℝ → ℂ`, continuous on `[0, 1]`, with `γ 0 = γ 1`; only its values on
`[0, 1]` matter. For a point `p` off the curve, `ind γ p : ℤ` is the degree of the loop `t ↦ γ t -
p`: for every continuous logarithm `Γ` of `t ↦ γ t - p` on `[0, 1]`, `Γ 1 - Γ 0 = 2πi · ind γ p`.

It vanishes outside a disc that contains the curve (`ind_eq_zero_of_norm_lt`).
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- The index (winding number) of the closed curve `γ|[0, 1]` about the point `p`. -/
def ind (γ : ℝ → ℂ) (p : ℂ) : ℤ := loopDeg (fun t => γ t - p)

variable {γ : ℝ → ℂ}

theorem continuousOn_sub_const (hγ : ContinuousOn γ (Icc 0 1)) (p : ℂ) :
    ContinuousOn (fun t => γ t - p) (Icc 0 1) :=
  hγ.sub continuousOn_const

theorem ind_spec (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p) {Γ : ℝ → ℂ} (hΓ : IsLogLift (fun t => γ t - p) Γ) :
    Γ 1 - Γ 0 = 2 * π * I * ind γ p := by
  obtain ⟨Γ', hΓ', hn⟩ := exists_isLogLift_loopDeg (continuousOn_sub_const hγ p)
    (fun t ht => sub_ne_zero.2 (hp t ht)) (by simp only [hcl])
  rw [hΓ.sub_eq hΓ', hn]
  rfl

/-- A continuous logarithm of `t ↦ γ t - p` exists, with increment `2πi · ind γ p`. -/
theorem exists_isLogLift_ind (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p) :
    ∃ Γ, IsLogLift (fun t => γ t - p) Γ ∧ Γ 1 - Γ 0 = 2 * π * I * ind γ p :=
  exists_isLogLift_loopDeg (continuousOn_sub_const hγ p)
    (fun t ht => sub_ne_zero.2 (hp t ht)) (by simp only [hcl])

/-- The difference of two indices is the degree of a quotient loop. -/
theorem ind_sub_ind (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p q : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p) (hq : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ q) :
    ind γ q - ind γ p = loopDeg (fun t => (γ t - q) / (γ t - p)) :=
  (loopDeg_div (continuousOn_sub_const hγ q) (fun t ht => sub_ne_zero.2 (hq t ht))
    (by simp only [hcl]) (continuousOn_sub_const hγ p) (fun t ht => sub_ne_zero.2 (hp t ht))
    (by simp only [hcl])).symm

/-- If `q` is closer to `p` than every point of the curve, the two indices agree. -/
theorem ind_eq_of_norm_sub_lt (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p q : ℂ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, ‖q - p‖ < ‖γ t - p‖) : ind γ q = ind γ p := by
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p := fun t ht h => by
    have := hq t ht; rw [h, sub_self, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hq' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ q := fun t ht h => by
    have := hq t ht; rw [h] at this; exact lt_irrefl _ this
  have key := ind_sub_ind hγ hcl hp hq'
  have h0 : loopDeg (fun t => (γ t - q) / (γ t - p)) = 0 :=
    loopDeg_eq_zero_of_slitPlane (f := fun t => (γ t - q) / (γ t - p))
      ((continuousOn_sub_const hγ q).div (continuousOn_sub_const hγ p)
        (fun t ht => sub_ne_zero.2 (hp t ht))) ?_ (by simp only [hcl])
  · omega
  intro t ht
  have hne : γ t - p ≠ 0 := sub_ne_zero.2 (hp t ht)
  have hlt : ‖(q - p) / (γ t - p)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]; exact hq t ht
  have heq : (γ t - q) / (γ t - p) = 1 - (q - p) / (γ t - p) := by
    field_simp; ring
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  rw [heq, sub_re, one_re]
  linarith [re_le_norm ((q - p) / (γ t - p))]

/-- Off the curve, a whole ball has the same index. -/
theorem exists_ball_ind_eq (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p) :
    ∃ r > 0, ∀ q : ℂ, ‖q - p‖ < r → ind γ q = ind γ p := by
  obtain ⟨t', ht', hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_sub_const hγ p).norm
  refine ⟨‖γ t' - p‖, norm_pos_iff.2 (sub_ne_zero.2 (hp t' ht')), fun q hq => ?_⟩
  exact ind_eq_of_norm_sub_lt hγ hcl fun t ht => hq.trans_le (hmin ht)

theorem ind_eq_of_isPreconnected (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {S : Set ℂ} (hS : IsPreconnected S) (hSγ : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) : ind γ p = ind γ q := by
  have hcont : ContinuousOn (fun z => 2 * π * I * (ind γ z : ℂ)) S := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := exists_ball_ind_eq hγ hcl (hSγ z hz)
    have hev : (fun _ : ℂ => 2 * π * I * (ind γ z : ℂ)) =ᶠ[𝓝 z]
        fun y => 2 * π * I * (ind γ y : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds z hr] with y hy
      rw [hball y (by rwa [← dist_eq_norm])]
    exact (continuousAt_const.congr hev).continuousWithinAt
  have key := eq_of_exp_eq_one hS hcont
    (fun z _ => by rw [show 2 * π * I * (ind γ z : ℂ) = (ind γ z : ℂ) * (2 * π * I) by ring]
                   exact Complex.exp_int_mul_two_pi_mul_I _) hp hq
  exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero key

theorem ind_eq_of_path (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {c : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (havoid : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ c s) : ind γ (c a) = ind γ (c b) :=
  ind_eq_of_isPreconnected hγ hcl (isPreconnected_Icc.image c hc)
    (fun _ ⟨s, hs, hsz⟩ t ht => hsz ▸ havoid s hs t ht)
    ⟨a, left_mem_Icc.2 hab, rfl⟩ ⟨b, right_mem_Icc.2 hab, rfl⟩

theorem ind_eq_of_segment (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p q : ℂ}
    (havoid : ∀ z ∈ segment ℝ p q, ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z) : ind γ p = ind γ q :=
  ind_eq_of_isPreconnected hγ hcl (convex_segment p q).isPreconnected havoid
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)

theorem ind_eq_of_mem_pathComponentIn (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {p q : ℂ} (hp : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ p)
    (hq : q ∈ pathComponentIn {z | ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z} p) : ind γ p = ind γ q := by
  have hp' : p ∈ {z : ℂ | ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z} := hp
  exact ind_eq_of_isPreconnected hγ hcl
    (isPathConnected_pathComponentIn hp').isConnected.isPreconnected
    (fun _ hz => pathComponentIn_subset hz) (mem_pathComponentIn_self hp') hq

/-- The index vanishes about a point farther from `0` than every point of the curve. -/
theorem ind_eq_zero_of_norm_lt (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {p : ℂ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < ‖p‖) : ind γ p = 0 := by
  have hp0 : p ≠ 0 := fun h => by
    have := hp 0 (left_mem_Icc.2 zero_le_one); rw [h, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 - γ t / p ∈ slitPlane := by
    intro t ht
    have hlt : ‖γ t / p‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hp0)]; exact hp t ht
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [sub_re, one_re]
    linarith [re_le_norm (γ t / p)]
  refine loopDeg_eq (Γ := fun t => log (-p) + log (1 - γ t / p)) ⟨?_, fun t ht => ?_⟩ ?_
  · exact continuousOn_const.add ((continuousOn_const.sub (hγ.div_const p)).clog hsl)
  · rw [exp_add, exp_log (neg_ne_zero.2 hp0), exp_log (slitPlane_ne_zero (hsl t ht))]
    field_simp
    ring
  · simp [hcl]

end

end CurveIndex
