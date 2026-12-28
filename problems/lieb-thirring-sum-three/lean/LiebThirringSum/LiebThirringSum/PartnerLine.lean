import Mathlib
import LiebThirringSum.GroundStateShooting

set_option autoImplicit false

/-!
# The Riccati solution of a ground state on the line

Let `V` vanish for `R ≤ |x|`, and let `F` solve `F' = V - κ² + F²` at every point of
`[-R, R]` with `F (-R) = -κ` and `F R = κ`. The function equal to `-κ` on `(-∞, -R]`, to `F`
on `[-R, R]` and to `κ` on `[R, ∞)` solves the Riccati equation at every point of the line: on
the two half-lines both sides vanish, and at `±R` the one-sided derivative is `0` from the
constant side and `V (±R) - κ² + κ² = 0` from the inner side. The partner potential
`Ṽ = V - 2 (V - κ² + F²)` vanishes for `R ≤ |x|`, and `∫ V² - ∫ Ṽ² = (16/3) κ³` over the line.

* `riccatiExtension`: the glued function;
* `hasDerivAt_of_Iic_Ici`: equal one-sided derivatives give the derivative;
* `hasDerivAt_riccatiExtension`: the Riccati equation on the line;
* `partner_eq_zero_of_le_abs`, `continuous_partner`: the partner potential has the support
  of `V` and is continuous;
* `commutation_identity_extension`: `∫ V² - ∫ Ṽ² = (16/3) κ³` over the line;
* `exists_partner_of_negative_form`: for every member of the class of
  `exists_ground_state_riccati`, a level `-κ²`, a Riccati solution on the line equal to `∓κ`
  off `(-R, R)`, and a continuous partner potential vanishing for `R ≤ |x|` with
  `∫ Ṽ² = ∫ V² - (16/3) κ³`;
* `cube_le_integral_sq`: `(16/3) κ³ ≤ ∫ V²` over the line.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LiebThirringSum

/-- The Riccati solution `F` on `[-R, R]` continued by `-κ` on `(-∞, -R]` and by `κ` on
`[R, ∞)`. -/
noncomputable def riccatiExtension (F : ℝ → ℝ) (κ R : ℝ) (x : ℝ) : ℝ :=
  if x ≤ -R then -κ else if R ≤ x then κ else F x

/-- A function with the same derivative within `(-∞, a]` and within `[a, ∞)` has that
derivative at `a`. -/
theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ} (hl : HasDerivWithinAt f f' (Iic a) a)
    (hr : HasDerivWithinAt f f' (Ici a) a) : HasDerivAt f f' a := by
  have h := hl.union hr
  rw [Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

section Extension

variable {F : ℝ → ℝ} {κ R : ℝ}

theorem riccatiExtension_of_le (x : ℝ) (hx : x ≤ -R) : riccatiExtension F κ R x = -κ := by
  simp [riccatiExtension, hx]

theorem riccatiExtension_of_ge (hR : 0 < R) (x : ℝ) (hx : R ≤ x) :
    riccatiExtension F κ R x = κ := by
  have h : ¬ x ≤ -R := by linarith
  simp [riccatiExtension, h, hx]

theorem riccatiExtension_of_mem (ha : F (-R) = -κ) (hb : F R = κ) (x : ℝ)
    (hx : x ∈ Icc (-R) R) : riccatiExtension F κ R x = F x := by
  unfold riccatiExtension
  split_ifs with h1 h2
  · rw [le_antisymm h1 hx.1, ha]
  · rw [le_antisymm hx.2 h2, hb]
  · rfl

theorem riccatiExtension_sq_of_le_abs (hR : 0 < R) (x : ℝ) (hx : R ≤ |x|) :
    riccatiExtension F κ R x ^ 2 = κ ^ 2 := by
  rcases le_abs'.mp hx with h | h
  · rw [riccatiExtension_of_le x h]
    ring
  · rw [riccatiExtension_of_ge hR x h]

/-- The glued function solves the Riccati equation `F' = V - κ² + F²` at every point of the
line. -/
theorem hasDerivAt_riccatiExtension {V : ℝ → ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0)
    (hF : ∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (ha : F (-R) = -κ) (hb : F R = κ) (x : ℝ) :
    HasDerivAt (riccatiExtension F κ R) (V x - κ ^ 2 + riccatiExtension F κ R x ^ 2) x := by
  have hRR : -R < R := by linarith
  have hIcc : uIcc (-R) R = Icc (-R) R := uIcc_of_le hRR.le
  rcases lt_trichotomy x (-R) with hx | hx | hx
  · have hV : V x = 0 := hsupp x (by rw [abs_of_neg (by linarith)]; linarith)
    rw [riccatiExtension_of_le x hx.le, hV]
    have e : (0 : ℝ) - κ ^ 2 + (-κ) ^ 2 = 0 := by ring
    rw [e]
    apply (hasDerivAt_const x (-κ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact riccatiExtension_of_le y hy.le
  · subst hx
    have hV : V (-R) = 0 := hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
    rw [riccatiExtension_of_le (-R) le_rfl, hV]
    have e : (0 : ℝ) - κ ^ 2 + (-κ) ^ 2 = 0 := by ring
    rw [e]
    apply hasDerivAt_of_Iic_Ici
    · exact (hasDerivWithinAt_const (-R) (Iic (-R)) (-κ)).congr_of_mem
        (fun y hy => riccatiExtension_of_le y hy) (mem_Iic.mpr le_rfl)
    · have h0 : HasDerivAt F 0 (-R) := by
        have h := hF (-R) left_mem_uIcc
        rw [hV, ha] at h
        exact h.congr_deriv (by ring)
      apply h0.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hRR),
          self_mem_nhdsWithin] with y hy1 hy2
        exact riccatiExtension_of_mem ha hb y ⟨hy2, hy1.le⟩
      · exact riccatiExtension_of_mem ha hb (-R) ⟨le_rfl, hRR.le⟩
  · rcases lt_trichotomy x R with hx' | hx' | hx'
    · have hmem : x ∈ uIcc (-R) R := by rw [hIcc]; exact ⟨hx.le, hx'.le⟩
      rw [riccatiExtension_of_mem ha hb x ⟨hx.le, hx'.le⟩]
      apply (hF x hmem).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx hx'] with y hy
      exact riccatiExtension_of_mem ha hb y ⟨hy.1.le, hy.2.le⟩
    · subst hx'
      have hV : V x = 0 := hsupp x (by rw [abs_of_pos hR])
      rw [riccatiExtension_of_ge hR x le_rfl, hV]
      have e : (0 : ℝ) - κ ^ 2 + κ ^ 2 = 0 := by ring
      rw [e]
      apply hasDerivAt_of_Iic_Ici
      · have h0 : HasDerivAt F 0 x := by
          have h := hF x right_mem_uIcc
          rw [hV, hb] at h
          exact h.congr_deriv (by ring)
        apply h0.hasDerivWithinAt.congr_of_eventuallyEq
        · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hRR),
            self_mem_nhdsWithin] with y hy1 hy2
          exact riccatiExtension_of_mem ha hb y ⟨hy1.le, hy2⟩
        · exact riccatiExtension_of_mem ha hb x ⟨hRR.le, le_rfl⟩
      · exact (hasDerivWithinAt_const x (Ici x) κ).congr_of_mem
          (fun y hy => riccatiExtension_of_ge hR y hy) (mem_Ici.mpr le_rfl)
    · have hV : V x = 0 := hsupp x (by rw [abs_of_pos (by linarith)]; exact hx'.le)
      rw [riccatiExtension_of_ge hR x hx'.le, hV]
      have e : (0 : ℝ) - κ ^ 2 + κ ^ 2 = 0 := by ring
      rw [e]
      apply (hasDerivAt_const x κ).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hx'] with y hy
      exact riccatiExtension_of_ge hR y hy.le

theorem continuous_riccatiExtension {V : ℝ → ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0)
    (hF : ∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (ha : F (-R) = -κ) (hb : F R = κ) : Continuous (riccatiExtension F κ R) :=
  continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_riccatiExtension hR hsupp hF ha hb x).continuousAt

theorem tendsto_riccatiExtension_atBot :
    Tendsto (riccatiExtension F κ R) atBot (𝓝 (-κ)) :=
  tendsto_nhds_of_eventually_eq (by
    filter_upwards [eventually_le_atBot (-R)] with y hy
    exact riccatiExtension_of_le y hy)

theorem tendsto_riccatiExtension_atTop (hR : 0 < R) :
    Tendsto (riccatiExtension F κ R) atTop (𝓝 κ) :=
  tendsto_nhds_of_eventually_eq (by
    filter_upwards [eventually_ge_atTop R] with y hy
    exact riccatiExtension_of_ge hR y hy)

end Extension

/-- The partner potential `Ṽ = V - 2 (V - κ² + G²)` of a function `G` with `G² = κ²` off
`(-R, R)` vanishes where `V` does. -/
theorem partner_eq_zero_of_le_abs {V G : ℝ → ℝ} {κ R : ℝ} (hsupp : ∀ x, R ≤ |x| → V x = 0)
    (hG : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) (x : ℝ) (hx : R ≤ |x|) :
    V x - 2 * (V x - κ ^ 2 + G x ^ 2) = 0 := by
  rw [hsupp x hx, hG x hx]
  ring

theorem continuous_partner {V G : ℝ → ℝ} {κ : ℝ} (hV : Continuous V) (hG : Continuous G) :
    Continuous (fun x => V x - 2 * (V x - κ ^ 2 + G x ^ 2)) :=
  hV.sub (continuous_const.mul ((hV.sub continuous_const).add (hG.pow 2)))

/-- A continuous function vanishing for `R ≤ |x|` has an integrable square. -/
theorem integrable_sq_of_support {f : ℝ → ℝ} {R : ℝ} (hf : Continuous f)
    (hsupp : ∀ x, R ≤ |x| → f x = 0) : Integrable (fun x => f x ^ 2) := by
  apply (hf.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
  intro x hx
  have hx' : R ≤ |x| := by
    by_contra h
    push Not at h
    exact hx ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  simp [hsupp x hx']

/-- The commutation identity over the line for the glued Riccati solution:
`∫ V² - ∫ Ṽ² = (16/3) κ³`. -/
theorem commutation_identity_extension {V F : ℝ → ℝ} {κ R : ℝ} (hV : Continuous V)
    (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → V x = 0)
    (hF : ∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (ha : F (-R) = -κ) (hb : F R = κ) :
    (∫ x, V x ^ 2) -
        ∫ x, (V x - 2 * (V x - κ ^ 2 + riccatiExtension F κ R x ^ 2)) ^ 2 =
      16 / 3 * κ ^ 3 := by
  have hc := continuous_riccatiExtension hR hsupp hF ha hb
  exact commutation_identity_line (hasDerivAt_riccatiExtension hR hsupp hF ha hb)
    (integrable_sq_of_support hV hsupp)
    (integrable_sq_of_support (continuous_partner hV hc)
      (partner_eq_zero_of_le_abs hsupp (riccatiExtension_sq_of_le_abs hR)))
    tendsto_riccatiExtension_atBot (tendsto_riccatiExtension_atTop hR)

/-- The ground state of the class of `exists_ground_state_riccati` on the line: a level `-κ²`, a
Riccati solution `F' = V - κ² + F²` at every point of the line with `F = -κ` on `(-∞, -R]`
and `F = κ` on `[R, ∞)`, and the partner potential `Ṽ = V - 2 F'`, continuous and vanishing
for `R ≤ |x|`, with `∫ V² - ∫ Ṽ² = (16/3) κ³` over the line. -/
theorem exists_partner_of_negative_form {V : ℝ → ℝ} (hV : Continuous V) {R L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) {u du : ℝ → ℝ}
    (hdu : ContinuousOn du (uIcc (-L) L)) (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x)
    (hua : u (-L) = 0) (hub : u L = 0)
    (hneg : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ κ > 0, ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) ∧
      (∀ x, x ≤ -R → F x = -κ) ∧ (∀ x, R ≤ x → F x = κ) ∧
      Continuous (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ∧
      (∀ x, R ≤ |x| → V x - 2 * (V x - κ ^ 2 + F x ^ 2) = 0) ∧
      (∫ x, V x ^ 2) - ∫ x, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 = 16 / 3 * κ ^ 3 := by
  obtain ⟨κ, hκ, F, hF, ha, hb⟩ :=
    exists_ground_state_riccati hV hR hRL hsupp hdu hu hua hub hneg
  refine ⟨κ, hκ, riccatiExtension F κ R, hasDerivAt_riccatiExtension hR hsupp hF ha hb,
    fun x hx => riccatiExtension_of_le x hx, fun x hx => riccatiExtension_of_ge hR x hx,
    continuous_partner hV (continuous_riccatiExtension hR hsupp hF ha hb),
    partner_eq_zero_of_le_abs hsupp (riccatiExtension_sq_of_le_abs hR),
    commutation_identity_extension hV hR hsupp hF ha hb⟩

/-- The first level costs `(16/3) κ³` of `∫ V²` over the line. -/
theorem cube_le_integral_sq {V F : ℝ → ℝ} {κ R : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0)
    (hF : ∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (ha : F (-R) = -κ) (hb : F R = κ) :
    16 / 3 * κ ^ 3 ≤ ∫ x, V x ^ 2 := by
  have h := commutation_identity_extension hV hR hsupp hF ha hb
  have h0 : 0 ≤ ∫ x, (V x - 2 * (V x - κ ^ 2 + riccatiExtension F κ R x ^ 2)) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  linarith

end LiebThirringSum
