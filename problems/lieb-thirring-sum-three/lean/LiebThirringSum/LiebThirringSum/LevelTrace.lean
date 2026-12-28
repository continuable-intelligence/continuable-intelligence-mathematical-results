import Mathlib
import LiebThirringSum.LevelGap
import LiebThirringSum.OrthonormalTrace

set_option autoImplicit false

/-!
# The trace bound on the decaying class

For `V` continuous and vanishing on `|x| ≥ R`: the gap of the form outside finitely many
levels (`exists_levels_form_gap`) gives the bound of the form by the levels,
`∫ (V u² - u'²) ≤ ∑_μ μ² (∫ ψ_μ u)² / ∫ ψ_μ² + m² ∫ u²` with `∑_μ (∫ ψ_μ u)² / ∫ ψ_μ² ≤ ∫ u²`,
and, for an orthonormal family `u_1, …, u_N` of the decaying class,
`(max (∑_j ∫ (V u_j² - u_j'²)) 0)³ ≤ (3/16)² (∫ V²)² N`.

* `IsBoundState.exists_isDecaying`: a bound state is in the decaying class;
* `integral_form_pair_of_level`: `∫ (ψ' w' - V ψ w) = -μ² ∫ ψ w`;
* `form_add_level`, `mass_add_level`: the form and the mass at `w + a ψ`;
* `form_bound_of_gap_aux`: the bound by the levels of a subset, by induction on the subset;
* `exists_levels_form_bound`: the bound by finitely many levels above `m`;
* `sum_sq_integral_mul_le`: Bessel's inequality for a finite orthonormal family on the line;
* `trace_cube_le_of_decaying`: the trace bound for an orthonormal family.
-/

open MeasureTheory Set Filter Topology

namespace LiebThirringSum

/-- A bound state lies in the decaying class together with its derivative. -/
theorem IsBoundState.exists_isDecaying {V ψ : ℝ → ℝ} {R μ : ℝ} (hR : 0 ≤ R)
    (hψ : IsBoundState V R μ ψ) :
    ∃ dψ, IsDecaying ψ dψ ∧ ∀ x, HasDerivAt dψ ((μ ^ 2 - V x) * ψ x) x := by
  obtain ⟨hμ, -, dψ, h1, h2, hl, hr⟩ := hψ
  have hdc : Continuous dψ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  obtain ⟨hb1, hb2⟩ := isExpBounded_of_tail_eqs hμ hR h1 hdc hl hr
  exact ⟨dψ, ⟨h1, hdc, hb1, hb2⟩, h2⟩

theorem IsDecaying.sub_const_mul {u du v dv : ℝ → ℝ} (hu : IsDecaying u du)
    (hv : IsDecaying v dv) (a : ℝ) :
    IsDecaying (fun x => u x - a * v x) fun x => du x - a * dv x :=
  ⟨fun x => (hu.1 x).sub ((hv.1 x).const_mul a), hu.2.1.sub (continuous_const.mul hv.2.1),
    hu.2.2.1.sub (hv.2.2.1.const_mul a), hu.2.2.2.sub (hv.2.2.2.const_mul a)⟩

/-- The pair density `u' v' - V u v` of two decaying functions is integrable. -/
theorem integrable_form_pair {V u du v dv : ℝ → ℝ} {R : ℝ} (hV : Continuous V)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (hu : IsDecaying u du) (hv : IsDecaying v dv) :
    Integrable fun x => du x * dv x - V x * (u x * v x) := by
  have h1 : Integrable fun x => du x * dv x :=
    (hu.2.2.2.mul hv.2.2.2).integrable (hu.2.1.mul hv.2.1)
  have h2 : Integrable fun x => V x * (u x * v x) :=
    ((hu.2.2.1.mul hv.2.2.1).mul_bounded (bounded_of_support hV hsupp)).integrable
      (hV.mul (hu.continuous.mul hv.continuous))
  exact h1.sub h2

/-- `∫ (ψ' w' - V ψ w) = -μ² ∫ ψ w` for a decaying `ψ` with `ψ'' = (μ² - V) ψ` and a
decaying `w`. -/
theorem integral_form_pair_of_level {V ψ dψ w dw : ℝ → ℝ} {R μ : ℝ} (hV : Continuous V)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (hψ : IsDecaying ψ dψ)
    (h2 : ∀ x, HasDerivAt dψ ((μ ^ 2 - V x) * ψ x) x) (hw : IsDecaying w dw) :
    ∫ x, (dψ x * dw x - V x * (ψ x * w x)) = -(μ ^ 2 * ∫ x, ψ x * w x) := by
  obtain ⟨B, hB⟩ := bounded_of_support hV hsupp
  have hμb : ∃ B', ∀ x, |μ ^ 2 - V x| ≤ B' := ⟨μ ^ 2 + B, fun x => by
    have h := abs_le.mp (hB x)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg μ], by nlinarith [sq_nonneg μ]⟩⟩
  have hψc := hψ.continuous
  have hp2 : IsDecaying dψ fun x => (μ ^ 2 - V x) * ψ x :=
    ⟨h2, by fun_prop, hψ.2.2.2, hψ.2.2.1.mul_bounded hμb⟩
  have hi : Integrable fun x => -μ ^ 2 * (ψ x * w x) :=
    ((hψ.2.2.1.mul hw.2.2.1).integrable (hψc.mul hw.continuous)).const_mul _
  have e := integral_eq_of_eq_add_deriv (f := fun x => dψ x * dw x - V x * (ψ x * w x)) hi
    (hp2.mul hw) 1 fun x => by ring
  rw [e, integral_const_mul]
  ring

/-- The form at `w + a ψ`: `Q (w + a ψ) = Q w - 2 a μ² ∫ ψ w - a² μ² ∫ ψ²`. -/
theorem form_add_level {V ψ dψ w dw : ℝ → ℝ} {R μ : ℝ} (hV : Continuous V)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (hψ : IsDecaying ψ dψ)
    (h2 : ∀ x, HasDerivAt dψ ((μ ^ 2 - V x) * ψ x) x) (hw : IsDecaying w dw) (a : ℝ) :
    ∫ x, ((dw x + a * dψ x) ^ 2 - V x * (w x + a * ψ x) ^ 2) =
      (∫ x, (dw x ^ 2 - V x * w x ^ 2)) - 2 * a * μ ^ 2 * (∫ x, ψ x * w x) -
        a ^ 2 * μ ^ 2 * ∫ x, ψ x ^ 2 := by
  have hww := integrable_form_pair hV hsupp hw hw
  have hpw := integrable_form_pair hV hsupp hψ hw
  have hpp := integrable_form_pair hV hsupp hψ hψ
  have i2 : Integrable fun x => 2 * a * (dψ x * dw x - V x * (ψ x * w x)) := hpw.const_mul _
  have i3 : Integrable fun x => a ^ 2 * (dψ x * dψ x - V x * (ψ x * ψ x)) := hpp.const_mul _
  have i12 : Integrable fun x => (dw x * dw x - V x * (w x * w x)) +
      2 * a * (dψ x * dw x - V x * (ψ x * w x)) := hww.add i2
  have e1 : ∫ x, ((dw x + a * dψ x) ^ 2 - V x * (w x + a * ψ x) ^ 2) =
      ∫ x, ((dw x * dw x - V x * (w x * w x)) + 2 * a * (dψ x * dw x - V x * (ψ x * w x)) +
        a ^ 2 * (dψ x * dψ x - V x * (ψ x * ψ x))) := by
    congr 1
    ext x
    ring
  have e2 : ∫ x, (dw x ^ 2 - V x * w x ^ 2) = ∫ x, (dw x * dw x - V x * (w x * w x)) := by
    congr 1
    ext x
    ring
  have e3 : ∫ x, ψ x ^ 2 = ∫ x, ψ x * ψ x := by
    congr 1
    ext x
    ring
  rw [e1, integral_add i12 i3, integral_add hww i2, integral_const_mul, integral_const_mul,
    integral_form_pair_of_level hV hsupp hψ h2 hw, integral_form_pair_of_level hV hsupp hψ h2 hψ,
    e2, e3]
  ring

/-- The mass at `w + a ψ`: `∫ (w + a ψ)² = ∫ w² + 2 a ∫ ψ w + a² ∫ ψ²`. -/
theorem mass_add_level {ψ w : ℝ → ℝ} (hψ : IsExpBounded ψ) (hψc : Continuous ψ)
    (hw : IsExpBounded w) (hwc : Continuous w) (a : ℝ) :
    ∫ x, (w x + a * ψ x) ^ 2 =
      (∫ x, w x ^ 2) + 2 * a * (∫ x, ψ x * w x) + a ^ 2 * ∫ x, ψ x ^ 2 := by
  have i1 : Integrable fun x => w x ^ 2 := hw.sq.integrable (hwc.pow 2)
  have i2 : Integrable fun x => 2 * a * (ψ x * w x) :=
    ((hψ.mul hw).integrable (hψc.mul hwc)).const_mul _
  have i3 : Integrable fun x => a ^ 2 * ψ x ^ 2 := (hψ.sq.integrable (hψc.pow 2)).const_mul _
  have i12 : Integrable fun x => w x ^ 2 + 2 * a * (ψ x * w x) := i1.add i2
  have e1 : ∫ x, (w x + a * ψ x) ^ 2 =
      ∫ x, (w x ^ 2 + 2 * a * (ψ x * w x) + a ^ 2 * ψ x ^ 2) := by
    congr 1
    ext x
    ring
  rw [e1, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]

/-- The bound by the levels of a subset `T` of `S`, for the decaying functions orthogonal to
the states of `S \ T`, given the gap `-m²` on the functions orthogonal to every state of
`S`; induction on `T`, one level removed by `u = (u - a ψ_ν) + a ψ_ν`, `a = ∫ ψ_ν u / ∫ ψ_ν²`. -/
theorem form_bound_of_gap_aux {V : ℝ → ℝ} {R m : ℝ} (hV : Continuous V) (hR : 0 ≤ R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (S : Finset ℝ) (ψ : ℝ → ℝ → ℝ)
    (hS : ∀ μ ∈ S, IsBoundState V R μ (ψ μ))
    (hgap : ∀ r dr, IsDecaying r dr → (∀ μ ∈ S, ∫ x, ψ μ x * r x = 0) →
      -(m ^ 2 * ∫ x, r x ^ 2) ≤ ∫ x, (dr x ^ 2 - V x * r x ^ 2)) (T : Finset ℝ) :
    T ⊆ S → ∀ u du, IsDecaying u du → (∀ μ ∈ S, μ ∉ T → ∫ x, ψ μ x * u x = 0) →
      -(∫ x, (du x ^ 2 - V x * u x ^ 2)) ≤
          ∑ μ ∈ T, μ ^ 2 * ((∫ x, ψ μ x * u x) ^ 2 / ∫ x, ψ μ x ^ 2) +
            m ^ 2 * ∫ x, u x ^ 2 ∧
        ∑ μ ∈ T, (∫ x, ψ μ x * u x) ^ 2 / ∫ x, ψ μ x ^ 2 ≤ ∫ x, u x ^ 2 := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ u du hu horth
    rw [Finset.sum_empty, Finset.sum_empty, zero_add]
    refine ⟨?_, integral_nonneg fun x => sq_nonneg _⟩
    have h := hgap u du hu fun μ hμ => horth μ hμ (Finset.notMem_empty μ)
    linarith
  | insert ν T hνT ih =>
    intro hsub u du hu horth
    have hνS : ν ∈ S := hsub (Finset.mem_insert_self ν T)
    have hTS : T ⊆ S := (Finset.subset_insert ν T).trans hsub
    obtain ⟨dψ, hψd, h2⟩ := (hS ν hνS).exists_isDecaying hR
    have hNpos : 0 < ∫ x, ψ ν x ^ 2 := integral_sq_pos_of_isBoundState (hS ν hνS)
    have hN0 : (∫ x, ψ ν x ^ 2) ≠ 0 := hNpos.ne'
    set a := (∫ x, ψ ν x * u x) / ∫ x, ψ ν x ^ 2 with ha
    have hu' := hu.sub_const_mul hψd a
    have hcoef : ∀ μ ∈ S, ∫ x, ψ μ x * (u x - a * ψ ν x) =
        (∫ x, ψ μ x * u x) - a * ∫ x, ψ μ x * ψ ν x := fun μ hμ => by
      obtain ⟨dφ, hφd, -⟩ := (hS μ hμ).exists_isDecaying hR
      have i1 : Integrable fun x => ψ μ x * u x :=
        (hφd.2.2.1.mul hu.2.2.1).integrable (hφd.continuous.mul hu.continuous)
      have i2 : Integrable fun x => a * (ψ μ x * ψ ν x) :=
        ((hφd.2.2.1.mul hψd.2.2.1).integrable (hφd.continuous.mul hψd.continuous)).const_mul _
      have e : ∫ x, ψ μ x * (u x - a * ψ ν x) = ∫ x, (ψ μ x * u x - a * (ψ μ x * ψ ν x)) := by
        congr 1
        ext x
        ring
      rw [e, integral_sub i1 i2, integral_const_mul]
    have hother : ∀ μ ∈ S, μ ≠ ν → ∫ x, ψ μ x * (u x - a * ψ ν x) = ∫ x, ψ μ x * u x :=
      fun μ hμ hμν => by
        rw [hcoef μ hμ, integral_mul_eq_zero_of_isBoundState (hS μ hμ) (hS ν hνS) hμν,
          mul_zero, sub_zero]
    have hself : ∫ x, ψ ν x * (u x - a * ψ ν x) = 0 := by
      have e : ∫ x, ψ ν x * ψ ν x = ∫ x, ψ ν x ^ 2 := by
        congr 1
        ext x
        ring
      rw [hcoef ν hνS, e, ha, div_mul_cancel₀ _ hN0, sub_self]
    have horth' : ∀ μ ∈ S, μ ∉ T → ∫ x, ψ μ x * (u x - a * ψ ν x) = 0 := fun μ hμ hμT => by
      by_cases hμν : μ = ν
      · rw [hμν]
        exact hself
      · rw [hother μ hμ hμν]
        exact horth μ hμ fun h => (Finset.mem_insert.mp h).elim hμν hμT
    obtain ⟨ihQ, ihB⟩ := ih hTS _ _ hu' horth'
    have hsum1 : ∑ μ ∈ T, μ ^ 2 * ((∫ x, ψ μ x * (u x - a * ψ ν x)) ^ 2 / ∫ x, ψ μ x ^ 2) =
        ∑ μ ∈ T, μ ^ 2 * ((∫ x, ψ μ x * u x) ^ 2 / ∫ x, ψ μ x ^ 2) :=
      Finset.sum_congr rfl fun μ hμ => by
        rw [hother μ (hTS hμ) fun e => hνT (e ▸ hμ)]
    have hsum2 : ∑ μ ∈ T, (∫ x, ψ μ x * (u x - a * ψ ν x)) ^ 2 / ∫ x, ψ μ x ^ 2 =
        ∑ μ ∈ T, (∫ x, ψ μ x * u x) ^ 2 / ∫ x, ψ μ x ^ 2 :=
      Finset.sum_congr rfl fun μ hμ => by
        rw [hother μ (hTS hμ) fun e => hνT (e ▸ hμ)]
    rw [hsum1] at ihQ
    rw [hsum2] at ihB
    have hQ := form_add_level hV hsupp hψd h2 hu' a
    have hM := mass_add_level hψd.2.2.1 hψd.continuous hu'.2.2.1 hu'.continuous a
    have eQ : ∫ x, ((du x - a * dψ x + a * dψ x) ^ 2 -
        V x * (u x - a * ψ ν x + a * ψ ν x) ^ 2) = ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
      congr 1
      ext x
      ring
    have eM : ∫ x, (u x - a * ψ ν x + a * ψ ν x) ^ 2 = ∫ x, u x ^ 2 := by
      congr 1
      ext x
      ring
    rw [eQ, hself] at hQ
    rw [eM, hself] at hM
    have haN : a ^ 2 * ∫ x, ψ ν x ^ 2 = (∫ x, ψ ν x * u x) ^ 2 / ∫ x, ψ ν x ^ 2 := by
      rw [ha]
      field_simp
    have key : ν ^ 2 * ((∫ x, ψ ν x * u x) ^ 2 / ∫ x, ψ ν x ^ 2) =
        a ^ 2 * ν ^ 2 * ∫ x, ψ ν x ^ 2 := by
      rw [← haN]
      ring
    have hm2 : m ^ 2 * ∫ x, (u x - a * ψ ν x) ^ 2 ≤ m ^ 2 * ∫ x, u x ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m)
      have : 0 ≤ a ^ 2 * ∫ x, ψ ν x ^ 2 := by positivity
      linarith
    rw [Finset.sum_insert hνT, Finset.sum_insert hνT]
    constructor
    · linarith
    · linarith

/-- The bound of the form by finitely many levels above `m`: for `V` continuous and vanishing
on `|x| ≥ R` and `m > 0` there are finitely many distinct levels `μ > m` with bound states
`ψ_μ` such that every decaying `u` has
`∫ (V u² - u'²) ≤ ∑_μ μ² (∫ ψ_μ u)² / ∫ ψ_μ² + m² ∫ u²` and `∑_μ (∫ ψ_μ u)² / ∫ ψ_μ² ≤ ∫ u²`. -/
theorem exists_levels_form_bound {V : ℝ → ℝ} {R m : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (hm : 0 < m) :
    ∃ (S : Finset ℝ) (ψ : ℝ → ℝ → ℝ), (∀ μ ∈ S, m < μ ∧ IsBoundState V R μ (ψ μ)) ∧
      ∀ u du, IsDecaying u du →
        -(∫ x, (du x ^ 2 - V x * u x ^ 2)) ≤
            ∑ μ ∈ S, μ ^ 2 * ((∫ x, ψ μ x * u x) ^ 2 / ∫ x, ψ μ x ^ 2) +
              m ^ 2 * ∫ x, u x ^ 2 ∧
          ∑ μ ∈ S, (∫ x, ψ μ x * u x) ^ 2 / ∫ x, ψ μ x ^ 2 ≤ ∫ x, u x ^ 2 := by
  obtain ⟨S, ψ, hS, hgap⟩ := exists_levels_form_gap hV hR hsupp hm
  exact ⟨S, ψ, hS, fun u du hu => form_bound_of_gap_aux hV hR.le hsupp S ψ
    (fun μ hμ => (hS μ hμ).2) hgap S subset_rfl u du hu fun μ hμ hμS => absurd hμ hμS⟩

/-- Bessel's inequality for a finite orthonormal family on the line:
`∑_j (∫ f e_j)² ≤ ∫ f²`. -/
theorem sum_sq_integral_mul_le {ι : Type*} (s : Finset ι) {f : ℝ → ℝ} {e : ι → ℝ → ℝ}
    (hf : Integrable fun x => f x ^ 2) (hfe : ∀ j ∈ s, Integrable fun x => f x * e j x)
    (hee : ∀ j ∈ s, ∀ k ∈ s, Integrable fun x => e j x * e k x)
    (hnorm : ∀ j ∈ s, ∫ x, e j x ^ 2 = 1)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∫ x, e j x * e k x = 0) :
    ∑ j ∈ s, (∫ x, f x * e j x) ^ 2 ≤ ∫ x, f x ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b : ι → ℝ, ∀ j, b j = ∫ x, f x * e j x := ⟨_, fun _ => rfl⟩
  have i1 : Integrable fun x => ∑ j ∈ s, b j * (f x * e j x) :=
    integrable_finsetSum s fun j hj => (hfe j hj).const_mul (b j)
  have i2j : ∀ j ∈ s, Integrable fun x => ∑ k ∈ s, b j * b k * (e j x * e k x) :=
    fun j hj => integrable_finsetSum s fun k hk => (hee j hj k hk).const_mul (b j * b k)
  have i2 : Integrable fun x => ∑ j ∈ s, ∑ k ∈ s, b j * b k * (e j x * e k x) :=
    integrable_finsetSum s i2j
  have i1' : Integrable fun x => 2 * ∑ j ∈ s, b j * (f x * e j x) := i1.const_mul 2
  have i12 : Integrable fun x => f x ^ 2 - 2 * ∑ j ∈ s, b j * (f x * e j x) := hf.sub i1'
  have expand : ∀ x, (f x - ∑ j ∈ s, b j * e j x) ^ 2 = f x ^ 2 -
      2 * ∑ j ∈ s, b j * (f x * e j x) + ∑ j ∈ s, ∑ k ∈ s, b j * b k * (e j x * e k x) := by
    intro x
    have h1 : f x * ∑ j ∈ s, b j * e j x = ∑ j ∈ s, b j * (f x * e j x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ j ∈ s, b j * e j x) * ∑ k ∈ s, b k * e k x =
        ∑ j ∈ s, ∑ k ∈ s, b j * b k * (e j x * e k x) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [← h1, ← h2]
    ring
  have e1 : ∫ x, (f x - ∑ j ∈ s, b j * e j x) ^ 2 = ∫ x, (f x ^ 2 -
      2 * ∑ j ∈ s, b j * (f x * e j x) + ∑ j ∈ s, ∑ k ∈ s, b j * b k * (e j x * e k x)) := by
    congr 1
    ext x
    exact expand x
  have e2 : ∫ x, ∑ j ∈ s, b j * (f x * e j x) = ∑ j ∈ s, b j * b j := by
    rw [integral_finsetSum s fun j hj => (hfe j hj).const_mul (b j)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hb j]
  have e3 : ∫ x, ∑ j ∈ s, ∑ k ∈ s, b j * b k * (e j x * e k x) = ∑ j ∈ s, b j * b j := by
    rw [integral_finsetSum s i2j]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjj : ∫ x, e j x * e j x = 1 := by
      rw [← hnorm j hj]
      congr 1
      ext x
      ring
    rw [integral_finsetSum s fun k hk => (hee j hj k hk).const_mul (b j * b k),
      Finset.sum_eq_single_of_mem j hj]
    · rw [integral_const_mul, hjj, mul_one]
    · intro k hk hkj
      rw [integral_const_mul, horth j hj k hk (Ne.symm hkj), mul_zero]
  have key : 0 ≤ ∫ x, (f x - ∑ j ∈ s, b j * e j x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [e1, integral_add i12 i2, integral_sub hf i1', integral_const_mul, e2, e3] at key
  have hsq : ∑ j ∈ s, (∫ x, f x * e j x) ^ 2 = ∑ j ∈ s, b j * b j :=
    Finset.sum_congr rfl fun j _ => by rw [hb j, sq]
  rw [hsq]
  linarith

/-- The trace bound on the decaying class: for `V` continuous and vanishing on `|x| ≥ R` and
an orthonormal family `u_j`, `j ∈ s`, of decaying functions,
`(max (∑_j ∫ (V u_j² - u_j'²)) 0)³ ≤ (3/16)² (∫ V²)² N` with `N` the number of members. -/
theorem trace_cube_le_of_decaying {V : ℝ → ℝ} {R : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) {ι : Type*} (s : Finset ι) (u du : ι → ℝ → ℝ)
    (hu : ∀ j ∈ s, IsDecaying (u j) (du j)) (hnorm : ∀ j ∈ s, ∫ x, u j x ^ 2 = 1)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∫ x, u j x * u k x = 0) :
    (max (∑ j ∈ s, ∫ x, (V x * u j x ^ 2 - du j x ^ 2)) 0) ^ 3 ≤
      (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * s.card := by
  have hneg : ∀ j, ∫ x, (V x * u j x ^ 2 - du j x ^ 2) =
      -∫ x, (du j x ^ 2 - V x * u j x ^ 2) := fun j => by
    rw [← integral_neg]
    congr 1
    ext x
    ring
  have hbound : ∀ m : ℝ, 0 < m →
      (max ((∑ j ∈ s, ∫ x, (V x * u j x ^ 2 - du j x ^ 2)) - s.card * m ^ 2) 0) ^ 3 ≤
        (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * s.card := by
    intro m hm
    obtain ⟨S, ψ, hS, hEX⟩ := exists_levels_form_bound hV hR hsupp hm
    have hN : ∀ μ ∈ S, 0 < ∫ x, ψ μ x ^ 2 := fun μ hμ =>
      integral_sq_pos_of_isBoundState (hS μ hμ).2
    have hc2 : ∀ j, ∀ μ ∈ S, ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 =
        (∫ x, ψ μ x * u j x) ^ 2 / ∫ x, ψ μ x ^ 2 := fun j μ hμ => by
      rw [div_pow, Real.sq_sqrt (hN μ hμ).le]
    have hcol : ∀ μ ∈ S,
        ∑ j ∈ s, ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 ≤ 1 := by
      intro μ hμ
      obtain ⟨dψ, hψd, -⟩ := (hS μ hμ).2.exists_isDecaying hR.le
      have hB := sum_sq_integral_mul_le s (f := ψ μ) (e := u)
        (hψd.2.2.1.sq.integrable (hψd.continuous.pow 2))
        (fun j hj => (hψd.2.2.1.mul (hu j hj).2.2.1).integrable
          (hψd.continuous.mul (hu j hj).continuous))
        (fun j hj k hk => ((hu j hj).2.2.1.mul (hu k hk).2.2.1).integrable
          ((hu j hj).continuous.mul (hu k hk).continuous))
        hnorm horth
      have hs : ∑ j ∈ s, ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 =
          (∑ j ∈ s, (∫ x, ψ μ x * u j x) ^ 2) / ∫ x, ψ μ x ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => hc2 j μ hμ
      rw [hs, div_le_one (hN μ hμ)]
      exact hB
    have hrow : ∀ j ∈ s,
        ∑ μ ∈ S, ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 ≤ 1 := by
      intro j hj
      have hs : ∑ μ ∈ S, ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 =
          ∑ μ ∈ S, (∫ x, ψ μ x * u j x) ^ 2 / ∫ x, ψ μ x ^ 2 :=
        Finset.sum_congr rfl fun μ hμ => hc2 j μ hμ
      rw [hs, ← hnorm j hj]
      exact (hEX (u j) (du j) (hu j hj)).2
    have hq : ∀ j ∈ s, (∫ x, (V x * u j x ^ 2 - du j x ^ 2)) - m ^ 2 ≤
        ∑ μ ∈ S, μ ^ 2 * ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 := by
      intro j hj
      have hs : ∑ μ ∈ S, μ ^ 2 * ((∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) ^ 2 =
          ∑ μ ∈ S, μ ^ 2 * ((∫ x, ψ μ x * u j x) ^ 2 / ∫ x, ψ μ x ^ 2) :=
        Finset.sum_congr rfl fun μ hμ => by rw [hc2 j μ hμ]
      have h := (hEX (u j) (du j) (hu j hj)).1
      rw [hnorm j hj, mul_one] at h
      rw [hs, hneg j]
      linarith
    have h := trace_cube_le_of_levels_card hV hR hsupp S (fun μ hμ => ⟨ψ μ, (hS μ hμ).2⟩) s
      (q := fun j => (∫ x, (V x * u j x ^ 2 - du j x ^ 2)) - m ^ 2)
      (c := fun j μ => (∫ x, ψ μ x * u j x) / Real.sqrt (∫ x, ψ μ x ^ 2)) hcol hrow hq
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hcont : Continuous fun m : ℝ =>
      (max ((∑ j ∈ s, ∫ x, (V x * u j x ^ 2 - du j x ^ 2)) - s.card * m ^ 2) 0) ^ 3 :=
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).max
      continuous_const).pow 3
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle := le_of_tendsto ht (eventually_nhdsWithin_of_forall fun m hm => hbound m hm)
  simpa using hle

end LiebThirringSum
