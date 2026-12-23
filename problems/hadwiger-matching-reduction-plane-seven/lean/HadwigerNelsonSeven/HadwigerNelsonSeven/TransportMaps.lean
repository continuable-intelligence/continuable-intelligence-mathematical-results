import Mathlib
import HadwigerNelsonSeven.DensityInterval

set_option autoImplicit false

/-!
# The six transport maps of Lemma 5.5

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3, proof of
Lemma 5.5, paragraphs "The maps forced by palette transport" and "Uniform expansions of the six
maps":

> Define real lifts `Θd(t) = t + Im log(1 + d e^{−it})`, `α±(t) = Θd(t) ± arccos(|d + e^{it}|/2)`
> [...] These formulas give the exact representation `y + e^{it} = x + e^{iα+(t)} + e^{iα−(t)}`.
> [...] `s_x` is invariant almost everywhere under `H = α+ ∘ α−⁻¹`. [...] Define
> `F(t) = H(t) − 2κ`, `Fj(t) = jκ + F(t − jκ)`, `0 ≤ j ≤ 5`. [...] we obtain absolute constants
> `c0, C0, d1 > 0` [...] such that whenever `0 < d < d1`, for every `t`,
> `max_j (Fj(t) − t) ≥ c0 d`, `max_j Fj′(t) ≥ 1 + c0 d`,
> `|Fj(t) − t|, |Fj′(t) − 1|, |Fj″(t)| ≤ C0 d`.

Here `x = 0`, `y = d` and the map is written with the direction `s` at `x` as its parameter, so no
inverse map is needed: for `q = e^{is}` the point `z = q + e^{iH(s)}` is the intersection of the
unit circles about `q` and `y` on the branch `H(s) = s + 2κ` at `d = 0`. With `ρ = |e^{is} − d|`.

`H(s) = s + π + arctan (d sin s / (1 − d cos s)) − arccos (ρ / 2)`.

so `transportF d s = H(s) − 2κ` (`κ = π / 3`), and `transport_identity` is the representation
`y + e^{it} = x + e^{is} + e^{iH(s)}` in coordinates. At `s = α−(t)` this `H` is the source's
`α+ ∘ α−⁻¹` (both send the direction at `x` of the first unit step to the direction of the second
one on the same branch).

The constants are closed forms, no Taylor remainder and no sampling: for `0 < d ≤ 1/40`
- `transportF` has derivative `transportG = 1 + d (cos s − d) / P + d sin s / √(P (4 − P))`,
  `P = ρ²`, with `9/10 ≤ G ≤ 11/10` and `|G′| ≤ 2 d` (`transportG'_abs`).
- slope distortion with `θ = 3 d` (mean value theorem twice and `1 + x ≤ eˣ`).
- `G ≥ 1 + d / 5` on `[0, 6/5]`, an arc longer than `κ + 1/10`, so every interval shorter than
  `L = 1/10` is expanded by `λ = 1 + d / 5` by one of the six maps (`sixMap_expansion`).
- `F(s) − s ≥ d / 5` on `[π/2, π/2 + κ]` (there `ρ ≥ 1` and `arctan y ≥ sin (arctan y)`), so for
  every `t` one of the six maps moves `t` by at least `c = d / 5` (`sixMap_displacement_hi`).
- `F(s) − s ≤ 3 d` everywhere (`arctan y ≤ |y|` and `arccos ((1 + d)/2) ≥ π/3 − d`), and
  `C = 3 d < L`.

`sixMap_data` collects these: every hypothesis of `binary_dynamics_false` other than those on the
set. `not_exists_sixMap_invariant_antiperiodic` is the analytic core of Lemma 5.5 for the actual
maps: no measurable set satisfies (5.8) with `κ = π / 3` and is invariant modulo null sets under
the six maps.
-/
namespace HadwigerNelsonSeven

open Real MeasureTheory Set Filter
open scoped NNReal

/-- `transportP d s = |e^{is} - d|^2`. -/
noncomputable def transportP (d s : ℝ) : ℝ := 1 - 2 * d * Real.cos s + d ^ 2

/-- `transportQ d s = P (4 - P)`. -/
noncomputable def transportQ (d s : ℝ) : ℝ := transportP d s * (4 - transportP d s)

/-- The transport map minus `2κ`. -/
noncomputable def transportF (d s : ℝ) : ℝ :=
  s + π / 3 + Real.arctan (d * Real.sin s / (1 - d * Real.cos s)) -
    Real.arccos (√(transportP d s) / 2)

/-- Its derivative. -/
noncomputable def transportG (d s : ℝ) : ℝ :=
  1 + d * (Real.cos s - d) / transportP d s + d * Real.sin s / √(transportQ d s)

theorem le_sqrt_of_sq_le_aux {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ √x :=
  calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ √x := Real.sqrt_le_sqrt h

theorem sqrt_le_of_le_sq_aux {b x : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b :=
  calc √x ≤ √(b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

theorem transportP_eq (d s : ℝ) :
    transportP d s = (1 - d * Real.cos s) ^ 2 + (d * Real.sin s) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq s
  unfold transportP
  linear_combination (-d ^ 2) * h

theorem transportP_ge (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) : 19 / 20 ≤ transportP d s := by
  have h1 := Real.cos_le_one s
  unfold transportP
  nlinarith [mul_le_mul_of_nonneg_left h1 hd0]

theorem transportP_le (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) : transportP d s ≤ 11 / 10 := by
  have h1 := Real.neg_one_le_cos s
  unfold transportP
  nlinarith [mul_le_mul_of_nonneg_left h1 hd0]

theorem transportQ_ge (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) : 11 / 4 ≤ transportQ d s := by
  have h1 := transportP_ge d s hd0 hd
  have h2 := transportP_le d s hd0 hd
  unfold transportQ
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem transportQ_le (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) : transportQ d s ≤ 7 / 2 := by
  have h1 := transportP_ge d s hd0 hd
  have h2 := transportP_le d s hd0 hd
  unfold transportQ
  nlinarith

theorem sqrt_transportQ_ge (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    8 / 5 ≤ √(transportQ d s) :=
  le_sqrt_of_sq_le_aux (by norm_num) (by linarith [transportQ_ge d s hd0 hd])

theorem sqrt_transportQ_le (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    √(transportQ d s) ≤ 2 :=
  sqrt_le_of_le_sq_aux (by norm_num) (by linarith [transportQ_le d s hd0 hd])

theorem hasDerivAt_transportP (d s : ℝ) :
    HasDerivAt (transportP d) (2 * d * Real.sin s) s := by
  have h := (((Real.hasDerivAt_cos s).const_mul (2 * d)).const_sub 1).add_const (d ^ 2)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_transportF (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    HasDerivAt (transportF d) (transportG d s) s := by
  have hP := transportP_ge d s hd0 hd
  have hP' := transportP_le d s hd0 hd
  have hc := Real.cos_le_one s
  have hDn : 0 < 1 - d * Real.cos s := by nlinarith [mul_le_mul_of_nonneg_left hc hd0]
  have hN : HasDerivAt (fun y => d * Real.sin y) (d * Real.cos s) s :=
    (Real.hasDerivAt_sin s).const_mul d
  have hD : HasDerivAt (fun y => 1 - d * Real.cos y) (-(d * -Real.sin s)) s :=
    ((Real.hasDerivAt_cos s).const_mul d).const_sub 1
  have hx : HasDerivAt (fun y => d * Real.sin y / (1 - d * Real.cos y))
      ((d * Real.cos s - d ^ 2) / (1 - d * Real.cos s) ^ 2) s := by
    refine (hN.div hD hDn.ne').congr_deriv ?_
    have h := Real.sin_sq_add_cos_sq s
    congr 1
    linear_combination (-d ^ 2) * h
  have hat : HasDerivAt (fun y => Real.arctan (d * Real.sin y / (1 - d * Real.cos y)))
      (d * (Real.cos s - d) / transportP d s) s := by
    refine hx.arctan.congr_deriv ?_
    rw [transportP_eq]
    field_simp
  have hr1 : √(transportP d s) ≤ 21 / 20 := sqrt_le_of_le_sq_aux (by norm_num) (by linarith)
  have hr0 : 9 / 10 ≤ √(transportP d s) := le_sqrt_of_sq_le_aux (by norm_num) (by linarith)
  have hsq := ((hasDerivAt_transportP d s).sqrt (by linarith)).div_const 2
  have hac := (Real.hasDerivAt_arccos (x := √(transportP d s) / 2) (fun h => by linarith)
    (fun h => by linarith)).comp s hsq
  have h4 : 0 < 4 - transportP d s := by linarith
  have hq : √(1 - (√(transportP d s) / 2) ^ 2) = √(4 - transportP d s) / 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √(4 - transportP d s) / 2)]
    congr 1
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt h4.le]
    ring
  have hQ : √(transportQ d s) = √(transportP d s) * √(4 - transportP d s) :=
    Real.sqrt_mul (by linarith) _
  have hpos4 : 0 < √(4 - transportP d s) := Real.sqrt_pos.mpr h4
  have hsum := (((hasDerivAt_id s).add_const (π / 3)).add hat).sub hac
  refine HasDerivAt.congr_deriv (f := transportF d) hsum ?_
  unfold transportG
  rw [hq, hQ]
  field_simp
  ring

theorem abs_div_le_aux {a b α β : ℝ} (hβ : 0 < β) (hb : β ≤ b) (ha : |a| ≤ α) :
    |a / b| ≤ α / β := by
  have hb0 : 0 < b := lt_of_lt_of_le hβ hb
  rw [abs_div, abs_of_pos hb0]
  calc |a| / b ≤ α / b := div_le_div_of_nonneg_right ha hb0.le
    _ ≤ α / β := div_le_div_of_nonneg_left ((abs_nonneg a).trans ha) hβ hb

theorem transportG_sub_one_abs (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    |transportG d s - 1| ≤ 1 / 10 := by
  have hP := transportP_ge d s hd0 hd
  have hQ := sqrt_transportQ_ge d s hd0 hd
  have hc1 := Real.cos_le_one s
  have hc2 := Real.neg_one_le_cos s
  have hs := Real.abs_sin_le_one s
  have h1 : |d * (Real.cos s - d)| ≤ 41 / 1600 := by
    rw [abs_mul, abs_of_nonneg hd0]
    have : |Real.cos s - d| ≤ 41 / 40 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (Real.cos s - d)]
  have h2 : |d * Real.sin s| ≤ 1 / 40 := by
    rw [abs_mul, abs_of_nonneg hd0]
    nlinarith [abs_nonneg (Real.sin s)]
  have e1 := abs_div_le_aux (by norm_num) hP h1
  have e2 := abs_div_le_aux (by norm_num) hQ h2
  have : transportG d s - 1 = d * (Real.cos s - d) / transportP d s +
      d * Real.sin s / √(transportQ d s) := by unfold transportG; ring
  rw [this]
  calc _ ≤ |d * (Real.cos s - d) / transportP d s| + |d * Real.sin s / √(transportQ d s)| :=
        abs_add_le _ _
    _ ≤ 41 / 1600 / (19 / 20) + 1 / 40 / (8 / 5) := add_le_add e1 e2
    _ ≤ 1 / 10 := by norm_num

theorem transportG_ge (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) : 9 / 10 ≤ transportG d s := by
  have h := (abs_le.mp (transportG_sub_one_abs d s hd0 hd)).1
  linarith

theorem transportG_le (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) : transportG d s ≤ 11 / 10 := by
  have h := (abs_le.mp (transportG_sub_one_abs d s hd0 hd)).2
  linarith

/-- The derivative of `transportG` (the second derivative of the transport map). -/
noncomputable def transportG' (d s : ℝ) : ℝ :=
  (d * -Real.sin s * transportP d s - d * (Real.cos s - d) * (2 * d * Real.sin s)) /
      transportP d s ^ 2 +
    (d * Real.cos s * √(transportQ d s) - d * Real.sin s *
      ((2 * d * Real.sin s * (4 - transportP d s) + transportP d s * -(2 * d * Real.sin s)) /
        (2 * √(transportQ d s)))) / √(transportQ d s) ^ 2

theorem hasDerivAt_transportG (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    HasDerivAt (transportG d) (transportG' d s) s := by
  have hP := transportP_ge d s hd0 hd
  have hQ := transportQ_ge d s hd0 hd
  have hT1 := (((Real.hasDerivAt_cos s).sub_const d).const_mul d).div
    (hasDerivAt_transportP d s) (by linarith)
  have hQd : HasDerivAt (transportQ d)
      (2 * d * Real.sin s * (4 - transportP d s) + transportP d s * -(2 * d * Real.sin s)) s :=
    (hasDerivAt_transportP d s).mul ((hasDerivAt_transportP d s).const_sub 4)
  have hT2 := ((Real.hasDerivAt_sin s).const_mul d).div (hQd.sqrt (by linarith))
    (Real.sqrt_pos.mpr (by linarith)).ne'
  exact ((hT1.const_add 1).add hT2 :)

theorem transportG'_abs (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    |transportG' d s| ≤ 2 * d := by
  have hP := transportP_ge d s hd0 hd
  have hP' := transportP_le d s hd0 hd
  have hQ := transportQ_ge d s hd0 hd
  have hrQ := sqrt_transportQ_ge d s hd0 hd
  have hrQ' := sqrt_transportQ_le d s hd0 hd
  have hs := Real.abs_sin_le_one s
  have hc := Real.abs_cos_le_one s
  have hsq : √(transportQ d s) ^ 2 = transportQ d s := Real.sq_sqrt (by linarith)
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  -- first term
  have hA : d * -Real.sin s * transportP d s - d * (Real.cos s - d) * (2 * d * Real.sin s) =
      -(d * (1 - d ^ 2)) * Real.sin s := by unfold transportP; ring
  have hA' : |-(d * (1 - d ^ 2)) * Real.sin s| ≤ d := by
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hd0 (by linarith))]
    nlinarith [abs_nonneg (Real.sin s), mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ 1 - d ^ 2),
      mul_nonneg (mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ 1 - d ^ 2)) (sub_nonneg.mpr hs)]
  have hP2 : (19 / 20 : ℝ) ^ 2 ≤ transportP d s ^ 2 := by nlinarith
  have e1 := abs_div_le_aux (by norm_num) hP2 (hA ▸ hA')
  -- second term
  have hQ' : 2 * d * Real.sin s * (4 - transportP d s) + transportP d s * -(2 * d * Real.sin s) =
      (2 * d * (4 - 2 * transportP d s)) * Real.sin s := by ring
  have hQ'abs : |(2 * d * (4 - 2 * transportP d s)) * Real.sin s| ≤ 1 / 9 := by
    have hk0 : (0 : ℝ) ≤ 2 * d * (4 - 2 * transportP d s) := by nlinarith
    have hk : 2 * d * (4 - 2 * transportP d s) ≤ 21 / 200 := by nlinarith
    rw [abs_mul, abs_of_nonneg hk0]
    nlinarith [mul_le_mul_of_nonneg_left hs hk0]
  have hB : |d * Real.sin s * ((2 * d * (4 - 2 * transportP d s)) * Real.sin s /
      (2 * √(transportQ d s)))| ≤ d * (1 / 9 / (16 / 5)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd0]
    have := abs_div_le_aux (by norm_num) (by linarith : (16 / 5 : ℝ) ≤ 2 * √(transportQ d s))
      hQ'abs
    have h0 : 0 ≤ |(2 * d * (4 - 2 * transportP d s)) * Real.sin s / (2 * √(transportQ d s))| :=
      abs_nonneg _
    calc d * |Real.sin s| * |2 * d * (4 - 2 * transportP d s) * Real.sin s /
          (2 * √(transportQ d s))|
        ≤ d * 1 * (1 / 9 / (16 / 5)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hs hd0) this h0 (by positivity)
      _ = d * (1 / 9 / (16 / 5)) := by ring
  have hC : |d * Real.cos s * √(transportQ d s)| ≤ d * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc d * |Real.cos s| * √(transportQ d s) ≤ d * 1 * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hc hd0) hrQ' (Real.sqrt_nonneg _)
            (by positivity)
      _ = d * 2 := by ring
  have hnum : |d * Real.cos s * √(transportQ d s) - d * Real.sin s *
      ((2 * d * Real.sin s * (4 - transportP d s) + transportP d s * -(2 * d * Real.sin s)) /
        (2 * √(transportQ d s)))| ≤ d * 2 + d * (1 / 9 / (16 / 5)) := by
    rw [hQ']
    exact (abs_sub _ _).trans (add_le_add hC hB)
  have hQ2 : (11 / 4 : ℝ) ≤ √(transportQ d s) ^ 2 := by rw [hsq]; exact hQ
  have e2 := abs_div_le_aux (by norm_num) hQ2 hnum
  unfold transportG'
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ d / (19 / 20) ^ 2 + (d * 2 + d * (1 / 9 / (16 / 5))) / (11 / 4) := add_le_add e1 e2
    _ = d * (400 / 361 + (2 + 5 / 144) * (4 / 11)) := by ring
    _ ≤ 2 * d := by nlinarith

theorem transportG_lipschitz (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (a b : ℝ) :
    |transportG d a - transportG d b| ≤ 2 * d * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := transportG d)
    (f' := transportG' d) (s := univ) (x := b) (y := a)
    (fun x _ => (hasDerivAt_transportG d x hd0 hd).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact transportG'_abs d x hd0 hd) convex_univ
    (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

theorem transportF_slope (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, transportF d y - transportF d x = transportG d ξ * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (transportF d) (transportG d) hxy
    (fun t _ => (hasDerivAt_transportF d t hd0 hd).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_transportF d t hd0 hd)
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hxy).ne']

/-- **(reduced form).** The transport map is bi-Lipschitz: its slope lies in `[9/10, 11/10]`, so it
and its inverse preserve null sets (the only use of the source's inverse `α−⁻¹`). -/
theorem transportF_sub_ge (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) {x y : ℝ} (hxy : x ≤ y) :
    9 / 10 * (y - x) ≤ transportF d y - transportF d x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, -, h⟩ := transportF_slope d hd0 hd hlt
  have := transportG_ge d ξ hd0 hd
  rw [h]
  exact mul_le_mul_of_nonneg_right this (by linarith)

theorem transportF_monotone (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    Monotone (transportF d) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ, -, h⟩ := transportF_slope d hd0 hd hlt
  have := transportG_ge d ξ hd0 hd
  nlinarith

theorem transportF_lipschitz (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    LipschitzWith (3 / 2) (transportF d) := by
  have key : ∀ x y, x ≤ y → |transportF d y - transportF d x| ≤ 3 / 2 * |y - x| := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨ξ, -, h⟩ := transportF_slope d hd0 hd hlt
    have h1 := transportG_ge d ξ hd0 hd
    have h2 := transportG_le d ξ hd0 hd
    rw [h, abs_mul, abs_of_pos (by linarith : 0 < transportG d ξ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_sub_comm x]
    exact key x y hxy
  · exact key y x hxy

theorem transportF_distortion (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (u x y v : ℝ)
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    (transportF d y - transportF d x) * (v - u) ≤
      Real.exp (3 * d * (v - u)) * (transportF d v - transportF d u) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have huv : u < v := by linarith
  obtain ⟨ξ, hξ, hξe⟩ := transportF_slope d hd0 hd hlt
  obtain ⟨ζ, hζ, hζe⟩ := transportF_slope d hd0 hd huv
  rw [hξe, hζe]
  have hlip := transportG_lipschitz d hd0 hd ξ ζ
  have hξζ : |ξ - ζ| ≤ v - u := by
    rw [abs_le]
    constructor <;> linarith [hξ.1, hξ.2, hζ.1, hζ.2]
  have hg := transportG_ge d ζ hd0 hd
  have h1 : transportG d ξ ≤ transportG d ζ + 2 * d * (v - u) := by
    have := (abs_le.mp hlip).2
    nlinarith
  have hexp := Real.add_one_le_exp (3 * d * (v - u))
  have hvu : 0 ≤ v - u := by linarith
  have hyx : 0 ≤ y - x := by linarith
  have hkey : transportG d ξ ≤ Real.exp (3 * d * (v - u)) * transportG d ζ := by
    have hb : 0 ≤ transportG d ζ := by linarith
    calc transportG d ξ ≤ (3 * d * (v - u) + 1) * transportG d ζ := by
          nlinarith [mul_nonneg hd0 hvu]
      _ ≤ Real.exp (3 * d * (v - u)) * transportG d ζ := mul_le_mul_of_nonneg_right hexp hb
  calc transportG d ξ * (y - x) * (v - u)
      = ((y - x) * (v - u)) * transportG d ξ := by ring
    _ ≤ ((y - x) * (v - u)) * (Real.exp (3 * d * (v - u)) * transportG d ζ) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hyx hvu)
    _ = Real.exp (3 * d * (v - u)) * (transportG d ζ * (v - u)) * (y - x) := by ring

theorem transportF_add_two_pi (d s : ℝ) :
    transportF d (s + 2 * π) = transportF d s + 2 * π := by
  simp only [transportF, transportP, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

theorem transportF_add_int_mul (d s : ℝ) (m : ℤ) :
    transportF d (s + m * (2 * π)) = transportF d s + m * (2 * π) := by
  have hper : Function.Periodic (fun x => transportF d x - x) (2 * π) := fun x => by
    beta_reduce
    rw [transportF_add_two_pi]
    ring
  have h : transportF d (s + m * (2 * π)) - (s + m * (2 * π)) = transportF d s - s :=
    hper.int_mul m s
  linarith

/-- Every real `t` is `s + j κ + m 2π` with `j < 6` and `s` in a given window `[a, a + κ)`. -/
theorem exists_fin_six_shift (t a : ℝ) : ∃ (j : Fin 6) (m : ℤ),
    a ≤ t - ((j : ℕ) : ℝ) * (π / 3) - m * (2 * π) ∧
      t - ((j : ℕ) : ℝ) * (π / 3) - m * (2 * π) < a + π / 3 := by
  have hκ : 0 < π / 3 := by positivity
  set k : ℤ := ⌊(t - a) / (π / 3)⌋ with hk
  have h1 := Int.floor_le ((t - a) / (π / 3))
  have h2 := Int.lt_floor_add_one ((t - a) / (π / 3))
  rw [← hk] at h1 h2
  have h1' : (k : ℝ) * (π / 3) ≤ t - a := (le_div_iff₀ hκ).mp h1
  have h2' : t - a < ((k : ℝ) + 1) * (π / 3) := (div_lt_iff₀ hκ).mp h2
  have hj : (k % 6).toNat < 6 := by omega
  refine ⟨⟨(k % 6).toNat, hj⟩, k / 6, ?_, ?_⟩ <;>
  · have hcast : (((k % 6).toNat : ℕ) : ℝ) = ((k % 6 : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num : (6 : ℤ) ≠ 0))
      exact_mod_cast this
    have hdiv : ((k % 6 : ℤ) : ℝ) + 6 * ((k / 6 : ℤ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.emod_add_mul_ediv k 6
    simp only [hcast]
    nlinarith

theorem transportF_le (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    transportF d s ≤ s + 3 * d := by
  have hc1 := Real.cos_le_one s
  have hc2 := Real.neg_one_le_cos s
  have hs := Real.abs_sin_le_one s
  have hDn : 39 / 40 ≤ 1 - d * Real.cos s := by nlinarith [mul_le_mul_of_nonneg_left hc1 hd0]
  -- the arctan term
  set x := d * Real.sin s / (1 - d * Real.cos s) with hx
  have hat : Real.arctan x ≤ |x| := by
    rcases le_or_gt 0 x with h | h
    · have h' := Real.le_tan (Real.arctan_nonneg.mpr h) (Real.arctan_lt_pi_div_two x)
      rw [Real.tan_arctan] at h'
      rw [abs_of_nonneg h]
      exact h'
    · have : Real.arctan x < 0 := by
        have := Real.arctan_strictMono h
        rwa [Real.arctan_zero] at this
      linarith [abs_nonneg x]
  have hxabs : |x| ≤ d / (39 / 40) := by
    refine abs_div_le_aux (by norm_num) hDn ?_
    rw [abs_mul, abs_of_nonneg hd0]
    nlinarith [abs_nonneg (Real.sin s)]
  -- the arccos term
  have hP1 : transportP d s ≤ (1 + d) ^ 2 := by
    unfold transportP
    nlinarith [mul_le_mul_of_nonneg_left hc2 hd0]
  have hr : √(transportP d s) / 2 ≤ (1 + d) / 2 := by
    have := sqrt_le_of_le_sq_aux (by linarith) hP1
    linarith
  have hsqrt3 : 17 / 10 ≤ √3 := le_sqrt_of_sq_le_aux (by norm_num) (by norm_num)
  have hsin : d - d ^ 3 / 6 ≤ Real.sin d := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.sin_gt_sub_cube h).le
  have hsin0 : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_gt_three])
  have hcos := Real.one_sub_sq_div_two_le_cos (x := d)
  have hcos3 : (1 + d) / 2 ≤ Real.cos (π / 3 - d) := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have h3 : 17 / 10 * Real.sin d ≤ √3 * Real.sin d := mul_le_mul_of_nonneg_right hsqrt3 hsin0
    have hd3 : d ^ 3 ≤ d := by nlinarith
    nlinarith
  have hac : π / 3 - d ≤ Real.arccos (√(transportP d s) / 2) := by
    have h1 := Real.antitone_arccos hcos3
    rw [Real.arccos_cos (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1
    exact h1.trans (Real.antitone_arccos hr)
  unfold transportF
  rw [← hx]
  have : d / (39 / 40) ≤ 2 * d := by linarith
  linarith

theorem transportF_ge_on_arc (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (hs1 : π / 2 ≤ s)
    (hs2 : s ≤ π / 2 + π / 3) : s + d / 5 ≤ transportF d s := by
  have hpi := Real.pi_gt_three
  have hcos : Real.cos s ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hs1 (by linarith)
  have hsin : 1 / 2 ≤ Real.sin s := by
    rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs1' := Real.sin_le_one s
  have hDn1 : 1 ≤ 1 - d * Real.cos s := by nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨hd0, hcos⟩)]
  have hDn2 : 1 - d * Real.cos s ≤ 41 / 40 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos s) hd0]
  -- the arccos term is at most π/3
  have hP : 1 ≤ transportP d s := by
    unfold transportP
    nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨hd0, hcos⟩)]
  have hr : 1 / 2 ≤ √(transportP d s) / 2 := by
    have := le_sqrt_of_sq_le_aux (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
    linarith
  have hac : Real.arccos (√(transportP d s) / 2) ≤ π / 3 := by
    have h := Real.antitone_arccos hr
    rwa [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)] at h
  -- the arctan term is at least d / 5
  set x := d * Real.sin s / (1 - d * Real.cos s) with hx
  have hx1 : 2 * d / 5 ≤ x := by
    rw [hx, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hsin hd0]
  have hx2 : x ≤ 1 := by
    rw [hx, div_le_one (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hs1' hd0]
  have hx0 : 0 ≤ x := by linarith
  have hat : x / 2 ≤ Real.arctan x := by
    have h1 := Real.sin_le (Real.arctan_nonneg.mpr hx0)
    rw [Real.sin_arctan] at h1
    have h2 : √(1 + x ^ 2) ≤ 2 := sqrt_le_of_le_sq_aux (by norm_num) (by nlinarith)
    have h3 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact (div_le_div_of_nonneg_left hx0 h3 h2).trans h1
  unfold transportF
  rw [← hx]
  linarith

theorem transportG_ge_on_arc (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (hs1 : 0 ≤ s)
    (hs2 : s ≤ 6 / 5) : 1 + d / 5 ≤ transportG d s := by
  have hpi := Real.pi_gt_three
  have hP := transportP_ge d s hd0 hd
  have hP' := transportP_le d s hd0 hd
  have hcos := Real.one_sub_sq_div_two_le_cos (x := s)
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs1 (by linarith)
  have hT2 : 0 ≤ d * Real.sin s / √(transportQ d s) :=
    div_nonneg (mul_nonneg hd0 hsin) (Real.sqrt_nonneg _)
  have hT1 : d / 5 ≤ d * (Real.cos s - d) / transportP d s := by
    rw [le_div_iff₀ (by linarith)]
    have hcd : 0 ≤ Real.cos s - d - transportP d s / 5 := by nlinarith
    nlinarith [mul_nonneg hd0 hcd]
  unfold transportG
  linarith

/-- The six maps `F_j(t) = j κ + F(t − j κ)`, `κ = π / 3`. -/
noncomputable def sixMap (d : ℝ) (j : Fin 6) (t : ℝ) : ℝ :=
  ((j : ℕ) : ℝ) * (π / 3) + transportF d (t - ((j : ℕ) : ℝ) * (π / 3))

theorem sixMap_monotone (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (j : Fin 6) :
    Monotone (sixMap d j) := by
  intro x y hxy
  unfold sixMap
  have := transportF_monotone d hd0 hd (by linarith : x - ((j : ℕ) : ℝ) * (π / 3) ≤
    y - ((j : ℕ) : ℝ) * (π / 3))
  linarith

theorem sixMap_lipschitz (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (j : Fin 6) :
    LipschitzWith (3 / 2) (sixMap d j) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := (transportF_lipschitz d hd0 hd).dist_le_mul (x - ((j : ℕ) : ℝ) * (π / 3))
    (y - ((j : ℕ) : ℝ) * (π / 3))
  rw [Real.dist_eq, Real.dist_eq] at h ⊢
  unfold sixMap
  rw [show x - ((j : ℕ) : ℝ) * (π / 3) - (y - ((j : ℕ) : ℝ) * (π / 3)) = x - y by ring] at h
  rw [show ((j : ℕ) : ℝ) * (π / 3) + transportF d (x - ((j : ℕ) : ℝ) * (π / 3)) -
      (((j : ℕ) : ℝ) * (π / 3) + transportF d (y - ((j : ℕ) : ℝ) * (π / 3))) =
      transportF d (x - ((j : ℕ) : ℝ) * (π / 3)) - transportF d (y - ((j : ℕ) : ℝ) * (π / 3))
      by ring]
  exact h

theorem sixMap_distortion (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (j : Fin 6) (u x y v : ℝ)
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    (sixMap d j y - sixMap d j x) * (v - u) ≤
      Real.exp (3 * d * (v - u)) * (sixMap d j v - sixMap d j u) * (y - x) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((j : ℕ) : ℝ) * (π / 3) := ⟨_, rfl⟩
  have h := transportF_distortion d hd0 hd (u - c) (x - c) (y - c) (v - c) (by linarith)
    (by linarith) (by linarith)
  unfold sixMap
  rw [← hc]
  have e1 : v - c - (u - c) = v - u := by ring
  have e2 : y - c - (x - c) = y - x := by ring
  rw [e1, e2] at h
  have e3 : c + transportF d (y - c) - (c + transportF d (x - c)) =
      transportF d (y - c) - transportF d (x - c) := by ring
  have e4 : c + transportF d (v - c) - (c + transportF d (u - c)) =
      transportF d (v - c) - transportF d (u - c) := by ring
  rw [e3, e4]
  exact h

theorem sixMap_expansion (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (u v : ℝ) (huv : u < v)
    (hL : v - u < 1 / 10) : ∃ j, (1 + d / 5) * (v - u) ≤ sixMap d j v - sixMap d j u := by
  obtain ⟨j, m, h1, h2⟩ := exists_fin_six_shift u 0
  refine ⟨j, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((j : ℕ) : ℝ) * (π / 3) := ⟨_, rfl⟩
  rw [← hc] at h1 h2
  set s := u - c - m * (2 * π) with hs
  have hu : u - c = s + m * (2 * π) := by rw [hs]; ring
  have hv : v - c = (s + (v - u)) + m * (2 * π) := by rw [hs]; ring
  have hdiff : sixMap d j v - sixMap d j u = transportF d (s + (v - u)) - transportF d s := by
    unfold sixMap
    rw [← hc, hu, hv, transportF_add_int_mul, transportF_add_int_mul]
    ring
  rw [hdiff]
  obtain ⟨ξ, hξ, hξe⟩ := transportF_slope d hd0 hd (by linarith : s < s + (v - u))
  rw [hξe, show s + (v - u) - s = v - u by ring]
  have hpi := Real.pi_lt_d2
  have hg := transportG_ge_on_arc d ξ hd0 hd (by linarith [hξ.1]) (by linarith [hξ.2])
  exact mul_le_mul_of_nonneg_right hg (by linarith)

theorem sixMap_displacement_hi (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (t : ℝ) :
    ∃ j, t + d / 5 ≤ sixMap d j t := by
  obtain ⟨j, m, h1, h2⟩ := exists_fin_six_shift t (π / 2)
  refine ⟨j, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((j : ℕ) : ℝ) * (π / 3) := ⟨_, rfl⟩
  rw [← hc] at h1 h2
  set s := t - c - m * (2 * π) with hs
  have ht : t - c = s + m * (2 * π) := by rw [hs]; ring
  have h := transportF_ge_on_arc d s hd0 hd h1 (by linarith)
  unfold sixMap
  rw [← hc, ht, transportF_add_int_mul]
  linarith

theorem sixMap_displacement_lo (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (j : Fin 6) (t : ℝ) :
    sixMap d j t ≤ t + 3 * d := by
  have h := transportF_le d (t - ((j : ℕ) : ℝ) * (π / 3)) hd0 hd
  unfold sixMap
  linarith

/-- For `0 < d ≤ 1/40` the six transport maps satisfy every hypothesis of `binary_dynamics_false`
other than those on the set: monotone, `3/2`-Lipschitz, slope distortion with `θ = 3 d`, expansion
with `λ = 1 + d / 5` on intervals shorter than `L = 1/10`, displacement `c = d / 5` from below for
some map and `C = 3 d < L` from above for all maps. -/
theorem sixMap_data {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 40) :
    (∀ j, Monotone (sixMap d j)) ∧ (∀ j, LipschitzWith (3 / 2) (sixMap d j)) ∧
      (∀ j u x y v, u ≤ x → x ≤ y → y ≤ v →
        (sixMap d j y - sixMap d j x) * (v - u) ≤
          Real.exp (3 * d * (v - u)) * (sixMap d j v - sixMap d j u) * (y - x)) ∧
      (∀ u v, u < v → v - u < 1 / 10 →
        ∃ j, (1 + d / 5) * (v - u) ≤ sixMap d j v - sixMap d j u) ∧
      (∀ t, ∃ j, t + d / 5 ≤ sixMap d j t) ∧ (∀ j t, sixMap d j t ≤ t + 3 * d) ∧
      0 < d / 5 ∧ 3 * d < 1 / 10 ∧ 1 < 1 + d / 5 :=
  ⟨sixMap_monotone d hd0.le hd, sixMap_lipschitz d hd0.le hd,
    sixMap_distortion d hd0.le hd, sixMap_expansion d hd0.le hd,
    sixMap_displacement_hi d hd0.le hd, sixMap_displacement_lo d hd0.le hd,
    by positivity, by linarith, by linarith⟩

/-- **Lemma 5.5, analytic core with the actual maps.** For `0 < d ≤ 1/40` no measurable set
`A ⊆ ℝ` satisfies the antiperiodicity (5.8) with `κ = π / 3` and is invariant modulo null
sets under the six transport maps. -/
theorem not_exists_sixMap_invariant_antiperiodic {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 40) :
    ¬ ∃ A : Set ℝ, MeasurableSet A ∧ (∀ᵐ t, (t + π / 3 ∈ A ↔ t ∉ A)) ∧
      ∀ j, ∀ᵐ t, (sixMap d j t ∈ A ↔ t ∈ A) := by
  rintro ⟨A, hA, hanti, hinv⟩
  obtain ⟨hmono, hlip, hdist, hexp, hhi, hlo, hc, hCL, hlam⟩ := sixMap_data hd0 hd
  exact binary_dynamics_false (by positivity) hanti hA (sixMap d) (K := 3 / 2) hc hCL
    (by positivity) hlam hmono hlip hdist hexp hinv hhi hlo

/-- **(representation).** With `x = 0`, `y = d`, the direction `s` at `x` and `H(s) = F(s) + 2κ`:
the point `z = e^{is} + e^{iH(s)}` lies on the unit circle about `y`, i.e.
`y + e^{it} = x + e^{is} + e^{iH(s)}` for some `t`, in coordinates. -/
theorem transport_identity (d s : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    (Real.cos s + Real.cos (transportF d s + 2 * (π / 3)) - d) ^ 2 +
      (Real.sin s + Real.sin (transportF d s + 2 * (π / 3))) ^ 2 = 1 := by
  have hP := transportP_ge d s hd0 hd
  have hP' := transportP_le d s hd0 hd
  have hc := Real.cos_le_one s
  have hsc := Real.sin_sq_add_cos_sq s
  have hDn : 0 < 1 - d * Real.cos s := by nlinarith [mul_le_mul_of_nonneg_left hc hd0]
  set ρ := √(transportP d s) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρsq : ρ ^ 2 = 1 - 2 * d * Real.cos s + d ^ 2 := by
    rw [hρ, Real.sq_sqrt (by linarith)]
    rfl
  have hρ1 : ρ ≤ 21 / 20 := sqrt_le_of_le_sq_aux (by norm_num) (by linarith)
  set x := d * Real.sin s / (1 - d * Real.cos s) with hx
  have hPx : transportP d s = (1 + x ^ 2) * (1 - d * Real.cos s) ^ 2 := by
    rw [transportP_eq, hx]
    field_simp
  have hsq1 : √(1 + x ^ 2) * (1 - d * Real.cos s) = ρ := by
    rw [hρ, hPx, Real.sqrt_mul (by positivity), Real.sqrt_sq hDn.le]
  have h1x : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcφ : Real.cos (Real.arctan x) = (1 - d * Real.cos s) / ρ := by
    rw [Real.cos_arctan, ← hsq1]
    field_simp
  have hsφ : Real.sin (Real.arctan x) = d * Real.sin s / ρ := by
    rw [Real.sin_arctan, ← hsq1, hx]
    field_simp
  have hcψ : Real.cos (Real.arccos (ρ / 2)) = ρ / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  set σ := √(1 - (ρ / 2) ^ 2) with hσ
  have hsψ : Real.sin (Real.arccos (ρ / 2)) = σ := Real.sin_arccos _
  have hσsq : σ ^ 2 = 1 - ρ ^ 2 / 4 := by
    rw [hσ, Real.sq_sqrt (by nlinarith)]
    ring
  have hcs : Real.cos (s + Real.arctan x) = (Real.cos s - d) / ρ := by
    rw [Real.cos_add, hcφ, hsφ]
    field_simp
    linear_combination (-d) * hsc
  have hss : Real.sin (s + Real.arctan x) = Real.sin s / ρ := by
    rw [Real.sin_add, hcφ, hsφ]
    field_simp
    ring
  have hH : transportF d s + 2 * (π / 3) = (s + Real.arctan x - Real.arccos (ρ / 2)) + π := by
    unfold transportF
    rw [← hx, ← hρ]
    ring
  set t := σ / ρ with ht
  have hX : Real.cos s + Real.cos (transportF d s + 2 * (π / 3)) - d =
      (Real.cos s - d) / 2 - Real.sin s * t := by
    rw [hH, Real.cos_add_pi, Real.cos_sub, hcs, hss, hcψ, hsψ, ht]
    field_simp
    ring
  have hY : Real.sin s + Real.sin (transportF d s + 2 * (π / 3)) =
      Real.sin s / 2 + (Real.cos s - d) * t := by
    rw [hH, Real.sin_add_pi, Real.sin_sub, hcs, hss, hcψ, hsψ, ht]
    field_simp
    ring
  have E1 : (Real.cos s - d) ^ 2 + Real.sin s ^ 2 = ρ ^ 2 := by
    linear_combination hsc - hρsq
  have E2 : ρ ^ 2 * t ^ 2 = σ ^ 2 := by
    rw [ht]
    field_simp
  rw [hX, hY]
  linear_combination (1 / 4 + t ^ 2) * E1 + E2 + hσsq

end HadwigerNelsonSeven
