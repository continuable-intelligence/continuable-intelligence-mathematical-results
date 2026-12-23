import BorceaDegreeFour.JForm
import BorceaDegreeFour.Double

set_option autoImplicit false

/-!
# The Double-type apolar triple for K4t (Lemma 10(c) of the note)

The triple of the (1,1,2) stratum (`Double.lean`), moved off the stratum: with `X = p - a`,
`u = q - p`, `v = s - p`, the points `h₁ = a + X/4 + α v`, `h₂ = a + X/4 + ᾱ v` (`α = graceAlpha`,
`α + ᾱ = 1/6`, `αᾱ = 1/16`) lie within `(‖X‖ + ‖v‖)/4` of `a`, and the third point `h₃ = a + k`
is fixed by apolarity, which is linear in `k`:
`apolarForm X (X + u) (X + v) (X/4 + αv) (X/4 + ᾱv) k = k·dtQ/4 - dtP/48` (`apolarForm_dt`) with
`dtP = 27X³ + 57X²u + 27X²v + 70Xuv + Xv² - 7uv² + 9v³`, `dtQ = 9X² + 10Xu + 6Xv + v² + 6uv`.
So `k = dtP/(12 dtQ)`, and `‖dtP‖ ≤ 3T‖dtQ‖` (`T = ‖X‖ + ‖u‖ + ‖v‖`) gives the conclusion of K4t
for any labelled quartic (`exists_critical_of_double_type`): a closed-form test, free of roots.

Partition of K4t (`k4t_of_ineqDT`): GH at `p`, `q` or `s`, the concentrated-triple test, RQ at
the centre of the J-form, the Double-type test with `v = s - p` or with `v = q - p`, or `IneqDT`
(definition, the disjunction of the two Double-type tests on the rest). `IneqDT` is a reduction
step, not a hypothesis of `main`, and `main` does not use it.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Numerator of the third point of the Double-type triple (`k = dtP/(12 dtQ)`). -/
def dtP (X u v : ℂ) : ℂ :=
  27 * X ^ 3 + 57 * X ^ 2 * u + 27 * X ^ 2 * v + 70 * X * (u * v) + X * v ^ 2 - 7 * (u * v ^ 2)
    + 9 * v ^ 3

/-- Denominator of the third point of the Double-type triple. -/
def dtQ (X u v : ℂ) : ℂ := 9 * X ^ 2 + 10 * X * u + 6 * X * v + v ^ 2 + 6 * (u * v)

/-- Apolarity of the Double-type triple is linear in the third point. -/
lemma apolarForm_dt (X u v k : ℂ) :
    apolarForm X (X + u) (X + v) (X / 4 + graceAlpha * v) (X / 4 + graceBeta * v) k =
      k * dtQ X u v / 4 - dtP X u v / 48 := by
  unfold apolarForm dtP dtQ
  linear_combination
    ((X * v / 4) * (12 * k - 3 * (3 * X + u + v)) +
      v * (2 * (X * (X + u) + X * (X + v) + (X + u) * (X + v)) - 3 * (3 * X + u + v) * k)) *
        grace_sum +
    (v ^ 2 * (12 * k - 3 * (3 * X + u + v))) * grace_prod

/-- Satisfiability witness: at the (1,3) equality object (`X = 1`, `u = v = 0`) the third point
is `27/108 = 1/4`, the critical point. -/
lemma dt_equality : dtP 1 0 0 / (12 * dtQ 1 0 0) = 1 / 4 := by
  unfold dtP dtQ; norm_num

/-- The Double-type test (Lemma 10(c) of the note): if `‖dtP‖ ≤ 3T‖dtQ‖` (`X = p - a`,
`u = q - p`, `v = s - p`, `T = ‖a - p‖ + ‖q - p‖ + ‖s - p‖`), some critical point `ζ` has
`4‖a - ζ‖ ≤ T`. -/
theorem exists_critical_of_double_type (F : ℂ[X]) (hF : F.natDegree = 4) (a p q s : ℂ)
    (hr : F.roots = a ::ₘ p ::ₘ q ::ₘ {s})
    (h : ‖dtP (p - a) (q - p) (s - p)‖ ≤
      3 * (‖a - p‖ + ‖q - p‖ + ‖s - p‖) * ‖dtQ (p - a) (q - p) (s - p)‖) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by
  set T := ‖a - p‖ + ‖q - p‖ + ‖s - p‖ with hT
  set X := p - a with hX
  set u := q - p with hu
  set v := s - p with hv
  set P := dtP X u v with hP
  set Q := dtQ X u v with hQ
  set k : ℂ := P / (12 * Q) with hk
  have hXn : ‖X‖ = ‖a - p‖ := norm_sub_rev p a
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  -- the third point
  have hkT : ‖k‖ ≤ T / 4 := by
    rcases eq_or_ne Q 0 with hQ0 | hQ0
    · rw [hk, hQ0, mul_zero, div_zero, norm_zero]; positivity
    · have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
      rw [hk, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
      nlinarith
  have hkey : k * Q / 4 - P / 48 = 0 := by
    rcases eq_or_ne Q 0 with hQ0 | hQ0
    · have hP0 : P = 0 := by
        rw [hQ0, norm_zero, mul_zero] at h
        exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      rw [hP0, hQ0]; ring
    · rw [hk]; field_simp; ring
  have hΦ : apolarForm (p - a) (q - a) (s - a) ((a + (X / 4 + graceAlpha * v)) - a)
      ((a + (X / 4 + graceBeta * v)) - a) ((a + k) - a) = 0 := by
    simp only [add_sub_cancel_left]
    rw [show q - a = X + u by rw [hX, hu]; ring, show s - a = X + v by rw [hX, hv]; ring,
      apolarForm_dt]
    exact hkey
  have n₁ : ∀ β : ℂ, ‖β‖ ≤ 1 / 4 → ‖(a + (X / 4 + β * v)) - a‖ ≤ T / 4 := by
    intro β hβ
    rw [add_sub_cancel_left]
    calc ‖X / 4 + β * v‖ ≤ ‖X / 4‖ + ‖β * v‖ := norm_add_le _ _
      _ ≤ ‖X‖ / 4 + ‖v‖ / 4 := by
          rw [norm_div, Complex.norm_ofNat, norm_mul]
          nlinarith [norm_nonneg β]
      _ ≤ T / 4 := by rw [hXn, hT]; linarith
  have n₃ : ‖(a + k) - a‖ ≤ T / 4 := by rw [add_sub_cancel_left]; exact hkT
  obtain ⟨ζ, hζ, hle⟩ := critical_of_apolar F hF a p q s hr (T / 4) _ _ _ hΦ
    (n₁ _ norm_graceAlpha) (n₁ _ norm_graceBeta) n₃
  exact ⟨ζ, hζ, by linarith⟩

/-- A remaining formula of K4t after the Double-type test (reduction step, not a hypothesis of
`main`): on the domain of `IneqJ` (outside GH, the concentrated region and RQ at the centre), one
of the two Double-type tests holds: `‖dtP X u v‖ ≤ 3T‖dtQ X u v‖` or
`‖dtP X v u‖ ≤ 3T‖dtQ X v u‖`. -/
def IneqDT : Prop :=
  ∀ X u v : ℂ,
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + u‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + v‖ ^ 2 →
    ‖X‖ < 4 * (‖u‖ + ‖v‖) →
    ‖jfB X u v‖ * (‖u‖ + ‖v‖) ≤ ‖jfA X u v‖ * (‖u‖ + ‖v‖) ^ 2 + ‖jfC X u v‖ →
    ‖dtP X u v‖ ≤ 3 * (‖X‖ + ‖u‖ + ‖v‖) * ‖dtQ X u v‖ ∨
      ‖dtP X v u‖ ≤ 3 * (‖X‖ + ‖u‖ + ‖v‖) * ‖dtQ X v u‖

/-- Partition of K4t by GH, the concentrated-triple test, RQ at the centre and the two Double-type
tests (`IneqDT` on the rest). -/
theorem k4t_of_ineqDT (h : IneqDT) : K4t := by
  intro F hF a p q s hr _ _ _ _ _ _ _ _ _ _ _ _ _ _
  set T := ‖a - p‖ + ‖q - p‖ + ‖s - p‖ with hT
  by_cases gp : 8 * ‖a - p‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr p (Or.inl rfl) gp
  by_cases gq : 8 * ‖a - q‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr q (Or.inr (Or.inl rfl)) gq
  by_cases gs : 8 * ‖a - s‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr s (Or.inr (Or.inr rfl)) gs
  by_cases nc : 4 * (‖q - p‖ + ‖s - p‖) ≤ ‖a - p‖
  · exact exists_critical_of_near_cluster F hF a p q s hr nc
  push Not at gp gq gs nc
  by_cases rq : ‖jfA (p - a) (q - p) (s - p)‖ * (‖q - p‖ + ‖s - p‖) ^ 2 +
      ‖jfC (p - a) (q - p) (s - p)‖ < ‖jfB (p - a) (q - p) (s - p)‖ * (‖q - p‖ + ‖s - p‖)
  · obtain ⟨J, hJ, hJN⟩ := jform_of_rq _ _ _ rq
    exact exists_critical_of_jform F hF a p q s hr J hJ hJN
  push Not at rq
  have eX : ‖p - a‖ = ‖a - p‖ := norm_sub_rev p a
  have eq' : ‖(p - a) + (q - p)‖ = ‖a - q‖ := by
    rw [show (p - a) + (q - p) = q - a by ring, norm_sub_rev]
  have es' : ‖(p - a) + (s - p)‖ = ‖a - s‖ := by
    rw [show (p - a) + (s - p) = s - a by ring, norm_sub_rev]
  rcases h (p - a) (q - p) (s - p) (by rw [eX]; exact gp)
    (by rw [eX, eq']; exact gq) (by rw [eX, es']; exact gs) (by rw [eX]; exact nc) rq with
    hd | hd
  · rw [eX] at hd
    exact exists_critical_of_double_type F hF a p q s hr hd
  · rw [eX] at hd
    have hd' : ‖dtP (p - a) (s - p) (q - p)‖ ≤
        3 * (‖a - p‖ + ‖s - p‖ + ‖q - p‖) * ‖dtQ (p - a) (s - p) (q - p)‖ := by
      have e : ‖a - p‖ + ‖s - p‖ + ‖q - p‖ = ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by ring
      rw [e]; exact hd
    obtain ⟨ζ, hζ, hle⟩ := exists_critical_of_double_type F hF a p s q
      (roots_swap₃₄ F a p q s hr) hd'
    exact ⟨ζ, hζ, by linarith⟩

end BorceaDegreeFour
