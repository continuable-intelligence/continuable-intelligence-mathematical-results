import BorceaDegreeFour.DoubleType

set_option autoImplicit false

/-!
# Rouché at the Newton centre of the J-form, and a split of K4t by `N` against `‖X‖`

The Newton-centre test RN (`jform_of_newton`). For the J-form `A J² + B J - C` (`A = jfA`,
`B = jfB`, `C = jfC`), take the Newton point `J₀ = C/B` (the zero of the linear part) as the
centre and the radius `ρ = N - ‖J₀‖`. The shifted quadratic is `A t² + (2AJ₀ + B) t + AJ₀²`,
and Rouché in degree two (`exists_root_of_rouche_two`) gives a zero `J₀ + t` with
`‖J₀ + t‖ < N` as soon as `‖A‖ ((N‖B‖ - ‖C‖)² + ‖C‖²) < ‖2AC + B²‖ (N‖B‖ - ‖C‖)` and
`‖C‖ < N‖B‖`
(the condition multiplied by `‖B‖²`, free of divisions).

Split of K4t (`k4t_of_ineqI_II`): after GH at `p`, `q`, `s` and the concentrated-triple test,
with `X = p - a`, `u = q - p`, `v = s - p`, `N = ‖u‖ + ‖v‖`:
* `N ≤ ‖X‖`: the Double-type test with the triple built on the larger of `u`, `v`
  (`IneqI`, a statement with no GH condition; proved in `IneqI.lean`, Proposition 11 of the note);
* `‖X‖ < N`: the test RN (`IneqII`).
`IneqI` and `IneqII` are reduction steps, not hypotheses of `main`; `main` uses `IneqI` (proved)
and replaces `IneqII` by `IneqIIp` (`IneqTwo.lean`).
-/

namespace BorceaDegreeFour

open Polynomial

/-- The test RN (Rouché at the Newton centre): if `‖C‖ < N‖B‖` and
`‖A‖((N‖B‖ - ‖C‖)² + ‖C‖²) < ‖2AC + B²‖(N‖B‖ - ‖C‖)`, the quadratic `A J² + B J - C` has a
zero `J` with `‖J‖ ≤ N`. -/
theorem jform_of_newton (A B C : ℂ) (N : ℝ) (h0 : ‖C‖ < N * ‖B‖)
    (h : ‖A‖ * ((N * ‖B‖ - ‖C‖) ^ 2 + ‖C‖ ^ 2) <
      ‖2 * A * C + B ^ 2‖ * (N * ‖B‖ - ‖C‖)) :
    ∃ J : ℂ, A * J ^ 2 + B * J - C = 0 ∧ ‖J‖ ≤ N := by
  have hB : B ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at h0
    linarith [norm_nonneg C]
  have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  set J₀ : ℂ := C / B with hJ₀
  set ρ : ℝ := N - ‖C‖ / ‖B‖ with hρ
  have hρB : ρ * ‖B‖ = N * ‖B‖ - ‖C‖ := by rw [hρ]; field_simp
  have hJ₀n : ‖J₀‖ = ‖C‖ / ‖B‖ := by rw [hJ₀, norm_div]
  have hBJ : B * J₀ = C := by rw [hJ₀]; field_simp
  have e1 : ‖2 * A * J₀ + B‖ * ‖B‖ = ‖2 * A * C + B ^ 2‖ := by
    rw [← norm_mul]
    congr 1
    linear_combination (2 * A) * hBJ
  have e2 : ‖A * J₀ ^ 2‖ * ‖B‖ ^ 2 = ‖A‖ * ‖C‖ ^ 2 := by
    rw [norm_mul, norm_pow, hJ₀n]
    field_simp
  have key : (‖A‖ * ρ ^ 2 + ‖A * J₀ ^ 2‖) * ‖B‖ ^ 2 <
      (‖2 * A * J₀ + B‖ * ρ) * ‖B‖ ^ 2 := by
    have l : (‖A‖ * ρ ^ 2 + ‖A * J₀ ^ 2‖) * ‖B‖ ^ 2 =
        ‖A‖ * ((N * ‖B‖ - ‖C‖) ^ 2 + ‖C‖ ^ 2) := by
      rw [add_mul, e2, ← hρB]; ring
    have r : (‖2 * A * J₀ + B‖ * ρ) * ‖B‖ ^ 2 =
        ‖2 * A * C + B ^ 2‖ * (N * ‖B‖ - ‖C‖) := by
      rw [← e1, ← hρB]; ring
    rw [l, r]
    exact h
  have hR : ‖A‖ * ρ ^ 2 + ‖A * J₀ ^ 2‖ < ‖2 * A * J₀ + B‖ * ρ :=
    lt_of_mul_lt_mul_right key (by positivity)
  obtain ⟨t, ht, htn⟩ := exists_root_of_rouche_two A (2 * A * J₀ + B) (A * J₀ ^ 2) ρ hR
  refine ⟨J₀ + t, ?_, ?_⟩
  · linear_combination ht + hBJ
  · calc ‖J₀ + t‖ ≤ ‖J₀‖ + ‖t‖ := norm_add_le _ _
      _ ≤ N := by rw [hJ₀n]; linarith

/-- The near part of K4t (reduction step, not a hypothesis of `main`): for `‖u‖ ≤ ‖v‖`, outside the
concentrated region (`‖X‖ < 4(‖u‖ + ‖v‖)`) and with `‖u‖ + ‖v‖ ≤ ‖X‖`, the Double-type test with
the triple built on `v` holds. No GH condition. -/
def IneqI : Prop :=
  ∀ X u v : ℂ, ‖u‖ ≤ ‖v‖ → ‖X‖ < 4 * (‖u‖ + ‖v‖) → ‖u‖ + ‖v‖ ≤ ‖X‖ →
    ‖dtP X u v‖ ≤ 3 * (‖X‖ + ‖u‖ + ‖v‖) * ‖dtQ X u v‖

/-- The far part of K4t (reduction step, not a hypothesis of `main`): outside GH and with
`‖X‖ < ‖u‖ + ‖v‖`, the condition of the test RN holds for the J-form. -/
def IneqII : Prop :=
  ∀ X u v : ℂ,
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + u‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + v‖ ^ 2 →
    ‖X‖ < ‖u‖ + ‖v‖ →
    ‖jfC X u v‖ < (‖u‖ + ‖v‖) * ‖jfB X u v‖ ∧
      ‖jfA X u v‖ * (((‖u‖ + ‖v‖) * ‖jfB X u v‖ - ‖jfC X u v‖) ^ 2 + ‖jfC X u v‖ ^ 2) <
        ‖2 * jfA X u v * jfC X u v + jfB X u v ^ 2‖ *
          ((‖u‖ + ‖v‖) * ‖jfB X u v‖ - ‖jfC X u v‖)

/-- Split of K4t: GH at `p`, `q` or `s`, the concentrated-triple test, then `IneqI` (Double-type
test on the larger of `q - p`, `s - p`) when `‖q - p‖ + ‖s - p‖ ≤ ‖a - p‖`, and `IneqII` (the
test RN) otherwise. -/
theorem k4t_of_ineqI_II (hI : IneqI) (hII : IneqII) : K4t := by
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
  have eX : ‖p - a‖ = ‖a - p‖ := norm_sub_rev p a
  by_cases hN : ‖q - p‖ + ‖s - p‖ ≤ ‖a - p‖
  · rcases le_total ‖q - p‖ ‖s - p‖ with huv | hvu
    · have hd := hI (p - a) (q - p) (s - p) huv (by rw [eX]; exact nc) (by rw [eX]; exact hN)
      rw [eX] at hd
      exact exists_critical_of_double_type F hF a p q s hr hd
    · have hd := hI (p - a) (s - p) (q - p) hvu (by rw [eX]; linarith) (by rw [eX]; linarith)
      rw [eX] at hd
      obtain ⟨ζ, hζ, hle⟩ := exists_critical_of_double_type F hF a p s q
        (roots_swap₃₄ F a p q s hr) hd
      exact ⟨ζ, hζ, by linarith⟩
  · push Not at hN
    have eq' : ‖(p - a) + (q - p)‖ = ‖a - q‖ := by
      rw [show (p - a) + (q - p) = q - a by ring, norm_sub_rev]
    have es' : ‖(p - a) + (s - p)‖ = ‖a - s‖ := by
      rw [show (p - a) + (s - p) = s - a by ring, norm_sub_rev]
    obtain ⟨h0, h1⟩ := hII (p - a) (q - p) (s - p) (by rw [eX]; exact gp)
      (by rw [eX, eq']; exact gq) (by rw [eX, es']; exact gs) (by rw [eX]; exact hN)
    obtain ⟨J, hJ, hJN⟩ := jform_of_newton _ _ _ _ h0 h1
    exact exists_critical_of_jform F hF a p q s hr J hJ hJN

end BorceaDegreeFour
