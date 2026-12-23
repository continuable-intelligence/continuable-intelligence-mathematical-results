import TridiscTetrablockParrott.Tridisc.YesSlice
import TridiscTetrablockParrott.Tridisc.YesSchur
import TridiscTetrablockParrott.Tridisc.YesOuter

/-!
# Weighted Taylor coefficients of a rational slice

For a polynomial `F ∈ ℂ[s₁, s₂, s₃]` and a point `s`, the slice `ζ ↦ F(ζ s₁, ζ² s₂, ζ³ s₃)` is a
polynomial in `ζ` whose coefficient of `ζᵏ` collects the monomials of weighted degree
`a + 2b + 3c = k` (`wdeg`). Up to `k = 3` these are seven monomials, so
`F(ζ · s) = F₀ + ζ (F₁₀₀ s₁ + ζ ((F₀₁₀ s₂ + F₂₀₀ s₁²) +`
`ζ ((F₀₀₁ s₃ + F₁₁₀ s₁ s₂ + F₃₀₀ s₁³) + ζ ρ(ζ))))` with `ρ` a polynomial
(`eval_wact_expand`; the remainder `F − trunc3 F` has only monomials of weighted degree at least
four,
`coeff_sub_trunc3`).

For a quotient `P / Q` with `P(0) = 0`, `Q(0) ≠ 0` the three Taylor coefficients of the slice are
`h₁ = t₁ s₁`, `h₂ = t₂ s₂ + b s₁²`, `h₃ = t₃ s₃ + c s₁ s₂ + d s₁³` with
`t_j = ∂_j P(0) / Q(0)` and `b, c, d` (`slB`, `slC`, `slD`) built from the coefficients of `P` and
`Q` of weighted degree at most three only, the same for every `s` (`quot_expand`,
`slice_schurCoeff`). With `schur_three` this gives the slice condition `SchurCoeff` at every point
of `Γ₃` (`slice_schurCoeff`) and, at `π₃(1, 1, p)`, the condition `CurveCond` of `star`
(`curveCond_of_bound`).
-/

set_option autoImplicit false

open MvPolynomial Metric Set
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.Tridisc

/-- The multi-index `(a, b, c)`, i.e. the monomial `s₁ᵃ s₂ᵇ s₃ᶜ`. -/
noncomputable def mi (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

theorem mi_apply (a b c : ℕ) (i : Fin 3) : mi a b c i = ![a, b, c] i := by simp [mi]

theorem mi_inj {a b c a' b' c' : ℕ} : mi a b c = mi a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp only [mi_apply] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem eq_mi (d : Fin 3 →₀ ℕ) : d = mi (d 0) (d 1) (d 2) := by
  ext i
  fin_cases i <;> simp [mi_apply]

/-- The coefficient of `s₁ᵃ s₂ᵇ s₃ᶜ`. -/
noncomputable def cf (F : MvPolynomial (Fin 3) ℂ) (a b c : ℕ) : ℂ := F.coeff (mi a b c)

/-- The weighted degree `a + 2b + 3c`. -/
def wdeg (d : Fin 3 →₀ ℕ) : ℕ := d 0 + 2 * d 1 + 3 * d 2

/-- The value of a monomial along the weighted circle action. -/
theorem eval_wact_monomial (ζ : ℂ) (s : Fin 3 → ℂ) (d : Fin 3 →₀ ℕ) (r : ℂ) :
    eval (wact ζ s) (monomial d r) =
      r * (ζ ^ wdeg d * (s 0 ^ d 0 * s 1 ^ d 1 * s 2 ^ d 2)) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  simp only [wact, wdeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_pow, pow_add, pow_mul]
  ring

/-- The part of weighted degree at most three. -/
noncomputable def trunc3 (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  monomial (mi 0 0 0) (cf F 0 0 0) + monomial (mi 1 0 0) (cf F 1 0 0) +
    monomial (mi 0 1 0) (cf F 0 1 0) + monomial (mi 2 0 0) (cf F 2 0 0) +
    monomial (mi 0 0 1) (cf F 0 0 1) + monomial (mi 1 1 0) (cf F 1 1 0) +
    monomial (mi 3 0 0) (cf F 3 0 0)

/-- The monomials of weighted degree at most three are the seven of `trunc3`. -/
theorem wdeg_le_three {d : Fin 3 →₀ ℕ} (h : wdeg d ≤ 3) :
    d = mi 0 0 0 ∨ d = mi 1 0 0 ∨ d = mi 0 1 0 ∨ d = mi 2 0 0 ∨ d = mi 0 0 1 ∨
      d = mi 1 1 0 ∨ d = mi 3 0 0 := by
  rw [eq_mi d]
  simp only [mi_inj]
  unfold wdeg at h
  omega

/-- The remainder `F − trunc3 F` has no monomial of weighted degree at most three. -/
theorem coeff_sub_trunc3 (F : MvPolynomial (Fin 3) ℂ) {d : Fin 3 →₀ ℕ} (h : wdeg d ≤ 3) :
    coeff d (F - trunc3 F) = 0 := by
  rcases wdeg_le_three h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [trunc3, coeff_monomial, mi_inj, cf]

/-- **Weighted Taylor expansion of a slice.** -/
theorem eval_wact_expand (F : MvPolynomial (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    ∃ ρ : ℂ → ℂ, Differentiable ℂ ρ ∧ ∀ ζ : ℂ, eval (wact ζ s) F =
      cf F 0 0 0 + ζ * (cf F 1 0 0 * s 0 + ζ * ((cf F 0 1 0 * s 1 + cf F 2 0 0 * s 0 ^ 2) +
        ζ * ((cf F 0 0 1 * s 2 + cf F 1 1 0 * (s 0 * s 1) + cf F 3 0 0 * s 0 ^ 3) +
          ζ * ρ ζ))) := by
  set E := F - trunc3 F with hE
  refine ⟨fun ζ => ∑ d ∈ E.support,
      coeff d E * (s 0 ^ d 0 * s 1 ^ d 1 * s 2 ^ d 2) * ζ ^ (wdeg d - 4), ?_, fun ζ => ?_⟩
  · exact Differentiable.fun_sum fun d _ => (differentiable_pow _).const_mul _
  · have hF : F = trunc3 F + E := by rw [hE]; ring
    have hEv : eval (wact ζ s) E = ζ ^ 4 * ∑ d ∈ E.support,
        coeff d E * (s 0 ^ d 0 * s 1 ^ d 1 * s 2 ^ d 2) * ζ ^ (wdeg d - 4) := by
      rw [eval_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have h4 : 4 ≤ wdeg d := by
        by_contra hlt
        exact (mem_support_iff.1 hd) (coeff_sub_trunc3 F (by omega))
      have hp : ∏ i, wact ζ s i ^ d i = ζ ^ wdeg d * (s 0 ^ d 0 * s 1 ^ d 1 * s 2 ^ d 2) := by
        have := eval_wact_monomial ζ s d 1
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), one_mul] at this
        rw [this, one_mul]
      rw [hp, show wdeg d = 4 + (wdeg d - 4) by omega, pow_add, Nat.add_sub_cancel_left]
      ring
    conv_lhs => rw [hF]
    rw [map_add, hEv]
    simp only [trunc3, map_add, eval_wact_monomial, wdeg, mi_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-! ## The quotient -/

/-- **Taylor coefficients of a quotient.** If `N(ζ) = ζ(π₁ + ζ(π₂ + ζ(π₃ + ζ ρ_N)))` and
`D(ζ) = κ₀ + ζ(κ₁ + ζ(κ₂ + ζ(κ₃ + ζ ρ_D)))` with `D ≠ 0` on the disc, then
`N / D = ζ(h₁ + ζ(h₂ + ζ φ₃))` with `h₁ = π₁/κ₀`, `h₂ = (π₂ − h₁κ₁)/κ₀`, `φ₃` analytic and
`φ₃(0) = (π₃ − h₁κ₂ − h₂κ₁)/κ₀`. -/
theorem quot_expand {π₁ π₂ π₃ κ₀ κ₁ κ₂ κ₃ : ℂ} {ρN ρD : ℂ → ℂ} (hρN : Differentiable ℂ ρN)
    (hρD : Differentiable ℂ ρD) (hκ : κ₀ ≠ 0)
    (hD : ∀ ζ ∈ ball (0 : ℂ) 1, κ₀ + ζ * (κ₁ + ζ * (κ₂ + ζ * (κ₃ + ζ * ρD ζ))) ≠ 0) :
    ∃ φ₃ : ℂ → ℂ, DifferentiableOn ℂ φ₃ (ball 0 1) ∧
      φ₃ 0 = (π₃ - π₁ / κ₀ * κ₂ - (π₂ - π₁ / κ₀ * κ₁) / κ₀ * κ₁) / κ₀ ∧
      ∀ ζ ∈ ball (0 : ℂ) 1,
        ζ * (π₁ + ζ * (π₂ + ζ * (π₃ + ζ * ρN ζ))) /
            (κ₀ + ζ * (κ₁ + ζ * (κ₂ + ζ * (κ₃ + ζ * ρD ζ)))) =
          ζ * (π₁ / κ₀ + ζ * ((π₂ - π₁ / κ₀ * κ₁) / κ₀ + ζ * φ₃ ζ)) := by
  set h₁ := π₁ / κ₀ with hh₁
  set h₂ := (π₂ - h₁ * κ₁) / κ₀ with hh₂
  set h₃ := (π₃ - h₁ * κ₂ - h₂ * κ₁) / κ₀ with hh₃
  set Dz : ℂ → ℂ := fun ζ => κ₀ + ζ * (κ₁ + ζ * (κ₂ + ζ * (κ₃ + ζ * ρD ζ))) with hDz
  set Nz : ℂ → ℂ := fun ζ => κ₀ * h₃ +
    ζ * (ρN ζ - h₁ * κ₃ - h₂ * κ₂ - h₂ * κ₃ * ζ - (h₁ + h₂ * ζ) * ζ * ρD ζ) with hNz
  refine ⟨fun ζ => Nz ζ / Dz ζ, ?_, ?_, fun ζ hζ => ?_⟩
  · refine DifferentiableOn.div ?_ ?_ hD
    · exact (Differentiable.differentiableOn (by fun_prop))
    · exact (Differentiable.differentiableOn (by fun_prop))
  · simp only [hNz, hDz, zero_mul, add_zero]
    field_simp
  · have hDζ : Dz ζ ≠ 0 := hD ζ hζ
    change _ / Dz ζ = ζ * (h₁ + ζ * (h₂ + ζ * (Nz ζ / Dz ζ)))
    rw [div_eq_iff hDζ]
    simp only [hNz, hDz, hh₃, hh₂, hh₁] at hDζ ⊢
    field_simp
    ring

/-! ## The slice coefficients of a quotient -/

/-- `t_j = P_{e_j} / Q₀`. -/
noncomputable def slT (P Q : MvPolynomial (Fin 3) ℂ) : Fin 3 → ℂ :=
  ![cf P 1 0 0 / cf Q 0 0 0, cf P 0 1 0 / cf Q 0 0 0, cf P 0 0 1 / cf Q 0 0 0]

/-- The coefficient `b` of `s₁²` in `h₂`. -/
noncomputable def slB (P Q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  (cf P 2 0 0 - slT P Q 0 * cf Q 1 0 0) / cf Q 0 0 0

/-- The coefficient `c` of `s₁ s₂` in `h₃`. -/
noncomputable def slC (P Q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  (cf P 1 1 0 - slT P Q 0 * cf Q 0 1 0 - slT P Q 1 * cf Q 1 0 0) / cf Q 0 0 0

/-- The coefficient `d` of `s₁³` in `h₃`. -/
noncomputable def slD (P Q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  (cf P 3 0 0 - slT P Q 0 * cf Q 2 0 0 - slB P Q * cf Q 1 0 0) / cf Q 0 0 0

/-- **Lemma 7 (b) of the note.** If `P(0) = 0`, `Q(0) ≠ 0`, and along the slice through `s` the
quotient `P / Q` is defined and bounded by one on the open disc, then the three Taylor coefficients
of the slice satisfy the Schur conditions; they are `t₁ s₁`, `t₂ s₂ + b s₁²`,
`t₃ s₃ + c s₁ s₂ + d s₁³` with `t, b, c, d` independent of `s`. -/
theorem slice_schurCoeff {P Q : MvPolynomial (Fin 3) ℂ} (hP0 : cf P 0 0 0 = 0)
    (hQ0 : cf Q 0 0 0 ≠ 0) {s : Fin 3 → ℂ}
    (hQ : ∀ ζ ∈ ball (0 : ℂ) 1, eval (wact ζ s) Q ≠ 0)
    (hb : ∀ ζ ∈ ball (0 : ℂ) 1, ‖eval (wact ζ s) P / eval (wact ζ s) Q‖ ≤ 1) :
    SchurCoeff (slT P Q 0 * s 0) (slT P Q 1 * s 1 + slB P Q * s 0 ^ 2)
      (slT P Q 2 * s 2 + slC P Q * (s 0 * s 1) + slD P Q * s 0 ^ 3) := by
  obtain ⟨ρP, hρP, hPe⟩ := eval_wact_expand P s
  obtain ⟨ρQ, hρQ, hQe⟩ := eval_wact_expand Q s
  have hQ' : ∀ ζ ∈ ball (0 : ℂ) 1, cf Q 0 0 0 + ζ * (cf Q 1 0 0 * s 0 + ζ *
      ((cf Q 0 1 0 * s 1 + cf Q 2 0 0 * s 0 ^ 2) + ζ * ((cf Q 0 0 1 * s 2 +
        cf Q 1 1 0 * (s 0 * s 1) + cf Q 3 0 0 * s 0 ^ 3) + ζ * ρQ ζ))) ≠ 0 := by
    intro ζ hζ
    rw [← hQe]
    exact hQ ζ hζ
  obtain ⟨φ₃, hφ, hφ0, hφe⟩ := quot_expand (π₁ := cf P 1 0 0 * s 0)
    (π₂ := cf P 0 1 0 * s 1 + cf P 2 0 0 * s 0 ^ 2)
    (π₃ := cf P 0 0 1 * s 2 + cf P 1 1 0 * (s 0 * s 1) + cf P 3 0 0 * s 0 ^ 3) hρP hρQ hQ0 hQ'
  have hs := schur_three hφ (fun ζ hζ => by
    rw [← hφe ζ hζ]
    have e := hb ζ hζ
    rw [hPe ζ, hQe ζ, hP0, zero_add] at e
    exact e)
  have e1 : cf P 1 0 0 * s 0 / cf Q 0 0 0 = slT P Q 0 * s 0 := by
    simp only [slT, Matrix.cons_val_zero]; field_simp
  have e2 : (cf P 0 1 0 * s 1 + cf P 2 0 0 * s 0 ^ 2 -
      cf P 1 0 0 * s 0 / cf Q 0 0 0 * (cf Q 1 0 0 * s 0)) / cf Q 0 0 0 =
      slT P Q 1 * s 1 + slB P Q * s 0 ^ 2 := by
    simp only [slT, slB, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [hφ0] at hs
  have e3 : (cf P 0 0 1 * s 2 + cf P 1 1 0 * (s 0 * s 1) + cf P 3 0 0 * s 0 ^ 3 -
      cf P 1 0 0 * s 0 / cf Q 0 0 0 * (cf Q 0 1 0 * s 1 + cf Q 2 0 0 * s 0 ^ 2) -
      (cf P 0 1 0 * s 1 + cf P 2 0 0 * s 0 ^ 2 -
        cf P 1 0 0 * s 0 / cf Q 0 0 0 * (cf Q 1 0 0 * s 0)) / cf Q 0 0 0 *
        (cf Q 1 0 0 * s 0)) / cf Q 0 0 0 =
      slT P Q 2 * s 2 + slC P Q * (s 0 * s 1) + slD P Q * s 0 ^ 3 := by
    simp only [slT, slB, slC, slD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [e3, e2, e1] at hs
  exact hs

end TridiscTetrablockParrott.Tridisc
