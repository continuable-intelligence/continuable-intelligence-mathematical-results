import TridiscTetrablockParrott.GammaN.Basic
import TridiscTetrablockParrott.Tridisc.YesTaylor

/-!
# Weighted slices of `Γ_n` and their order-two Schur condition

For `F ∈ ℂ[s₁, …, s_n]` and a point `s`, the slice `ζ ↦ F(ζ · s)` is the polynomial
`slPoly F s = F(C(s₁) X, C(s₂) X², …, C(s_n) Xⁿ)` (`eval_slPoly`), whose coefficient of `X^k` is the
sum of `F_d s^d` over the monomials `d` of weighted degree `∑ (j + 1) d_j = k` (`coeff_slPoly`).
With `n = m + 2` the monomials of weighted degree one and two are `s₁` and `s₁², s₂`
(`wdegN_eq_one`, `wdegN_eq_two`), so for a quotient `P / Q` with `P(0) = 0 ≠ Q(0)` the slice is
`ζ (h₁ + ζ (h₂ + ζ φ₃))` with `h₁ = t₁ s₁`, `h₂ = t₂ s₂ + b s₁²` (`t_j = P_{e_j}/Q₀`, `tN`; `b`,
`bN`, independent of `s`), and the order-two Schur condition `|h₂| ≤ 1 − |h₁|²` holds whenever the
slice is defined and bounded by one on the disc (`slice_schur2`, from `quot_expand` and
`schur_three`).
-/

set_option autoImplicit false

open MvPolynomial Metric

namespace TridiscTetrablockParrott.GammaN

/-- The weighted degree `∑ (j + 1) d_j`. -/
def wdegN {k : ℕ} (d : Fin k →₀ ℕ) : ℕ := ∑ j, (j.val + 1) * d j

/-- The slice polynomial `F(C(s₁) X, C(s₂) X², …)`. -/
noncomputable def slPoly {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) : Polynomial ℂ :=
  aeval (fun j => Polynomial.C (s j) * Polynomial.X ^ (j.val + 1)) F

theorem eval_slPoly {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) (ζ : ℂ) :
    (slPoly F s).eval ζ = eval (wactN ζ s) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [slPoly]
  | add p q hp hq =>
    simp only [slPoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [slPoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, eval_X, wactN] at hp ⊢
    rw [hp]
    ring

theorem prod_slice_monomial {k : ℕ} (s : Fin k → ℂ) (d : Fin k →₀ ℕ) :
    ∏ j, (Polynomial.C (s j) * Polynomial.X ^ (j.val + 1)) ^ d j =
      Polynomial.C (∏ j, s j ^ d j) * Polynomial.X ^ wdegN d := by
  simp only [mul_pow, Finset.prod_mul_distrib]
  congr 1
  · rw [map_prod]
    simp only [map_pow]
  · rw [wdegN, ← Finset.prod_pow_eq_pow_sum]
    simp only [← pow_mul]

theorem slPoly_eq_sum {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) :
    slPoly F s = ∑ d ∈ F.support,
      Polynomial.C (coeff d F * ∏ j, s j ^ d j) * Polynomial.X ^ wdegN d := by
  rw [slPoly, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [prod_slice_monomial, Polynomial.algebraMap_eq, map_mul, mul_assoc]

/-- The coefficient of `X^k` of a slice. -/
theorem coeff_slPoly {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) (n : ℕ) :
    (slPoly F s).coeff n =
      ∑ d ∈ F.support, if n = wdegN d then coeff d F * ∏ j, s j ^ d j else 0 := by
  rw [slPoly_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]

theorem coeff_slPoly_of_unique {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) (n : ℕ)
    (d₀ : Fin k →₀ ℕ) (h₀ : wdegN d₀ = n) (hu : ∀ d, wdegN d = n → d = d₀) :
    (slPoly F s).coeff n = coeff d₀ F * ∏ j, s j ^ d₀ j := by
  rw [coeff_slPoly, Finset.sum_eq_single d₀]
  · rw [if_pos h₀.symm]
  · intro d _ hd
    rw [if_neg]
    intro h
    exact hd (hu d h.symm)
  · intro hd
    rw [notMem_support_iff.1 hd, zero_mul, ite_self]

theorem coeff_slPoly_of_pair {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) (n : ℕ)
    (d₁ d₂ : Fin k →₀ ℕ) (hne : d₁ ≠ d₂) (h₁ : wdegN d₁ = n) (h₂ : wdegN d₂ = n)
    (hu : ∀ d, wdegN d = n → d = d₁ ∨ d = d₂) :
    (slPoly F s).coeff n = coeff d₁ F * ∏ j, s j ^ d₁ j + coeff d₂ F * ∏ j, s j ^ d₂ j := by
  rw [coeff_slPoly, Finset.sum_eq_add d₁ d₂ hne]
  · rw [if_pos h₁.symm, if_pos h₂.symm]
  · intro d _ hd
    rw [if_neg]
    intro h
    rcases hu d h.symm with e | e
    · exact hd.1 e
    · exact hd.2 e
  · intro hd
    rw [notMem_support_iff.1 hd, zero_mul, ite_self]
  · intro hd
    rw [notMem_support_iff.1 hd, zero_mul, ite_self]

theorem wdegN_single {k : ℕ} (j : Fin k) (a : ℕ) :
    wdegN (Finsupp.single j a) = (j.val + 1) * a := by
  simp [wdegN, Finsupp.single_apply]

theorem wdegN_add {k : ℕ} (d e : Fin k →₀ ℕ) : wdegN (d + e) = wdegN d + wdegN e := by
  simp [wdegN, mul_add, Finset.sum_add_distrib]

theorem prod_pow_single {k : ℕ} (s : Fin k → ℂ) (j : Fin k) (a : ℕ) :
    ∏ i, s i ^ (Finsupp.single j a) i = s j ^ a := by
  simp [Finsupp.single_apply]

/-- The constant coefficient of a slice is `F(0)`. -/
theorem coeff_slPoly_zero {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (s : Fin k → ℂ) :
    (slPoly F s).coeff 0 = coeff 0 F := by
  rw [coeff_slPoly_of_unique F s 0 0 (by simp [wdegN]) fun d h => ?_]
  · simp
  · ext j
    have hj := (Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ _)
    rw [Finsupp.zero_apply]
    exact (Nat.mul_eq_zero.1 hj).resolve_left (Nat.succ_ne_zero _)

/-- Above weighted degree two only `s₁` and `s₂` are left. -/
theorem tail_zero {m : ℕ} {d : Fin (m + 2) →₀ ℕ} (h : wdegN d ≤ 2) (j : Fin m) :
    d j.succ.succ = 0 := by
  have hle : (j.succ.succ.val + 1) * d j.succ.succ ≤ wdegN d :=
    Finset.single_le_sum (f := fun i : Fin (m + 2) => (i.val + 1) * d i)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [Fin.val_succ, Fin.val_succ] at hle
  by_contra hne
  have h1 : 1 ≤ d j.succ.succ := Nat.one_le_iff_ne_zero.2 hne
  nlinarith

theorem eq_of_tail {m : ℕ} {d : Fin (m + 2) →₀ ℕ} (h : ∀ j : Fin m, d j.succ.succ = 0) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have h1 : (1 : Fin (m + 2)) ≠ j.succ.succ := by
        rw [← Fin.succ_zero_eq_one]
        exact fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e).symm
      simp [h1, h j]

theorem wdegN_low {m : ℕ} {d : Fin (m + 2) →₀ ℕ} (h : wdegN d ≤ 2) :
    wdegN d = d 0 + 2 * d 1 := by
  have e := eq_of_tail (tail_zero h)
  conv_lhs => rw [e]
  rw [wdegN_add, wdegN_single, wdegN_single]
  simp only [Fin.val_zero, Fin.val_one]
  ring

/-- The only monomial of weighted degree one is `s₁`. -/
theorem wdegN_eq_one {m : ℕ} {d : Fin (m + 2) →₀ ℕ} (h : wdegN d = 1) :
    d = Finsupp.single 0 1 := by
  have e := eq_of_tail (tail_zero (d := d) (by omega))
  have hl := wdegN_low (d := d) (by omega)
  have h0 : d 0 = 1 := by omega
  have h1 : d 1 = 0 := by omega
  rw [e, h0, h1, Finsupp.single_zero, add_zero]

/-- The monomials of weighted degree two are `s₁²` and `s₂`. -/
theorem wdegN_eq_two {m : ℕ} {d : Fin (m + 2) →₀ ℕ} (h : wdegN d = 2) :
    d = Finsupp.single 0 2 ∨ d = Finsupp.single 1 1 := by
  have e := eq_of_tail (tail_zero (d := d) (by omega))
  have hl := wdegN_low (d := d) (by omega)
  rcases (by omega : (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    rw [e, h0, h1, Finsupp.single_zero, add_zero]
  · right
    rw [e, h0, h1, Finsupp.single_zero, zero_add]

theorem coeff_slPoly_one {m : ℕ} (F : MvPolynomial (Fin (m + 2)) ℂ) (s : Fin (m + 2) → ℂ) :
    (slPoly F s).coeff 1 = coeff (Finsupp.single 0 1) F * s 0 := by
  rw [coeff_slPoly_of_unique F s 1 (Finsupp.single 0 1) (by simp [wdegN_single])
    fun d h => wdegN_eq_one h, prod_pow_single, pow_one]

theorem coeff_slPoly_two {m : ℕ} (F : MvPolynomial (Fin (m + 2)) ℂ) (s : Fin (m + 2) → ℂ) :
    (slPoly F s).coeff 2 =
      coeff (Finsupp.single 0 2) F * s 0 ^ 2 + coeff (Finsupp.single 1 1) F * s 1 := by
  have hne : (Finsupp.single 0 2 : Fin (m + 2) →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp at this
  rw [coeff_slPoly_of_pair F s 2 _ _ hne (by simp [wdegN_single]) (by simp [wdegN_single])
    fun d h => wdegN_eq_two h, prod_pow_single, prod_pow_single, pow_one]

/-! ## The Taylor form of a polynomial -/

theorem poly_expand (f : Polynomial ℂ) (ζ : ℂ) :
    f.eval ζ = f.coeff 0 + ζ * (f.coeff 1 + ζ * (f.coeff 2 + ζ * (f.coeff 3 +
      ζ * f.divX.divX.divX.divX.eval ζ))) := by
  have key : ∀ g : Polynomial ℂ, g.eval ζ = g.coeff 0 + ζ * g.divX.eval ζ := fun g => by
    conv_lhs => rw [← Polynomial.divX_mul_X_add g]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [key f, key f.divX, key f.divX.divX, key f.divX.divX.divX]
  simp only [Polynomial.coeff_divX]

/-! ## The slice condition of a quotient -/

/-- `t_j = P_{e_j} / Q₀`. -/
noncomputable def tN {k : ℕ} (P Q : MvPolynomial (Fin k) ℂ) (j : Fin k) : ℂ :=
  coeff (Finsupp.single j 1) P / coeff 0 Q

/-- The coefficient `b` of `s₁²` in `h₂`. -/
noncomputable def bN {m : ℕ} (P Q : MvPolynomial (Fin (m + 2)) ℂ) : ℂ :=
  (coeff (Finsupp.single 0 2) P - tN P Q 0 * coeff (Finsupp.single 0 1) Q) / coeff 0 Q

/-- **The order-two Schur condition of a weighted slice.** If `P(0) = 0 ≠ Q(0)` and the slice of `P / Q` through `s` is defined and bounded
by one on the open disc, then `|t₂ s₂ + b s₁²| ≤ 1 − |t₁ s₁|²`. -/
theorem slice_schur2 {m : ℕ} {P Q : MvPolynomial (Fin (m + 2)) ℂ} (hP0 : coeff 0 P = 0)
    (hQ0 : coeff 0 Q ≠ 0) {s : Fin (m + 2) → ℂ}
    (hQ : ∀ ζ ∈ ball (0 : ℂ) 1, eval (wactN ζ s) Q ≠ 0)
    (hb : ∀ ζ ∈ ball (0 : ℂ) 1, ‖eval (wactN ζ s) P / eval (wactN ζ s) Q‖ ≤ 1) :
    ‖tN P Q 1 * s 1 + bN P Q * s 0 ^ 2‖ ≤ 1 - ‖tN P Q 0 * s 0‖ ^ 2 := by
  have c0P : (slPoly P s).coeff 0 = 0 := by rw [coeff_slPoly_zero, hP0]
  have hκ : (slPoly Q s).coeff 0 ≠ 0 := by rw [coeff_slPoly_zero]; exact hQ0
  have hD : ∀ ζ ∈ ball (0 : ℂ) 1, (slPoly Q s).coeff 0 + ζ * ((slPoly Q s).coeff 1 +
      ζ * ((slPoly Q s).coeff 2 + ζ * ((slPoly Q s).coeff 3 +
        ζ * (slPoly Q s).divX.divX.divX.divX.eval ζ))) ≠ 0 := fun ζ hζ => by
    rw [← poly_expand, eval_slPoly]
    exact hQ ζ hζ
  obtain ⟨φ₃, hφ, -, hφe⟩ := Tridisc.quot_expand (π₁ := (slPoly P s).coeff 1)
    (π₂ := (slPoly P s).coeff 2) (π₃ := (slPoly P s).coeff 3) (κ₀ := (slPoly Q s).coeff 0)
    (κ₁ := (slPoly Q s).coeff 1) (κ₂ := (slPoly Q s).coeff 2) (κ₃ := (slPoly Q s).coeff 3)
    (ρN := fun ζ => (slPoly P s).divX.divX.divX.divX.eval ζ)
    (ρD := fun ζ => (slPoly Q s).divX.divX.divX.divX.eval ζ)
    (Polynomial.differentiable (p := _)) (Polynomial.differentiable (p := _)) hκ hD
  have hs := (Tridisc.schur_three (h₁ := (slPoly P s).coeff 1 / (slPoly Q s).coeff 0)
    (h₂ := ((slPoly P s).coeff 2 - (slPoly P s).coeff 1 / (slPoly Q s).coeff 0 *
      (slPoly Q s).coeff 1) / (slPoly Q s).coeff 0) hφ fun ζ hζ => by
        rw [← hφe ζ hζ]
        have e := hb ζ hζ
        rw [← eval_slPoly P s ζ, ← eval_slPoly Q s ζ, poly_expand (slPoly P s) ζ,
          poly_expand (slPoly Q s) ζ, c0P, zero_add] at e
        exact e).1
  rw [coeff_slPoly_one P s, coeff_slPoly_two P s, coeff_slPoly_one Q s,
    coeff_slPoly_zero Q s] at hs
  have e1 : coeff (Finsupp.single 0 1) P * s 0 / coeff 0 Q = tN P Q 0 * s 0 := by
    simp only [tN]
    ring
  have e2 : (coeff (Finsupp.single 0 2) P * s 0 ^ 2 + coeff (Finsupp.single 1 1) P * s 1 -
      coeff (Finsupp.single 0 1) P * s 0 / coeff 0 Q * (coeff (Finsupp.single 0 1) Q * s 0)) /
        coeff 0 Q = tN P Q 1 * s 1 + bN P Q * s 0 ^ 2 := by
    simp only [tN, bN]
    ring
  rw [e2, e1] at hs
  exact hs

end TridiscTetrablockParrott.GammaN
