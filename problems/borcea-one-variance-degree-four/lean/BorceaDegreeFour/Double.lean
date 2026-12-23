import BorceaDegreeFour.Matching
import BorceaDegreeFour.Walsh

set_option autoImplicit false

namespace BorceaDegreeFour

open Polynomial

/-- The Grace weight `α = (1 + 2√2 i)/12`: `α + ᾱ = 1/6`, `α ᾱ = 1/16`, `|α| = 1/4`. -/
noncomputable def graceAlpha : ℂ := ⟨1 / 12, Real.sqrt 2 / 6⟩
noncomputable def graceBeta : ℂ := ⟨1 / 12, -(Real.sqrt 2 / 6)⟩

lemma grace_sum : graceAlpha + graceBeta = 1 / 6 := by
  apply Complex.ext <;> simp [graceAlpha, graceBeta]; norm_num

lemma grace_prod : graceAlpha * graceBeta = 1 / 16 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [graceAlpha, graceBeta, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [h2]

lemma norm_le_quarter_of_sq (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1 / 16) : ‖z‖ ≤ 1 / 4 := by
  have hs : ‖z‖ ^ 2 = 1 / 16 := by rw [norm_sq_eq_re_im, h]
  nlinarith [norm_nonneg z]

lemma norm_graceAlpha : ‖graceAlpha‖ ≤ 1 / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply norm_le_quarter_of_sq
  simp [graceAlpha]; nlinarith [h2]

lemma norm_graceBeta : ‖graceBeta‖ ≤ 1 / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply norm_le_quarter_of_sq
  simp [graceBeta]; nlinarith [h2]

/-- K4 on the stratum of zero pattern `(1, 1, 2)`: if the zeros of a quartic are `a, b, c, c`,
some critical point lies within `(|a - c| + |b - c|)/4 ≤ σ_1(F)` of `a`. The critical points
other than `c` are the zeros of `g = 4z² - (3a + 3b + 2c) z + (2ab + ac + bc)`, and the polar
form of `g` vanishes at `h = a + (c - a)/4 + α (b - c)`, `h' = a + (c - a)/4 + ᾱ (b - c)`
(`α = (1 + 2√2 i)/12`), both within the radius of `a`; Walsh's theorem in degree two
(`walsh_two`) gives a zero of `g` in that disk. -/
theorem simple_simple_double (F : ℂ[X]) (hF : F.natDegree = 4) (a b c : ℂ)
    (hr : F.roots = a ::ₘ b ::ₘ Multiset.replicate 2 c) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hr] at hfac
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
    Multiset.prod_replicate] at hfac
  set l := F.leadingCoeff
  set g : ℂ[X] := C 4 * X ^ 2 + C (-(3 * a + 3 * b + 2 * c)) * X + C (2 * a * b + a * c + b * c)
    with hg_def
  have hder : derivative F = C l * ((X - C c) * g) := by
    rw [← hfac, hg_def]
    simp only [derivative_mul, derivative_C, derivative_pow, zero_mul,
      zero_add, mul_one, derivative_sub, derivative_X, sub_zero]
    simp only [map_add, map_mul, map_neg, Nat.cast_ofNat, C_ofNat]
    ring
  have hd0 : derivative F ≠ 0 := derivative_ne_zero.mpr (by rw [hF]; norm_num)
  -- the zeros of `g`
  have hg2 : g.natDegree = 2 := natDegree_quadratic (by norm_num)
  have hgl : g.leadingCoeff = 4 := leadingCoeff_quadratic (by norm_num)
  have hgcard : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hgfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hgcard
  rw [hg2] at hgcard
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp hgcard
  rw [hroots, hgl] at hgfac
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hgfac
  have hev : ∀ z : ℂ, 4 * z ^ 2 + (-(3 * a + 3 * b + 2 * c)) * z + (2 * a * b + a * c + b * c)
      = 4 * ((z - r₁) * (z - r₂)) := by
    intro z
    have := congrArg (eval z) hgfac
    simp only [hg_def, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at this
    exact this.symm
  have hP : r₁ * r₂ = (2 * a * b + a * c + b * c) / 4 := by
    have := hev 0; linear_combination (-1 / 4 : ℂ) * this
  have hS : r₁ + r₂ = (3 * a + 3 * b + 2 * c) / 4 := by
    have h1 := hev 1; have h0 := hev 0
    linear_combination (1 / 4 : ℂ) * h1 - (1 / 4 : ℂ) * h0
  have hcrit : ∀ r : ℂ, 4 * ((r - r₁) * (r - r₂)) = 0 → r ∈ (derivative F).roots := by
    intro r hr0
    rw [mem_roots hd0, IsRoot, hder]
    have := hev r
    simp only [hg_def, eval_mul, eval_C, eval_sub, eval_X, eval_add, eval_pow]
    rw [this, hr0, mul_zero, mul_zero]
  have hr₁ : r₁ ∈ (derivative F).roots := hcrit r₁ (by ring)
  have hr₂ : r₂ ∈ (derivative F).roots := hcrit r₂ (by ring)
  -- the radius
  set R := (‖a - c‖ + ‖b - c‖) / 4 with hR_def
  have hRσ : R ≤ pVariance 1 F := by
    have hm := matching_le_pVariance_one F {(a, c), (b, c)} (by
      rw [hr]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.add_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.replicate_succ,
        Multiset.replicate_zero, Multiset.cons_zero]
      exact le_of_eq (by rw [Multiset.cons_swap c a, Multiset.cons_swap c b]))
    rw [hF] at hm
    simpa [hR_def, Multiset.insert_eq_cons] using hm
  -- the Grace points
  set h₁ := a + (c - a) / 4 + graceAlpha * (b - c) with hh₁
  set h₂ := a + (c - a) / 4 + graceBeta * (b - c) with hh₂
  have hpol : 2 * (h₁ - a) * (h₂ - a) - ((r₁ - a) + (r₂ - a)) * ((h₁ - a) + (h₂ - a))
      + 2 * (r₁ - a) * (r₂ - a) = 0 := by
    rw [hh₁, hh₂]
    linear_combination
      (-(2 * a + (c - a) / 2 + (graceAlpha + graceBeta) * (b - c) - 2 * a) - 2 * a) * hS
      + 2 * hP
      + (2 * ((c - a) / 4) * (b - c) - ((3 * a + 3 * b + 2 * c) / 4 - 2 * a) * (b - c))
        * grace_sum
      + 2 * (b - c) ^ 2 * grace_prod
  have hnorm : ∀ γ : ℂ, ‖γ‖ ≤ 1 / 4 → ‖(a + (c - a) / 4 + γ * (b - c)) - a‖ ≤ R := by
    intro γ hγ
    have e : (a + (c - a) / 4 + γ * (b - c)) - a = (c - a) / 4 + γ * (b - c) := by ring
    rw [e, hR_def]
    calc ‖(c - a) / 4 + γ * (b - c)‖ ≤ ‖(c - a) / 4‖ + ‖γ * (b - c)‖ := norm_add_le _ _
      _ = ‖a - c‖ / 4 + ‖γ‖ * ‖b - c‖ := by
          rw [norm_div, norm_mul, norm_sub_rev c a]; norm_num
      _ ≤ ‖a - c‖ / 4 + 1 / 4 * ‖b - c‖ := by gcongr
      _ = (‖a - c‖ + ‖b - c‖) / 4 := by ring
  rcases walsh_two (r₁ - a) (r₂ - a) (h₁ - a) (h₂ - a) R hpol (hnorm _ norm_graceAlpha)
      (hnorm _ norm_graceBeta) with h | h
  · exact ⟨r₁, hr₁, by rw [norm_sub_rev]; exact h.trans hRσ⟩
  · exact ⟨r₂, hr₂, by rw [norm_sub_rev]; exact h.trans hRσ⟩

end BorceaDegreeFour
