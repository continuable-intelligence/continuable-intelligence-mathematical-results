import Mathlib

/-!
# A real univariate polynomial nonnegative on `ℝ` is a sum of two squares

Proof: strong induction on `natDegree`. A polynomial of positive degree has a complex root `z`
(`IsAlgClosed.exists_aeval_eq_zero`). If `z` is not real, the quadratic
`(X - re z)^2 + (im z)^2` divides it (`Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero`).
If `z` is real, it is a global minimum of the polynomial, so the derivative vanishes there
(`IsLocalMin.deriv_eq_zero`) and `(X - re z)^2` divides it. In both cases the cofactor is
nonnegative (off one point by division, at that point by continuity), and the product of
`(X - u)^2 + v^2` with a sum of two squares is a sum of two squares by the two-square identity.

The facts proved here that the interval form (`UnivariateSOS.Lukacs`) reuses are stated
separately: `nonneg_Icc_of_nonneg_Ioo`, `root_or_quadratic_factor`, `sq_dvd_of_isLocalMin`.
-/

set_option autoImplicit false

open Polynomial Set Filter Topology

namespace UnivariateSOS

/-- A polynomial nonnegative on a nonempty open interval is nonnegative on its closure. -/
theorem nonneg_Icc_of_nonneg_Ioo {r : ℝ[X]} {c e : ℝ} (hce : c < e)
    (h : ∀ x ∈ Ioo c e, 0 ≤ r.eval x) : ∀ x ∈ Icc c e, 0 ≤ r.eval x := by
  have hcl : IsClosed {x : ℝ | 0 ≤ r.eval x} := isClosed_le continuous_const r.continuous
  intro x hx
  rw [← closure_Ioo hce.ne] at hx
  exact (hcl.closure_subset_iff.mpr h) hx

/-- A real polynomial of positive degree has a real linear factor or a factor
`(X - u)^2 + v^2` with `v ≠ 0`. -/
theorem root_or_quadratic_factor {p : ℝ[X]} (hp : 0 < p.natDegree) :
    (∃ x₀ : ℝ, ∃ r : ℝ[X], p = (X - C x₀) * r) ∨
      ∃ u v : ℝ, ∃ r : ℝ[X], v ≠ 0 ∧ p = ((X - C u) ^ 2 + C v ^ 2) * r := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z p = 0 :=
    IsAlgClosed.exists_aeval_eq_zero _ p (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]
      exact_mod_cast hp.ne')
  by_cases him : z.im = 0
  · left
    have hzre : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
    have hroot : p.IsRoot z.re := by
      rw [hzre, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      exact (algebraMap ℝ ℂ).injective (by rw [hz, map_zero])
    exact ⟨z.re, p /ₘ (X - C z.re), ((mul_divByMonic_eq_iff_isRoot).mpr hroot).symm⟩
  · right
    obtain ⟨r, hr⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    refine ⟨z.re, z.im, r, him, ?_⟩
    rw [hr]
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hn, C_add, C_mul, C_pow, C_pow]
    have h2 : (C 2 : ℝ[X]) = 2 := rfl
    rw [h2]
    ring

/-- At a local minimum where the polynomial vanishes, the root is at least double. -/
theorem sq_dvd_of_isLocalMin {p r : ℝ[X]} {x₀ : ℝ} (hp : p = (X - C x₀) * r)
    (hmin : ∀ᶠ x in 𝓝 x₀, 0 ≤ p.eval x) : ∃ s : ℝ[X], p = (X - C x₀) ^ 2 * s := by
  have h0 : p.eval x₀ = 0 := by rw [hp]; simp
  have hloc : IsLocalMin (fun x => p.eval x) x₀ :=
    hmin.mono fun x hx => by simpa [h0] using hx
  have hd : p.derivative.eval x₀ = 0 := by
    rw [← Polynomial.deriv]; exact hloc.deriv_eq_zero
  have hr : r.eval x₀ = 0 := by
    rw [hp, derivative_mul] at hd; simpa using hd
  refine ⟨r /ₘ (X - C x₀), ?_⟩
  rw [hp, pow_two, mul_assoc, (mul_divByMonic_eq_iff_isRoot).mpr hr]

/-- The quadratic `(X - u)^2 + v^2` has degree two. -/
theorem natDegree_quadratic (u v : ℝ) : ((X - C u) ^ 2 + C v ^ 2 : ℝ[X]).natDegree = 2 := by
  have h1 : ((X - C u) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C]
  have h2 : (C v ^ 2 : ℝ[X]).natDegree = 0 := by rw [← C_pow, natDegree_C]
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

theorem quadratic_ne_zero (u v : ℝ) : ((X - C u) ^ 2 + C v ^ 2 : ℝ[X]) ≠ 0 := by
  intro h
  have := natDegree_quadratic u v
  rw [h, natDegree_zero] at this
  omega

/-- `(X - u)^2 + v^2` is positive away from `u`. -/
theorem eval_quadratic_pos {u v x : ℝ} (hx : x ≠ u) :
    0 < ((X - C u) ^ 2 + C v ^ 2 : ℝ[X]).eval x := by
  have hne : x - u ≠ 0 := sub_ne_zero.mpr hx
  have hsq : 0 < (x - u) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  exact add_pos_of_pos_of_nonneg hsq (sq_nonneg v)

/-- The cofactor of `(X - u)^2 + v^2` in a polynomial nonnegative on `ℝ` is nonnegative on `ℝ`. -/
theorem cofactor_nonneg {p r : ℝ[X]} {u v : ℝ} (hp : ∀ x, 0 ≤ p.eval x)
    (hpr : p = ((X - C u) ^ 2 + C v ^ 2) * r) : ∀ x, 0 ≤ r.eval x := by
  have hoff : ∀ x, x ≠ u → 0 ≤ r.eval x := by
    intro x hx
    have h := hp x
    rw [hpr, eval_mul] at h
    exact (mul_nonneg_iff_of_pos_left (eval_quadratic_pos hx)).mp h
  intro x
  by_cases hx : x = u
  · subst hx
    exact nonneg_Icc_of_nonneg_Ioo (lt_add_one x) (fun y hy => hoff y hy.1.ne')
      x ⟨le_rfl, (lt_add_one x).le⟩
  · exact hoff x hx

/-- A polynomial nonnegative on `ℝ` of positive degree has a factor `(X - u)^2 + v^2`
with a cofactor nonnegative on `ℝ`. -/
theorem exists_quadratic_factor {p : ℝ[X]} (hp : ∀ x, 0 ≤ p.eval x) (hd : 0 < p.natDegree) :
    ∃ u v : ℝ, ∃ r : ℝ[X], p = ((X - C u) ^ 2 + C v ^ 2) * r ∧ ∀ x, 0 ≤ r.eval x := by
  rcases root_or_quadratic_factor hd with ⟨x₀, r, hr⟩ | ⟨u, v, r, -, hr⟩
  · obtain ⟨s, hs⟩ := sq_dvd_of_isLocalMin hr (Eventually.of_forall hp)
    have hs' : p = ((X - C x₀) ^ 2 + C 0 ^ 2) * s := by rw [hs]; simp
    exact ⟨x₀, 0, s, hs', cofactor_nonneg hp hs'⟩
  · exact ⟨u, v, r, hr, cofactor_nonneg hp hr⟩

/-- The two-square identity for `((X - u)^2 + v^2) (a^2 + b^2)`. -/
theorem quadratic_mul_two_sq (u v : ℝ) (a b : ℝ[X]) :
    ((X - C u) ^ 2 + C v ^ 2) * (a ^ 2 + b ^ 2) =
      ((X - C u) * a - C v * b) ^ 2 + ((X - C u) * b + C v * a) ^ 2 := by
  ring

/-- **A real univariate polynomial nonnegative on `ℝ` is a sum of two squares**, with both
squares of degree at most half the degree. -/
theorem nonneg_sum_two_sq (p : ℝ[X]) (hp : ∀ x, 0 ≤ p.eval x) :
    ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 ∧
      a.natDegree ≤ p.natDegree / 2 ∧ b.natDegree ≤ p.natDegree / 2 := by
  suffices key : ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree = n → (∀ x, 0 ≤ p.eval x) →
      ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 ∧ a.natDegree ≤ n / 2 ∧ b.natDegree ≤ n / 2 from
    key _ p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hn
    have hc : 0 ≤ c := by simpa using hp 0
    refine ⟨C (Real.sqrt c), 0, ?_, by simp, by simp⟩
    rw [← C_pow, Real.sq_sqrt hc]
    simp
  · obtain ⟨u, v, r, hpr, hr⟩ := exists_quadratic_factor hp (hn ▸ hpos)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hpr
      rw [hpr, natDegree_zero] at hn
      omega
    have hdeg : n = r.natDegree + 2 := by
      rw [← hn, hpr, natDegree_mul (quadratic_ne_zero u v) hr0, natDegree_quadratic]
      ring
    obtain ⟨a, b, hab, ha, hb⟩ := ih r.natDegree (by omega) r rfl hr
    refine ⟨(X - C u) * a - C v * b, (X - C u) * b + C v * a, ?_, ?_, ?_⟩
    · rw [hpr, hab, quadratic_mul_two_sq]
    · have h1 : ((X - C u) * a).natDegree ≤ n / 2 :=
        natDegree_mul_le_of_le (natDegree_X_sub_C u).le ha |>.trans (by omega)
      have h2 : (C v * b).natDegree ≤ n / 2 := (natDegree_C_mul_le v b).trans (by omega)
      exact (natDegree_sub_le _ _).trans (max_le h1 h2)
    · have h1 : ((X - C u) * b).natDegree ≤ n / 2 :=
        natDegree_mul_le_of_le (natDegree_X_sub_C u).le hb |>.trans (by omega)
      have h2 : (C v * a).natDegree ≤ n / 2 := (natDegree_C_mul_le v a).trans (by omega)
      exact (natDegree_add_le _ _).trans (max_le h1 h2)

end UnivariateSOS
