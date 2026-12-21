import TridiscParrott.Sanity

/-!
# Points and discs of the closed symmetrized tridisc from Schur parameters

A point `s ∈ ℂ³` lies in `Γ₃` as soon as every root of the cubic `t³ - s₁ t² + s₂ t - s₃` lies in
the closed unit disc (`mem_of_roots`): the cubic splits over `ℂ`, and its three roots `z` give
`s = π₃(z)`.

The Schur-Cohn step gives an explicit parametrization (`schurPoint_mem`): for `w, p, r` in the
closed unit disc put `σ = w + p w̄`; then
`(σ + r p̄, p + r σ̄, r) ∈ Γ₃`.
The cubic is `t Q(t) - r Q^#(t)` with `Q(t) = t L(t) + p L^#(t)`, `L(t) = t - w`, where
`L^#(t) = 1 - w̄ t` and `Q^#(t) = L^#(t) + p̄ t L(t)` are the reversed polynomials. The one identity
behind every step is `|a + p b|² - |b + p̄ a|² = (|a|² - |b|²)(1 - |p|²)` (`norm_sq_sub_norm_sq`):
on `|t| ≥ 1` it gives `|L^#| ≤ |L|`, then `|Q^#| ≤ |Q|`, and for `|t| > 1` the cubic has modulus at
least `(|t| - 1)³ > 0`. An analytic disc in `Γ₃` is then any analytic map whose value at each
point has Schur parameters in the closed disc; the parameters themselves need not be analytic.
-/

set_option autoImplicit false

open Polynomial
open scoped ComplexConjugate

namespace TridiscParrott

/-- **Membership from the roots.** If every root of `t³ - s₁ t² + s₂ t - s₃` lies in the closed
unit disc, then `s ∈ Γ₃`. -/
theorem mem_of_roots {s : Fin 3 → ℂ}
    (h : ∀ t : ℂ, t ^ 3 - s 0 * t ^ 2 + s 1 * t - s 2 = 0 → ‖t‖ ≤ 1) :
    s ∈ closedSymmetrizedTridisc := by
  have hdeg : (X ^ 3 - C (s 0) * X ^ 2 + C (s 1) * X - C (s 2) : ℂ[X]).degree = 3 := by
    compute_degree!
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root
    (X ^ 3 - C (s 0) * X ^ 2 + C (s 1) * X - C (s 2) : ℂ[X]) (by rw [hdeg]; decide)
  have e0 : z0 ^ 3 - s 0 * z0 ^ 2 + s 1 * z0 - s 2 = 0 := by
    simpa [IsRoot] using hz0
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self
    ((s 0 - z0) ^ 2 - 4 * (s 1 - z0 * (s 0 - z0)))
  have hfac : ∀ t : ℂ, t ^ 3 - s 0 * t ^ 2 + s 1 * t - s 2 =
      (t - z0) * (t - (s 0 - z0 + d) / 2) * (t - (s 0 - z0 - d) / 2) := by
    intro t
    linear_combination e0 - (t - z0) / 4 * hd
  have hroot : ∀ t : ℂ, (t - z0) * (t - (s 0 - z0 + d) / 2) * (t - (s 0 - z0 - d) / 2) = 0 →
      ‖t‖ ≤ 1 := fun t ht => h t ((hfac t).trans ht)
  refine ⟨![z0, (s 0 - z0 + d) / 2, (s 0 - z0 - d) / 2], fun i => ?_, ?_⟩
  · fin_cases i
    · exact hroot _ (by simp)
    · exact hroot _ (by simp)
    · exact hroot _ (by simp)
  · funext i
    fin_cases i <;> simp [symmetrize]
    · ring
    · linear_combination (1 / 4 : ℂ) * hd
    · linear_combination e0 + z0 / 4 * hd

/-- The identity behind the Schur-Cohn step. -/
theorem norm_sq_sub_norm_sq (a b p : ℂ) :
    ‖a + p * b‖ ^ 2 - ‖b + conj p * a‖ ^ 2 = (‖a‖ ^ 2 - ‖b‖ ^ 2) * (1 - ‖p‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The point with Schur parameters `(w, p, r)`: with `σ = w + p w̄`, the point
`(σ + r p̄, p + r σ̄, r)`. -/
def schurPoint (w p r : ℂ) : Fin 3 → ℂ :=
  ![w + p * conj w + r * conj p, p + r * conj (w + p * conj w), r]

/-- **The Schur-Cohn parametrization.** For `w, p, r` in the closed unit disc the point with Schur
parameters `(w, p, r)` lies in `Γ₃`. -/
theorem schurPoint_mem {w p r : ℂ} (hw : ‖w‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    schurPoint w p r ∈ closedSymmetrizedTridisc := by
  refine mem_of_roots fun t ht => ?_
  by_contra hlt
  rw [not_le] at hlt
  have ht1 : 0 < ‖t‖ - 1 := by linarith
  set L : ℂ := t - w with hL
  set L' : ℂ := 1 - conj w * t with hL'
  set Q : ℂ := t * L + p * L' with hQ
  set Q' : ℂ := L' + conj p * (t * L) with hQ'
  have hP : t ^ 3 - schurPoint w p r 0 * t ^ 2 + schurPoint w p r 1 * t - schurPoint w p r 2 =
      t * Q - r * Q' := by
    simp only [schurPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, Complex.conj_conj, hQ, hQ', hL, hL']
    ring
  -- `|L^#| ≤ |L|` on `|t| ≥ 1`
  have hLL : ‖L'‖ ≤ ‖L‖ := by
    have e' : ‖L‖ ^ 2 - ‖L'‖ ^ 2 = (‖t‖ ^ 2 - 1) * (1 - ‖w‖ ^ 2) := by
      simp only [hL, hL', Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]
      ring
    have : 0 ≤ (‖t‖ ^ 2 - 1) * (1 - ‖w‖ ^ 2) := by
      apply mul_nonneg <;> nlinarith [norm_nonneg w, norm_nonneg t]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  -- `|L| ≥ |t| - 1 > 0`
  have hLpos : ‖t‖ - 1 ≤ ‖L‖ := by
    have := norm_sub_norm_le t w
    rw [hL]; linarith
  -- `|Q^#| ≤ |Q|`
  have hQQ : ‖Q'‖ ≤ ‖Q‖ := by
    have e := norm_sq_sub_norm_sq (t * L) L' p
    have htL : ‖L'‖ ≤ ‖t * L‖ := by
      rw [norm_mul]; nlinarith [norm_nonneg L]
    have : 0 ≤ (‖t * L‖ ^ 2 - ‖L'‖ ^ 2) * (1 - ‖p‖ ^ 2) := by
      apply mul_nonneg
      · nlinarith [norm_nonneg L', norm_nonneg (t * L)]
      · nlinarith [norm_nonneg p]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hQ, hQ']; linarith)
  -- `|Q| ≥ (|t| - 1)|L|`
  have hQpos : (‖t‖ - 1) * ‖L‖ ≤ ‖Q‖ := by
    have h1 := norm_sub_norm_le (t * L) (-(p * L'))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul] at h1
    have h2 : ‖p‖ * ‖L'‖ ≤ ‖L‖ := by nlinarith [norm_nonneg p, norm_nonneg L']
    rw [hQ]; nlinarith
  -- `|t Q - r Q^#| ≥ (|t| - 1)|Q| > 0`
  have hfin : (‖t‖ - 1) * ‖Q‖ ≤ ‖t * Q - r * Q'‖ := by
    have h1 := norm_sub_norm_le (t * Q) (r * Q')
    rw [norm_mul, norm_mul] at h1
    have h2 : ‖r‖ * ‖Q'‖ ≤ ‖Q‖ := by nlinarith [norm_nonneg r, norm_nonneg Q']
    nlinarith
  have hpos : 0 < ‖t * Q - r * Q'‖ := by
    have : 0 < (‖t‖ - 1) * ‖L‖ := mul_pos ht1 (by linarith)
    nlinarith
  rw [← hP, ht, norm_zero] at hpos
  exact lt_irrefl _ hpos

end TridiscParrott
