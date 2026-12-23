import TridiscTetrablockParrott.Tridisc.YesComplete

/-!
# A polynomial row bounded by one on the closed symmetrized tridisc

On `Γ₃`,

  `|s₁|² / 9 + |s₁² − 3 s₂|² / 18 ≤ 1`.

On the torus `T³` take the Fourier coordinates `A = x + y + z`, `a = x + ω y + ω² z`,
`b = x + ω² y + ω z` (`ω = ee`, `ω² + ω + 1 = 0`). Then `a b = s₁² − 3 s₂` (`fourier_mul`),
`|A|² + |a|² + |b|² = 9` (`parseval`), and `Ā a + ā b + A b̄ = 3 (|x|² + ω |y|² + ω² |z|²) = 0`
(`fourier_cross`), so `|a| |b| ≤ |A| (|a| + |b|)`; the real inequality `real_row` turns this into
`2 |s₁|² + |s₁² − 3 s₂|² ≤ 18` (`torus_row`). For fixed `u, v` the polynomial
`f = u s₁ + v (s₁² − 3 s₂)` is then bounded on `T³` by `(|u|²/2 + |v|² + 18)/2`
(`torus_rowForm`), hence on the closed polydisc by the maximum modulus principle in each variable
(`polydisc_rowForm`); at a point of the polydisc the choice `u = 2 s̄₁`, `v = conj (s₁² − 3 s₂)`
gives `Q ≤ (Q + 18)/2` for `Q = 2 |s₁|² + |s₁² − 3 s₂|²`, i.e. `Q ≤ 18` (`rowg`).

`disc_bound` is the maximum modulus principle on the closed disc.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace TridiscTetrablockParrott.RowThree

open Tridisc (ee ee_sq_add conj_ee parseval)

/-- The product of the two non-trivial Fourier coefficients is `s₁² − 3 s₂`. -/
theorem fourier_mul (x y z : ℂ) :
    (x + ee * y + ee ^ 2 * z) * (x + ee ^ 2 * y + ee * z) =
      (x + y + z) ^ 2 - 3 * (x * y + y * z + z * x) := by
  linear_combination (x * y + x * z + y * z * (ee ^ 2 - ee + 1) + (y ^ 2 + z ^ 2) * (ee - 1)) *
    ee_sq_add

/-- The cross term of the Fourier coordinates: `Ā a + ā b + A b̄ = 3 (x x̄ + ω y ȳ + ω² z z̄)`. -/
theorem fourier_cross (x y z : ℂ) :
    conj (x + y + z) * (x + ee * y + ee ^ 2 * z) +
        conj (x + ee * y + ee ^ 2 * z) * (x + ee ^ 2 * y + ee * z) +
        (x + y + z) * conj (x + ee ^ 2 * y + ee * z) =
      3 * (x * conj x + ee * (y * conj y) + ee ^ 2 * (z * conj z)) := by
  simp only [map_add, map_mul, map_pow, conj_ee]
  linear_combination (conj x * y + conj x * z + conj y * x * (ee ^ 2 - ee + 1) +
    conj y * y * (2 * ee * (ee - 1)) + conj y * z * ee ^ 2 + conj z * x * (ee ^ 2 - ee + 1) +
    conj z * y * ((ee - 1) * (ee ^ 3 + 1) + 1) + conj z * z * (ee ^ 2 * (ee - 1))) * ee_sq_add

/-- The real inequality of the row: `R² + p² + q² = 9` and `p q ≤ R (p + q)` give
`2 R² + (p q)² ≤ 18`. -/
theorem real_row {R p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : R ^ 2 + p ^ 2 + q ^ 2 = 9) (hm : p * q ≤ R * (p + q)) :
    2 * R ^ 2 + (p * q) ^ 2 ≤ 18 := by
  have hm0 : 0 ≤ p * q := mul_nonneg hp hq
  have h4 : 4 * (p * q) ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
  have hR2 : R ^ 2 = 9 - (p + q) ^ 2 + 2 * (p * q) := by nlinarith
  have hsq : (p * q) ^ 2 ≤ R ^ 2 * (p + q) ^ 2 := by
    have h := pow_le_pow_left₀ hm0 hm 2
    nlinarith [h]
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 4 * (p * q) < (p * q) ^ 2 := by nlinarith
  have hm4 : 4 < p * q := by nlinarith
  have hneg : 9 - 2 * (p * q) - (p + q) ^ 2 < 0 := by linarith
  have e : (9 - (p + q) ^ 2 + 2 * (p * q)) * (p + q) ^ 2 =
      4 * (p * q) * (9 - 2 * (p * q)) +
        ((p + q) ^ 2 - 4 * (p * q)) * (9 - 2 * (p * q) - (p + q) ^ 2) := by ring
  have hprod : ((p + q) ^ 2 - 4 * (p * q)) * (9 - 2 * (p * q) - (p + q) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
  have key : (p * q) ^ 2 ≤ 4 * (p * q) * (9 - 2 * (p * q)) := by
    rw [hR2] at hsq
    linarith
  nlinarith

/-- The row on the torus: `2 |s₁|² + |s₁² − 3 s₂|² ≤ 18`. -/
theorem torus_row {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    2 * ‖x + y + z‖ ^ 2 + ‖(x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)‖ ^ 2 ≤ 18 := by
  have hpar := parseval x y z
  rw [hx, hy, hz] at hpar
  have h1 : ∀ w : ℂ, ‖w‖ = 1 → w * conj w = 1 := fun w hw => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have hcross := fourier_cross x y z
  rw [h1 x hx, h1 y hy, h1 z hz] at hcross
  have hc : conj (x + ee * y + ee ^ 2 * z) * (x + ee ^ 2 * y + ee * z) =
      -(conj (x + y + z) * (x + ee * y + ee ^ 2 * z) +
        (x + y + z) * conj (x + ee ^ 2 * y + ee * z)) := by
    linear_combination hcross + 3 * ee_sq_add
  have hab : ‖x + ee * y + ee ^ 2 * z‖ * ‖x + ee ^ 2 * y + ee * z‖ ≤
      ‖x + y + z‖ * (‖x + ee * y + ee ^ 2 * z‖ + ‖x + ee ^ 2 * y + ee * z‖) := by
    have e : ‖conj (x + ee * y + ee ^ 2 * z) * (x + ee ^ 2 * y + ee * z)‖ =
        ‖x + ee * y + ee ^ 2 * z‖ * ‖x + ee ^ 2 * y + ee * z‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← e, hc, norm_neg]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    ring
  rw [← fourier_mul, norm_mul]
  exact real_row (norm_nonneg _) (norm_nonneg _) (by linarith) hab

/-- The dual form `f = u s₁ + v (s₁² − 3 s₂)` of the row. -/
def rowForm (u v x y z : ℂ) : ℂ :=
  u * (x + y + z) + v * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))

/-- The real inequality of the dual form. -/
theorem real_dual {α β s w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (h : 2 * s ^ 2 + w ^ 2 ≤ 18) : α * s + β * w ≤ (α ^ 2 / 2 + β ^ 2 + 18) / 2 := by
  have h1 : (α * s + β * w) ^ 2 ≤ (α ^ 2 / 2 + β ^ 2) * (2 * s ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (α * w - 2 * β * s)]
  have h2 : (α ^ 2 / 2 + β ^ 2) * (2 * s ^ 2 + w ^ 2) ≤ (α ^ 2 / 2 + β ^ 2) * 18 :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h3 : (α ^ 2 / 2 + β ^ 2) * 18 ≤ ((α ^ 2 / 2 + β ^ 2 + 18) / 2) ^ 2 := by
    nlinarith [sq_nonneg (α ^ 2 / 2 + β ^ 2 - 18)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 (h1.trans (h2.trans h3))

/-- The dual form on the torus. -/
theorem torus_rowForm (u v : ℂ) {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖rowForm u v x y z‖ ≤ (‖u‖ ^ 2 / 2 + ‖v‖ ^ 2 + 18) / 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact real_dual (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (torus_row hx hy hz)

/-- Maximum modulus on the disc. -/
theorem disc_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K : ℝ}
    (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ K := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0 : ℂ))
    (r := 1)) hf.diffContOnCl (fun w hw => h w ?_) ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    simpa using hw
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using hz

/-- The dual form on the closed polydisc. -/
theorem polydisc_rowForm (u v : ℂ) {x y z : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖rowForm u v x y z‖ ≤ (‖u‖ ^ 2 / 2 + ‖v‖ ^ 2 + 18) / 2 := by
  refine disc_bound (f := fun t => rowForm u v t y z) ?_ (fun y₁ k₁ => ?_) hx
  · unfold rowForm; fun_prop
  refine disc_bound (f := fun t => rowForm u v y₁ t z) ?_ (fun y₂ k₂ => ?_) hy
  · unfold rowForm; fun_prop
  refine disc_bound (f := fun t => rowForm u v y₁ y₂ t) ?_ (fun y₃ k₃ => ?_) hz
  · unfold rowForm; fun_prop
  exact torus_rowForm u v k₁ k₂ k₃

/-- **Row bound**: `|s₁|² / 9 + |s₁² − 3 s₂|² / 18 ≤ 1` on `Γ₃`. -/
theorem rowg {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc) :
    ‖s 0‖ ^ 2 / 9 + ‖s 0 ^ 2 - 3 * s 1‖ ^ 2 / 18 ≤ 1 := by
  obtain ⟨ζ, hζ, rfl⟩ := hs
  have e0 : symmetrize ζ 0 = ζ 0 + ζ 1 + ζ 2 := by simp [symmetrize]
  have e1 : symmetrize ζ 1 = ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0 := by simp [symmetrize]
  rw [e0, e1]
  have hb := polydisc_rowForm (2 * conj (ζ 0 + ζ 1 + ζ 2))
    (conj ((ζ 0 + ζ 1 + ζ 2) ^ 2 - 3 * (ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0))) (hζ 0) (hζ 1) (hζ 2)
  have hval : rowForm (2 * conj (ζ 0 + ζ 1 + ζ 2))
      (conj ((ζ 0 + ζ 1 + ζ 2) ^ 2 - 3 * (ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0))) (ζ 0) (ζ 1) (ζ 2) =
      ((2 * ‖ζ 0 + ζ 1 + ζ 2‖ ^ 2 +
        ‖(ζ 0 + ζ 1 + ζ 2) ^ 2 - 3 * (ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0)‖ ^ 2 : ℝ) : ℂ) := by
    unfold rowForm
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_conj,
    Complex.norm_conj, Complex.norm_ofNat] at hb
  nlinarith [hb]

end TridiscTetrablockParrott.RowThree
