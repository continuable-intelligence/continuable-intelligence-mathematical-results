import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

/-!
# The solutions beyond the edge of a self-consistent zone

Beyond the edge of a zone the density decays like `c e^{-2 q x}`, so the self-consistent
potential `-W ρ^{2/3}` is `-β e^{-4 q x / 3}` to leading order. At the level `-q ^ 2` the equation
`f'' = (q ^ 2 - β e^{-4 q x / 3}) f` is Bessel's equation of order `3/2` in the variable
`z = a e^{-2 q x / 3}`, `β = (2 q a / 3) ^ 2`, and its solutions are elementary:

* `expTailGrow q a x = e^{q x} (cos z + z sin z)`, the growing solution; `cos z + z sin z` is a
  series in `z ^ 2`, so it has no `e^{-q x}` term;
* `expTailDecay q a x = e^{q x} (sin z - z cos z)`, the decaying solution, `(a ^ 3 / 3) e^{-q x}`
  to leading order.

Declarations:
* `hasDerivAt_expTailVar`: `z' = -(2 q / 3) z`;
* `hasDerivAt_expTailGrow`, `hasDerivAt_expTailGrowDeriv`, `hasDerivAt_expTailDecay`,
  `hasDerivAt_expTailDecayDeriv`: both solve `f'' = (q ^ 2 - expTailPot q a x) f`,
  `expTailPot q a x = (2 q / 3) ^ 2 z ^ 2`;
* `expTail_wronskian`: their Wronskian is `-(2 q / 3) a ^ 3` at every point;
* `hasDerivAt_wronskian_of_ode`, `wronskian_eq_of_ode`: the Wronskian of two solutions of one
  equation `f'' = U f` has derivative zero and is constant;
* `expTail_decomposition`: every solution `c` of the tail equation is `G · grow + H · decay` with
  the constants `G = W[c, decay] / w₀`, `H = W[grow, c] / w₀`, `w₀ = -(2 q / 3) a ^ 3`, read at
  any one point `x₀`.
-/

open Real

namespace LiebThirringSum

/-- The variable `z = a e^{-2 q x / 3}` of the exponential tail. -/
noncomputable def expTailVar (q a x : ℝ) : ℝ := a * exp (-(2 * q / 3) * x)

/-- The tail potential `(2 q / 3) ^ 2 z ^ 2 = β e^{-4 q x / 3}`, the depth of the well. -/
noncomputable def expTailPot (q a x : ℝ) : ℝ := (2 * q / 3) ^ 2 * expTailVar q a x ^ 2

/-- The growing solution `e^{q x} (cos z + z sin z)`. -/
noncomputable def expTailGrow (q a x : ℝ) : ℝ :=
  exp (q * x) * (cos (expTailVar q a x) + expTailVar q a x * sin (expTailVar q a x))

/-- The derivative of the growing solution. -/
noncomputable def expTailGrowDeriv (q a x : ℝ) : ℝ :=
  exp (q * x) * (q * (cos (expTailVar q a x) + expTailVar q a x * sin (expTailVar q a x))
    - 2 * q / 3 * expTailVar q a x ^ 2 * cos (expTailVar q a x))

/-- The decaying solution `e^{q x} (sin z - z cos z)`. -/
noncomputable def expTailDecay (q a x : ℝ) : ℝ :=
  exp (q * x) * (sin (expTailVar q a x) - expTailVar q a x * cos (expTailVar q a x))

/-- The derivative of the decaying solution. -/
noncomputable def expTailDecayDeriv (q a x : ℝ) : ℝ :=
  exp (q * x) * (q * (sin (expTailVar q a x) - expTailVar q a x * cos (expTailVar q a x))
    - 2 * q / 3 * expTailVar q a x ^ 2 * sin (expTailVar q a x))

/-- `z' = -(2 q / 3) z`. -/
theorem hasDerivAt_expTailVar (q a x : ℝ) :
    HasDerivAt (expTailVar q a) (-(2 * q / 3) * expTailVar q a x) x := by
  have h := (((hasDerivAt_id' x).const_mul (-(2 * q / 3))).exp).const_mul a
  unfold expTailVar
  exact h.congr_deriv (by ring)

theorem hasDerivAt_exp_mul (q x : ℝ) :
    HasDerivAt (fun y ↦ exp (q * y)) (exp (q * x) * q) x := by
  exact ((hasDerivAt_id' x).const_mul q).exp.congr_deriv (by ring)

/-- The growing solution has derivative `expTailGrowDeriv`. -/
theorem hasDerivAt_expTailGrow (q a x : ℝ) :
    HasDerivAt (expTailGrow q a) (expTailGrowDeriv q a x) x := by
  have hz := hasDerivAt_expTailVar q a x
  have h := (hasDerivAt_exp_mul q x).mul (hz.cos.add (hz.mul hz.sin))
  unfold expTailGrow expTailGrowDeriv
  exact h.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- The decaying solution has derivative `expTailDecayDeriv`. -/
theorem hasDerivAt_expTailDecay (q a x : ℝ) :
    HasDerivAt (expTailDecay q a) (expTailDecayDeriv q a x) x := by
  have hz := hasDerivAt_expTailVar q a x
  have h := (hasDerivAt_exp_mul q x).mul (hz.sin.sub (hz.mul hz.cos))
  unfold expTailDecay expTailDecayDeriv
  exact h.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply]; ring)

/-- The growing solution solves `f'' = (q ^ 2 - expTailPot q a x) f`. -/
theorem hasDerivAt_expTailGrowDeriv (q a x : ℝ) :
    HasDerivAt (expTailGrowDeriv q a) ((q ^ 2 - expTailPot q a x) * expTailGrow q a x) x := by
  have hz := hasDerivAt_expTailVar q a x
  have h := (hasDerivAt_exp_mul q x).mul
    (((hz.cos.add (hz.mul hz.sin)).const_mul q).sub (((hz.pow 2).const_mul (2 * q / 3)).mul hz.cos))
  unfold expTailGrowDeriv expTailGrow expTailPot
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

/-- The decaying solution solves `f'' = (q ^ 2 - expTailPot q a x) f`. -/
theorem hasDerivAt_expTailDecayDeriv (q a x : ℝ) :
    HasDerivAt (expTailDecayDeriv q a) ((q ^ 2 - expTailPot q a x) * expTailDecay q a x) x := by
  have hz := hasDerivAt_expTailVar q a x
  have h := (hasDerivAt_exp_mul q x).mul
    (((hz.sin.sub (hz.mul hz.cos)).const_mul q).sub (((hz.pow 2).const_mul (2 * q / 3)).mul hz.sin))
  unfold expTailDecayDeriv expTailDecay expTailPot
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

/-- The Wronskian of the two tail solutions is `-(2 q / 3) a ^ 3` at every point. -/
theorem expTail_wronskian (q a x : ℝ) :
    expTailGrow q a x * expTailDecayDeriv q a x - expTailGrowDeriv q a x * expTailDecay q a x
      = -(2 * q / 3) * a ^ 3 := by
  have he : exp (q * x) ^ 2 * exp (-(2 * q / 3) * x) ^ 3 = 1 := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    rw [show ((2 : ℕ) : ℝ) * (q * x) + ((3 : ℕ) : ℝ) * (-(2 * q / 3) * x) = 0 by push_cast; ring]
    exact exp_zero
  have hs := sin_sq_add_cos_sq (expTailVar q a x)
  unfold expTailGrow expTailDecayDeriv expTailGrowDeriv expTailDecay
  unfold expTailVar at hs ⊢
  linear_combination (-(2 * q / 3) * a ^ 3 * exp (q * x) ^ 2 * exp (-(2 * q / 3) * x) ^ 3) * hs
    + (-(2 * q / 3) * a ^ 3) * he

/-- The Wronskian of two solutions of one equation `f'' = U f` has derivative zero. -/
theorem hasDerivAt_wronskian_of_ode (U f f' g g' : ℝ → ℝ) {x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' (U x * f x) x)
    (hg : HasDerivAt g (g' x) x) (hg' : HasDerivAt g' (U x * g x) x) :
    HasDerivAt (fun y ↦ f y * g' y - f' y * g y) 0 x := by
  exact ((hf.mul hg').sub (hf'.mul hg)).congr_deriv (by ring)

/-- The Wronskian of two solutions of one equation `f'' = U f` on the line is constant. -/
theorem wronskian_eq_of_ode (U f f' g g' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (U x * f x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (U x * g x) x) (x y : ℝ) :
    f x * g' x - f' x * g x = f y * g' y - f' y * g y := by
  have hd : ∀ t, HasDerivAt (fun s ↦ f s * g' s - f' s * g s) 0 t := fun t ↦
    hasDerivAt_wronskian_of_ode U f f' g g' (hf t) (hf' t) (hg t) (hg' t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) x y

/-- Every solution of the tail equation is `G · grow + H · decay` with the constants
`G = W[c, decay] / w₀` and `H = W[grow, c] / w₀`, `w₀ = -(2 q / 3) a ^ 3`, read at one point
`x₀`; in particular the coefficient `H` of the decaying solution does not depend on the point
where it is read. -/
theorem expTail_decomposition {q a : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (c c' : ℝ → ℝ)
    (hc : ∀ x, HasDerivAt c (c' x) x)
    (hc' : ∀ x, HasDerivAt c' ((q ^ 2 - expTailPot q a x) * c x) x) (x₀ x : ℝ) :
    c x = (c x₀ * expTailDecayDeriv q a x₀ - c' x₀ * expTailDecay q a x₀) / (-(2 * q / 3) * a ^ 3)
        * expTailGrow q a x
      + (expTailGrow q a x₀ * c' x₀ - expTailGrowDeriv q a x₀ * c x₀) / (-(2 * q / 3) * a ^ 3)
        * expTailDecay q a x := by
  set U : ℝ → ℝ := fun y ↦ q ^ 2 - expTailPot q a y
  have h1 := wronskian_eq_of_ode U c c' (expTailDecay q a) (expTailDecayDeriv q a) hc hc'
    (hasDerivAt_expTailDecay q a) (hasDerivAt_expTailDecayDeriv q a) x x₀
  have h2 := wronskian_eq_of_ode U (expTailGrow q a) (expTailGrowDeriv q a) c c'
    (hasDerivAt_expTailGrow q a) (hasDerivAt_expTailGrowDeriv q a) hc hc' x x₀
  have hw := expTail_wronskian q a x
  have hw0 : -(2 * q / 3) * a ^ 3 ≠ 0 := by
    have : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
    intro h
    rcases mul_eq_zero.mp h with h | h
    · exact hq (by linarith)
    · exact this h
  rw [← h1, ← h2]
  field_simp
  linear_combination (3 * c x) * hw

end LiebThirringSum
