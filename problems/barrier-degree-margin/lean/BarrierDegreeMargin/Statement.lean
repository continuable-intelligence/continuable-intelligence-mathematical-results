import Mathlib

set_option autoImplicit false

/-!
# Degree of a polynomial barrier against the safety margin

Vector field `f (x, y) = (-x, -lam * y)` with `0 < lam`, initial point `(1, 1)`. The trajectory
is `(exp (-t), exp (-(lam * t)))`, `t ≥ 0`, that is the curve `y = x ^ lam`, `0 < x ≤ 1`.
The unsafe set is the arc of the curve `y = (1 + δ) * x ^ lam` over `a ≤ x ≤ 1`, `0 < a < 1`.
The state set is `[0, 1] × [0, 2]`. The number `δ` is the safety margin.

Two classes of certificates are used.

* `Separates lam a δ B`: `B ≤ 0` on the trajectory, `0 < B` on the unsafe arc; no condition on the
  derivative. This is the weakest requirement, and lower bounds are stated for it.
* `IsBarrier lam a δ mu B`: `B ≤ 0` at the initial point, `0 < B` on the unsafe arc, and
  `∇B · f ≤ -mu * B` on the state set (exponential barrier certificate of rate `mu`). Upper bounds
  are stated for it. An exponential barrier separates (`IsBarrier.separates`).
-/

namespace BarrierDegreeMargin

open Real Set MvPolynomial

/-- The function on the plane given by a polynomial in two variables. -/
noncomputable def polyFun (B : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] B

/-- The trajectory of `x' = -x`, `y' = -lam * y` from the point `(1, 1)`. -/
def trajectory (lam : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ p = (exp (-t), exp (-(lam * t)))}

/-- The unsafe arc: the graph of `(1 + δ) * x ^ lam` over `a ≤ x ≤ 1`. -/
def unsafeArc (lam a δ : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = (1 + δ) * p.1 ^ lam}

/-- The state set `[0, 1] × [0, 2]`. -/
def stateSet : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 2

/-- `B` separates the trajectory from the unsafe arc. -/
def Separates (lam a δ : ℝ) (B : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ trajectory lam, B p ≤ 0) ∧ ∀ p ∈ unsafeArc lam a δ, 0 < B p

/-- The derivative of the polynomial `B` along the vector field `(-x, -lam * y)`. -/
noncomputable def lieDerivative (lam : ℝ) (B : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  polyFun (pderiv 0 B) p * (-p.1) + polyFun (pderiv 1 B) p * (-(lam * p.2))

/-- `B` is an exponential barrier certificate of rate `mu`. -/
def IsBarrier (lam a δ mu : ℝ) (B : MvPolynomial (Fin 2) ℝ) : Prop :=
  polyFun B (1, 1) ≤ 0 ∧ (∀ p ∈ unsafeArc lam a δ, 0 < polyFun B p) ∧
    ∀ p ∈ stateSet, lieDerivative lam B p ≤ -mu * polyFun B p

/-- Two-sided bound. For `0 < lam < 1` irrational and not a Liouville number, the least degree of a
polynomial certificate at margin `δ` lies between `c * √(log (1/δ) / log log (1/δ))` and
`C * log (1/δ)`: the upper bound is attained by an exponential barrier of rate `lam`, the lower
bound holds for every polynomial that merely separates. -/
def Statement : Prop :=
  ∀ lam a : ℝ, 0 < lam → lam < 1 → 0 < a → a < 1 → Irrational lam → ¬ Liouville lam →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 →
      (∃ B : MvPolynomial (Fin 2) ℝ, IsBarrier lam a δ lam B ∧
        (B.totalDegree : ℝ) ≤ C * log (1 / δ)) ∧
      ∀ B : MvPolynomial (Fin 2) ℝ, Separates lam a δ (polyFun B) →
        c * √(log (1 / δ) / log (log (1 / δ))) ≤ (B.totalDegree : ℝ)

/-- Finite-dimensional classes. If a finite-dimensional space `V` of functions continuous on the
state set contains, up to equality on the state set, no nonzero function vanishing on the arc of the
trajectory over `a ≤ x ≤ 1`, then no element of `V` separates at small margins. The condition on the
arc cannot be dropped: the span of `1`, `y`, `x ^ lam` separates at every margin. -/
def StatementClass : Prop :=
  ∀ lam a : ℝ, 0 < lam → 0 < a → a < 1 →
    (∀ V : Submodule ℝ (ℝ × ℝ → ℝ), FiniteDimensional ℝ V →
      (∀ B ∈ V, ContinuousOn B stateSet) →
      (∀ B ∈ V, (∀ x : ℝ, a ≤ x → x ≤ 1 → B (x, x ^ lam) = 0) → EqOn B 0 stateSet) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ B ∈ V, ¬ Separates lam a δ B) ∧
    ∀ δ : ℝ, 0 < δ → ∃ B ∈ Submodule.span ℝ
      {fun _ : ℝ × ℝ => (1 : ℝ), fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.1 ^ lam},
      Separates lam a δ B

/-- Irrationality. The degree of a separating polynomial is unbounded as the margin tends to zero
exactly when `lam` is irrational. For `lam = p / q` the polynomial `y ^ q - (1 + δ / 2) ^ q * x ^ p`
is an exponential barrier of rate `p` at every margin. -/
def StatementIrrational : Prop :=
  ∀ lam a : ℝ, 0 < lam → 0 < a → a < 1 →
    (Irrational lam ↔ ∀ d : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ B : MvPolynomial (Fin 2) ℝ, B.totalDegree ≤ d → ¬ Separates lam a δ (polyFun B)) ∧
    ∀ p q : ℕ, 0 < p → 0 < q → lam = p / q → ∀ δ : ℝ, 0 < δ →
      IsBarrier lam a δ p (X 1 ^ q - C ((1 + δ / 2) ^ q) * X 0 ^ p)

end BarrierDegreeMargin
