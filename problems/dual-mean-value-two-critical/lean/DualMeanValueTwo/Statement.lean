import Mathlib

set_option autoImplicit false

/-!
# The dual mean value conjecture for polynomials with exactly two distinct critical points

Source (Kayumov, Khammatova, arXiv:2611.41097v1, Sec. 1; Hinkkanen, Kayumov, Khammatova,
arXiv:2303.17586v1, Sec. 1): `P_n` is "the class of all polynomials f(z) of degree n such that
f(0) = 0 and f'(0) = 1", n ≥ 2, and the conjecture reads "For every f in P_n, there exists a
critical point ζ of f satisfying |f(ζ)/ζ| ≥ 1/n" (Dubinin and Sugawa, arXiv:0906.4605v1:
"the conjecture L(d) = 1/d").

The statement below is that conjecture restricted to the polynomials whose critical points take
exactly two distinct values (the restriction is ours). A critical point is a root of the
derivative; since `f'(0) = 1`, the point `0` is never critical, so `f(ζ)/ζ` is the difference
quotient of the source at every critical point.
-/

namespace DualMeanValueTwo

open Polynomial

/-- The class `P_n` of the source: degree `n`, `f(0) = 0`, `f'(0) = 1`. -/
def InPn (n : ℕ) (f : ℂ[X]) : Prop :=
  f.natDegree = n ∧ f.eval 0 = 0 ∧ (derivative f).eval 0 = 1

/-- The critical points of `f` take exactly two distinct values. -/
def TwoCriticalValues (f : ℂ[X]) : Prop :=
  (derivative f).roots.toFinset.card = 2

/-- The dual mean value conjecture on the class of polynomials with exactly two distinct critical
points: for every `n ≥ 2` and every `f ∈ P_n` with exactly two distinct critical points, some
critical point `ζ` has `|f(ζ)/ζ| ≥ 1/n`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ f : ℂ[X], InPn n f → TwoCriticalValues f →
    ∃ ζ ∈ (derivative f).roots, (1 : ℝ) / n ≤ ‖f.eval ζ / ζ‖

end DualMeanValueTwo
