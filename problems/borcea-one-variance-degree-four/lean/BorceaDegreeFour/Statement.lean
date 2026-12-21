import Mathlib

set_option autoImplicit false

/-!
# Borcea's conjecture at p = 1: degree four; extreme zero of a real-rooted polynomial

Source (Khavinson, Pereira, Putinar, Saff, Shimorin, arXiv:1010.5167v2, Sec. 2):
"Definition 2.1. Let F(z) = a prod_{k=1}^n (z - z_k) be a polynomial and let p in (0, infinity).
Define the p-variance of the zero set of F by sigma_p(F) = min_{c in C} ((1/n) sum_{k=1}^n
|z_k - c|^p)^{1/p}." and "Conjecture 1 (Borcea variance conjectures). Let F be a polynomial of
degree at least two and let p in [1, infinity). Then h(F, F') <= sigma_p(F)", with
h(F, F') = max_{F(z)=0} min_{F'(w)=0} |z - w|. In the zero-by-zero form of Zhang
(arXiv:2610.02035v1, Conjecture 1.1): "For every zero a of P, there exists a critical point ζ of
P such that |a - ζ| <= sigma_p(P)."

`Statement` (the main statement) is that conjecture at `p = 1`, its strongest member, restricted
to degree four, with no condition on the zeros: the first degree after the cubic case (KPPSS,
Sec. 1: "the even stronger p = 1 version of Borcea's conjecture for cubic polynomials in section
four"; Zhang, Sec. 1: "n <= 3 and p = 1 [KPPSS11, §4]").

`StatementRealExtreme` (additional) is the conjecture at `p = 1` restricted to complex polynomials
all of whose zeros are real and to a zero that is the smallest or the largest; it follows from
KPPSS Theorem 6.1 (Borcea) with `σ_2 ≤ √(n - 1) σ_1`, and this project proves it as a check.

Zeros are counted with multiplicity (`Polynomial.roots`), `n` is the degree, and the minimum over
`c ∈ ℂ` is written as an infimum.
-/

namespace BorceaDegreeFour

open Polynomial

/-- The `p`-variance of Definition 2.1: `σ_p(F) = inf_{c ∈ ℂ} ((1/n) ∑_k |z_k - c|^p)^{1/p}`,
the zeros `z_k` counted with multiplicity, `n = deg F`. -/
noncomputable def pVariance (p : ℝ) (F : ℂ[X]) : ℝ :=
  ⨅ c : ℂ, ((F.roots.map fun z => ‖z - c‖ ^ p).sum / F.natDegree) ^ (1 / p)

/-- Borcea's conjecture at `p = 1` in degree four: for every complex polynomial `F` of degree four
and every zero `a` of `F`, some critical point `ζ` of `F` has `|a - ζ| ≤ σ_1(F)`. -/
def Statement : Prop :=
  ∀ F : ℂ[X], F.natDegree = 4 →
    ∀ a ∈ F.roots, ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F

/-- Borcea's conjecture at `p = 1` for an extreme zero of a polynomial with real zeros: for every
complex polynomial `F` of degree at least two all of whose zeros are real, and every zero `a` of
`F` that is the smallest or the largest zero, some critical point `ζ` of `F` has
`|a - ζ| ≤ σ_1(F)`. -/
def StatementRealExtreme : Prop :=
  ∀ F : ℂ[X], 2 ≤ F.natDegree → (∀ z ∈ F.roots, z.im = 0) →
    ∀ a ∈ F.roots, ((∀ z ∈ F.roots, a.re ≤ z.re) ∨ (∀ z ∈ F.roots, z.re ≤ a.re)) →
      ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F

end BorceaDegreeFour
