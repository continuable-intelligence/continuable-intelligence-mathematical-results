import Mathlib

set_option autoImplicit false

/-!
# Lehmer's problem for polynomials with odd coefficients: beyond Garza's factor family

Borwein, Dobrowolski and Mossinghoff (Ann. of Math. 166 (2007), Corollary 3.4) proved that a
polynomial `f ∈ ℤ[X]` of degree `n` whose coefficients are all odd and which has no cyclotomic
factor satisfies `log M(f) ≥ (log 5 / 4) · n / (n + 1)`. Garza, Ishak, Mossinghoff, Pinner and
Wiles (J. Théor. Nombres Bordeaux 22 (2010), Theorem 1.1) raised the constant to `0.427800`
with an auxiliary polynomial built from seven factor types, and bounded the best possible
constant from above by `log((1 + √5)/2) = 0.481211…` (their Theorem 1.2). Re-optimizing the
exponents of their seven factors gives `0.42783…` (our recomputation, credit to Garza et al.); an
exact dual certificate (computed outside Lean, see the note) shows that, within their bound (3.5),
no choice of exponents of those seven factors exceeds `0.42784`.

`Statement` asks for a constant strictly above `0.42784`, in the Mahler-measure form of the
bound (`log M(f) ≥ c · d / (n + 1)` with `d = n` when `f` has no cyclotomic factor), so, within
the same bound, it needs an auxiliary factor outside Garza's family. For nonreciprocal `f` the
constant `log((1+√5)/2)` is already known (Borwein-Hare-Mossinghoff 2004), so the open content is
reciprocal `f`.
-/

open Polynomial

namespace OddCoeffLehmer

/-- All coefficients `a_0, …, a_n` (`n = natDegree f`) are odd: the class `D_2` of BDM 2007. -/
def OddCoeffs (f : ℤ[X]) : Prop :=
  ∀ i ≤ f.natDegree, Odd (f.coeff i)

/-- `f` has no cyclotomic factor `Φ_k` (`k ≥ 1`) in `ℤ[X]`. -/
def NoCyclotomicFactor (f : ℤ[X]) : Prop :=
  ∀ k : ℕ, 0 < k → ¬ cyclotomic k ℤ ∣ f

/-- `log M(f)` of an integer polynomial, through mathlib's Jensen-integral form over `ℂ`. -/
noncomputable def logMahler (f : ℤ[X]) : ℝ :=
  (f.map (Int.castRingHom ℂ)).logMahlerMeasure

/-- The ceiling of Garza's seven-factor family (exact dual certificate): `0.42784`. -/
noncomputable def recordConstant : ℝ :=
  42784 / 10 ^ 5

/-- There is a constant `c > 0.42784` such that every integer polynomial with odd coefficients and
no cyclotomic factor satisfies `log M(f) ≥ c · n / (n + 1)`, `n = deg f`. -/
def Statement : Prop :=
  ∃ c : ℝ, recordConstant < c ∧
    ∀ f : ℤ[X], OddCoeffs f → NoCyclotomicFactor f →
      c * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f

end OddCoeffLehmer
