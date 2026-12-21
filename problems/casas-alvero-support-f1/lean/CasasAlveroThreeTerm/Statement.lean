import Mathlib

set_option autoImplicit false

/-!
# The Casas-Alvero conjecture on the three-element support stratum

Source of the property (Castryck, Laterveer, Ounaïes, arXiv:1208.5404v1, (1.1)): "Conjecture 1
(The Casas-Alvero conjecture, 2001). Let f(x) in C[x] be of degree d > 0 and suppose that for each
j = 1, ..., d - 1 there exists an a in C such that f(a) = f^(j)(a) = 0, where f^(j)(x) denotes the
jth derivative. Then f(x) is the dth power of a linear polynomial."

Source of the stratification (Marashdeh, arXiv:2608.14726v1, Sec. 1 and Sec. 2): a monic `f` of
degree `d` is in centred normal form when `f = x^d + Σ_{m=2}^{d-1} a_m x^{d-m}` (`a_1 = a_d = 0`),
and `supp(f) = {m : a_m ≠ 0} ⊆ {2, ..., d-1}`. Theorem D of that preprint: "no CA-polynomial over a
field of characteristic zero has two-element support", and "The centred normal form of a
counterexample to the Casas-Alvero conjecture has at least four nonzero terms".

`Statement` is the next stratum: no polynomial in centred normal form with a three-element support
`{m₁, m₂, m₃}` has the Casas-Alvero property, over any algebraically closed field of characteristic
zero (the complex numbers among them). Such a polynomial is never a `d`-th power of a linear
polynomial, so the conclusion of the conjecture on this stratum is exactly the failure of the
property. The restriction to three-element supports is ours.
-/

namespace CasasAlveroThreeTerm

open Polynomial

/-- The Casas-Alvero property of Castryck-Laterveer-Ounaïes (1.1): for each `j = 1, ..., d - 1`,
`d = deg f`, some `a` is a common root of `f` and of its `j`-th derivative. -/
def HasCasasAlveroProperty {K : Type} [Field K] (f : K[X]) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ f.natDegree - 1 → ∃ a : K, f.IsRoot a ∧ (derivative^[j] f).IsRoot a

/-- The polynomial `x^d + a x^(d-m₁) + b x^(d-m₂) + c x^(d-m₃)`: with `2 ≤ m₁ < m₂ < m₃ ≤ d - 1`
and `a b c ≠ 0` it is in centred normal form with support `{m₁, m₂, m₃}` (Marashdeh's indexing:
`a_m` is the coefficient of `x^(d-m)`). -/
noncomputable def threeTerm {K : Type} [Field K] (d m₁ m₂ m₃ : ℕ) (a b c : K) : K[X] :=
  X ^ d + C a * X ^ (d - m₁) + C b * X ^ (d - m₂) + C c * X ^ (d - m₃)

/-- The polynomial `x^d + a x^(d-m₁) + b x^(d-m₂)`: centred normal form with support `{m₁, m₂}`. -/
noncomputable def twoTerm {K : Type} [Field K] (d m₁ m₂ : ℕ) (a b : K) : K[X] :=
  X ^ d + C a * X ^ (d - m₁) + C b * X ^ (d - m₂)

/-- **Main statement (three-element support stratum).** Over every algebraically closed field of
characteristic zero, no polynomial in centred normal form with a three-element support has the
Casas-Alvero property. -/
def Statement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (d m₁ m₂ m₃ : ℕ) (a b c : K),
    2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c)

/-- A check, not a main: the two-element stratum, Theorem D of Marashdeh (arXiv:2608.14726v1,
Theorem 5.9), stated in the same terms. -/
def TwoTermStatement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (d m₁ m₂ : ℕ) (a b : K),
    2 ≤ m₁ → m₁ < m₂ → m₂ ≤ d - 1 → a ≠ 0 → b ≠ 0 →
      ¬ HasCasasAlveroProperty (twoTerm d m₁ m₂ a b)

/-- For reference, not a main: the Casas-Alvero conjecture of (1.1) over every algebraically closed
field of characteristic zero. -/
def CasasAlveroConjecture : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : K[X]),
    0 < f.natDegree → HasCasasAlveroProperty f →
      ∃ u α : K, f = C u * (X - C α) ^ f.natDegree

end CasasAlveroThreeTerm
