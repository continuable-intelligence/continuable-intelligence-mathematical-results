import CasasAlveroThreeTerm.Statement

set_option autoImplicit false

/-!
# The Casas-Alvero conjecture on the support `{2, q, 2q - 1}` in degree `2q`

Source of the property (Castryck, Laterveer, Ounaïes, arXiv:1208.5404v1, (1.1)): "Conjecture 1
(The Casas-Alvero conjecture, 2001). Let f(x) in C[x] be of degree d > 0 and suppose that for each
j = 1, ..., d - 1 there exists an a in C such that f(a) = f^(j)(a) = 0, where f^(j)(x) denotes the
jth derivative. Then f(x) is the dth power of a linear polynomial."

Source of the stratification (Marashdeh, arXiv:2608.14726v1, Sec. 1 and Sec. 2): a monic `f` of
degree `d` is in centred normal form when `f = x^d + Σ_{m=2}^{d-1} a_m x^{d-m}`, with support
`{m : a_m ≠ 0}`; Theorem D of that preprint excludes supports of one and two elements in
characteristic zero.

`Statement` is the conjecture on one family of three-element supports: in degree `d = 2q` the
support `{2, q, 2q - 1}`, that is the polynomials `x^(2q) + a x^(2q-2) + b x^q + c x` with
`a b c ≠ 0`, over every algebraically closed field of characteristic zero (the complex numbers
among them). Such a polynomial is never a `(2q)`-th power of a linear polynomial (its coefficient
at `x^(2q-1)` is `0` and its coefficient at `x^(2q-2)` is `a ≠ 0`), so on this family the
conclusion of the conjecture is exactly the failure of the property. The exact statement with
the range q ≥ 15 is ours. The impossibility of the support {2, m, 2m − 1} is stated with an
argument in an unrefereed AI-generated manuscript of 2026-12-13 (Cuixjnoob/AI4Maths, CasasAlvero,
f2385656; for odd 3 ≤ m < 100000 the argument rests on a script we have not run); see the note.

The statement covers the integers `q ≥ 15`; the values `q ≤ 14` are outside it.

The property `HasCasasAlveroProperty` is defined in the module `CasasAlveroThreeTerm.Statement`,
used here through a byte-identical copy of that module.
-/

namespace CasasAlveroSupportF1

open Polynomial CasasAlveroThreeTerm

/-- **Main statement (support `{2, q, 2q - 1}`, `q ≥ 15`).** Over every algebraically closed field
of characteristic zero, for every `q ≥ 15` and all nonzero `a, b, c`, the polynomial
`X^(2q) + a X^(2q-2) + b X^q + c X` does not have the Casas-Alvero property. -/
def Statement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ), 15 ≤ q →
    ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ¬ HasCasasAlveroProperty (X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X)

end CasasAlveroSupportF1
