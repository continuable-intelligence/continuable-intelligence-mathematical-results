import CasasAlveroSupportF1.Sanity
import CasasAlveroThreeTerm.ArchE

set_option autoImplicit false

/-!
# Proof of `Statement`

The chain, in the copied modules `CasasAlveroThreeTerm.*` (byte-identical copies):

* `poly_eq_threeTerm` (Sanity of this project): the polynomial of `Statement` is
  `threeTerm (2q) 2 q (2q - 1) a b c`;
* `normalForm_of_hasCA` (`CasasAlveroThreeTerm.NormalForm`): the Casas-Alvero property of a
  three-term polynomial with nonzero coefficients on a support `2 ≤ m₁ < m₂ < m₃ ≤ d - 1` gives a
  solution of the normal form `NormalForm K d m₁ m₂ m₃`;
* `normalForm_complex` (`CasasAlveroThreeTerm.Trans`): a solution of the normal form over a field
  of characteristic zero gives one over `ℂ`;
* `not_normalForm_F₁_complex` (`CasasAlveroThreeTerm.ArchE`): the normal form of the support
  `(2q, 2, q, 2q - 1)` has no complex solution once `q ≥ 15`.

The side conditions `2 ≤ 2 < q < 2q - 1 ≤ 2q - 1` and `0 < 2 < q < 2q - 1 < 2q` hold for `q ≥ 15`.
-/

namespace CasasAlveroSupportF1

open Polynomial CasasAlveroThreeTerm

/-- For `q ≥ 15` the Casas-Alvero property of the polynomial of `Statement` gives a solution of the
normal form of the support `(2q, 2, q, 2q - 1)` over the field itself. -/
lemma normalForm_of_poly {K : Type} [Field K] [CharZero K] {q : ℕ} (hq : 15 ≤ q) {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hCA : HasCasasAlveroProperty
      (X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X)) :
    NormalForm K (2 * q) 2 q (2 * q - 1) := by
  obtain ⟨h1, h12, h23, h3⟩ := support_conditions hq
  rw [poly_eq_threeTerm (by omega)] at hCA
  exact normalForm_of_hasCA h1 h12 h23 h3 ha hb hc hCA

/-- **Main theorem.** Over every algebraically closed field of characteristic zero, for every
`q ≥ 15` and all nonzero `a, b, c`, the polynomial `X^(2q) + a X^(2q-2) + b X^q + c X` does not
have the Casas-Alvero property. -/
theorem main : Statement := by
  intro K _ _ _ q hq a b c ha hb hc hCA
  exact not_normalForm_F₁_complex hq
    (normalForm_complex (by omega) (by omega) (by omega) (by omega)
      (normalForm_of_poly hq ha hb hc hCA))

end CasasAlveroSupportF1
