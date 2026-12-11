import Mathlib

set_option autoImplicit false

/-!
# Eigenvalues and singular values of a product of two sectorial matrices

`A` and `B` are complex `n × n` matrices with numerical range in the sectors
`S_α = {z : Re z > 0, |Im z| ≤ tan α * Re z}` and `S_β`, with `0 ≤ α, β < π / 2`. These are the
sectors of Drury and Lin, *Singular value inequalities for matrices with numerical ranges in a
sector*, Oper. Matrices 8 (2014), and of F. Zhang, *A matrix decomposition and its applications*,
Linear Multilinear Algebra 63 (2015). The statement compares the eigenvalues and the singular values
of `A * B` with those of `Re A * Re B`.
-/

namespace SectorialProduct

open Matrix Real

variable {n : ℕ}

/-- The numerical range of `A` lies in the sector of half-angle `α`:
`Re ⟨x, A x⟩ > 0` and `|Im ⟨x, A x⟩| ≤ tan α · Re ⟨x, A x⟩` for all `x ≠ 0`. -/
def Sector (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re ∧
    |(star x ⬝ᵥ A *ᵥ x).im| ≤ tan α * (star x ⬝ᵥ A *ᵥ x).re

/-- The Hermitian part `Re A = (A + Aᴴ) / 2`. -/
noncomputable def hermitianPart (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (A + Aᴴ)

/-- The moduli of the `n` eigenvalues (the roots of the characteristic polynomial, with
multiplicity), in decreasing order. -/
noncomputable def moduli (M : Matrix (Fin n) (Fin n) ℂ) : List ℝ :=
  (M.charpoly.roots.map fun z => ‖z‖).sort (· ≥ ·)

/-- The product of the `k` largest moduli of eigenvalues. -/
noncomputable def largest (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((moduli M).take k).prod

/-- The product of the `k` smallest moduli of eigenvalues (`k ≤ n`). -/
noncomputable def smallest (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((moduli M).drop (n - k)).prod

/-- The product of the `k` largest singular values. -/
noncomputable def singular (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∏ j ∈ Finset.range k, (toEuclideanLin M).singularValues j

/-- The numbers `c` with `f (A * B) ≤ c * f (Re A * Re B)` for all sectorial `A`, `B`. -/
def UpperConstants (α β : ℝ) (f : Matrix (Fin n) (Fin n) ℂ → ℝ) : Set ℝ :=
  {c | ∀ A B, Sector α A → Sector β B → f (A * B) ≤ c * f (hermitianPart A * hermitianPart B)}

/-- The numbers `c` with `c * f (Re A * Re B) ≤ f (A * B)` for all sectorial `A`, `B`. -/
def LowerConstants (α β : ℝ) (f : Matrix (Fin n) (Fin n) ℂ → ℝ) : Set ℝ :=
  {c | ∀ A B, Sector α A → Sector β B → c * f (hermitianPart A * hermitianPart B) ≤ f (A * B)}

/-- The number `(1 + (n - 1) sin α) (1 + (n - 1) sin β)`. -/
noncomputable def sineFactor (n : ℕ) (α β : ℝ) : ℝ :=
  (1 + (n - 1) * sin α) * (1 + (n - 1) * sin β)

/-- For all `n`, `0 ≤ α, β < π / 2` and `k ≤ n`:

1. The least constant in `∏ (k largest |λ| of A B) ≤ c ∏ (k largest λ of Re A Re B)` is
   `(cos α cos β)⁻¹ ^ k`.
2. The greatest constant in `c ∏ (k smallest λ of Re A Re B) ≤ ∏ (k smallest |λ| of A B)` is `1`.
3. For the products of all `n` singular values the best constants are `(cos α cos β)⁻¹ ^ n` and `1`.
4. The constant `(sineFactor n α β)⁻¹ ^ k` is admissible in
   `c ∏ (k largest λ of Re A Re B) ≤ ∏ (k largest |λ| of A B)`, and the constant
   `(cos α cos β)⁻¹ ^ n * sineFactor n α β ^ (n - k)` is admissible in
   `∏ (k smallest |λ| of A B) ≤ c ∏ (k smallest λ of Re A Re B)`.

For `1 ≤ k < n`:

5. The constants in the two inequalities of item 4 are at most `((1 + sin α) (1 + sin β))⁻¹` and at
   least `((1 - sin α) (1 - sin β))⁻¹` respectively.
6. If `α > 0` or `β > 0`, then the products of the `k` largest singular values of `A B` and of
   `Re A Re B` are not comparable: there is no upper constant and no positive lower constant.

For `n = 2`, `k = 1`:

7. The two constants of item 5 are the best ones. -/
def Statement : Prop :=
  ∀ (n k : ℕ) (α β : ℝ), 0 ≤ α → α < π / 2 → 0 ≤ β → β < π / 2 → k ≤ n →
    IsLeast (UpperConstants (n := n) α β (largest k)) ((cos α * cos β)⁻¹ ^ k) ∧
    IsGreatest (LowerConstants (n := n) α β (smallest k)) 1 ∧
    (IsLeast (UpperConstants (n := n) α β (singular n)) ((cos α * cos β)⁻¹ ^ n) ∧
      IsGreatest (LowerConstants (n := n) α β (singular n)) 1) ∧
    ((sineFactor n α β)⁻¹ ^ k ∈ LowerConstants (n := n) α β (largest k) ∧
      (cos α * cos β)⁻¹ ^ n * sineFactor n α β ^ (n - k) ∈
        UpperConstants (n := n) α β (smallest k)) ∧
    (1 ≤ k → k < n →
      (∀ c ∈ LowerConstants (n := n) α β (largest k), c ≤ ((1 + sin α) * (1 + sin β))⁻¹) ∧
      (∀ c ∈ UpperConstants (n := n) α β (smallest k), ((1 - sin α) * (1 - sin β))⁻¹ ≤ c) ∧
      (0 < α ∨ 0 < β →
        UpperConstants (n := n) α β (singular k) = ∅ ∧
        ∀ c ∈ LowerConstants (n := n) α β (singular k), c ≤ 0)) ∧
    (n = 2 → k = 1 →
      IsGreatest (LowerConstants (n := n) α β (largest k)) ((1 + sin α) * (1 + sin β))⁻¹ ∧
      IsLeast (UpperConstants (n := n) α β (smallest k)) ((1 - sin α) * (1 - sin β))⁻¹)

end SectorialProduct
