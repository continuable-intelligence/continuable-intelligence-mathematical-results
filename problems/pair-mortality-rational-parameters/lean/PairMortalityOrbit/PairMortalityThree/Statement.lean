import Mathlib

/-!
# Pair mortality of 3 × 3 rational matrices reduced to a plane family

O. Bournez and M. Branicky, *On matrix mortality in low dimensions*, Problem 14 of V. D. Blondel,
E. D. Sontag, M. Vidyasagar and J. C. Willems (eds.), *Open Problems in Mathematical Systems and
Control Theory*, Springer 1999, Section 1.1:

> A set F = {A1, ..., Am} of n × n matrices is said to be mortal if there exist integers k ≥ 1
> and i1, i2, ..., ik ∈ {1, ..., m} such that Ai1 Ai2 ··· Aik = 0. [...] However, the general
> complexity of Mortality(2) and Pair-Mortality(n), n < 27, remains unknown.

J. Cassaigne, V. Halava, T. Harju and F. Nicolas (arXiv:1404.0644v3, Section 5.1) name the cell
`M_3(2)` (pairs of 3 × 3 integer matrices) as open; the question here asks it over `ℚ`.

`Mortal F` is the definition of the source: a nonempty finite word over `F` whose product is the
zero matrix. It is stated for any set of square matrices, so it also applies to an infinite family.

`planeFamily A C L k = L * A ^ k * C` is a 2 × 2 rational matrix. `Statement` reduces every
instance of the cell with a singular generator to the mortality of such a family:

* every singular `B ∈ M_3(ℚ)` factors as `B = C * L` through `ℚ²`;
* for every `A ∈ M_3(ℚ)` and every factorization `B = C * L` (no condition on `A` and none on
  the factorization), the pair `{A, B}` is mortal if and only if the family
  `{L A^k C : k ≥ 0}` of 2 × 2 matrices is mortal;
* the family is C-finite of order three: by Cayley–Hamilton,
  `M_{k+3} = c₂ M_{k+2} + c₁ M_{k+1} + c₀ M_k` with `X³ - c₂X² - c₁X - c₀` the characteristic
  polynomial of `A`.

The transfer is Lemma 6 of Cassaigne–Halava–Harju–Nicolas (arXiv:1404.0644v3), carried from a
row and a column to a factorization through a plane; a check, with credit to them.
-/

set_option autoImplicit false

namespace PairMortalityThree

open Matrix

/-- A set of square matrices is mortal if some nonempty finite product of its members
(repetitions allowed, in any order) is the zero matrix. -/
def Mortal {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (F : Set (Matrix n n R)) :
    Prop :=
  ∃ w : List F, w ≠ [] ∧ (w.map Subtype.val).prod = 0

/-- The plane family of `A` along the factorization `C * L`: `k ↦ L * A ^ k * C`. -/
def planeFamily (A : Matrix (Fin 3) (Fin 3) ℚ) (C : Matrix (Fin 3) (Fin 2) ℚ)
    (L : Matrix (Fin 2) (Fin 3) ℚ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  L * A ^ k * C

/-- Every singular `B ∈ M_3(ℚ)` factors through the plane, and for every `A` and every such
factorization `B = C * L` the pair `{A, B}` is mortal if and only if the order-three C-finite
family `L A^k C` of 2 × 2 rational matrices is mortal. -/
def Statement : Prop :=
  (∀ B : Matrix (Fin 3) (Fin 3) ℚ, B.det = 0 →
      ∃ (C : Matrix (Fin 3) (Fin 2) ℚ) (L : Matrix (Fin 2) (Fin 3) ℚ), B = C * L) ∧
  ∀ (A : Matrix (Fin 3) (Fin 3) ℚ) (C : Matrix (Fin 3) (Fin 2) ℚ) (L : Matrix (Fin 2) (Fin 3) ℚ),
    (Mortal ({A, C * L} : Set (Matrix (Fin 3) (Fin 3) ℚ)) ↔
        Mortal (Set.range (planeFamily A C L))) ∧
      ∀ k : ℕ, planeFamily A C L (k + 3) =
        -(A.charpoly.coeff 2) • planeFamily A C L (k + 2)
          - A.charpoly.coeff 1 • planeFamily A C L (k + 1)
          - A.charpoly.coeff 0 • planeFamily A C L k

end PairMortalityThree
