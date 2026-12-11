import PartitionDiameter.Polytope

/-!
# The diameter of partition polytopes: the coefficient `4/3 + ε`

The definitions follow Borgwardt, Dvorak, Frederickson, Nix and Yoo, *Improved Decomposition Bounds
for Partition Polytopes and Odd-Covers*, arXiv:2507.12748v2, Section 1.1. Conjecture 1.3 there asks
for a constant `c` such that the diameter of every partition polytope `PP(κ₁, …, κₙ)` is at most
`⌈4κ₁/3⌉ + c`; the bound proved there is `κ₁ + ⌈κ₂/2⌉`.
-/

set_option autoImplicit false

namespace PartitionPolytope

open Finset

/-- A walk of `t` edges from `x` to `y` in the polytope `P`: consecutive vertices are different and
the segment between them is a face. -/
def EdgeWalk {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (t : ℕ) (x y : E) : Prop :=
  ∃ f : ℕ → E, f 0 = x ∧ f t = y ∧ (∀ i ≤ t, f i ∈ P.extremePoints ℝ) ∧
    ∀ i < t, f i ≠ f (i + 1) ∧ IsExtreme ℝ P (segment ℝ (f i) (f (i + 1)))

/-- For every `ε > 0` there is a constant `c` such that the diameter of every partition polytope
with largest cluster size `κ₁` is at most `(4/3 + ε) κ₁ + c`. -/
def StatementDiameter : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℕ, ∀ (m n : ℕ) (κ : Fin n → ℕ),
    ∀ x ∈ (partitionPolytope (Fin m) κ).extremePoints ℝ,
    ∀ y ∈ (partitionPolytope (Fin m) κ).extremePoints ℝ,
      ∃ t : ℕ, EdgeWalk (partitionPolytope (Fin m) κ) t x y ∧
        (t : ℝ) ≤ (4 / 3 + ε) * (univ.sup κ : ℕ) + c

/-- The coefficient `4/3 + ε` is sufficient for all pairs of partitions of the same shape, with an
additive constant that depends on `ε` only. -/
def StatementAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℕ, ∀ (m n : ℕ) (p p' : Fin m → Fin n), shape p = shape p' →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p',
      (w.length : ℝ) ≤ (4 / 3 + ε) * maxOutDegree p p' + c

/-- The same bound with the size of a largest cluster. -/
def StatementAsymptoticSize : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℕ, ∀ (m n : ℕ) (p p' : Fin m → Fin n), shape p = shape p' →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p',
      (w.length : ℝ) ≤ (4 / 3 + ε) * maxSize p + c

end PartitionPolytope
