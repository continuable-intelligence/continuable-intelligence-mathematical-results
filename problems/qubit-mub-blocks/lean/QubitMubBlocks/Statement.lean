import Mathlib

/-!
# Block-diagonal pairs of orthonormal bases in every dimension

The incompatibility depolarising robustness of a pair of measurements (arXiv:1906.00448v5,
Definition 3, Eq. (2), with the noise (22) of Section III.A) and the number of Eq. (80), as in the
case `d = 3`; the conjecture of Section IV.C.2 for the pairs of orthonormal bases of `ℂ^d` whose
overlap matrix is block diagonal, with blocks of size at most three, after a permutation of the rows
and a permutation of the columns.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace QubitMubBlocks

/-- Orthonormal bases of `ℂ^d` with the standard inner product. -/
abbrev Bases (d : ℕ) := OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))

/-- The rank-one projective measurement `A_i = |a_i⟩⟨a_i|` of a basis. -/
noncomputable def measurement {d : ℕ} (a : Bases d) (i : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  vecMulVec (a i).ofLp (star (a i).ofLp)

/-- Two families `A`, `B` of matrices are jointly measurable: they are the two marginals of a family
`G` of positive semidefinite matrices. -/
def JointlyMeasurable {d m n : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ G : Fin m → Fin n → Matrix (Fin d) (Fin d) ℂ,
    (∀ i j, (G i j).PosSemidef) ∧ (∀ i, ∑ j, G i j = A i) ∧ (∀ j, ∑ i, G i j = B j)

/-- The depolarised family `η A_i + (1 - η) tr(A_i) 1 / d`. -/
noncomputable def depolarise {d m : ℕ} (η : ℝ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  (η : ℂ) • A i + ((1 - η : ℝ) * (A i).trace / d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The incompatibility depolarising robustness `η^d`: the supremum of the `η ∈ [0, 1]` for
which the depolarised families are jointly measurable. -/
noncomputable def robustness {d m n : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {η : ℝ | 0 ≤ η ∧ η ≤ 1 ∧ JointlyMeasurable (depolarise η A) (depolarise η B)}

/-- The number `(1/2) (1 + √2 / (d + √2))` of Eq. (80). -/
noncomputable def qMUBValue (d : ℕ) : ℝ := 1 / 2 * (1 + √2 / (d + √2))

/-- The overlap matrix `(⟨a_i, b_j⟩)` of the pair is block diagonal, with blocks of size at most
three, after a permutation `σ` of the rows and a permutation `τ` of the columns: the block of the
index `i` is `blk i`, the blocks are consecutive (`blk` is monotone), each has at most three
indices, and the overlaps between different blocks vanish. -/
def BlockThree {d : ℕ} (a b : Bases d) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin d)) (blk : Fin d → ℕ), Monotone blk ∧
    (∀ k, (Finset.univ.filter fun i => blk i = k).card ≤ 3) ∧
    ∀ i j, blk i ≠ blk j → ⟪a (σ i), b (τ j)⟫_ℂ = 0

/-- The overlap matrix of the pair qMUB of `ℂ^d` (Eq. (78) for `d = 3`): the block
`(1/√2) [[1, 1], [1, -1]]` on the first two indices and the identity on the others. -/
noncomputable def qMUBMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := fun i j =>
  if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then
    (if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -1 / (√2 : ℝ) else 1 / (√2 : ℝ))
  else if i = j then 1 else 0

/-- The pair `a`, `b` is a pair qMUB of `ℂ^d`. -/
def IsQMUB {d : ℕ} (a b : Bases d) : Prop := ∀ i j, ⟪a i, b j⟫_ℂ = qMUBMatrix d i j

/-- Every dimension, block-diagonal pairs. For every `d` and every pair of orthonormal bases of
`ℂ^d` whose overlap matrix is block diagonal with blocks of size at most three after permutations
of rows and columns, the pair depolarised with `η = (1/2) (1 + √2 / (d + √2))` is jointly
measurable, so its robustness is at least this number; for `d ≥ 2` every pair qMUB of `ℂ^d` is
such a pair and has exactly this robustness; so this number is the least robustness of these
pairs. -/
def Statement : Prop :=
  (∀ (d : ℕ) (a b : Bases d), BlockThree a b →
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) ∧
    qMUBValue d ≤ robustness (measurement a) (measurement b)) ∧
  (∀ d : ℕ, 2 ≤ d → ∀ a b : Bases d, IsQMUB a b →
    BlockThree a b ∧ robustness (measurement a) (measurement b) = qMUBValue d) ∧
  (∀ d : ℕ, 2 ≤ d →
    IsLeast {r : ℝ | ∃ a b : Bases d, BlockThree a b ∧
      r = robustness (measurement a) (measurement b)} (qMUBValue d))

end QubitMubBlocks
