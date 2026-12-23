import Mathlib

/-!
# Rota's basis conjecture for all binary matroids

Rota's basis conjecture as stated by T. Y. Chow (SIAM J. Discrete Math. 23 (2009) 369-371,
Conjecture 1): "Let M be a matroid of rank n on n2 elements that is a disjoint union of n bases
B1, B2, ..., Bn. Then there exists an n × n grid G containing each element of M exactly once, such
that for every i the elements of Bi appear in the ith row of G and such that every column of G is a
basis of M." `Statement` is this sentence for every binary matroid, with `n` pairwise disjoint
bases inside a ground set that may hold further elements (the grid uses the elements of the bases).

Objects: `Matroid`, `Matroid.IsBase`, `Matroid.eRank` and `LinearIndepOn` of Mathlib. Mathlib
has no notion of a representable matroid; `IsBinary` is the textbook one (the vector matroid of
a matrix over the field with two elements whose columns are labelled by the ground set).
-/

set_option autoImplicit false

namespace RotaBinary

open Set

universe u

/-- The matroid `M` is binary: for some `m` a labelling `φ` of the elements by vectors of
`Fin m → ZMod 2` (the columns of an `m`-row matrix over the field with two elements) represents it,
that is, a set is independent in `M` exactly when it lies in the ground set and the labels of its
elements are linearly independent as a family indexed by the set (two parallel elements carry equal
labels, a loop carries the zero label). -/
def IsBinary {α : Type u} (M : Matroid α) : Prop :=
  ∃ (m : ℕ) (φ : α → Fin m → ZMod 2),
    ∀ I : Set α, M.Indep I ↔ I ⊆ M.E ∧ LinearIndepOn (ZMod 2) φ I

/-- An `n × n` grid `g` with rows `B 0, …, B (n - 1)` whose columns are bases of `M`: row `i` lists
every element of `B i` exactly once (`g i` maps `Fin n` bijectively onto `B i`), and for every `j`
the set `{g 0 j, …, g (n - 1) j}` of the entries of column `j` is a basis of `M`. -/
def IsRotaGrid {α : Type u} (M : Matroid α) {n : ℕ} (B : Fin n → Set α)
    (g : Fin n → Fin n → α) : Prop :=
  (∀ i, BijOn (g i) univ (B i)) ∧ ∀ j, M.IsBase (range fun i => g i j)

/-- **Rota's basis conjecture for all binary matroids.** For every binary matroid `M` of rank `n`
and every `n` pairwise disjoint bases `B 0, …, B (n - 1)` of `M`, their `n²` elements can be
arranged into an `n × n` grid whose rows are the `B i` and whose columns are bases of `M`. -/
def Statement : Prop :=
  ∀ (α : Type u) (M : Matroid α), IsBinary M →
    ∀ n : ℕ, M.eRank = n →
      ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) →
        Pairwise (fun i j => Disjoint (B i) (B j)) →
          ∃ g : Fin n → Fin n → α, IsRotaGrid M B g

end RotaBinary
