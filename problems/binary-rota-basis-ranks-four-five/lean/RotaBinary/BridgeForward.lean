import RotaBinary.Bridge
import RotaBinary.VectorMatroid

/-!
# The bridge, forward direction: the matroid form gives the vector form

Given `n` bases `B 0, …, B (n - 1)` of `𝔽₂ⁿ` (repetitions between rows allowed), label the `n²`
positions `(i, k)` by `B i k`. The vector matroid of this labelling is binary of rank `n`, and the
rows `{(i, 0), …, (i, n - 1)}` are pairwise disjoint bases: repeated vectors become parallel
elements. A grid for these rows is a family of row permutations with independent columns.
-/

set_option autoImplicit false

namespace RotaBinary

open Set

universe u

/-- The matroid form of Rota's basis conjecture for binary matroids (disjoint bases) implies the
vector form over `𝔽₂ⁿ` (arbitrary bases) in every dimension. -/
theorem vectorStatement_of_statement (h : Statement.{u}) : VectorStatement := by
  intro n B hB
  obtain _ | n := n
  · exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  let α := ULift.{u} (Fin (n + 1) × Fin (n + 1))
  let φ : α → Fin (n + 1) → ZMod 2 := fun p => B p.down.1 p.down.2
  let row : Fin (n + 1) → Set α := fun i => range fun k => ULift.up (i, k)
  have hrow : ∀ i, (vecMatroid φ).IsBase (row i) := fun i =>
    isBase_range_of_linearIndependent φ (f := fun k => ULift.up (i, k)) (hB i)
  have hrank : (vecMatroid φ).eRank = ((n + 1 : ℕ) : ℕ∞) :=
    eRank_vecMatroid φ (f := fun k => ULift.up (0, k)) (hB 0)
  have hdisj : Pairwise (fun i j => Disjoint (row i) (row j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', h'⟩
    exact hij (congrArg (fun p : α => p.down.1) h').symm
  obtain ⟨g, hrows, hcols⟩ :=
    h α (vecMatroid φ) (isBinary_vecMatroid φ) (n + 1) hrank row hrow hdisj
  let τ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) := fun i j => (g i j).down.2
  have hg : ∀ i j, g i j = ULift.up (i, τ i j) := by
    intro i j
    obtain ⟨k, hk⟩ := (hrows i).mapsTo (mem_univ j)
    simp [τ, ← hk]
  have hbij : ∀ i, Function.Bijective (τ i) := by
    intro i
    refine ⟨fun a b hab => (hrows i).injOn (mem_univ a) (mem_univ b) ?_, fun k => ?_⟩
    · rw [hg i a, hg i b, hab]
    · obtain ⟨j, -, hj⟩ := (hrows i).surjOn (⟨k, rfl⟩ : ULift.up (i, k) ∈ row i)
      exact ⟨j, by simp [τ, hj]⟩
  refine ⟨fun i => Equiv.ofBijective (τ i) (hbij i), fun j => ?_⟩
  have hind := (hcols j).indep
  rw [vecMatroid_indep_iff] at hind
  have hcol : (range fun i => g i j) = range fun i => ULift.up (i, τ i j) := by
    simp_rw [hg]
  rw [hcol, linearIndepOn_range_iff] at hind
  · exact hind
  · intro a b hab
    exact congrArg (fun p : α => p.down.1) hab

end RotaBinary
