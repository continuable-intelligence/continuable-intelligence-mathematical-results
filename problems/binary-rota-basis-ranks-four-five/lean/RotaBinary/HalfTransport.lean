import RotaBinary.HalfChoice
import RotaBinary.MixedTransport

/-!
# The sparse-edge case: the one-occupant pivot (X-step) and its transport

On a frame with sparse edges (`EdgeSparse`) the pivot edge `(A 0 (α 0), A 0 (α 1))` of row 0
holds one foreign vector `o = A 1 (β 0)`. Case P-exchange is used with `o` in column 0 beside a
vector `w0` of row 2, and a vector `b1` of row 1 beside a vector `w1` of row 2 of the same class in
column 1. By `flatX_half` the block `X` is
`(b1 0 + w1 0) * ω (class w0, class b1)`.

* `r2'_three_of_half`: the transport of this choice to the frame: in the coordinates of row 0
  ordered by `α`, `o` with coordinate 1 equal to 1 and coordinates 2, 3 zero, `b1`, `w1` of one
  class, a nonzero first factor, a nonzero form `ω` and a nonzero block `Y` of the remaining
  pairs give a placement with independent column normals.
* `notMem_edge_of_common` (the half law at an endpoint): if the occupant is a vector common
  to row 0 and row 1, no vector of row 2 lies on an edge of row 1 through it (sparse edges).
* `r2'_three_of_half_endpoint`: at an endpoint occupant (`o = A 0 (α 1)`) the first factor of
  `X` is never zero on a sparse-edge frame: `b1 0 + w1 0 = 0` would put `w1` on the row-1 edge
  `span (o, b1)`.
* `common_unique`: without a shared plane two rows have at most one common vector.

## decide sites

The fixed fact `(2 : ZMod 2) = 0` and inequalities of fixed indices of Fin 3 and Fin 4 only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- **The half law at an endpoint.** A vector common to rows `r` and `s`: on a frame with
sparse edges no vector of the third row `t` lies on an edge of row `s` through it. -/
theorem notMem_edge_of_common (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) (hE : EdgeSparse A)
    (r s t : Fin 3) (hrs : r ≠ s) (hts : t ≠ s) (hrt : r ≠ t) (k m m' l : Fin 4) (hmm : m ≠ m')
    (hk : A s m = A r k) :
    A t l ∉ Submodule.span (ZMod 2) {A s m, A s m'} := by
  intro hl
  refine hE s m m' hmm r k t l hrs hts (Or.inl hrt) ⟨?_, hl⟩
  rw [← hk]
  exact Submodule.subset_span (Set.mem_insert _ _)

/-- Without a shared plane two rows have at most one common vector. -/
theorem common_unique (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hS : ¬ SharedPlane A) (r s : Fin 3)
    (hrs : r ≠ s) (k k' m m' : Fin 4) (hkk : k ≠ k') (h : A s m = A r k)
    (h' : A s m' = A r k') : False := by
  have hmm : m ≠ m' := by
    intro he
    subst he
    exact (hA r).injective.ne hkk (h.symm.trans h')
  refine hS (sharedPlane_of A r s hrs k k' hkk m m' hmm ?_ ?_)
  · rw [h]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [h']
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- A vector equal to `u` in the coordinates `0, 2, 3` differs from `u` by a multiple of
`e 1`. -/
theorem eq_add_single_one (u v : Fin 4 → ZMod 2) (h0 : v 0 = u 0) (h2 : v 2 = u 2)
    (h3 : v 3 = u 3) : v = u + (v 1 - u 1) • Pi.single 1 1 := by
  funext r
  fin_cases r <;> simp [h0, h2, h3]

/-- **Case P-exchange at a one-occupant pivot** (the half choice, transported to the frame). -/
theorem r2'_three_of_half (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (α β γ : Equiv.Perm (Fin 4))
    (hd1 : flatCoord A α 1 (β 0) 1 = 1) (hd2 : flatCoord A α 1 (β 0) 2 = 0)
    (hd3 : flatCoord A α 1 (β 0) 3 = 0)
    (hc2 : flatCoord A α 2 (γ 1) 2 = flatCoord A α 1 (β 1) 2)
    (hc3 : flatCoord A α 2 (γ 1) 3 = flatCoord A α 1 (β 1) 3)
    (hX0 : flatCoord A α 1 (β 1) 0 + flatCoord A α 2 (γ 1) 0 ≠ 0)
    (hω : flatCoord A α 2 (γ 0) 3 * flatCoord A α 1 (β 1) 2 +
        flatCoord A α 2 (γ 0) 2 * flatCoord A α 1 (β 1) 3 ≠ 0)
    (hY : flatY (flatCoord A α 1 (β 2)) (flatCoord A α 2 (γ 2)) (flatCoord A α 1 (β 3))
      (flatCoord A α 2 (γ 3)) ≠ 0) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  refine r2'_three_of_flat A hA α β γ ?_ ?_ ?_ hY
  · unfold minor2
    rw [hd2, hd3]
    ring
  · unfold minor2
    rw [hc2, hc3]
    ring
  · rw [flatX_half _ _ _ _ hd1 hd2 hd3 hc2 hc3]
    exact mul_ne_zero hX0 hω

/-- **Case P-exchange at an endpoint occupant of a sparse-edge frame.** The occupant of the pivot
edge is the endpoint `A 0 (α 1)`; the first factor of `X` is then nonzero by sparse edges. -/
theorem r2'_three_of_half_endpoint (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hE : EdgeSparse A)
    (α β γ : Equiv.Perm (Fin 4)) (hβ0 : A 1 (β 0) = A 0 (α 1))
    (hc2 : flatCoord A α 2 (γ 1) 2 = flatCoord A α 1 (β 1) 2)
    (hc3 : flatCoord A α 2 (γ 1) 3 = flatCoord A α 1 (β 1) 3)
    (hω : flatCoord A α 2 (γ 0) 3 * flatCoord A α 1 (β 1) 2 +
        flatCoord A α 2 (γ 0) 2 * flatCoord A α 1 (β 1) 3 ≠ 0)
    (hY : flatY (flatCoord A α 1 (β 2)) (flatCoord A α 2 (γ 2)) (flatCoord A α 1 (β 3))
      (flatCoord A α 2 (γ 3)) ≠ 0) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set M := colMat fun k => A 0 (α k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have hMa : ∀ k, M *ᵥ Pi.single k 1 = A 0 (α k) := fun k => colMat_mulVec_single _ k
  have hd : flatCoord A α 1 (β 0) = Pi.single 1 1 := by
    change M⁻¹ *ᵥ A 1 (β 0) = _
    rw [hβ0, ← hMa 1, mulVec_mulVec, hNM, one_mulVec]
  have hX0 : flatCoord A α 1 (β 1) 0 + flatCoord A α 2 (γ 1) 0 ≠ 0 := by
    intro h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    have he : flatCoord A α 2 (γ 1) 0 = flatCoord A α 1 (β 1) 0 := by
      linear_combination h0 - flatCoord A α 1 (β 1) 0 * h2
    have hv := eq_add_single_one _ _ he hc2 hc3
    have hβ01 : β 0 ≠ β 1 := β.injective.ne (by decide)
    refine notMem_edge_of_common A hE 0 1 2 (by decide) (by decide) (by decide) (α 1) (β 0)
      (β 1) (γ 1) hβ01 hβ0 ?_
    refine Submodule.mem_span_pair.2
      ⟨flatCoord A α 2 (γ 1) 1 - flatCoord A α 1 (β 1) 1, 1, ?_⟩
    have hv' := congrArg (M *ᵥ ·) hv
    simp only [mulVec_add, mulVec_smul] at hv'
    change M *ᵥ (M⁻¹ *ᵥ A 2 (γ 1)) = M *ᵥ (M⁻¹ *ᵥ A 1 (β 1)) + _ at hv'
    rw [mulVec_back hMN, mulVec_back hMN, hMa 1, ← hβ0] at hv'
    rw [one_smul, add_comm]
    exact hv'.symm
  exact r2'_three_of_half A hA α β γ (by rw [hd]; simp) (by rw [hd]; simp) (by rw [hd]; simp)
    hc2 hc3 hX0 hω hY

end RotaBinary
