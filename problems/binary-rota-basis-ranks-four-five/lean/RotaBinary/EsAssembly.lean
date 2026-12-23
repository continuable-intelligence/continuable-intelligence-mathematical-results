import RotaBinary.Cut211
import RotaBinary.EsTransport
import RotaBinary.HalfTransport

/-!
# The sparse-edge case: the assembly at an oriented pivot

* `flatY_swap01`: exchanging coordinates 0, 1 of the four vectors changes the sign of `flatY`,
  which in characteristic 2 is no change.
* **`r2'_three_of_es_pivot`**: on a frame of three bases with sparse edges, a vector `A 1 (β 0)`
  of row 1 that is the endpoint `A 0 (α 1)` or the diagonal `A 0 (α 0) + A 0 (α 1)` of the pivot
  edge gives a placement with independent column normals. The frame is moved into pivot
  coordinates (`esHyp_flatCoord`), the sparse-edge Y-lemma `esGood_es` gives the orderings, and
  the half case closes: at an endpoint by `r2'_three_of_half_endpoint`; at the diagonal by
  `r2'_three_of_half`, at `α` when `b1 0 + w1 0 ≠ 0`, else at `α * swap 0 1` (then
  `b1 1 + w1 1 ≠ 0` since `b1 ≠ w1` have one class; the diagonal, the classes and `ω` are kept,
  and `flatY` by `flatY_swap01`).

## decide sites

The fixed fact `(2 : ZMod 2) = 0` and inequalities of fixed indices of Fin 4 only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Exchanging coordinates 0, 1 keeps `flatY` (characteristic 2). -/
theorem flatY_swap01 (b2 w2 b3 w3 : Fin 4 → ZMod 2) :
    flatY (fun r => b2 (Equiv.swap 0 1 r)) (fun r => w2 (Equiv.swap 0 1 r))
      (fun r => b3 (Equiv.swap 0 1 r)) (fun r => w3 (Equiv.swap 0 1 r)) = flatY b2 w2 b3 w3 := by
  have s0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have s1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have s2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have s3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h2 : (2 : ZMod 2) = 0 := by decide
  unfold flatY minor2
  simp only [s0, s1, s2, s3]
  linear_combination (-((b2 1 * w2 3 - b2 3 * w2 1) * (b3 0 * w3 2 - b3 2 * w3 0) -
    (b2 0 * w2 3 - b2 3 * w2 0) * (b3 1 * w3 2 - b3 2 * w3 1))) * h2

/-- **The sparse-edge case at an oriented pivot.** -/
theorem r2'_three_of_es_pivot (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hE : EdgeSparse A) (α β : Equiv.Perm (Fin 4))
    (hpiv : A 1 (β 0) = A 0 (α 1) ∨ A 1 (β 0) = A 0 (α 0) + A 0 (α 1)) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hocc : A 1 (β 0) ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)} := by
    rcases hpiv with h | h
    · rw [h]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [h]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨β', γ, hb0, hcl, hne, hω, hY⟩ := esGood_es _ _ (esHyp_flatCoord A hA hE α β hocc)
  have hc2 : flatCoord A α 2 (γ 1) 2 = flatCoord A α 1 ((β * β') 1) 2 := congrArg Prod.fst hcl
  have hc3 : flatCoord A α 2 (γ 1) 3 = flatCoord A α 1 ((β * β') 1) 3 := congrArg Prod.snd hcl
  have hb : (β * β') 0 = β 0 := by rw [Equiv.Perm.mul_apply, hb0]
  rcases hpiv with h | h
  · exact r2'_three_of_half_endpoint A hA hE α (β * β') γ (by rw [hb]; exact h) hc2 hc3 hω hY
  · set M := colMat fun k => A 0 (α k) with hMdef
    have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
    have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
    have hMa : ∀ k, M *ᵥ Pi.single k 1 = A 0 (α k) := fun k => colMat_mulVec_single _ k
    have hNa : ∀ k, M⁻¹ *ᵥ A 0 (α k) = Pi.single k 1 := by
      intro k
      rw [← hMa k, mulVec_mulVec, hNM, one_mulVec]
    have hd : flatCoord A α 1 ((β * β') 0) = Pi.single 0 1 + Pi.single 1 1 := by
      rw [hb]
      change M⁻¹ *ᵥ A 1 (β 0) = _
      rw [h, mulVec_add, hNa 0, hNa 1]
    have h2 : (2 : ZMod 2) = 0 := by decide
    by_cases hx : flatCoord A α 1 ((β * β') 1) 0 + flatCoord A α 2 (γ 1) 0 = 0
    · set s : Equiv.Perm (Fin 4) := Equiv.swap 0 1 with hsdef
      have s0 : s 0 = 1 := Equiv.swap_apply_left 0 1
      have s1 : s 1 = 0 := Equiv.swap_apply_right 0 1
      have s2 : s 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have s3 : s 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hs : ∀ i k r, flatCoord A (α * s) i k r = flatCoord A α i k (s r) := fun i k r => by
        rw [flatCoord_mul A hA α s]
      have hx1 : flatCoord A α 1 ((β * β') 1) 1 + flatCoord A α 2 (γ 1) 1 ≠ 0 := by
        intro h1
        have e0 : flatCoord A α 1 ((β * β') 1) 0 = flatCoord A α 2 (γ 1) 0 := by
          linear_combination hx - flatCoord A α 2 (γ 1) 0 * h2
        have e1 : flatCoord A α 1 ((β * β') 1) 1 = flatCoord A α 2 (γ 1) 1 := by
          linear_combination h1 - flatCoord A α 2 (γ 1) 1 * h2
        apply hne
        change flatCoord A α 1 ((β * β') 1) = flatCoord A α 2 (γ 1)
        funext r
        fin_cases r
        · exact e0
        · exact e1
        · exact hc2.symm
        · exact hc3.symm
      refine r2'_three_of_half A hA (α * s) (β * β') γ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hs, s1, hd]
        simp
      · rw [hs, s2, hd]
        simp
      · rw [hs, s3, hd]
        simp
      · rw [hs, hs, s2]
        exact hc2
      · rw [hs, hs, s3]
        exact hc3
      · rw [hs, hs, s0]
        exact hx1
      · rw [hs, hs, hs, hs, s2, s3]
        exact hω
      · rw [flatCoord_mul A hA α s 1 ((β * β') 2), flatCoord_mul A hA α s 2 (γ 2),
          flatCoord_mul A hA α s 1 ((β * β') 3), flatCoord_mul A hA α s 2 (γ 3), hsdef,
          flatY_swap01]
        exact hY
    · refine r2'_three_of_half A hA α (β * β') γ ?_ ?_ ?_ hc2 hc3 hx hω hY
      · rw [hd]
        simp
      · rw [hd]
        simp
      · rw [hd]
        simp

end RotaBinary
