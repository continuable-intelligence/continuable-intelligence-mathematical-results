import MubSixMaximum.Statement

set_option autoImplicit false

/-!
# The residue rank law

At a place `P | 2` of the field of the scaled entries with `conj P = P` and residue field
`F = O / P` (`F = 𝔽_{2^f}` for residue degree `f`), the Gram identity `E_y E_yᴴ = 2 k` reduces
modulo `P` (`2 ∈ P`) to `E₀ (E₀^σ)ᵀ = 0`, `σ` the action of conjugation on `F` and `E₀` the
residue matrix of `E_y`.

* `rank_le_rank_map`: a ring automorphism `σ` of a field does not lower the rank of a matrix.
* `two_mul_rank_le_of_mul_map_transpose`: `E (E^σ)ᵀ = 0` forces `2 rank E ≤ n` (the row space of
  `E` is totally isotropic for the nondegenerate `σ`-sesquilinear form; here through Sylvester's
  inequality `rank E + rank (E^σ)ᵀ ≤ n`).

No `decide`.
-/

namespace MubSixMaximum

open Matrix

/-- A ring automorphism of a field does not lower the rank of a matrix. -/
theorem rank_le_rank_map {K : Type*} [Field K] (σ : K ≃+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : A.rank ≤ (A.map σ).rank := by
  unfold Matrix.rank
  have hmem : ∀ w ∈ LinearMap.range A.mulVecLin,
      (fun i => σ (w i)) ∈ LinearMap.range (A.map σ).mulVecLin := by
    intro w hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
    refine LinearMap.mem_range.2 ⟨fun i => σ (v i), funext fun i => ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
      map_mul]
  let j : LinearMap.range A.mulVecLin →+ LinearMap.range (A.map σ).mulVecLin :=
    { toFun := fun w => ⟨fun i => σ (w.1 i), hmem w.1 w.2⟩
      map_zero' := by
        ext i
        simp
      map_add' := fun x y => by
        ext i
        simp }
  have hj : Function.Injective j := by
    intro x y hxy
    ext i
    have := congrArg (fun w : LinearMap.range (A.map σ).mulVecLin => w.1 i) hxy
    simpa [j] using this
  have hc : ∀ (r : K) (w : LinearMap.range A.mulVecLin), j (r • w) = σ r • j w := by
    intro r w
    ext i
    simp [j]
  have h := rank_le_of_surjective_injective σ j σ.surjective hj hc
  exact Module.finrank_le_finrank_of_rank_le_rank (by simpa only [Cardinal.lift_id] using h)
    (Module.rank_lt_aleph0 (R := K) (M := LinearMap.range (A.map σ).mulVecLin))

/-- `E (E^σ)ᵀ = 0` forces `2 rank E ≤ n`. -/
theorem two_mul_rank_le_of_mul_map_transpose {K : Type*} [Field K] (σ : K ≃+* K) {n : ℕ}
    (E : Matrix (Fin n) (Fin n) K) (h : E * (E.map σ)ᵀ = 0) : 2 * E.rank ≤ n := by
  have h1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  rw [Matrix.rank_transpose, Fintype.card_fin] at h1
  have h2 := rank_le_rank_map σ E
  omega

end MubSixMaximum
