import PolyakMisspecified.Upper
import PolyakMisspecified.Attained
import PolyakMisspecified.Factor

set_option autoImplicit false

/-!
# The main theorem
-/

namespace PolyakMisspecified

universe u

/-- The radius is exactly `δ / s`, with a geometric rate whose one-step factor is exact. -/
theorem main : Statement.{u} := ⟨upper, attained, factorAttained⟩

/-- The hypotheses of the three parts of `Statement` hold jointly: a two-cycle of `‖x‖` on the line
with `s = G = δ = 1`; the line with `s = 1 < G = 2`, `δ = 1`; the Euclidean plane with
`s = 1 < G = 2`, `δ = 1` and `d = 2`. -/
theorem main_witness :
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (s G δ : ℝ)
      (_ : 0 < s) (_ : s ≤ G) (_ : 0 ≤ δ) (f : E → ℝ) (x : ℕ → E)
      (_ : SharpLipschitz s G f) (_ : IsPolyakOrbit f δ x) (_ : ℕ), True) ∧
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : Nontrivial E)
      (s G δ : ℝ) (_ : 0 < s) (_ : s ≤ G) (_ : 0 < δ), True) ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : 1 < Module.rank ℝ E) (s G δ d : ℝ) (_ : 0 < s) (_ : s ≤ G) (_ : 0 ≤ δ)
      (_ : δ / s < d), True := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, -, -⟩ := norm_two_cycle (E := ℝ) (s := 1) (δ := 1) one_pos one_pos
      (e := 1) (by simp)
    exact ⟨ℝ, inferInstance, inferInstance, 1, 1, 1, one_pos, le_rfl, zero_le_one, _, x,
      sharpLipschitz_norm one_pos le_rfl, hx, 0, trivial⟩
  · exact ⟨ℝ, inferInstance, inferInstance, inferInstance, 1, 2, 1, one_pos, one_le_two, one_pos,
      trivial⟩
  · refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, ?_, 1, 2, 1, 2, one_pos,
      one_le_two, zero_le_one, by norm_num, trivial⟩
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two

end PolyakMisspecified
