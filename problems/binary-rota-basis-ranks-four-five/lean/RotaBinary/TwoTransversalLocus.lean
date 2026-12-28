import RotaBinary.ColumnPairCoupling
import RotaBinary.GreedyX

/-!
# Two column forms exist in every frame

Every row of a frame is a whole basis of `𝔽₂ⁿ⁺¹`; the greedy step `greedyX_fin` gives two
independent transversals `x`, `w` with `x i ≠ w i` in every row and distinct spans. Two distinct
hyperplanes are the kernels of two distinct nonzero forms, which are then a pair with X-columns.

* `xColumns2_of_spans_ne`: two independent transversals with distinct spans give `XColumns2`.
* **`pairLocusStatementAt`**: every frame of `n ≥ 1` bases of `𝔽₂ⁿ⁺¹` has two forms with X-columns;
  `pairLocusStatement` for every `n ≥ 4`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Two independent transversals that differ in every row and span distinct hyperplanes give a
pair of forms with X-columns. -/
theorem xColumns2_of_spans_ne {m : ℕ} (A : Fin (m + 1) → Fin (m + 2) → Fin (m + 2) → ZMod 2)
    (x w : Fin (m + 1) → Fin (m + 2)) (hxw : ∀ i, x i ≠ w i)
    (hx : LinearIndependent (ZMod 2) (fun i => A i (x i)))
    (hw : LinearIndependent (ZMod 2) (fun i => A i (w i)))
    (hne : Submodule.span (ZMod 2) (Set.range fun i => A i (x i)) ≠
      Submodule.span (ZMod 2) (Set.range fun i => A i (w i))) : XColumns2 A := by
  have hlt : ∀ y : Fin (m + 1) → Fin (m + 2), LinearIndependent (ZMod 2) (fun i => A i (y i)) →
      Submodule.span (ZMod 2) (Set.range fun i => A i (y i)) < ⊤ := fun y hy =>
    Submodule.lt_top_of_finrank_lt_finrank (by
      rw [finrank_span_eq_card hy, Fintype.card_fin, Module.finrank_fin_fun]
      omega)
  by_cases hle : Submodule.span (ZMod 2) (Set.range fun i => A i (w i)) ≤
      Submodule.span (ZMod 2) (Set.range fun i => A i (x i))
  · obtain ⟨y, hyx, hyw⟩ := SetLike.not_le_iff_exists.1 fun h => hne (le_antisymm h hle)
    obtain ⟨φ1, hφ1y, hφ1W⟩ := Submodule.exists_le_ker_of_notMem hyw
    obtain ⟨φ0, hφ0, hφ0X⟩ := Submodule.exists_le_ker_of_lt_top _ (hlt x hx)
    have hφ0y : φ0 y = 0 := LinearMap.mem_ker.1 (hφ0X hyx)
    refine ⟨φ0, φ1, hφ0, fun h => hφ1y (by rw [h, LinearMap.zero_apply]),
      fun h => hφ1y (by rw [← h, hφ0y]), x, w, fun i => ⟨hxw i, ?_, ?_⟩, hx, hw⟩
    · exact LinearMap.mem_ker.1 (hφ0X (Submodule.subset_span ⟨i, rfl⟩))
    · exact LinearMap.mem_ker.1 (hφ1W (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨y, hyw, hyx⟩ := SetLike.not_le_iff_exists.1 hle
    obtain ⟨φ0, hφ0y, hφ0X⟩ := Submodule.exists_le_ker_of_notMem hyx
    obtain ⟨φ1, hφ1, hφ1W⟩ := Submodule.exists_le_ker_of_lt_top _ (hlt w hw)
    have hφ1y : φ1 y = 0 := LinearMap.mem_ker.1 (hφ1W hyw)
    refine ⟨φ0, φ1, fun h => hφ0y (by rw [h, LinearMap.zero_apply]), hφ1,
      fun h => hφ0y (by rw [h, hφ1y]), x, w, fun i => ⟨hxw i, ?_, ?_⟩, hx, hw⟩
    · exact LinearMap.mem_ker.1 (hφ0X (Submodule.subset_span ⟨i, rfl⟩))
    · exact LinearMap.mem_ker.1 (hφ1W (Submodule.subset_span ⟨i, rfl⟩))

/-- **Every frame of `n ≥ 1` bases of `𝔽₂ⁿ⁺¹` has two forms with X-columns.** -/
theorem pairLocusStatementAt {n : ℕ} (hn : 1 ≤ n) : PairLocusStatementAt n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro A hA
  obtain ⟨x, w, hxw, hx, hw, hne, -⟩ := greedyX_fin A hA
  exact xColumns2_of_spans_ne A x w hxw hx hw hne

/-- Two forms with X-columns exist in every frame, for every `n ≥ 4`. -/
theorem pairLocusStatement : ∀ n, 4 ≤ n → PairLocusStatementAt n := fun _ hn =>
  pairLocusStatementAt (by omega)

end RotaBinary
