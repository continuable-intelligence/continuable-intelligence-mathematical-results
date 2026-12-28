import RotaBinary.KFreeConverse

/-!
# The window of primitive orders

Block sums keep the number `k` of free rows and add orders, so designs for `k` free rows at every
order `N ≥ k + 1` follow from the orders `k + 1 ≤ N ≤ 2 k + 1`, which no sum of two nonempty blocks
reaches (`kFree_of_window`). The two lowest orders of the window are `R2'` itself: order `k + 1` is
`R2' k` (`r2'_iff_kFree`), and order `k + 2` is `R2' (k + 1)`, since every frame is read in the
coordinates of one of its rows (`r2'_succ_iff_kFree`). For three free rows the window is
`4 ≤ N ≤ 7`: order `4` is `r2'_three`, order `5` is `R2' 4` (`kFree_three_of_window`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A design for `k` free rows at order `k + 2` gives `R2' (k + 1)`: the last row of a frame is
the background basis. -/
theorem r2'_succ_of_kFree {k : ℕ} (h : KFree k (Fin (k + 1 + 1))) : R2' (k + 1) := by
  intro A hA
  refine exists_columnNormal_of_rows_eq_but_free h A Fin.castSucc (Fin.castSucc_injective k)
    (A (Fin.last k)) (hA (Fin.last k)) (fun _ => 1) (fun i hi t => ?_) fun j => hA _
  induction i using Fin.lastCases with
  | last => rfl
  | cast j => exact absurd rfl (hi j)

/-- Order `k + 2` of the window is `R2' (k + 1)`. -/
theorem r2'_succ_iff_kFree {k : ℕ} : R2' (k + 1) ↔ KFree k (Fin (k + 1 + 1)) :=
  ⟨fun h => kFree_of_r2'_le h (Nat.le_succ k), r2'_succ_of_kFree⟩

/-- **The window.** Designs for `k` free rows at the orders `k + 1 ≤ N ≤ 2 k + 1` give designs at
every order `N ≥ k + 1`. -/
theorem kFree_of_window {k : ℕ} (h : ∀ N, k + 1 ≤ N → N ≤ 2 * k + 1 → KFree k (Fin N)) :
    ∀ N, k + 1 ≤ N → KFree k (Fin N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases hw : N ≤ 2 * k + 1
    · exact h N hN hw
    · have h1 := ih (N - (k + 1)) (by omega) (by omega)
      have h2 := h (k + 1) le_rfl (by omega)
      exact kFree_of_equiv (kFree_add h1 h2) (finCongr (by omega))

/-- **Three free rows at every order** from `R2' 4` and the orders `6` and `7` of the window. -/
theorem kFree_three_of_window (h5 : R2' 4) (h6 : KFree 3 (Fin 6)) (h7 : KFree 3 (Fin 7)) :
    ∀ N, 4 ≤ N → KFree 3 (Fin N) := by
  refine kFree_of_window fun N h4 h7' => ?_
  rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 by omega) with rfl | rfl | rfl | rfl
  · exact kFree_of_r2' r2'_three
  · exact kFree_of_r2'_le h5 (by norm_num)
  · exact h6
  · exact h7

end RotaBinary
