import RotaBinary.TwoEqualRows
import RotaBinary.KFreeWindow
import RotaBinary.ZeroMinorWindow

/-!
# Two equal rows are a design for the other rows

A frame of `n + 2` bases of `𝔽₂ⁿ⁺³` whose rows `0` and `1` are one basis is, in the coordinates of
that basis, the padded frame of its other `n` rows with two background rows. So the stratum of
two equal rows is the design for `n` free rows at order `n + 3` (`twoEqualRowsAt_iff_kFree`): a
placement of the padded frame is a placement of a frame with two equal rows after a renumbering
of the rows (`exists_perm_two_points`, `exists_columnNormal_of_perm_rows`), and a design places
every frame whose rows outside the free ones are one basis
(`exists_columnNormal_of_rows_eq_but_free`).

At `n = 3` this is `KFree 3 (Fin 6)`, the order six of the window of three free rows
(`twoEqualRowsAt_three_iff_kFree_three`, `kFree_three_of_twoEqualRowsAt`), and `R2' 5`
is this design together with the remainder whose rows are pairwise distinct as sets
(`r2'_five_iff_kFree_three_and_distinctRows`). For `n ≥ 2` the order `n + 3` lies below `2 (n + 1)`,
the least order of a block sum of designs for `n` free rows, so no two nonempty blocks of total
order `n + 3` both carry designs (`not_kFree_and_kFree_of_card_eq_add_three`): the stratum of two
equal rows is never a block sum.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- **A design from the stratum of two equal rows.** The padded frame of `n` bases with two
background rows, renumbered so that the background rows come first, has two equal rows. -/
theorem kFree_of_twoEqualRowsAt {n : ℕ} (h : TwoEqualRowsAt n) : KFree n (Fin (n + 2 + 1)) := by
  refine kFree_iff_padFrame.2 fun u hu => ?_
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h0
    have h0' := congrArg Fin.val h0
    simp at h0'
  have hxy : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 := by
    intro h0
    have h0' := congrArg Fin.val h0
    simp at h0'
  obtain ⟨τ, hτ0, hτ1, -⟩ := exists_perm_two_points h01 hxy
  refine exists_columnNormal_of_perm_rows (padFrame u) τ ?_
  refine h (fun i => padFrame u (τ i)) (fun i => ?_) ?_
  · generalize τ i = r
    induction r using Fin.addCases with
    | left j =>
      rw [padFrame_left]
      exact (linearIndependent_iff_det_ne_zero (u j)).2 (hu j)
    | right i' =>
      rw [padFrame_right]
      convert (Pi.basisFun (ZMod 2) (Fin (n + 2 + 1))).linearIndependent using 1
      funext t
      simp
  · change padFrame u (τ 1) = padFrame u (τ 0)
    rw [hτ0, hτ1, padFrame_right, padFrame_right]

/-- **The stratum of two equal rows from a design.** Rows `0` and `1` are the background basis
`A 0` in the identity order, and the other `n` rows are free. -/
theorem twoEqualRowsAt_of_kFree {n : ℕ} (h : KFree n (Fin (n + 2 + 1))) : TwoEqualRowsAt n := by
  intro A hA h10
  refine exists_columnNormal_of_rows_eq_but_free h A
    (fun j => ⟨j.val + 2, by have := j.isLt; omega⟩)
    (fun a b hab => Fin.ext (by have h' : a.val + 2 = b.val + 2 := congrArg Fin.val hab; omega))
    (A 0) (hA 0) (fun _ => 1) (fun i hi t => ?_) fun j => hA _
  have hlt : i.val < 2 := by
    by_contra hge
    exact hi ⟨i.val - 2, by have := i.isLt; omega⟩ (Fin.ext (by dsimp only; omega))
  change A i t = A 0 t
  by_cases h0 : i = 0
  · rw [h0]
  · have h1 : i = 1 := by
      apply Fin.ext
      have h' : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
      rw [Fin.val_one]
      omega
    rw [h1, h10]

/-- **Two equal rows are a design for the other rows**: the stratum of two equal rows among
`n + 2` bases of `𝔽₂ⁿ⁺³` is the design for `n` free rows at order `n + 3`. -/
theorem twoEqualRowsAt_iff_kFree {n : ℕ} : TwoEqualRowsAt n ↔ KFree n (Fin (n + 2 + 1)) :=
  ⟨kFree_of_twoEqualRowsAt, twoEqualRowsAt_of_kFree⟩

/-- Five bases of `𝔽₂⁶` with two equal rows: the design for three free rows at order six. -/
theorem twoEqualRowsAt_three_iff_kFree_three : TwoEqualRowsAt 3 ↔ KFree 3 (Fin 6) :=
  twoEqualRowsAt_iff_kFree

/-- **Three free rows at every order** from `R2' 4`, the stratum of two equal rows at order six,
and the order seven of the window. -/
theorem kFree_three_of_twoEqualRowsAt (h5 : R2' 4) (h6 : TwoEqualRowsAt 3)
    (h7 : KFree 3 (Fin 7)) : ∀ N, 4 ≤ N → KFree 3 (Fin N) :=
  kFree_three_of_window h5 (twoEqualRowsAt_three_iff_kFree_three.1 h6) h7

/-- **The stratum of two equal rows is never a block sum**: for `n ≥ 2` two nonempty blocks of
total order `n + 3` cannot both carry designs for `n` free rows. -/
theorem not_kFree_and_kFree_of_card_eq_add_three {n : ℕ} (hn : 2 ≤ n) {α β : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (hc : Fintype.card α + Fintype.card β = n + 2 + 1) : ¬ (KFree n α ∧ KFree n β) := by
  rintro ⟨hα, hβ⟩
  have h := two_mul_succ_le_card_sum hα hβ
  rw [Fintype.card_sum] at h
  omega

/-- **`R2' 5`** is the design for three free rows at order six together with the
remainder whose rows are pairwise distinct as sets. -/
theorem r2'_five_iff_kFree_three_and_distinctRows :
    R2' 5 ↔ KFree 3 (Fin 6) ∧
      ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → (∀ i0, ¬ PairWindow A i0) →
        (∀ (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)),
          ¬ ∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)) →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_twoEqualRows_and_distinctRows, twoEqualRowsAt_three_iff_kFree_three]

end RotaBinary
