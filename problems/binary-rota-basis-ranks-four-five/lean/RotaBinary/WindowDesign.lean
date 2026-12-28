import RotaBinary.BlockSumArrangement

/-!
# Window designs at order five

For two bases `u, v` of `𝔽₂⁵`, orders `f, f'` of them and a cyclic order `ω` of the
coordinates, column `c` reads `u (f c)` and `v (f' c)` on its window, the coordinates
`ω c, ω (c + 1), ω (c + 2)` (`winVec`). If the two windows of every column are independent and
the only vector whose every window lies in the plane of its column is zero (`WindowAt`), the pair
has a design (`twoFreeAt_of_windowAt`): `S c = {ω (c + 3), ω (c + 4)}`, and the normal of
column `c` is the cross product of its two windows placed on the window (`winNormal`). Row `c`
of the normals applied to `z` is the triple product of the window of `z` with the two windows
of column `c` (`winNormal_mulVec`), so a vector in the kernel of the normals has every window in
the plane of its column (`mem_span_pair_of_triple_eq_zero`).

## decide sites

Inequalities of fixed elements of `Fin 5` only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The coordinate `ω (c + i)` of the window of column `c`. -/
def winCoord (ω : Equiv.Perm (Fin 5)) (c : Fin 5) (i : Fin 3) : Fin 5 :=
  ω (c + Fin.castLE (by norm_num) i)

/-- A vector read on the window of column `c`. -/
def winVec (ω : Equiv.Perm (Fin 5)) (c : Fin 5) (w : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  fun i => w (winCoord ω c i)

/-- A window design for two bases of `𝔽₂⁵`: independent windows in every column, and no
nonzero vector whose every window lies in the plane of its column. -/
def WindowAt (u v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (ω f f' : Equiv.Perm (Fin 5)) : Prop :=
  (∀ c, LinearIndependent (ZMod 2) ![winVec ω c (u (f c)), winVec ω c (v (f' c))]) ∧
    ∀ z : Fin 5 → ZMod 2, (∀ c, winVec ω c z ∈ Submodule.span (ZMod 2)
      ({winVec ω c (u (f c)), winVec ω c (v (f' c))} : Set (Fin 3 → ZMod 2))) → z = 0

/-- The normals of a window design: the cross product of the two windows of column `c`, placed
on the window of `c`. -/
def winNormal (ω : Equiv.Perm (Fin 5)) (x y : Fin 5 → Fin 5 → ZMod 2) :
    Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  fun c k => ∑ i : Fin 3,
    if winCoord ω c i = k then (winVec ω c (x c) ⨯₃ winVec ω c (y c)) i else 0

/-- Row `c` of the normals applied to `z` is the triple product of the window of `z` with the
two windows of column `c`. -/
theorem winNormal_mulVec (ω : Equiv.Perm (Fin 5)) (x y : Fin 5 → Fin 5 → ZMod 2)
    (z : Fin 5 → ZMod 2) (c : Fin 5) :
    (winNormal ω x y *ᵥ z) c = winVec ω c z ⬝ᵥ winVec ω c (x c) ⨯₃ winVec ω c (y c) := by
  simp only [mulVec, dotProduct, winNormal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, winVec]
  ring

/-- A vector of `𝔽₂³` orthogonal to the cross product of two independent vectors lies in their
span. -/
theorem mem_span_pair_of_triple_eq_zero {X Y Z : Fin 3 → ZMod 2}
    (hXY : LinearIndependent (ZMod 2) ![X, Y]) (h : Z ⬝ᵥ X ⨯₃ Y = 0) :
    Z ∈ Submodule.span (ZMod 2) ({X, Y} : Set (Fin 3 → ZMod 2)) := by
  rw [triple_product_eq_det] at h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hcomb : w 0 • Z + (w 1 • X + w 2 • Y) = 0 := by
    funext j
    have hj := congrFun hw j
    simp only [vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [add_assoc] using hj
  by_cases h0 : w 0 = 0
  · rw [h0, zero_smul, zero_add] at hcomb
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hXY _ _ hcomb
    exact absurd (funext fun i => by fin_cases i <;> simp [h0, h1, h2]) hw0
  · rw [zmod_two_eq_one_of_ne_zero _ h0, one_smul] at hcomb
    rw [eq_neg_of_add_eq_zero_left hcomb]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))

/-- The window coordinates of column `c` avoid `ω (c + 3)` and `ω (c + 4)`. -/
theorem winCoord_ne (ω : Equiv.Perm (Fin 5)) (c : Fin 5) (i : Fin 3) :
    winCoord ω c i ≠ ω (c + 3) ∧ winCoord ω c i ≠ ω (c + 4) := by
  have hi := i.isLt
  constructor
  · intro h
    have h2 : (i : ℕ) = 3 := by
      simpa using congrArg Fin.val (add_left_cancel (ω.injective h))
    omega
  · intro h
    have h2 : (i : ℕ) = 4 := by
      simpa using congrArg Fin.val (add_left_cancel (ω.injective h))
    omega

/-- **Window designs.** Independent windows whose only common kernel word is zero give a design
for the pair, with `S c = {ω (c + 3), ω (c + 4)}`. -/
theorem twoFreeAt_of_windowAt {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω f f' : Equiv.Perm (Fin 5)} (h : WindowAt u v ω f f') : TwoFreeAt u v := by
  obtain ⟨hind, hker⟩ := h
  refine ⟨fun c => {ω (c + 3), ω (c + 4)}, f, f',
    winNormal ω (fun c => u (f c)) (fun c => v (f' c)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hdet
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine hz0 (hker z fun c => ?_)
    have h0 := congrFun hz c
    rw [winNormal_mulVec, Pi.zero_apply] at h0
    exact mem_span_pair_of_triple_eq_zero (hind c) h0
  · intro c k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rcases hk with rfl | rfl
    · exact (winCoord_ne ω c i).1
    · exact (winCoord_ne ω c i).2
  · intro c
    rw [winNormal_mulVec]
    exact dot_self_cross _ _
  · intro c
    rw [winNormal_mulVec]
    exact dot_cross_self _ _
  · intro c
    have hne : ω (c + 3) ≠ ω (c + 4) := fun he =>
      absurd (add_left_cancel (ω.injective he)) (by decide)
    rw [Finset.card_pair hne, Fintype.card_fin]
  · intro k
    have hfil : (Finset.univ.filter fun c : Fin 5 =>
        k ∈ ({ω (c + 3), ω (c + 4)} : Finset (Fin 5))) = {ω.symm k - 3, ω.symm k - 4} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (hk | hk)
        · left
          rw [hk, Equiv.symm_apply_apply, add_sub_cancel_right]
        · right
          rw [hk, Equiv.symm_apply_apply, add_sub_cancel_right]
      · rintro (hc | hc)
        · left
          rw [hc, sub_add_cancel, Equiv.apply_symm_apply]
        · right
          rw [hc, sub_add_cancel, Equiv.apply_symm_apply]
    have hne : ω.symm k - 3 ≠ ω.symm k - 4 := fun he =>
      absurd (sub_right_inj.1 he) (by decide)
    rw [hfil, Finset.card_pair hne, Fintype.card_fin]
  · intro c s t hst
    refine LinearIndependent.pair_iff.1 (hind c) s t (funext fun i => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, winVec]
    refine hst _ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact winCoord_ne ω c i

end RotaBinary
