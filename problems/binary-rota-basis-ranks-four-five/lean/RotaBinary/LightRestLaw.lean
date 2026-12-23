import RotaBinary.LightRestAdm

/-!
# Every frame of four bases of `𝔽₂⁵` has an admissible occupied flat

The light pivot
`exists_light` gives a vector of a row `j` on a codimension-two flat `F_ab` of a row `i0`.

* `rowCoord_eq_zero_of_mem`: a vector of `F_ab` has coordinates `a`, `b` equal to zero.
* **`exists_admissible_flat`** (the admissible-flat law): every frame of four bases of `𝔽₂⁵` has an
  occupied flat with an admissible pair (`AdmissibleOccupied`). Case A: the occupant has a third
  zero coordinate in the coordinates of row `i0`; the two-flat lemma
  (`admissibleOccupied_of_three_zero`) at the pivot `i0`. Case B: the occupant is
  `A i0 c1 + A i0 c2 + A i0 c3`, the sum of the three vectors spanning the flat. In the coordinates
  of row `p` these three vectors have coordinate sum `0` (the ones functional of `p` vanishes on the
  flat); either one has three zeros (the two-flat lemma at the pivot `p`, occupant row `i0`) or each
  has exactly one zero (`one_zero_of_even`), at distinct places, and their sum, the occupant, has
  zeros at those three places (the two-flat lemma at the pivot `p`, occupant row `j`).

No branch over flats, frames, pairs or placements: the branches are Case A / Case B and, in Case B,
three zeros or one zero for each of the three vectors.

The law tells `𝔽₂` from `𝔽₄` through the admissibility lemma (a nonzero value is `1`) and
`one_zero_of_even` (`1 + 1 = 0`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- The coordinates `a, b` of a vector of the flat `F_ab` are zero. -/
theorem rowCoord_eq_zero_of_mem {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) {a b : Fin N} {x : Fin N → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (v '' {c | c ≠ a ∧ c ≠ b})) :
    rowCoord v hv x a = 0 ∧ rowCoord v hv x b = 0 := by
  have fa : FlatForm v a b ((rowBasis v hv).coord a) := fun c hca _ => by
    rw [coord_row]; simp [hca]
  have fb : FlatForm v a b ((rowBasis v hv).coord b) := fun c _ hcb => by
    rw [coord_row]; simp [hcb]
  have ha := flatForm_mem fa hx
  have hb := flatForm_mem fb hx
  rw [Module.Basis.coord_apply] at ha hb
  exact ⟨ha, hb⟩

/-- Two vectors of a row with the same single zero coordinate are the same vector. -/
theorem eq_of_one_zero {N : ℕ} (v w : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (hw : LinearIndependent (ZMod 2) w) (c c' t : Fin N)
    (z : rowCoord v hv (w c) t = 0) (o : ∀ t', t' ≠ t → rowCoord v hv (w c) t' = 1)
    (z' : rowCoord v hv (w c') t = 0) (o' : ∀ t', t' ≠ t → rowCoord v hv (w c') t' = 1) :
    c = c' := by
  apply hw.injective
  apply rowCoord_injective v hv
  funext t'
  by_cases h : t' = t
  · rw [h, z, z']
  · rw [o t' h, o' t' h]

/-- **The admissible-flat law.** Every frame of four bases of `𝔽₂⁵` has an occupied flat with an
admissible pair. -/
theorem exists_admissible_flat (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) : AdmissibleOccupied A := by
  obtain ⟨i0, j, hji, k, a, b, hab, hmem⟩ :=
    exists_light (N := 5) ⟨2, rfl⟩ (by norm_num) A hA 0 1 (by simp)
  by_cases hadm : AdmissibleAt A i0 a b
  · exact ⟨i0, j, hji, k, a, b, hab, hmem, hadm⟩
  obtain ⟨p, q, fp, -, -⟩ := exists_two_of_not_admissible A hA i0 a b hab hadm
  obtain ⟨ha, hb⟩ := rowCoord_eq_zero_of_mem (A i0) (hA i0) hmem
  -- the three indices other than a, b
  have hcard : ((univ.erase a).erase b).card = 3 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, mem_univ b⟩),
      card_erase_of_mem (mem_univ a)]
    simp
  obtain ⟨c1, c2, c3, h12, h13, h23, hs⟩ := card_eq_three.1 hcard
  have mem_s : ∀ c, c ∈ (univ.erase a).erase b ↔ c ≠ a ∧ c ≠ b := by
    intro c
    simp only [mem_erase, mem_univ, and_true]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
  have hc1 : c1 ≠ a ∧ c1 ≠ b := (mem_s c1).1 (by rw [hs]; simp)
  have hc2 : c2 ≠ a ∧ c2 ≠ b := (mem_s c2).1 (by rw [hs]; simp)
  have hc3 : c3 ≠ a ∧ c3 ≠ b := (mem_s c3).1 (by rw [hs]; simp)
  have hcover : ∀ t, t ≠ a → t ≠ b → t = c1 ∨ t = c2 ∨ t = c3 := fun t hta htb => by
    have h := (mem_s t).2 ⟨hta, htb⟩
    rw [hs] at h
    simpa using h
  -- Case A: a third zero coordinate of the occupant in row i0
  by_cases hA3 : ∃ d, d ≠ a ∧ d ≠ b ∧ rowCoord (A i0) (hA i0) (A j k) d = 0
  · obtain ⟨d, hda, hdb, hd⟩ := hA3
    exact admissibleOccupied_of_three_zero A hA i0 j hji k a b d hab (Ne.symm hda) (Ne.symm hdb)
      ha hb hd
  push Not at hA3
  -- Case B: the occupant is the sum of the three vectors spanning the flat
  have hv : A j k = A i0 c1 + A i0 c2 + A i0 c3 := by
    apply rowCoord_injective (A i0) (hA i0)
    rw [rowCoord_add, rowCoord_add, rowCoord_self, rowCoord_self, rowCoord_self]
    funext t
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hta : t = a
    · rw [hta, ha]
      simp [hc1.1.symm, hc2.1.symm, hc3.1.symm]
    · by_cases htb : t = b
      · rw [htb, hb]
        simp [hc1.2.symm, hc2.2.symm, hc3.2.symm]
      · rw [(zmod_two_zero_or_one _).resolve_left (hA3 t hta htb)]
        rcases hcover t hta htb with e | e | e <;> rw [e] <;>
          simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  have hpi : p ≠ i0 := fun h => by
    subst h
    exact not_flatForm_self (A p) (hA p) hc1.1 hc1.2 fp
  have hpj : p ≠ j := fun h => by
    subst h
    exact not_flatForm_of_mem (hA p) hmem fp
  -- in the coordinates of row p
  have step : ∀ c, c ≠ a → c ≠ b → AdmissibleOccupied A ∨
      ∃ t, rowCoord (A p) (hA p) (A i0 c) t = 0 ∧
        ∀ t', t' ≠ t → rowCoord (A p) (hA p) (A i0 c) t' = 1 := by
    intro c hca hcb
    by_cases h3 : ∃ t1 t2 t3, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
        rowCoord (A p) (hA p) (A i0 c) t1 = 0 ∧ rowCoord (A p) (hA p) (A i0 c) t2 = 0 ∧
        rowCoord (A p) (hA p) (A i0 c) t3 = 0
    · obtain ⟨t1, t2, t3, e12, e13, e23, z1, z2, z3⟩ := h3
      exact Or.inl (admissibleOccupied_of_three_zero A hA p i0 (Ne.symm hpi) c t1 t2 t3 e12 e13 e23
        z1 z2 z3)
    · refine Or.inr (one_zero_of_even _ ?_ h3)
      rw [← onesF_apply]
      exact fp c hca hcb
  rcases step c1 hc1.1 hc1.2 with h | ⟨t1, z1, o1⟩
  · exact h
  rcases step c2 hc2.1 hc2.2 with h | ⟨t2, z2, o2⟩
  · exact h
  rcases step c3 hc3.1 hc3.2 with h | ⟨t3, z3, o3⟩
  · exact h
  have t12 : t1 ≠ t2 := fun e => by
    subst e
    exact h12 (eq_of_one_zero (A p) (A i0) (hA p) (hA i0) c1 c2 t1 z1 o1 z2 o2)
  have t13 : t1 ≠ t3 := fun e => by
    subst e
    exact h13 (eq_of_one_zero (A p) (A i0) (hA p) (hA i0) c1 c3 t1 z1 o1 z3 o3)
  have t23 : t2 ≠ t3 := fun e => by
    subst e
    exact h23 (eq_of_one_zero (A p) (A i0) (hA p) (hA i0) c2 c3 t2 z2 o2 z3 o3)
  have hvp : ∀ t, rowCoord (A p) (hA p) (A j k) t = rowCoord (A p) (hA p) (A i0 c1) t +
      rowCoord (A p) (hA p) (A i0 c2) t + rowCoord (A p) (hA p) (A i0 c3) t := fun t => by
    rw [hv, rowCoord_add, rowCoord_add]
    rfl
  have w1 : rowCoord (A p) (hA p) (A j k) t1 = 0 := by
    rw [hvp, z1, o2 t1 t12, o3 t1 t13]
    rfl
  have w2 : rowCoord (A p) (hA p) (A j k) t2 = 0 := by
    rw [hvp, o1 t2 (Ne.symm t12), z2, o3 t2 t23]
    rfl
  have w3 : rowCoord (A p) (hA p) (A j k) t3 = 0 := by
    rw [hvp, o1 t3 (Ne.symm t13), o2 t3 (Ne.symm t23), z3]
    rfl
  exact admissibleOccupied_of_three_zero A hA p j (Ne.symm hpj) k t1 t2 t3 t12 t13 t23 w1 w2 w3

end RotaBinary
