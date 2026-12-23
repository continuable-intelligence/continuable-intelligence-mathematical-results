import RotaBinary.ClassShadow

/-!
# The line collapse of the mixed pairing

* **`kernel_line_not_basis`**: for a basis `C` of `F_2^4` and a vector `t` with nonzero P-part,
  some combination of `C` with class sum zero pairs nontrivially with `t`; equivalently, the
  P-image of the class kernel of `span C` is not contained in the line `<t>` of `P`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

/-- The class of a combination is the combination of the classes. -/
theorem cls_sum (C : Fin 4 → Fin 4 → ZMod 2) (lam : Fin 4 → ZMod 2) :
    ∑ i, lam i • cls (C i) = cls (∑ i, lam i • C i) := by
  ext <;> simp [cls, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

/-- **The class kernel of a basis is not on a line.** -/
theorem kernel_line_not_basis (C : Fin 4 → Fin 4 → ZMod 2) (t : Fin 4 → ZMod 2)
    (hC : LinearIndependent (ZMod 2) C) (ht : ¬ PZ t) :
    ∃ lam : Fin 4 → ZMod 2, ∑ i, lam i • cls (C i) = 0 ∧ om (∑ i, lam i • C i) t ≠ 0 := by
  have htop : Submodule.span (ZMod 2) (Set.range C) = ⊤ :=
    hC.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨s, hs2, hs3, hst⟩ : ∃ s : Fin 4 → ZMod 2, s 2 = 0 ∧ s 3 = 0 ∧ om s t ≠ 0 := by
    by_cases h0 : t 0 = 0
    · have h1 : t 1 ≠ 0 := fun h1 => ht ⟨h0, h1⟩
      exact ⟨Pi.single 0 1, by simp, by simp, by simpa [om] using h1⟩
    · exact ⟨Pi.single 1 1, by simp, by simp, by simpa [om] using h0⟩
  have hmem : s ∈ Submodule.span (ZMod 2) (Set.range C) := htop ▸ Submodule.mem_top
  obtain ⟨lam, hl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hmem
  refine ⟨lam, ?_, by rw [hl]; exact hst⟩
  rw [cls_sum, hl]
  exact Prod.ext hs2 hs3

end RotaBinary
