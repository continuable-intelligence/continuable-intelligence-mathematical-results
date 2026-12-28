import RotaBinary.DoubleComplementChain

/-!
# A chain is carried by a renumbering of the rows

A chain of codimension two of the frame `A ∘ τ` at the row `i0` is a chain of `A` at the row
`τ i0` (`codimTwoChain_of_perm_rows`). Hence two rows equal to one basis `b` and two rows equal
to the basis `(∑ b) + b_t`, at any four positions, in any orders and after any change of
coordinates, form a chain at the fifth row (`codimTwoChain_of_doubleComplement_rows`), and no
such frame lies in the remainder after the chain law.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- A chain of the frame with renumbered rows `A ∘ τ` at `i0` is a chain of `A` at `τ i0`. -/
theorem codimTwoChain_of_perm_rows {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (τ : Equiv.Perm (Fin n)) (i0 : Fin n) (h : CodimTwoChain (fun i => A (τ i)) i0) :
    CodimTwoChain A (τ i0) := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  refine ⟨Φ, fun j => σ0 (τ.symm j), hΦ, fun c j hj => ?_, fun c => ?_⟩
  · have hi : τ.symm j ≠ i0 := fun e => hj (τ.symm_apply_eq.1 e)
    simpa only [Equiv.apply_symm_apply] using hker c (τ.symm j) hi
  · have hf : Function.Injective fun j : {j : Fin n // j ≠ τ i0} =>
        (⟨τ.symm j.1, fun e => j.2 (τ.symm_apply_eq.1 e)⟩ : {i // i ≠ i0}) :=
      fun a b e => Subtype.ext (τ.symm.injective (congrArg Subtype.val e))
    have hc := (hind c).comp _ hf
    convert hc using 1
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- **Two pairs of rows `b, b, b^c, b^c` at any positions form a chain at the remaining row.** If
after one invertible change of coordinates `P` and reorderings the rows `τ 0, τ 1` are the
coordinate basis and the rows `τ 2, τ 3` the complement basis, then the frame has a chain at the
row `τ 4`. -/
theorem codimTwoChain_of_doubleComplement_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin 5 → Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ 4 → ∀ k, P *ᵥ A (τ i) (π i k) = doubleComplementFrame 0 i k) :
    CodimTwoChain A (τ 4) :=
  codimTwoChain_of_perm_rows A τ 4
    (codimTwoChain_of_doubleComplement (fun i => A (τ i)) P hP π h)

/-- No frame with two pairs of rows `b, b, b^c, b^c` lies in the remainder after the chain law. -/
theorem not_chainRemainderSix_of_doubleComplement_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin 5 → Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ 4 → ∀ k, P *ᵥ A (τ i) (π i k) = doubleComplementFrame 0 i k) :
    ¬ ChainRemainderSix A :=
  fun hc => hc.2 (τ 4) (codimTwoChain_of_doubleComplement_rows A τ P hP π h)

end RotaBinary
