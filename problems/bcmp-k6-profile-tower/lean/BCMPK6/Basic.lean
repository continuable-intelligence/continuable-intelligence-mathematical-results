import BCMPK6.Sanity

/-!
# Finite histories, maxima seen infinitely often

1. `histories_finite`: with finite `D` and `Q` there are finitely many histories of each length;
   `endPos_length`: a history of length `k` ends at a node of depth `|w0| + k`.
2. `isMaxInfOften_two`: a label sequence in `Fin 3` with infinitely many `2` has `2` as its maximal
   label occurring infinitely often, and that label is unique.

Section 1 is copied from the Lean project of the accompanying note on Theorem R (finiteness of
the sets of σ-histories at a position); section 2 restates two lemmas of its play infrastructure.
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP

/-! ## 1. Finitely many histories of each length -/

section Fin

variable {D Q : Type} [Finite D] [Finite Q] (A : Arena D Q (Fin 3))

theorem edges_from_finite (x : Pos D Q) : {e : A.Edge | e.src = x}.Finite := by
  refine Set.Finite.of_finite_image (f := fun e : A.Edge => (e.label, e.dir, e.tgt))
    (Set.toFinite _) ?_
  rintro ⟨s, l, d, p, hl⟩ hs ⟨s', l', d', p', hl'⟩ hs' he
  simp only [Set.mem_ofPred_eq] at hs hs'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  subst hs hs'
  rfl

omit [Finite D] [Finite Q] in
theorem history_snoc (h' : List A.Edge) (k : ℕ) (hh : A.IsHistory h') (hl : h'.length = k + 1) :
    ∃ (h : List A.Edge) (e : A.Edge), h' = h ++ [e] ∧ A.IsHistory h ∧ h.length = k ∧
      e.src = A.endPos h := by
  have hk : k < h'.length := by omega
  refine ⟨h'.take k, h'[k], ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_getElem hk, List.take_of_length_le (by omega)]
  · intro i hi
    have hi' : i < h'.length := by simp at hi; omega
    have := hh i hi'
    rw [List.getElem_take, this, List.take_take]
    congr 2
    simp at hi; omega
  · simp; omega
  · exact hh k hk

theorem histories_finite (k : ℕ) : {h : List A.Edge | A.IsHistory h ∧ h.length = k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton ([] : List A.Edge)).subset ?_
    rintro h ⟨-, hl⟩
    simpa using hl
  | succ k ih =>
    refine (ih.biUnion fun h _ => (edges_from_finite A (A.endPos h)).image
      (fun e => h ++ [e])).subset ?_
    rintro h' ⟨hh, hl⟩
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨h, ⟨hh0, hl0⟩, e, he, rfl⟩

omit [Finite D] [Finite Q] in
theorem endPos_length (k : ℕ) : ∀ h : List A.Edge, A.IsHistory h → h.length = k →
    (A.endPos h).1.length = A.init.1.length + k := by
  induction k with
  | zero =>
    intro h _ hl
    rw [List.length_eq_zero_iff.mp hl]
    simp [Arena.endPos]
  | succ k ih =>
    intro h' hh hl
    obtain ⟨h, e, rfl, hh0, hl0, he⟩ := history_snoc A h' k hh hl
    have h1 : A.endPos (h ++ [e]) = e.target := by simp [Arena.endPos]
    rw [h1]
    change (e.src.1 ++ [e.dir]).length = _
    rw [List.length_append, he, ih h hh0 hl0]
    simp only [List.length_singleton]
    omega

end Fin

theorem move_congr {D Q Λ : Type} {A : Arena D Q Λ} {pl : Player} (σ : Strategy A pl)
    (h1 h2 : List A.Edge) (e : h1 = h2) (ho1 : A.owner (A.endPos h1) = pl)
    (ho2 : A.owner (A.endPos h2) = pl) : σ.move h1 ho1 = σ.move h2 ho2 := by
  subst e; rfl

/-! ## 2. The label `2` seen infinitely often is the maximal label seen infinitely often -/

theorem IsMaxInfOften.unique' {f : ℕ → Fin 3} {a b : Fin 3} (ha : IsMaxInfOften f a)
    (hb : IsMaxInfOften f b) : a = b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

theorem isMaxInfOften_two {f : ℕ → Fin 3} (h : InfOften f 2) : IsMaxInfOften f 2 :=
  ⟨h, fun b _ => Fin.le_last b⟩

end BCMPK6
