import RotaBinary.FullPXQChC

/-!
# The full-flat law with a short row, the choice law

The cores `fullPXq_coreD` and `fullPXq_coreC` ask for a normalization of the frame `N`; it is a
permutation of slots chosen by law from the classes of the one frame, kept by `fullPXq_inv` and
removed by `fullPXq_reindex`:

* `fullPXq_ccdPre`: case `(c, c, d)` with `[A 3 0] = [A 3 1]`; row 1 has a vector of class `d` and
  row 2 one of class `c + d` (the class `c` is absent, `fullPXq_excl`), moved to slot 0 by
  `swap 0 j`;
* `fullPXq_distPre`: distinct case; `A 1 0` has the class of `A 3 k1`, row 2 has a vector
  `A 2 j2` of another class, that of `A 3 k2`; row 3 is read through `ρ` with `ρ 0 = k2`,
  `ρ 1 = k1` (`fullPXq_perm`);
* **`fullPXq_chB`**: frame `N` and not (branch A) give a good placement (the case of the classes of
  row 3: `[A 3 0] = [A 3 1]`, `[A 3 0] = [A 3 4]` through `swap 1 4`, `[A 3 1] = [A 3 4]` through
  `(swap 1 4).trans (swap 0 1)`, or pairwise distinct);
* **`fullPXq_chN`**: the choice law, the frame `N` has a good placement (`fullPXq_chA` or
  `fullPXq_chB`).

## decide sites

Only evaluations of the fixed permutations `swap 1 4`, `(swap 1 4).trans (swap 0 1)` and
`swap 0 j` (`j ∈ {0, 1}`) of `Fin 5` at numerals, and inequalities of numerals of `Fin 4` and
`Fin 5` (constant size). `fin_cases` on one element of `Fin 3`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- `swap 0 j` with `j ∈ {0, 1}` fixes the slots 2, 3, 4. -/
theorem fullPXq_swap_fix (j : Fin 5) (hj : j = 0 ∨ j = 1) (k : Fin 3) :
    Equiv.swap 0 j (Fin.natAdd 2 k) = Fin.natAdd 2 k := by
  rcases hj with rfl | rfl <;> fin_cases k <;> decide

/-- (NORM-C) The case `(c, c, d)` with `[A 3 0] = [A 3 1]`: the slots of the classes `d` in row 1
and `c + d` in row 2 moved to 0, then `fullPXq_coreC`. -/
theorem fullPXq_ccdPre (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P) (hC : ¬ fullPXq_CHA A P)
    (hcc : P.mkQ (A 3 0) = P.mkQ (A 3 1)) (hcd : P.mkQ (A 3 0) ≠ P.mkQ (A 3 4)) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hN0 := hN
  obtain ⟨hA, hdim, hP, -, -, h30, -, h34⟩ := hN
  have hQ := fullPXq_finrankQ hdim
  have n0 : P.mkQ (A 3 0) ≠ 0 := fun h => h30 ((fullPXq_mem_iff _).2 h)
  have n4 : P.mkQ (A 3 4) ≠ 0 := fun h => h34 ((fullPXq_mem_iff _).2 h)
  have ncd : P.mkQ (A 3 0) + P.mkQ (A 3 4) ≠ 0 := fun h => hcd (fullPXq_eq_of_add h)
  obtain ⟨r1a, r1b, r1c⟩ := fullP_row_classes P hdim (A 1) (hA 1) (fun k => hP 1 k)
  obtain ⟨r2a, r2b, r2c⟩ := fullP_row_classes P hdim (A 2) (hA 2) (fun k => hP 2 k)
  have x10 : P.mkQ (A 1 0) ≠ P.mkQ (A 3 0) := fullPXq_excl A P hN0 hC hcc hcd 1 0
  have x11 : P.mkQ (A 1 1) ≠ P.mkQ (A 3 0) := fullPXq_excl A P hN0 hC hcc hcd 1 1
  have x20 : P.mkQ (A 2 0) ≠ P.mkQ (A 3 0) := fullPXq_excl A P hN0 hC hcc hcd 2 0
  have x21 : P.mkQ (A 2 1) ≠ P.mkQ (A 3 0) := fullPXq_excl A P hN0 hC hcc hcd 2 1
  have hj1 : ∃ j : Fin 5, (j = 0 ∨ j = 1) ∧ P.mkQ (A 1 j) = P.mkQ (A 3 4) := by
    by_cases h : P.mkQ (A 1 0) = P.mkQ (A 3 4)
    · exact ⟨0, Or.inl rfl, h⟩
    · have h' := fullPX_third_eq hQ n0 n4 hcd r1a x10 h
      refine ⟨1, Or.inr rfl, ?_⟩
      have h'' := fullPX_third_eq hQ n0 ncd (fullPXq_ne_add n4) r1b x11 (fun e => r1c (by
        rw [h', e]
        exact ZModModule.add_self _))
      rw [h'', fullPXq_cancel]
  have hj2 : ∃ j : Fin 5, (j = 0 ∨ j = 1) ∧
      P.mkQ (A 2 j) = P.mkQ (A 3 0) + P.mkQ (A 3 4) := by
    by_cases h : P.mkQ (A 2 0) = P.mkQ (A 3 0) + P.mkQ (A 3 4)
    · exact ⟨0, Or.inl rfl, h⟩
    · have h' : P.mkQ (A 2 0) = P.mkQ (A 3 4) := by
        rw [fullPX_third_eq hQ n0 ncd (fullPXq_ne_add n4) r2a x20 h, fullPXq_cancel]
      exact ⟨1, Or.inr rfl, fullPX_third_eq hQ n0 n4 hcd r2b x21 (fun e => r2c (by
        rw [h', e]
        exact ZModModule.add_self _))⟩
  obtain ⟨j1, hj1, hc1⟩ := hj1
  obtain ⟨j2, hj2, hc2⟩ := hj2
  let π : Fin 4 → Equiv.Perm (Fin 5) := fun r =>
    if r = 1 then Equiv.swap 0 j1 else if r = 2 then Equiv.swap 0 j2 else 1
  have hπ0 : π 0 = 1 := by
    change (if (0 : Fin 4) = 1 then _ else if (0 : Fin 4) = 2 then _ else _) = _
    rw [if_neg (by decide), if_neg (by decide)]
  have hπ1 : π 1 = Equiv.swap 0 j1 := if_pos rfl
  have hπ2 : π 2 = Equiv.swap 0 j2 := by
    change (if (2 : Fin 4) = 1 then _ else if (2 : Fin 4) = 2 then _ else _) = _
    rw [if_neg (by decide), if_pos rfl]
  have hπ3 : π 3 = 1 := by
    change (if (3 : Fin 4) = 1 then _ else if (3 : Fin 4) = 2 then _ else _) = _
    rw [if_neg (by decide), if_neg (by decide)]
  have hπ : ∀ (i k : Fin 3), π i.castSucc (Fin.natAdd 2 k) = Fin.natAdd 2 k := by
    intro i k
    fin_cases i
    · change π 0 _ = _
      rw [hπ0]
      rfl
    · change π 1 _ = _
      rw [hπ1]
      exact fullPXq_swap_fix j1 hj1 k
    · change π 2 _ = _
      rw [hπ2]
      exact fullPXq_swap_fix j2 hj2 k
  obtain ⟨hN', hC'⟩ := fullPXq_inv A P π hπ (by rw [hπ3]; rfl) (by rw [hπ3]; rfl) hN0 hC
  apply fullPXq_reindex A (Equiv.refl _) π
  refine fullPXq_coreC _ P hN' hC' ?_ ?_ ?_ ?_
  · change P.mkQ (A 3 (π 3 0)) = P.mkQ (A 3 (π 3 1))
    rw [hπ3]
    exact hcc
  · change P.mkQ (A 3 (π 3 0)) ≠ P.mkQ (A 3 (π 3 4))
    rw [hπ3]
    exact hcd
  · change P.mkQ (A 1 (π 1 0)) = P.mkQ (A 3 (π 3 4))
    rw [hπ1, hπ3, Equiv.swap_apply_left]
    exact hc1
  · change P.mkQ (A 2 (π 2 0)) = P.mkQ (A 3 (π 3 0)) + P.mkQ (A 3 (π 3 4))
    rw [hπ2, hπ3, Equiv.swap_apply_left]
    exact hc2

/-- (NORM-D) The distinct case: `A 1 0` has the class of `A 3 k1`, a vector `A 2 j2` of another
class that of `A 3 k2`; row 2 through `swap 0 j2`, row 3 through `ρ` with `ρ 0 = k2`,
`ρ 1 = k1`, then `fullPXq_coreD`. -/
theorem fullPXq_distPre (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P) (hC : ¬ fullPXq_CHA A P)
    (h01 : P.mkQ (A 3 0) ≠ P.mkQ (A 3 1)) (h04 : P.mkQ (A 3 0) ≠ P.mkQ (A 3 4))
    (h14 : P.mkQ (A 3 1) ≠ P.mkQ (A 3 4)) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hN0 := hN
  obtain ⟨hA, hdim, hP, -, -, h30, h31, h34⟩ := hN
  have hQ := fullPXq_finrankQ hdim
  have n0 : P.mkQ (A 3 0) ≠ 0 := fun h => h30 ((fullPXq_mem_iff _).2 h)
  have n1 : P.mkQ (A 3 1) ≠ 0 := fun h => h31 ((fullPXq_mem_iff _).2 h)
  have n4 : P.mkQ (A 3 4) ≠ 0 := fun h => h34 ((fullPXq_mem_iff _).2 h)
  have h4 : P.mkQ (A 3 4) = P.mkQ (A 3 0) + P.mkQ (A 3 1) :=
    fullPX_third_eq hQ n0 n1 h01 n4 (Ne.symm h04) (Ne.symm h14)
  have cover : ∀ t : (Fin 5 → ZMod 2) ⧸ P, t ≠ 0 →
      ∃ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 4) ∧ t = P.mkQ (A 3 k) := by
    intro t ht
    by_cases e0 : t = P.mkQ (A 3 0)
    · exact ⟨0, Or.inl rfl, e0⟩
    by_cases e1 : t = P.mkQ (A 3 1)
    · exact ⟨1, Or.inr (Or.inl rfl), e1⟩
    exact ⟨4, Or.inr (Or.inr rfl), (fullPX_third_eq hQ n0 n1 h01 ht e0 e1).trans h4.symm⟩
  have dslot : ∀ s t : Fin 5, (s = 0 ∨ s = 1 ∨ s = 4) → (t = 0 ∨ t = 1 ∨ t = 4) → s ≠ t →
      P.mkQ (A 3 s) ≠ P.mkQ (A 3 t) := by
    intro s t hs ht hst
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hst
        | exact h01
        | exact Ne.symm h01
        | exact h04
        | exact Ne.symm h04
        | exact h14
        | exact Ne.symm h14
  obtain ⟨r1a, -, -⟩ := fullP_row_classes P hdim (A 1) (hA 1) (fun k => hP 1 k)
  obtain ⟨r2a, r2b, r2c⟩ := fullP_row_classes P hdim (A 2) (hA 2) (fun k => hP 2 k)
  obtain ⟨k1, hk1, hck1⟩ := cover _ r1a
  have hj2 : ∃ j : Fin 5, (j = 0 ∨ j = 1) ∧ P.mkQ (A 2 j) ≠ P.mkQ (A 1 0) ∧
      P.mkQ (A 2 j) ≠ 0 := by
    by_cases h : P.mkQ (A 2 0) = P.mkQ (A 1 0)
    · exact ⟨1, Or.inr rfl, fun e => r2c (by
        rw [h, e]
        exact ZModModule.add_self _), r2b⟩
    · exact ⟨0, Or.inl rfl, h, r2a⟩
  obtain ⟨j2, hj2, hne, hnz⟩ := hj2
  obtain ⟨k2, hk2, hck2⟩ := cover _ hnz
  have hk12 : k2 ≠ k1 := fun e => hne (by rw [hck2, e, ← hck1])
  have off : ∀ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 4) → k ≠ 2 ∧ k ≠ 3 := by
    intro k hk
    rcases hk with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  obtain ⟨ρ, hρ0, hρ1, hρ2, hρ3⟩ := fullPXq_perm k2 k1 hk12 (off k2 hk2).1 (off k2 hk2).2
    (off k1 hk1).1 (off k1 hk1).2
  have hρ4 : ρ 4 = 0 ∨ ρ 4 = 1 ∨ ρ 4 = 4 := fullPXq_off5 _
    (fun e => absurd (ρ.injective (e.trans hρ2.symm)) (by decide))
    (fun e => absurd (ρ.injective (e.trans hρ3.symm)) (by decide))
  have h40 : ρ 4 ≠ k2 := fun e => absurd (ρ.injective (e.trans hρ0.symm)) (by decide)
  have h41 : ρ 4 ≠ k1 := fun e => absurd (ρ.injective (e.trans hρ1.symm)) (by decide)
  let π : Fin 4 → Equiv.Perm (Fin 5) := fun r =>
    if r = 2 then Equiv.swap 0 j2 else if r = 3 then ρ else 1
  have hπ0 : π 0 = 1 := by
    change (if (0 : Fin 4) = 2 then _ else if (0 : Fin 4) = 3 then _ else _) = _
    rw [if_neg (by decide), if_neg (by decide)]
  have hπ1 : π 1 = 1 := by
    change (if (1 : Fin 4) = 2 then _ else if (1 : Fin 4) = 3 then _ else _) = _
    rw [if_neg (by decide), if_neg (by decide)]
  have hπ2 : π 2 = Equiv.swap 0 j2 := if_pos rfl
  have hπ3 : π 3 = ρ := by
    change (if (3 : Fin 4) = 2 then _ else if (3 : Fin 4) = 3 then _ else _) = _
    rw [if_neg (by decide), if_pos rfl]
  have hπ : ∀ (i k : Fin 3), π i.castSucc (Fin.natAdd 2 k) = Fin.natAdd 2 k := by
    intro i k
    fin_cases i
    · change π 0 _ = _
      rw [hπ0]
      rfl
    · change π 1 _ = _
      rw [hπ1]
      rfl
    · change π 2 _ = _
      rw [hπ2]
      exact fullPXq_swap_fix j2 hj2 k
  obtain ⟨hN', hC'⟩ := fullPXq_inv A P π hπ (by rw [hπ3]; exact hρ2) (by rw [hπ3]; exact hρ3)
    hN0 hC
  apply fullPXq_reindex A (Equiv.refl _) π
  refine fullPXq_coreD _ P hN' hC' ?_ ?_ ?_ ?_ ?_
  · change P.mkQ (A 3 (π 3 0)) ≠ P.mkQ (A 3 (π 3 1))
    rw [hπ3, hρ0, hρ1]
    exact dslot k2 k1 hk2 hk1 hk12
  · change P.mkQ (A 3 (π 3 0)) ≠ P.mkQ (A 3 (π 3 4))
    rw [hπ3, hρ0]
    exact dslot k2 (ρ 4) hk2 hρ4 (Ne.symm h40)
  · change P.mkQ (A 3 (π 3 1)) ≠ P.mkQ (A 3 (π 3 4))
    rw [hπ3, hρ1]
    exact dslot k1 (ρ 4) hk1 hρ4 (Ne.symm h41)
  · change P.mkQ (A 1 (π 1 0)) = P.mkQ (A 3 (π 3 1))
    rw [hπ1, hπ3, hρ1]
    exact hck1
  · change P.mkQ (A 2 (π 2 0)) = P.mkQ (A 3 (π 3 0))
    rw [hπ2, hπ3, hρ0, Equiv.swap_apply_left]
    exact hck2

/-- (Branch B) **The second branch of the choice law.** Frame `N` and the negation of (branch A)
give a good placement, by the case of the classes of the off-`P` vectors of row 3. -/
theorem fullPXq_chB (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P)
    (hC : ¬ fullPXq_CHA A P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  by_cases h01 : P.mkQ (A 3 0) = P.mkQ (A 3 1)
  · exact fullPXq_ccdPre A P hN hC h01 (fun e => fullPXq_not_all_eq A P hN h01 e)
  have reorder : ∀ ρ : Equiv.Perm (Fin 5), ρ 2 = 2 → ρ 3 = 3 →
      (P.mkQ (A 3 (ρ 0)) = P.mkQ (A 3 (ρ 1))) → (P.mkQ (A 3 (ρ 0)) ≠ P.mkQ (A 3 (ρ 4))) →
      ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
    intro ρ hρ2 hρ3 hcc hcd
    let π : Fin 4 → Equiv.Perm (Fin 5) := fun r => if r = 3 then ρ else 1
    have hπ3 : π 3 = ρ := if_pos rfl
    have hπc : ∀ i : Fin 3, π i.castSucc = 1 := fun i => if_neg (Fin.castSucc_lt_last i).ne
    obtain ⟨hN', hC'⟩ := fullPXq_inv A P π (fun i k => by rw [hπc]; rfl)
      (by rw [hπ3]; exact hρ2) (by rw [hπ3]; exact hρ3) hN hC
    apply fullPXq_reindex A (Equiv.refl _) π
    refine fullPXq_ccdPre _ P hN' hC' ?_ ?_
    · change P.mkQ (A 3 (π 3 0)) = P.mkQ (A 3 (π 3 1))
      rw [hπ3]
      exact hcc
    · change P.mkQ (A 3 (π 3 0)) ≠ P.mkQ (A 3 (π 3 4))
      rw [hπ3]
      exact hcd
  by_cases h04 : P.mkQ (A 3 0) = P.mkQ (A 3 4)
  · have e0 : (Equiv.swap (1 : Fin 5) 4) 0 = 0 := by decide
    have e1 : (Equiv.swap (1 : Fin 5) 4) 1 = 4 := by decide
    have e4 : (Equiv.swap (1 : Fin 5) 4) 4 = 1 := by decide
    refine reorder (Equiv.swap 1 4) (by decide) (by decide) ?_ ?_
    · rw [e0, e1]
      exact h04
    · rw [e0, e4]
      exact h01
  by_cases h14 : P.mkQ (A 3 1) = P.mkQ (A 3 4)
  · have e0 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 0 = 1 := by decide
    have e1 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 1 = 4 := by decide
    have e4 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 4 = 0 := by decide
    refine reorder ((Equiv.swap 1 4).trans (Equiv.swap 0 1)) (by decide) (by decide) ?_ ?_
    · rw [e0, e1]
      exact h14
    · rw [e0, e4]
      exact fun e => h01 e.symm
  exact fullPXq_distPre A P hN hC h01 h04 h14

/-- (The choice law) **The choice law on the normalized frame.** Rows 0, 1, 2 bases of `𝔽₂⁵` with
slots 2, 3, 4 in a flat `P` of dimension three, row 3 a basis with slots 2, 3 in `P` and slots 0, 1,
4 off `P`: a placement with independent column normals exists, by the form (A) when the first
disjunct (branch A) holds and by the form (B) otherwise. -/
theorem fullPXq_chN (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  by_cases h : fullPXq_CHA A P
  · exact fullPXq_chA A P hN h
  · exact fullPXq_chB A P hN h

end RotaBinary
