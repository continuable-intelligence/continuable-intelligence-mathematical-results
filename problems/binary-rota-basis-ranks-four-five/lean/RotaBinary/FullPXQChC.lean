import RotaBinary.FullPXQChB

/-!
# The full-flat law with a short row, the choice law: the case (c, c, d)

On the normalized frame `N` under the negation of (branch A), with `[A 3 0] = [A 3 1] = c`,
`[A 3 4] = d ≠ c`, `[A 1 0] = d` and `[A 2 0] = c + d`:

* (U) at `(1, 0, 4)` and the class law (`g 0 = g 1`, `g 4 = 0`) give
  `A 1 0 = A 3 4 + μ (A 3 0 + A 3 1) + ℓ` with `ℓ ∈ span (p, p')`;
* The coordinates `l` of `A 2 0` in the basis `A 3` satisfy `l 4 = 1`, `l 0 + l 1 = 1` (class
  `c + d`);
* `μ = 1`: `z = A 1 0 + A 3 4`, row 3 in place; `μ = 0`, `l 0 = 1`: `z = A 1 0 + A 2 0 + A 3 1`,
  row 3 through `swap 1 4`; `μ = 0`, `l 0 = 0`: `z = A 1 0 + A 2 0 + A 3 0`, row 3 through
  `(swap 1 4).trans (swap 0 1)`. In each branch `z ∈ P` has the coordinates `(1, 1, 0)` at the
  slots 0, 1, 4 and `fullPXq_leaf` applies.

* **`fullPXq_coreC`**.

## decide sites

Only evaluations of the fixed permutations `swap 1 4` and `(swap 1 4).trans (swap 0 1)` of
`Fin 5` at numerals (constant size).
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- (CORE-C) The case `(c, c, d)` on the normalized frame with `[A 1 0] = d` and
`[A 2 0] = c + d`. -/
theorem fullPXq_coreC (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P) (hC : ¬ fullPXq_CHA A P)
    (hcc : P.mkQ (A 3 0) = P.mkQ (A 3 1)) (hcd : P.mkQ (A 3 0) ≠ P.mkQ (A 3 4))
    (hy1 : P.mkQ (A 1 0) = P.mkQ (A 3 4))
    (hy2 : P.mkQ (A 2 0) = P.mkQ (A 3 0) + P.mkQ (A 3 4)) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hN0 := hN
  obtain ⟨hA, hdim, hP, h32, h33, h30, h31, h34⟩ := hN
  have hQ := fullPXq_finrankQ hdim
  have n0 : P.mkQ (A 3 0) ≠ 0 := fun h => h30 ((fullPXq_mem_iff _).2 h)
  have n4 : P.mkQ (A 3 4) ≠ 0 := fun h => h34 ((fullPXq_mem_iff _).2 h)
  have ncd : P.mkQ (A 3 0) + P.mkQ (A 3 4) ≠ 0 := fun h => hcd (fullPXq_eq_of_add h)
  have kap : ∀ g : Fin 5 → ZMod 2, ∑ j, g j • A 3 j ∈ P → g 0 = g 1 ∧ g 4 = 0 := by
    intro g hg
    rw [fullPXq_mem_iff, fullPXq_mkQ_sum _ h32 h33, ← hcc] at hg
    have : (g 0 + g 1) • P.mkQ (A 3 0) + g 4 • P.mkQ (A 3 4) = 0 := by
      rw [← hg]
      module
    obtain ⟨a, b⟩ := fullPXq_indep2 n0 n4 hcd this
    exact ⟨fullPXq_eq_of_add a, b⟩
  have x11 : P.mkQ (A 1 1) ≠ P.mkQ (A 3 0) := fullPXq_excl A P hN0 hC hcc hcd 1 1
  have x21 : P.mkQ (A 2 1) ≠ P.mkQ (A 3 0) := fullPXq_excl A P hN0 hC hcc hcd 2 1
  obtain ⟨r1a, r1b, r1c⟩ := fullP_row_classes P hdim (A 1) (hA 1) (fun k => hP 1 k)
  obtain ⟨r2a, r2b, r2c⟩ := fullP_row_classes P hdim (A 2) (hA 2) (fun k => hP 2 k)
  have c21eq : P.mkQ (A 2 1) = P.mkQ (A 3 4) := by
    have ne : P.mkQ (A 2 1) ≠ P.mkQ (A 3 0) + P.mkQ (A 3 4) := fun e => r2c (by
      rw [hy2, e]
      exact ZModModule.add_self _)
    rw [fullPX_third_eq hQ n0 ncd (fullPXq_ne_add n4) r2b x21 ne, fullPXq_cancel]
  have c11eq : P.mkQ (A 1 1) = P.mkQ (A 3 0) + P.mkQ (A 3 4) :=
    fullPX_third_eq hQ n0 n4 hcd r1b x11 (fun e => r1c (by
      rw [hy1, e]
      exact ZModModule.add_self _))
  have in1 : A 3 4 + A 1 0 ∈ P := (fullPXq_add_mem_iff _ _).2 hy1.symm
  obtain ⟨g, hg4, hgeq⟩ : ∃ g : Fin 5 → ZMod 2, g 4 = 0 ∧ A 3 4 + A 1 0 = ∑ j, g j • A 3 j :=
    fullPXq_hN (hA 3) hC 1 0 (Or.inr (Or.inr rfl)) in1
  obtain ⟨kg01, -⟩ := kap g (by rw [← hgeq]; exact in1)
  have e1 : A 1 0 = A 3 4 + (g 0 • A 3 0 + g 0 • A 3 1 + g 2 • A 3 2 + g 3 • A 3 3) := by
    rw [fullPXq_solve hgeq, Fin.sum_univ_five, ← kg01, hg4]
    simp
  have htop : span (ZMod 2) (Set.range (A 3)) = ⊤ :=
    (hA 3).span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1
    (show A 2 0 ∈ span (ZMod 2) (Set.range (A 3)) by rw [htop]; exact Submodule.mem_top)
  have hcl : P.mkQ (A 2 0) = l 0 • P.mkQ (A 3 0) + l 1 • P.mkQ (A 3 1) +
      l 4 • P.mkQ (A 3 4) := by
    rw [← hl, fullPXq_mkQ_sum _ h32 h33]
  rw [hy2, ← hcc] at hcl
  have key : (l 0 + l 1 + 1) • P.mkQ (A 3 0) + (l 4 + 1) • P.mkQ (A 3 4) = 0 := by
    calc (l 0 + l 1 + 1) • P.mkQ (A 3 0) + (l 4 + 1) • P.mkQ (A 3 4) =
        (l 0 • P.mkQ (A 3 0) + l 1 • P.mkQ (A 3 0) + l 4 • P.mkQ (A 3 4)) +
          (P.mkQ (A 3 0) + P.mkQ (A 3 4)) := by module
      _ = (P.mkQ (A 3 0) + P.mkQ (A 3 4)) + (P.mkQ (A 3 0) + P.mkQ (A 3 4)) := by rw [← hcl]
      _ = 0 := ZModModule.add_self _
  obtain ⟨la, lb⟩ := fullPXq_indep2 n0 n4 hcd key
  have l4 : l 4 = 1 := fullPXq_eq_of_add lb
  have l01 : l 0 + l 1 = 1 := fullPXq_eq_of_add la
  have e2 : A 2 0 = l 0 • A 3 0 + l 1 • A 3 1 + l 2 • A 3 2 + l 3 • A 3 3 + A 3 4 := by
    rw [← hl, Fin.sum_univ_five, l4, one_smul]
  have hyy : A 1 0 + A 2 0 ∉ P := fun hm => n0 (by
    have e := (fullPXq_add_mem_iff _ _).1 hm
    rw [hy1, hy2] at e
    calc P.mkQ (A 3 0) = P.mkQ (A 3 0) + (P.mkQ (A 3 4) + P.mkQ (A 3 4)) := by
          rw [ZModModule.add_self, add_zero]
      _ = (P.mkQ (A 3 0) + P.mkQ (A 3 4)) + P.mkQ (A 3 4) := by abel
      _ = P.mkQ (A 3 4) + P.mkQ (A 3 4) := by rw [← e]
      _ = 0 := ZModModule.add_self _)
  have hy : A 1 0 ∉ P := fun hm => r1a ((fullPXq_mem_iff _).1 hm)
  have hy' : A 2 0 ∉ P := fun hm => r2a ((fullPXq_mem_iff _).1 hm)
  have hc4d : A 1 1 + A 3 4 ∉ P := fun hm => n0 (by
    have e := (fullPXq_add_mem_iff _ _).1 hm
    rw [c11eq] at e
    calc P.mkQ (A 3 0) = (P.mkQ (A 3 0) + P.mkQ (A 3 4)) + P.mkQ (A 3 4) := by
          rw [add_assoc, ZModModule.add_self, add_zero]
      _ = P.mkQ (A 3 4) + P.mkQ (A 3 4) := by rw [e]
      _ = 0 := ZModModule.add_self _)
  have hc3c : A 2 1 + A 3 0 ∉ P := fun hm => hcd (by
    have e := (fullPXq_add_mem_iff _ _).1 hm
    rw [c21eq] at e
    exact e.symm)
  rcases fullPXq_z2 (g 0) with hg0 | hg0
  · have e1' : A 1 0 = A 3 4 + (g 2 • A 3 2 + g 3 • A 3 3) := by
      rw [e1, hg0]
      module
    rcases fullPXq_z2 (l 0) with hl0 | hl0
    · have hl1 : l 1 = 1 := by
        rw [hl0, zero_add] at l01
        exact l01
      have hρ0 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 0 = 1 := by decide
      have hρ1 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 1 = 4 := by decide
      have hρ2 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 2 = 2 := by decide
      have hρ3 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 3 = 3 := by decide
      have hρ4 : ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 0 1)) 4 = 0 := by decide
      refine fullPXq_leaf A P hdim hA hP _ hρ2 hρ3 h32 h33 (by rw [hρ0]; exact h31)
        (by rw [hρ1]; exact h34) (A 1 0 + A 2 0 + A 3 0) ?_ ?_ 1 1 ?_ hy hy' hyy ?_
        (by rw [hρ1]; exact hc4d)
      · rw [fullPXq_mem_iff, map_add, map_add, hy1, hy2]
        exact fullPXq_c2eq2 (u := P.mkQ (A 3 0)) (w := P.mkQ (A 3 4)) (by abel)
      · refine fullPXq_zli (hA 3) (γ0 := 1) (γ1 := 1) (γ4 := 0) (α := g 2 + l 2)
          (β := g 3 + l 3) ?_ (Or.inl one_ne_zero)
        refine fullPXq_c2eq (w := A 3 4) ?_
        rw [e1', e2, hl0, hl1]
        module
      · rw [hρ4]
        exact (fullPXq_c2eq2 (u := A 1 0) (w := A 2 0) (by module)).symm
      · rw [hρ0]
        exact fun hm => hcd (by
          have e := (fullPXq_add_mem_iff _ _).1 hm
          rw [c21eq] at e
          rw [hcc, e])
    · have hl1 : l 1 = 0 := by
        rw [hl0] at l01
        have := congrArg (· + (1 : ZMod 2)) l01
        simpa [add_comm, ← add_assoc] using this
      have hρ0 : (Equiv.swap (1 : Fin 5) 4) 0 = 0 := by decide
      have hρ1 : (Equiv.swap (1 : Fin 5) 4) 1 = 4 := by decide
      have hρ2 : (Equiv.swap (1 : Fin 5) 4) 2 = 2 := by decide
      have hρ3 : (Equiv.swap (1 : Fin 5) 4) 3 = 3 := by decide
      have hρ4 : (Equiv.swap (1 : Fin 5) 4) 4 = 1 := by decide
      refine fullPXq_leaf A P hdim hA hP _ hρ2 hρ3 h32 h33 (by rw [hρ0]; exact h30)
        (by rw [hρ1]; exact h34) (A 1 0 + A 2 0 + A 3 1) ?_ ?_ 1 1 ?_ hy hy' hyy
        (by rw [hρ0]; exact hc3c) (by rw [hρ1]; exact hc4d)
      · rw [fullPXq_mem_iff, map_add, map_add, hy1, hy2, ← hcc]
        exact fullPXq_c2eq2 (u := P.mkQ (A 3 0)) (w := P.mkQ (A 3 4)) (by abel)
      · refine fullPXq_zli (hA 3) (γ0 := 1) (γ1 := 1) (γ4 := 0) (α := g 2 + l 2)
          (β := g 3 + l 3) ?_ (Or.inl one_ne_zero)
        refine fullPXq_c2eq (w := A 3 4) ?_
        rw [e1', e2, hl0, hl1]
        module
      · rw [hρ4]
        exact (fullPXq_c2eq2 (u := A 1 0) (w := A 2 0) (by module)).symm
  · have hc4c : A 1 1 + A 3 1 ∉ P := fun hm => n4 (by
      have e := (fullPXq_add_mem_iff _ _).1 hm
      rw [c11eq, ← hcc] at e
      calc P.mkQ (A 3 4) = P.mkQ (A 3 0) + (P.mkQ (A 3 0) + P.mkQ (A 3 4)) :=
            (fullPXq_cancel _ _).symm
        _ = P.mkQ (A 3 0) + P.mkQ (A 3 0) := by rw [e]
        _ = 0 := ZModModule.add_self _)
    refine fullPXq_leaf A P hdim hA hP 1 rfl rfl h32 h33 h30 h31 (A 1 0 + A 3 4) ?_ ?_ 1 0 ?_
      hy hy' hyy hc3c hc4c
    · rw [fullPXq_mem_iff, map_add, hy1]
      exact ZModModule.add_self _
    · refine fullPXq_zli (hA 3) (γ0 := 1) (γ1 := 1) (γ4 := 0) (α := g 2) (β := g 3) ?_
        (Or.inl one_ne_zero)
      refine fullPXq_c2eq (w := A 3 4) ?_
      rw [e1, hg0]
      module
    · change A 3 4 = _
      exact (fullPXq_c2eq (w := A 1 0) (by module)).symm

end RotaBinary
