import RotaBinary.FullP
import RotaBinary.FullPXQYcol

/-!
# The full-flat law with a short row, the form (B) on the normalized frame

Rows 0, 1, 2 are full (vectors `2, 3, 4` in a flat `P` of dimension three); row 3 is the short
row with `p = A 3 2`, `p' = A 3 3` in `P` and `A 3 0`, `A 3 1`, `A 3 4` off `P`. The form (B):

* `fullPXq_sigmaB`: row 0 in place (its vectors `0, 1` off `P` in the X-columns 0, 1); rows 1, 2
  put their vectors `2, 3` into the X-columns; the short row puts `p, p'` into the X-columns and its
  three vectors off `P` one per Y-column; column 2 `(A 0 2, A 1 0, A 2 0, A 3 4)` holds three
  vectors off `P`, column 3 `(A 0 3, A 1 4, A 2 1, A 3 0)`, column 4 `(A 0 4, A 1 1, A 2 4, A 3 1)`;
* `fullPXq_coreB`: the column normals of `fullPXq_sigmaB` are independent when the X-parts are
  bases of `P`, column 2 is independent with trace in `span {A 0 2, z}` (`fullPXq_ycol3`), the
  pairs of columns 3, 4 are independent with distinct classes off `P`, and the three planes
  `span {A 0 2, z}`, `span {A 0 3, A 1 4}`, `span {A 0 4, A 2 4}` meet in `0`.

## decide sites

None. `fin_cases` only on one index of `Fin 5`, `Fin 4` or `Fin 3` (a family of constant size),
for the fixed permutations of `fullPXq_sigmaB` and the entries of a column.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- **The fixed placement of form (B).** -/
def fullPXq_sigmaB : Fin 4 → Equiv.Perm (Fin 5) :=
  ![1,
    fullP_perm ![2, 3, 0, 4, 1] ![2, 4, 0, 1, 3] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl),
    fullP_perm ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl),
    fullP_perm ![2, 3, 4, 0, 1] ![3, 4, 0, 1, 2] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl)]

/-- (FB) **Form (B) on the normalized frame.** -/
theorem fullPXq_coreB (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (hP : ∀ (i : Fin 3) (k : Fin 3), A i.castSucc (Fin.natAdd 2 k) ∈ P)
    (h32 : A 3 2 ∈ P) (h33 : A 3 3 ∈ P) (h30 : A 3 0 ∉ P) (h31 : A 3 1 ∉ P)
    (hx : LinearIndependent (ZMod 2) ![A 1 2, A 2 2, A 3 2])
    (hw : LinearIndependent (ZMod 2) ![A 1 3, A 2 3, A 3 3])
    (z : Fin 5 → ZMod 2) (h2li : LinearIndependent (ZMod 2) ![A 0 2, A 1 0, A 2 0, A 3 4])
    (h2tr : ∀ w ∈ span (ZMod 2) (Set.range ![A 0 2, A 1 0, A 2 0, A 3 4]), w ∈ P →
      w ∈ span (ZMod 2) {A 0 2, z})
    (hy3 : LinearIndependent (ZMod 2) ![A 0 3, A 1 4])
    (hy4 : LinearIndependent (ZMod 2) ![A 0 4, A 2 4])
    (hmeet : ∀ w, w ∈ span (ZMod 2) {A 0 2, z} → w ∈ span (ZMod 2) {A 0 3, A 1 4} →
      w ∈ span (ZMod 2) {A 0 4, A 2 4} → w = 0)
    (hc3 : A 2 1 + A 3 0 ∉ P) (hc4 : A 1 1 + A 3 1 ∉ P) :
    LinearIndependent (ZMod 2) (columnNormal A fullPXq_sigmaB) := by
  have off : ∀ i : Fin 3, A i.castSucc 0 ∉ P ∧ A i.castSucc 1 ∉ P ∧
      A i.castSucc 0 + A i.castSucc 1 ∉ P := by
    intro i
    have hs := fullP_span_row P hdim (A i.castSucc) (hA _) (hP i)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact one_ne_zero (fullP_row_off (A i.castSucc) (hA _) hs (s := 1) (t := 0)
        (by rwa [one_smul, zero_smul, add_zero])).1
    · exact one_ne_zero (fullP_row_off (A i.castSucc) (hA _) hs (s := 0) (t := 1)
        (by rwa [one_smul, zero_smul, zero_add])).2
    · exact one_ne_zero (fullP_row_off (A i.castSucc) (hA _) hs (s := 1) (t := 1)
        (by rwa [one_smul, one_smul])).1
  have p02 : A 0 2 ∈ P := hP 0 0
  have p03 : A 0 3 ∈ P := hP 0 1
  have p04 : A 0 4 ∈ P := hP 0 2
  have p12 : A 1 2 ∈ P := hP 1 0
  have p13 : A 1 3 ∈ P := hP 1 1
  have p14 : A 1 4 ∈ P := hP 1 2
  have p22 : A 2 2 ∈ P := hP 2 0
  have p23 : A 2 3 ∈ P := hP 2 1
  have p24 : A 2 4 ∈ P := hP 2 2
  obtain ⟨li0, sp0⟩ := fullP_xcol (P := P) (fun i => A i (fullPXq_sigmaB i 0)) (off 0).1
    (fun k => by fin_cases k; exacts [p12, p22, h32])
    (by
      have e : (fun k : Fin 3 => A k.succ (fullPXq_sigmaB k.succ 0)) =
          ![A 1 2, A 2 2, A 3 2] := by
        funext k
        fin_cases k <;> rfl
      rw [e]
      exact hx)
  obtain ⟨li1, sp1⟩ := fullP_xcol (P := P) (fun i => A i (fullPXq_sigmaB i 1)) (off 0).2.1
    (fun k => by fin_cases k; exacts [p13, p23, h33])
    (by
      have e : (fun k : Fin 3 => A k.succ (fullPXq_sigmaB k.succ 1)) =
          ![A 1 3, A 2 3, A 3 3] := by
        funext k
        fin_cases k <;> rfl
      rw [e]
      exact hw)
  have e2 : (fun i => A i (fullPXq_sigmaB i 2)) = ![A 0 2, A 1 0, A 2 0, A 3 4] := by
    funext k
    fin_cases k <;> rfl
  obtain ⟨li3, sp3⟩ := fullP_ycol_perm (fun i => A i (fullPXq_sigmaB i 3)) 1
    (by funext k; fin_cases k <;> rfl) p03 p14 hy3 (off 2).2.1 h30 hc3
  obtain ⟨li4, sp4⟩ := fullP_ycol_perm (fun i => A i (fullPXq_sigmaB i 4)) fullP_pi3
    (by funext k; fin_cases k <;> rfl) p04 p24 hy4 (off 1).2.1 h31 hc4
  rw [linearIndependent_columnNormal_iff]
  refine ⟨fun c => ?_, fun w hw => ?_⟩
  · fin_cases c
    · exact li0
    · exact li1
    · change LinearIndependent (ZMod 2) fun i => A i (fullPXq_sigmaB i 2)
      rw [e2]
      exact h2li
    · exact li3
    · exact li4
  · obtain ⟨a, ha⟩ := sp0 w (hw 0)
    obtain ⟨b, hb⟩ := sp1 w (hw 1)
    have hwP : w ∈ P := fullP_meet (off 0).1 (off 0).2.1 (off 0).2.2 ha hb
    have hw2 := hw 2
    change w ∈ span (ZMod 2) (Set.range fun i => A i (fullPXq_sigmaB i 2)) at hw2
    rw [e2] at hw2
    exact hmeet w (h2tr w hw2 hwP) (sp3 w (hw 3) hwP) (sp4 w (hw 4) hwP)

end RotaBinary
