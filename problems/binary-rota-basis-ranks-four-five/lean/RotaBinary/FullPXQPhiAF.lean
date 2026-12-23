import RotaBinary.FullPXNoAF
import RotaBinary.ColumnKernel

/-!
# The full-flat law with a short row, test at Φ_AF: the form (B)

At the frame Φ_AF with `P = span (e2, e3, e4)`
(the flat `F_01` of row 0; `h_β = e0`, `h_α = e1`) the short row 3 has the coincidences
`u = h_ψ` (`fullPXq_phiAF_coinc`), which kill the form (A) (`fullPX_phiAF_col_dep`). The
form (B) passes:

* `fullPXq_phiAF_normal`: under the placement `fullPXq_phiAFσ` the normal of column `c` is
  `e (swap 2 3 c)` (`normal_eq_of_dot`);
* `fullPXq_phiAF_B`: row 0 puts `h_α, h_β` into the X-columns 0, 1, the short row puts its
  `P`-vectors `e3, e2` there and its three off-`P` vectors `e0 + e1 + e4, e0, e1` one per
  Y-column 2, 3, 4, and the five column normals are linearly independent.

## decide sites

`decide` only in the four fixed permutations of `Fin 5` of `fullPXq_phiAFσ` (the two
inverse laws of each, a family of constant size). `fin_cases` on `c : Fin 5` and on the row
index `i : Fin 4` of the one fixed frame Φ_AF.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- The placement of form (B) at Φ_AF: `σ i c` is the slot of row `i` in column `c`. -/
def fullPXq_phiAFσ : Fin 4 → Equiv.Perm (Fin 5) :=
  ![⟨![1, 0, 2, 4, 3], ![1, 0, 2, 4, 3], by decide, by decide⟩,
    ⟨![4, 3, 0, 1, 2], ![2, 3, 4, 1, 0], by decide, by decide⟩,
    ⟨![2, 4, 1, 3, 0], ![4, 2, 0, 3, 1], by decide, by decide⟩,
    ⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩]

/-- The coincidences `u = h_ψ` at Φ_AF: the short row's vectors of the classes of `h_β = A 0 0`
and `h_α = A 0 1` are `h_β` and `h_α` themselves. -/
theorem fullPXq_phiAF_coinc :
    fullPX_phiAF 3 0 = fullPX_phiAF 0 0 ∧ fullPX_phiAF 3 1 = fullPX_phiAF 0 1 := by
  simp [fullPX_phiAF]

/-- The column normals of the placement of form (B) at Φ_AF. -/
theorem fullPXq_phiAF_normal (c : Fin 5) :
    columnNormal fullPX_phiAF fullPXq_phiAFσ c =
      (Pi.single (Equiv.swap (2 : Fin 5) 3 c) 1 : Fin 5 → ZMod 2) := by
  unfold columnNormal
  apply normal_eq_of_dot
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    have h3 := congrFun hg 3
    have h4 := congrFun hg 4
    fin_cases c <;>
      simp [Fin.sum_univ_four, fullPX_phiAF, fullPXq_phiAFσ] at h0 h1 h2 h3 h4 <;>
      fin_cases i <;> simp_all
  · intro h
    have := congrFun h (Equiv.swap (2 : Fin 5) 3 c)
    simp at this
  · intro i
    fin_cases c <;> fin_cases i <;>
      simp [fullPX_phiAF, fullPXq_phiAFσ, Pi.single_apply, Equiv.swap_apply_def]

/-- (T0) **Form (B) at Φ_AF.** Row 0 (`i0`) puts `h_α = e1`, `h_β = e0` into the X-columns
0, 1; the short row 3 puts its `P`-vectors there and its off-`P` vectors one per Y-column; the
five column normals are linearly independent. -/
theorem fullPXq_phiAF_B :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5),
      σ 0 0 = 1 ∧ σ 0 1 = 0 ∧
      fullPX_phiAF 3 (σ 3 0) ∈ fullPX_phiAFP ∧ fullPX_phiAF 3 (σ 3 1) ∈ fullPX_phiAFP ∧
      fullPX_phiAF 3 (σ 3 2) ∉ fullPX_phiAFP ∧ fullPX_phiAF 3 (σ 3 3) ∉ fullPX_phiAFP ∧
      fullPX_phiAF 3 (σ 3 4) ∉ fullPX_phiAFP ∧
      LinearIndependent (ZMod 2) (columnNormal fullPX_phiAF σ) := by
  have hmem : ∀ t : Fin 3, (Pi.single (Fin.natAdd 2 t) 1 : Fin 5 → ZMod 2) ∈ fullPX_phiAFP :=
    fun t => subset_span ⟨t, rfl⟩
  refine ⟨fullPXq_phiAFσ, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [fullPX_phiAF, fullPXq_phiAFσ] using hmem 1
  · simpa [fullPX_phiAF, fullPXq_phiAFσ] using hmem 0
  · intro h
    have := (fullPX_phiAFP_coord h).1
    simp [fullPX_phiAF, fullPXq_phiAFσ] at this
  · intro h
    have := (fullPX_phiAFP_coord h).1
    simp [fullPX_phiAF, fullPXq_phiAFσ] at this
  · intro h
    have := (fullPX_phiAFP_coord h).2
    simp [fullPX_phiAF, fullPXq_phiAFσ] at this
  · rw [show columnNormal fullPX_phiAF fullPXq_phiAFσ =
        fun c => (Pi.single (Equiv.swap (2 : Fin 5) 3 c) 1 : Fin 5 → ZMod 2) from
      funext fullPXq_phiAF_normal]
    exact (Pi.linearIndependent_single_one (Fin 5) (ZMod 2)).comp _ (Equiv.swap _ _).injective

end RotaBinary
