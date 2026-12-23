import RotaBinary.FullPXFit

/-!
# The full-flat law with an off-flat row, a negative case: the frame Φ_AF

The frame: rows 0, 1, 2 the
coordinate basis of `𝔽₂⁵`, row 3 `(e0, e1, e2, e3, e0 + e1 + e4)`, `P = span (e2, e3, e4)`
(the flat `F_01` of row 0). Every full row puts `e2, e3, e4` into `P`; row 3 is the short row
(`e2, e3` in `P`, off `P` the classes `[e0], [e1], [e0] + [e1]`).

* `fullPX_phiAF_col_dep`: in every placement, a column whose entries of a full row and of row 3
  have equal classes, the full row's entry off `P`, is dependent (the two entries are equal);
  so Option A of the full-flat law with an off-flat row (an off-`P` vector of the short row beside
  the off-`P` vector of its class in an X-column) fails at this flat for every choice of the full
  row `i0`;
* `fullPX_phiAF_sum_class`: the class of `e0 + e1 + e4` is the class of no off-`P` vector of
  a full row.

## decide sites

No `decide`. `fin_cases` on the indices `k, k' : Fin 5` of one fixed frame (a family of
constant size, 25 coordinate evaluations) in `fullPX_phiAF_eq_of_class` and
`fullPX_phiAF_sum_class`, and on one index of `Fin 5` in `fullPX_phiAF_rows`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- The frame Φ_AF. -/
noncomputable def fullPX_phiAF (i : Fin 4) : Fin 5 → Fin 5 → ZMod 2 :=
  if i = 3 then
    ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
      Pi.single 0 1 + Pi.single 1 1 + Pi.single 4 1]
  else fun k => Pi.single k 1

/-- The flat `P = span (e2, e3, e4)`. -/
noncomputable def fullPX_phiAFP : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  span (ZMod 2) (Set.range fun k : Fin 3 => (Pi.single (Fin.natAdd 2 k) 1 : Fin 5 → ZMod 2))

theorem fullPX_phiAF_rows (i : Fin 4) : LinearIndependent (ZMod 2) (fullPX_phiAF i) := by
  unfold fullPX_phiAF
  split_ifs with h
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h4 : g 4 = 0 := by simpa [Fin.sum_univ_five] using congrFun hg 4
    have h0 : g 0 + g 4 = 0 := by simpa [Fin.sum_univ_five] using congrFun hg 0
    have h1 : g 1 + g 4 = 0 := by simpa [Fin.sum_univ_five] using congrFun hg 1
    have h2 : g 2 = 0 := by simpa [Fin.sum_univ_five] using congrFun hg 2
    have h3 : g 3 = 0 := by simpa [Fin.sum_univ_five] using congrFun hg 3
    rw [h4, add_zero] at h0 h1
    fin_cases k <;> simp_all
  · exact Pi.linearIndependent_single_one (Fin 5) (ZMod 2)

theorem fullPX_phiAFP_finrank : finrank (ZMod 2) fullPX_phiAFP = 3 := by
  have hinj : Function.Injective (Fin.natAdd 2 : Fin 3 → Fin 5) := Fin.natAdd_injective 3 2
  have hli3 : LinearIndependent (ZMod 2)
      fun k : Fin 3 => (Pi.single (Fin.natAdd 2 k) 1 : Fin 5 → ZMod 2) :=
    (Pi.linearIndependent_single_one (Fin 5) (ZMod 2)).comp _ hinj
  rw [fullPX_phiAFP, finrank_span_eq_card hli3]
  simp

/-- `P` lies in the common kernel of the coordinates 0 and 1. -/
theorem fullPX_phiAFP_coord {x : Fin 5 → ZMod 2} (hx : x ∈ fullPX_phiAFP) :
    x 0 = 0 ∧ x 1 = 0 := by
  let K : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 1)
  have hle : fullPX_phiAFP ≤ K := span_le.2 (by
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩ <;> rw [LinearMap.mem_ker, LinearMap.proj_apply]
    · exact Pi.single_eq_of_ne
        (Fin.ne_of_val_ne (by simp only [Fin.val_zero, Fin.val_natAdd]; omega)) _
    · exact Pi.single_eq_of_ne
        (Fin.ne_of_val_ne (by simp only [Fin.val_one, Fin.val_natAdd]; omega)) _)
  have := hle hx
  simpa [K] using this

/-- Equal classes of an off-`P` vector of a full row and a vector of row 3: equal vectors. -/
theorem fullPX_phiAF_eq_of_class (i : Fin 4) (hi : i ≠ 3) (k k' : Fin 5)
    (hoff : fullPX_phiAF i k ∉ fullPX_phiAFP)
    (hcls : fullPX_phiAFP.mkQ (fullPX_phiAF i k) = fullPX_phiAFP.mkQ (fullPX_phiAF 3 k')) :
    fullPX_phiAF i k = fullPX_phiAF 3 k' := by
  rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq] at hcls
  have hc := fullPX_phiAFP_coord hcls
  have hrow : fullPX_phiAF i = fun k => Pi.single k 1 := by simp [fullPX_phiAF, hi]
  rw [hrow] at hoff hc ⊢
  have hmem : ∀ t : Fin 3, (Pi.single (Fin.natAdd 2 t) 1 : Fin 5 → ZMod 2) ∈ fullPX_phiAFP :=
    fun t => subset_span ⟨t, rfl⟩
  fin_cases k
  · fin_cases k' <;> simp_all [fullPX_phiAF]
  · fin_cases k' <;> simp_all [fullPX_phiAF]
  · exact absurd (hmem 0) hoff
  · exact absurd (hmem 1) hoff
  · exact absurd (hmem 2) hoff

/-- In every placement, a column holding an off-`P` vector of a full row
and a vector of row 3 of the same class is dependent. -/
theorem fullPX_phiAF_col_dep (σ : Fin 4 → Equiv.Perm (Fin 5)) (c : Fin 5) (i : Fin 4)
    (hi : i ≠ 3) (hoff : fullPX_phiAF i (σ i c) ∉ fullPX_phiAFP)
    (hcls : fullPX_phiAFP.mkQ (fullPX_phiAF i (σ i c)) =
      fullPX_phiAFP.mkQ (fullPX_phiAF 3 (σ 3 c))) :
    ¬ LinearIndependent (ZMod 2) fun j => fullPX_phiAF j (σ j c) := fun h =>
  hi (h.injective (fullPX_phiAF_eq_of_class i hi _ _ hoff hcls))

/-- The class of `e0 + e1 + e4` (row 3, slot 4) is the class of no off-`P` vector of a full
row. -/
theorem fullPX_phiAF_sum_class (i : Fin 4) (hi : i ≠ 3) (k : Fin 5)
    (hoff : fullPX_phiAF i k ∉ fullPX_phiAFP) :
    fullPX_phiAFP.mkQ (fullPX_phiAF i k) ≠ fullPX_phiAFP.mkQ (fullPX_phiAF 3 4) := fun h => by
  have he := fullPX_phiAF_eq_of_class i hi k 4 hoff h
  have hrow : fullPX_phiAF i = fun k => Pi.single k 1 := by simp [fullPX_phiAF, hi]
  rw [hrow] at he
  have h4 := congrFun he 4
  have h0 := congrFun he 0
  fin_cases k <;> simp [fullPX_phiAF] at h4 h0

end RotaBinary
