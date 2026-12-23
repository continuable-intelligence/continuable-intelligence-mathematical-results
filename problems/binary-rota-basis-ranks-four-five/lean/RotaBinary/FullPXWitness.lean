import RotaBinary.FullP

/-!
# Witnesses of the full-flat law

The
hypothesis of `fullP_good` is stated through permutations `π i` that put three vectors of every
row into `P`. This module proves:

* `fullPX_perm_of_card`, `fullPX_card_of_perm`, `fullPX_good_card`: the permutation form
  is equivalent to the count form `3 ≤ #{k | A i k ∈ P}` (the form in which occupancy is
  counted elsewhere in this project, `jointXY_card_le_two`); the permutation is built by a law
  (a three-subset, an equivalence of three-sets, its extension to `Fin 5`), with no trial;
* `fullPX_good_of_card`: `fullP_good` in the count form;
* `fullPX_witness`, `fullPX_witness_card`: the coordinate frame, `P = span (e 2, e 3, e 4)`
  and `π = 1` satisfy every hypothesis of `fullP_good`, in both forms.

## decide sites

None. No `fin_cases`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- Three positions of `S`, met by a permutation on the last three slots. -/
theorem fullPX_perm_of_card (S : Finset (Fin 5)) (hS : 3 ≤ S.card) :
    ∃ τ : Equiv.Perm (Fin 5), ∀ k : Fin 3, τ (Fin.natAdd 2 k) ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  have hinj : Function.Injective (Fin.natAdd 2 : Fin 3 → Fin 5) := Fin.natAdd_injective 3 2
  let D : Finset (Fin 5) := Finset.univ.image (Fin.natAdd 2 : Fin 3 → Fin 5)
  have hD : D.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let e : {x // x ∈ D} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hD, hT])
  refine ⟨e.extendSubtype, fun k => hTS ?_⟩
  exact Equiv.extendSubtype_mem e _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

open Classical in
/-- The permutation form gives the count form. -/
theorem fullPX_card_of_perm (v : Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (τ : Equiv.Perm (Fin 5))
    (hτ : ∀ k : Fin 3, v (τ (Fin.natAdd 2 k)) ∈ P) :
    3 ≤ (Finset.univ.filter fun k => v k ∈ P).card := by
  have hinj : Function.Injective (fun k : Fin 3 => τ (Fin.natAdd 2 k)) :=
    τ.injective.comp (Fin.natAdd_injective 3 2)
  have hsub : Finset.univ.image (fun k : Fin 3 => τ (Fin.natAdd 2 k)) ⊆
      Finset.univ.filter fun k => v k ∈ P := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ k⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at h3
  simpa using h3

open Classical in
/-- (W1) The count form gives the permutation form of the hypothesis of `fullP_good`. -/
theorem fullPX_good_card (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hZ : ∀ i, 3 ≤ (Finset.univ.filter fun k => A i k ∈ P).card) :
    ∃ π : Fin 4 → Equiv.Perm (Fin 5), ∀ i (k : Fin 3), A i (π i (Fin.natAdd 2 k)) ∈ P := by
  choose π hπ using fun i => fullPX_perm_of_card _ (hZ i)
  exact ⟨π, fun i k => (Finset.mem_filter.1 (hπ i k)).2⟩

open Classical in
/-- (W1) the full-flat law in the count form: four bases of `𝔽₂⁵` and a subspace `P` of finrank
three holding at least three vectors of every row admit a placement with independent column
normals. -/
theorem fullPX_good_of_card (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hdim : finrank (ZMod 2) P = 3)
    (hZ : ∀ i, 3 ≤ (Finset.univ.filter fun k => A i k ∈ P).card) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨π, hπ⟩ := fullPX_good_card A P hZ
  exact fullP_good A hA P hdim π hπ

/-- (W2) The hypotheses of `fullP_good` are satisfiable: every row the coordinate basis,
`P = span (e 2, e 3, e 4)`, `π = 1`. -/
theorem fullPX_witness :
    ∃ (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
      (π : Fin 4 → Equiv.Perm (Fin 5)),
      (∀ i, LinearIndependent (ZMod 2) (A i)) ∧ finrank (ZMod 2) P = 3 ∧
      ∀ i (k : Fin 3), A i (π i (Fin.natAdd 2 k)) ∈ P := by
  have hli : LinearIndependent (ZMod 2) fun k : Fin 5 => (Pi.single k 1 : Fin 5 → ZMod 2) :=
    Pi.linearIndependent_single_one (Fin 5) (ZMod 2)
  have hinj : Function.Injective (Fin.natAdd 2 : Fin 3 → Fin 5) := Fin.natAdd_injective 3 2
  refine ⟨fun _ k => Pi.single k 1,
    span (ZMod 2) (Set.range fun k : Fin 3 => (Pi.single (Fin.natAdd 2 k) 1 : Fin 5 → ZMod 2)),
    fun _ => 1, fun _ => hli, ?_, fun _ k => subset_span ⟨k, rfl⟩⟩
  have hli3 : LinearIndependent (ZMod 2)
      fun k : Fin 3 => (Pi.single (Fin.natAdd 2 k) 1 : Fin 5 → ZMod 2) := hli.comp _ hinj
  rw [finrank_span_eq_card hli3]
  simp

open Classical in
/-- (W2) The hypotheses of `fullPX_good_of_card` are satisfiable (the frame of
`fullPX_witness`). -/
theorem fullPX_witness_card :
    ∃ (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      (∀ i, LinearIndependent (ZMod 2) (A i)) ∧ finrank (ZMod 2) P = 3 ∧
      ∀ i, 3 ≤ (Finset.univ.filter fun k => A i k ∈ P).card := by
  obtain ⟨A, P, π, hA, hdim, hπ⟩ := fullPX_witness
  exact ⟨A, P, hA, hdim, fun i => fullPX_card_of_perm (A i) P (π i) (hπ i)⟩

end RotaBinary
