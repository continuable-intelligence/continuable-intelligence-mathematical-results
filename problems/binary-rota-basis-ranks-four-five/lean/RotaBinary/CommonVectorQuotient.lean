import RotaBinary.HollowArrangement

/-!
# Hollow arrangements with a common vector, modulo that vector

If the rows `L i` of `𝔽₂ⁿ` all hold one vector `w`, every hollow arrangement puts `w` once on the
diagonal and in every column off the diagonal but one, `c0`. The spans of the other columns
contain `w`, so each is the preimage of its image in the quotient by `w`; the span of `c0` is a
complement of `w`. Hence the spans meet only in `0` exactly when the images of the spans other
than `c0` meet only in `0` in the quotient, of dimension `n - 1`.

* **`quotient_eq_zero_of_common`**, **`eq_zero_of_quotient_common`**,
  **`forall_eq_zero_iff_quotient`**: the intersection of a family of subspaces all through `w`
  but one, against the intersection of the images of those subspaces modulo `w`.
* **`hollow_common_shape`**: the place of a common vector in a hollow arrangement.
* **`hollowArrangement_iff_quotient`**: the hollow arrangement of rows with a common vector as a
  quotient arrangement one rank down.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

section Quotient

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subspace through `w` contains every vector whose image modulo `w` lies in its image. -/
theorem mem_of_mkQ_mem_map {U : Submodule K V} {w : V} (hw : w ∈ U) {z : V}
    (hz : (Submodule.span K {w}).mkQ z ∈ U.map (Submodule.span K {w}).mkQ) : z ∈ U := by
  have h : z ∈ (U.map (Submodule.span K {w}).mkQ).comap (Submodule.span K {w}).mkQ := hz
  rw [Submodule.comap_map_mkQ] at h
  exact sup_le ((Submodule.span_singleton_le_iff_mem w U).2 hw) le_rfl h

/-- **The isomorphism, first half.** If all subspaces `U c` but `U c0` contain `w` and `U c0`
together with `w` spans the space, subspaces meeting only in `0` have images other than `U c0`
meeting only in `0` modulo `w`. -/
theorem quotient_eq_zero_of_common (U : ι → Submodule K V) (w : V) (c0 : ι)
    (hw : ∀ c, c ≠ c0 → w ∈ U c) (hsup : U c0 ⊔ Submodule.span K {w} = ⊤)
    (h : ∀ z, (∀ c, z ∈ U c) → z = 0) :
    ∀ z : V ⧸ Submodule.span K {w},
      (∀ c, c ≠ c0 → z ∈ (U c).map (Submodule.span K {w}).mkQ) → z = 0 := by
  intro z hz
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (Submodule.span K {w}) z
  have hx : x ∈ U c0 ⊔ Submodule.span K {w} := hsup ▸ Submodule.mem_top
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hu0 : u = 0 := by
    refine h u fun c => ?_
    by_cases hc : c = c0
    · rw [hc]
      exact hu
    · have hxc : u + t • w ∈ U c := mem_of_mkQ_mem_map (hw c hc) (hz c hc)
      have hs := Submodule.sub_mem _ hxc (Submodule.smul_mem _ t (hw c hc))
      rwa [add_sub_cancel_right] at hs
  rw [hu0, zero_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self w)

/-- **The isomorphism, second half.** If `w ∉ U c0` and the images of the other subspaces modulo
`w` meet only in `0`, all subspaces meet only in `0`. -/
theorem eq_zero_of_quotient_common (U : ι → Submodule K V) (w : V) (c0 : ι) (hw0 : w ∉ U c0)
    (h : ∀ z : V ⧸ Submodule.span K {w},
      (∀ c, c ≠ c0 → z ∈ (U c).map (Submodule.span K {w}).mkQ) → z = 0) :
    ∀ z, (∀ c, z ∈ U c) → z = 0 := by
  intro z hz
  have h0 := h ((Submodule.span K {w}).mkQ z) fun c _ => Submodule.mem_map_of_mem (hz c)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h0
  by_cases ht : t = 0
  · rw [ht, zero_smul]
  · exact absurd ((Submodule.smul_mem_iff _ ht).1 (hz c0)) hw0

/-- **The isomorphism** `⋂ U c ≅ ⋂_{c ≠ c0} π (U c)`, `π` the quotient by `w`, read on the
vanishing of both sides. -/
theorem forall_eq_zero_iff_quotient (U : ι → Submodule K V) (w : V) (c0 : ι)
    (hw : ∀ c, c ≠ c0 → w ∈ U c) (hsup : U c0 ⊔ Submodule.span K {w} = ⊤) (hw0 : w ∉ U c0) :
    (∀ z, (∀ c, z ∈ U c) → z = 0) ↔
      ∀ z : V ⧸ Submodule.span K {w},
        (∀ c, c ≠ c0 → z ∈ (U c).map (Submodule.span K {w}).mkQ) → z = 0 :=
  ⟨quotient_eq_zero_of_common U w c0 hw hsup, eq_zero_of_quotient_common U w c0 hw0⟩

end Quotient

/-- The span of column `j` of an array off the diagonal. -/
def hollowSpan {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2) (τ : Fin n → Equiv.Perm (Fin n))
    (j : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i : {i // i ≠ j} => L i.1 (τ i.1 j))

/-- **The place of a common vector.** In a hollow arrangement of bases all holding `w`, the
vector `w` lies on the diagonal, the span of one column `c0` misses `w`, and every other column
holds `w` off the diagonal. -/
theorem hollow_common_shape {n : ℕ} (hn : 1 ≤ n) (L : Fin n → Fin n → Fin n → ZMod 2)
    (hL : ∀ i, LinearIndependent (ZMod 2) (L i)) (w : Fin n → ZMod 2)
    (hw : ∀ i, w ∈ Set.range (L i)) (τ : Fin n → Equiv.Perm (Fin n))
    (hd : LinearIndependent (ZMod 2) fun i => L i (τ i i))
    (hc : ∀ j, LinearIndependent (ZMod 2) fun i : {i // i ≠ j} => L i.1 (τ i.1 j))
    (hz : ∀ z : Fin n → ZMod 2, (∀ j, z ∈ hollowSpan L τ j) → z = 0) :
    ∃ i0 c0 : Fin n, L i0 (τ i0 i0) = w ∧ w ∉ hollowSpan L τ c0 ∧
      ∀ c, c ≠ c0 → ∃ i, i ≠ c ∧ L i (τ i c) = w := by
  classical
  choose κ hκ using hw
  set p : Fin n → Fin n := fun i => (τ i).symm (κ i) with hpdef
  have hp : ∀ i, L i (τ i (p i)) = w := fun i => by
    simp only [hpdef, Equiv.apply_symm_apply, hκ]
  have hw0 : w ≠ 0 := by
    rw [← hκ ⟨0, hn⟩]
    exact (hL _).ne_zero _
  have hcol : ∀ i j c, i ≠ c → j ≠ c → L i (τ i c) = L j (τ j c) → i = j := fun i j c hi hj e =>
    congrArg Subtype.val ((hc c).injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have hmem : ∀ i c, i ≠ c → L i (τ i c) ∈ hollowSpan L τ c := fun i c hi =>
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hdiag : ∃ i0, p i0 = i0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective p := fun i j e => by
      refine hcol i j (p i) (Ne.symm (hno i)) (e ▸ Ne.symm (hno j)) ?_
      rw [hp, e, hp]
    have hsurj := Finite.surjective_of_injective hinj
    refine hw0 (hz w fun c => ?_)
    obtain ⟨i, hi⟩ := hsurj c
    have hic : i ≠ c := fun e => hno i (hi.trans e.symm)
    rw [← hp i, hi]
    exact hmem i c hic
  obtain ⟨i0, hi0⟩ := hdiag
  have hdiag0 : L i0 (τ i0 i0) = w := by
    have h := hp i0
    rwa [hi0] at h
  have hoff : ∀ i, i ≠ i0 → p i ≠ i := fun i hi e => by
    have h := hp i
    rw [e] at h
    exact hi (hd.injective (h.trans hdiag0.symm))
  obtain ⟨c0, hc0⟩ : ∃ c0, w ∉ hollowSpan L τ c0 := by
    by_contra hno
    push Not at hno
    exact hw0 (hz w hno)
  have hpc0 : ∀ i, i ≠ i0 → p i ≠ c0 := fun i hi e => by
    refine hc0 ?_
    rw [← hp i, e]
    exact hmem i c0 (e ▸ (hoff i hi).symm)
  set q : {i // i ≠ i0} → {c // c ≠ c0} := fun i => ⟨p i.1, hpc0 i.1 i.2⟩ with hqdef
  have hqinj : Function.Injective q := fun i j e => by
    have e' : p i.1 = p j.1 := congrArg Subtype.val e
    refine Subtype.ext (hcol i.1 j.1 (p i.1) (Ne.symm (hoff i.1 i.2))
      (e' ▸ Ne.symm (hoff j.1 j.2)) ?_)
    rw [hp, e', hp]
  have heq : {i // i ≠ i0} ≃ {c // c ≠ c0} :=
    (Equiv.swap i0 c0).subtypeEquiv fun i => by
      constructor
      · intro hi e
        exact hi ((Equiv.swap_apply_eq_iff).1 e |>.trans (Equiv.swap_apply_right i0 c0))
      · intro hi e
        exact hi (by rw [e, Equiv.swap_apply_left])
  have hqsurj := (Finite.injective_iff_surjective_of_equiv heq).1 hqinj
  refine ⟨i0, c0, hdiag0, hc0, fun c hc => ?_⟩
  obtain ⟨i, hi⟩ := hqsurj ⟨c, hc⟩
  have e : p i.1 = c := congrArg Subtype.val hi
  refine ⟨i.1, fun h => hoff i.1 i.2 (e.trans h.symm), ?_⟩
  rw [← e]
  exact hp i.1

/-- **Hollow arrangements with a common vector, modulo it.** For bases `L i` of `𝔽₂ⁿ` all holding
`w`, a hollow arrangement exists iff some array has an independent diagonal and independent
columns off the diagonal, every column but one `c0` holds `w` in its span, the span of `c0` misses
`w`, and the images modulo `w` of the spans other than `c0` meet only in `0`. -/
theorem hollowArrangement_iff_quotient {n : ℕ} (hn : 1 ≤ n) (L : Fin n → Fin n → Fin n → ZMod 2)
    (hL : ∀ i, LinearIndependent (ZMod 2) (L i)) (w : Fin n → ZMod 2)
    (hw : ∀ i, w ∈ Set.range (L i)) :
    HollowArrangement L ↔ ∃ (τ : Fin n → Equiv.Perm (Fin n)) (c0 : Fin n),
      LinearIndependent (ZMod 2) (fun i => L i (τ i i)) ∧
      (∀ j, LinearIndependent (ZMod 2) fun i : {i // i ≠ j} => L i.1 (τ i.1 j)) ∧
      (∀ c, c ≠ c0 → w ∈ hollowSpan L τ c) ∧ w ∉ hollowSpan L τ c0 ∧
      ∀ z : (Fin n → ZMod 2) ⧸ Submodule.span (ZMod 2) {w},
        (∀ c, c ≠ c0 → z ∈ (hollowSpan L τ c).map (Submodule.span (ZMod 2) {w}).mkQ) → z = 0 := by
  classical
  constructor
  · rintro ⟨τ, hd, hc, hz⟩
    obtain ⟨i0, c0, -, hc0, hoth⟩ := hollow_common_shape hn L hL w hw τ hd hc hz
    have hwc : ∀ c, c ≠ c0 → w ∈ hollowSpan L τ c := fun c hcc => by
      obtain ⟨i, hi, e⟩ := hoth c hcc
      rw [← e]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have h3 := (linearIndependent_option' (x := w)
      (v := fun i : {i // i ≠ c0} => L i.1 (τ i.1 c0))).2 ⟨hc c0, hc0⟩
    have h4 := (linearIndependent_equiv (Equiv.optionSubtypeNe c0).symm).2 h3
    have htop := h4.span_eq_top_of_card_eq_finrank' (by simp)
    have hsup : hollowSpan L τ c0 ⊔ Submodule.span (ZMod 2) {w} = ⊤ := by
      refine top_le_iff.1 (htop ▸ Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      rcases hk : (Equiv.optionSubtypeNe c0).symm k with _ | i
      · simp only [Function.comp_apply, hk, Option.casesOn'_none, SetLike.mem_coe]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
      · simp only [Function.comp_apply, hk, Option.casesOn'_some, SetLike.mem_coe]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨τ, c0, hd, hc, hwc, hc0,
      quotient_eq_zero_of_common (hollowSpan L τ) w c0 hwc hsup hz⟩
  · rintro ⟨τ, c0, hd, hc, -, hc0, hq⟩
    exact ⟨τ, hd, hc, eq_zero_of_quotient_common (hollowSpan L τ) w c0 hc0 hq⟩

end RotaBinary
