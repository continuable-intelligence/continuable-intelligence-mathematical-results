import HadwigerAndPlane.CapSectionLaws
import HadwigerAndPlane.CapPencilSplit

set_option autoImplicit false

/-!
# The line laws of the projection of a cap from an outer point inside a solid

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, q a vector on no line ⟨p⟩, p ∈ P, and H a ρ-closed submodule through q with 256 vectors
(a solid of PG(4, 4) through the point Q of q). The planes through Q inside H are the lines of the
quotient plane H / ⟨q⟩: the orbits O ∈ planeSolids ρ' (fourLine ρ' q) of the functionals of H
vanishing on ⟨q⟩, ρ' the restriction of ρ to H, each with the plane (solidSpace O).map H.subtype
of W. With d = secantLinesIn ρ P q H, e = tangentsIn ρ P q H, and σ, λ the same counts on a plane:

* map_fourLine_restrict, mem_fourLine_restrict_iff, mem_sup_fourLine_restrict_iff: the lines and
  the planes ⟨p⟩ + ⟨p'⟩ of H are those of W.
* solidCount_subtype: a set S of vectors of H, read in H, has on the solid of O the points of S
  on the plane (solidSpace O).map H.subtype.
* mem_sup_of_mem_sup_fourLine (exchange) and mem_of_mem_sup_of_mem (partner).
* SolidProjectionLaws, solidProjectionLaws: 21 planes, ∑ σ = 5 d, ∑ λ = 5 e,
  ∑ C(σ, 2) = C(d, 2), ∑ σ λ = d e, ∑ C(λ, 2) = C(e, 2), |P ∩ H| = 2 d + e, and on every plane
  π, |P ∩ π| = 2 σ + λ with σ ≤ d and λ ≤ e; one point of P on each secant through q inside H
  and the tangent points of P in H are two sets of distinct points of H / ⟨q⟩ to which
  quotientPlane_lineLaws applies.
* solidProjectionLaws_of_twoSaturated: for a 2-saturated 22-cap in a space of 1024 vectors, a
  vector q off its point base with s = secantLineCount ρ P (vectorOrbit ρ q) and a solid H
  through q: 2 ≤ s ≤ 11, d ≤ s, e + 2 s ≤ 22, 1 ≤ 2 d + e ≤ 10, and the laws above.
-/

namespace HadwigerAndPlane

open Finset

section SolidProjection

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The F₄-line of x in a ρ-closed submodule H is the F₄-line of x in W. -/
theorem map_fourLine_restrict (ρ : W →ₗ[ZMod 2] W) {H : Submodule (ZMod 2) W}
    (hH : ∀ v ∈ H, ρ v ∈ H) (x : H) :
    (fourLine (ρ.restrict hH) x).map H.subtype = fourLine ρ (x : W) := by
  rw [fourLine, fourLine, Submodule.map_span, Set.image_pair]
  rfl

theorem mem_fourLine_restrict_iff (ρ : W →ₗ[ZMod 2] W) {H : Submodule (ZMod 2) W}
    (hH : ∀ v ∈ H, ρ v ∈ H) (x p : H) :
    x ∈ fourLine (ρ.restrict hH) p ↔ (x : W) ∈ fourLine ρ (p : W) := by
  rw [mem_iff_coe_mem_map_subtype, map_fourLine_restrict]

theorem mem_sup_fourLine_restrict_iff (ρ : W →ₗ[ZMod 2] W) {H : Submodule (ZMod 2) W}
    (hH : ∀ v ∈ H, ρ v ∈ H) (x p p' : H) :
    x ∈ fourLine (ρ.restrict hH) p ⊔ fourLine (ρ.restrict hH) p' ↔
      (x : W) ∈ fourLine ρ (p : W) ⊔ fourLine ρ (p' : W) := by
  rw [mem_iff_coe_mem_map_subtype, Submodule.map_sup, map_fourLine_restrict,
    map_fourLine_restrict]

/-- Exchange: a vector p' on ⟨q⟩ + ⟨p⟩ and off ⟨p⟩ puts q on ⟨p⟩ + ⟨p'⟩. -/
theorem mem_sup_of_mem_sup_fourLine (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p p' q : W} (h : p' ∈ fourLine ρ q ⊔ fourLine ρ p) (hp' : p' ∉ fourLine ρ p) :
    q ∈ fourLine ρ p ⊔ fourLine ρ p' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_add] at hxy
    exact hp' (hxy ▸ hy)
  have hxs : x ∈ fourLine ρ p ⊔ fourLine ρ p' := by
    have e : x = y + p' := by
      rw [← hxy, add_comm x y, ← add_assoc, add_self_zmod_two, zero_add]
    rw [e]
    exact Submodule.add_mem_sup hy (mem_fourLine_self ρ p')
  exact mem_sup_of_mem_fourLine ρ hρ hx hx0 hxs

/-- Partner: for p in a ρ-closed M through q, with q off ⟨p⟩ and on ⟨p⟩ + ⟨p'⟩, also p' lies
in M. -/
theorem mem_of_mem_sup_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {M : Submodule (ZMod 2) W} (hM : ∀ v ∈ M, ρ v ∈ M) {p p' q : W} (hqp : q ∉ fourLine ρ p)
    (hqM : q ∈ M) (hpM : p ∈ M) (h : q ∈ fourLine ρ p ⊔ fourLine ρ p') : p' ∈ M := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [add_zero] at hxy
    exact hqp (hxy ▸ hx)
  have hyM : y ∈ M := by
    have e : y = q + x := by
      rw [← hxy]
      exact (add_add_self_left_zmod_two x y).symm
    rw [e]
    exact M.add_mem hqM (fourLine_le ρ hM hpM hx)
  exact fourLine_le ρ hM hyM (mem_fourLine_of_mem ρ hρ hy hy0)

open Classical in
/-- A set S of vectors of H, read in H, has on the solid of an orbit O of functionals of H the
points of S on the plane (solidSpace O).map H.subtype of W. -/
theorem solidCount_subtype {H : Submodule (ZMod 2) W} (S : Finset W) (hS : ∀ x ∈ S, x ∈ H)
    (O : Finset (Module.Dual (ZMod 2) H)) :
    solidCount (S.subtype (· ∈ H)) O =
      (S.filter fun x => x ∈ (solidSpace O).map H.subtype).card := by
  rw [solidCount_eq_card_filter_mem_solidSpace]
  refine card_bij (fun x _ => (x : W)) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter, mem_subtype] at hx
    exact mem_filter.2 ⟨hx.1, (mem_iff_coe_mem_map_subtype _ x).1 hx.2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro y hy
    rw [mem_filter] at hy
    refine ⟨⟨y, hS y hy.1⟩, ?_, rfl⟩
    rw [mem_filter, mem_subtype]
    exact ⟨hy.1, (mem_iff_coe_mem_map_subtype _ ⟨y, hS y hy.1⟩).2 hy.2⟩

open Classical in
/-- The line laws of the projection of P from q inside a ρ-closed H through q, over the planes
(solidSpace O).map H.subtype for O ∈ planeSolids ρ' (fourLine ρ' q), ρ' the restriction of ρ:
21 planes, ∑ σ = 5 d, ∑ λ = 5 e, ∑ C(σ, 2) = C(d, 2), ∑ σ λ = d e, ∑ C(λ, 2) = C(e, 2),
|P ∩ H| = 2 d + e, and |P ∩ π| = 2 σ + λ, σ ≤ d, λ ≤ e on every plane π, with d, e the secant
lines and the tangent points from q inside H and σ, λ the same counts inside π. -/
def SolidProjectionLaws (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (q : W) (H : Submodule (ZMod 2) W)
    (hH : ∀ v ∈ H, ρ v ∈ H) (hqH : q ∈ H) [Fintype H] [Fintype (Module.Dual (ZMod 2) H)] :
    Prop :=
  (planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩)).card = 21 ∧
    ∑ O ∈ planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩),
      secantLinesIn ρ P q ((solidSpace O).map H.subtype) = 5 * secantLinesIn ρ P q H ∧
    ∑ O ∈ planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩),
      tangentsIn ρ P q ((solidSpace O).map H.subtype) = 5 * tangentsIn ρ P q H ∧
    ∑ O ∈ planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩),
      (secantLinesIn ρ P q ((solidSpace O).map H.subtype)).choose 2 =
        (secantLinesIn ρ P q H).choose 2 ∧
    ∑ O ∈ planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩),
      secantLinesIn ρ P q ((solidSpace O).map H.subtype) *
        tangentsIn ρ P q ((solidSpace O).map H.subtype) =
        secantLinesIn ρ P q H * tangentsIn ρ P q H ∧
    ∑ O ∈ planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩),
      (tangentsIn ρ P q ((solidSpace O).map H.subtype)).choose 2 =
        (tangentsIn ρ P q H).choose 2 ∧
    (P.filter fun p => p ∈ H).card = 2 * secantLinesIn ρ P q H + tangentsIn ρ P q H ∧
    ∀ O ∈ planeSolids (ρ.restrict hH) (fourLine (ρ.restrict hH) ⟨q, hqH⟩),
      (P.filter fun p => p ∈ (solidSpace O).map H.subtype).card =
          2 * secantLinesIn ρ P q ((solidSpace O).map H.subtype) +
            tangentsIn ρ P q ((solidSpace O).map H.subtype) ∧
        secantLinesIn ρ P q ((solidSpace O).map H.subtype) ≤ secantLinesIn ρ P q H ∧
        tangentsIn ρ P q ((solidSpace O).map H.subtype) ≤ tangentsIn ρ P q H

open Classical in
/-- For a cap P with 0 ∉ P and distinct points, a vector q ≠ 0 on no line ⟨p⟩, p ∈ P, and a
ρ-closed H of 256 vectors through q, the line laws of the projection from q inside H hold: one
point of P on each secant through q inside H (one choice on each line) and the tangent points of
P in H are two sets of distinct points of H / ⟨q⟩, and quotientPlane_lineLaws in H gives the
laws. -/
theorem solidProjectionLaws (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {q : W} (hq : ∀ p ∈ P, q ∉ fourLine ρ p) (hq0 : q ≠ 0) {H : Submodule (ZMod 2) W}
    (hH : ∀ v ∈ H, ρ v ∈ H) (hqH : q ∈ H) [Fintype H] [Fintype (Module.Dual (ZMod 2) H)]
    (hH256 : Fintype.card H = 256) : SolidProjectionLaws ρ P q H hH hqH := by
  unfold SolidProjectionLaws
  set ρ' : H →ₗ[ZMod 2] H := ρ.restrict hH
  have hρ' : ∀ x, ρ' (ρ' x) = ρ' x + x := fun x => Subtype.ext (hρ (x : W))
  set q' : H := ⟨q, hqH⟩
  have hq0' : q' ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
  have hV' : ∀ v ∈ fourLine ρ' q', ρ' v ∈ fourLine ρ' q' :=
    fun _ hv => map_mem_fourLine_of_mem ρ' hρ' hv
  -- the secant pairs and lines of P through q
  set A := P.offDiag.filter fun pq => q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 with hA
  set SL := A.image fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2
  have hsec : ∀ M : Submodule (ZMod 2) W,
      secantLinesIn ρ P q M = (SL.filter fun L => L ≤ M).card := fun M => rfl
  have hex : ∀ L ∈ SL, ∃ pq : W × W, pq ∈ A ∧ fourLine ρ pq.1 ⊔ fourLine ρ pq.2 = L :=
    fun L hL => mem_image.1 hL
  have : Nonempty (W × W) := ⟨(0, 0)⟩
  choose! pr hprA hprL using hex
  have hAmem : ∀ L ∈ SL, (pr L).1 ∈ P ∧ (pr L).2 ∈ P ∧ (pr L).1 ≠ (pr L).2 ∧
      q ∈ fourLine ρ (pr L).1 ⊔ fourLine ρ (pr L).2 := by
    intro L hL
    have a := hprA L hL
    rw [hA, mem_filter, mem_offDiag] at a
    exact ⟨a.1.1, a.1.2.1, a.1.2.2, a.2⟩
  have hmemL : ∀ L ∈ SL, (pr L).1 ∈ L := by
    intro L hL
    have h : (pr L).1 ∈ fourLine ρ (pr L).1 ⊔ fourLine ρ (pr L).2 :=
      Submodule.mem_sup_left (mem_fourLine_self ρ _)
    rwa [hprL L hL] at h
  -- a secant through q and a second point of P with q on its line to the chosen point
  have hline : ∀ L ∈ SL, ∀ p' ∈ P, p' ≠ (pr L).1 → q ∈ fourLine ρ (pr L).1 ⊔ fourLine ρ p' →
      L = fourLine ρ (pr L).1 ⊔ fourLine ρ p' := by
    intro L hL p' hp' hne hqp
    obtain ⟨a1, a2, a3, a4⟩ := hAmem L hL
    have e := eq_of_mem_sup_of_mem_sup ρ hρ hPcap hq a1 a2 hp' a3 (Ne.symm hne) a4 hqp
    rw [← e]
    exact (hprL L hL).symm
  have hinj : ∀ L₁ ∈ SL, ∀ L₂ ∈ SL, (pr L₁).1 = (pr L₂).1 → L₁ = L₂ := by
    intro L₁ h₁ L₂ h₂ he
    obtain ⟨b1, b2, b3, b4⟩ := hAmem L₂ h₂
    have e1 := hline L₁ h₁ (pr L₂).2 b2 (by rw [he]; exact Ne.symm b3) (by rw [he]; exact b4)
    rw [e1, he]
    exact (hprL L₂ h₂)
  have hpick : ∀ L ∈ SL, ∀ M : Submodule (ZMod 2) W, (∀ v ∈ M, ρ v ∈ M) → q ∈ M →
      ((pr L).1 ∈ M ↔ L ≤ M) := by
    intro L hL M hM hqM
    obtain ⟨a1, -, -, a4⟩ := hAmem L hL
    constructor
    · intro hpM
      rw [← hprL L hL]
      exact sup_le (fourLine_le ρ hM hpM)
        (fourLine_le ρ hM (mem_of_mem_sup_of_mem ρ hρ hM (hq _ a1) hqM hpM a4))
    · intro hLM
      exact hLM (hmemL L hL)
  -- D: the chosen points of the secants through q inside H; E: the tangent points in H
  set D := (SL.filter fun L => L ≤ H).image fun L => (pr L).1 with hD
  set E := P.filter fun p => p ∈ H ∧ ∀ p' ∈ P, p' ≠ p → q ∉ fourLine ρ p ⊔ fourLine ρ p'
    with hE
  have hDmem : ∀ x ∈ D, ∃ L ∈ SL, L ≤ H ∧ (pr L).1 = x := by
    intro x hx
    rw [hD, mem_image] at hx
    obtain ⟨L, hL, rfl⟩ := hx
    rw [mem_filter] at hL
    exact ⟨L, hL.1, hL.2, rfl⟩
  have hDH : ∀ x ∈ D, x ∈ H := by
    intro x hx
    obtain ⟨L, hL, hLH, rfl⟩ := hDmem x hx
    exact hLH (hmemL L hL)
  have hEmem : ∀ x ∈ E, x ∈ P ∧ x ∈ H ∧
      ∀ p' ∈ P, p' ≠ x → q ∉ fourLine ρ x ⊔ fourLine ρ p' := by
    intro x hx
    rw [hE, mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have hEH : ∀ x ∈ E, x ∈ H := fun x hx => (hEmem x hx).2.1
  have hDM : ∀ M : Submodule (ZMod 2) W, (∀ v ∈ M, ρ v ∈ M) → q ∈ M → M ≤ H →
      (D.filter fun x => x ∈ M).card = secantLinesIn ρ P q M := by
    intro M hM hqM hMH
    rw [hsec M, hD, filter_image, card_image_of_injOn]
    · congr 1
      ext L
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hL, -⟩, hpM⟩
        exact ⟨hL, (hpick L hL M hM hqM).1 hpM⟩
      · rintro ⟨hL, hLM⟩
        exact ⟨⟨hL, hLM.trans hMH⟩, (hpick L hL M hM hqM).2 hLM⟩
    · intro L₁ h₁ L₂ h₂ he
      exact hinj L₁ (mem_filter.1 (mem_filter.1 (mem_coe.1 h₁)).1).1 L₂
        (mem_filter.1 (mem_filter.1 (mem_coe.1 h₂)).1).1 he
  have hEM : ∀ M : Submodule (ZMod 2) W, M ≤ H →
      (E.filter fun x => x ∈ M).card = tangentsIn ρ P q M := by
    intro M hMH
    rw [hE, filter_filter]
    unfold tangentsIn
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, ⟨-, ht⟩, hpM⟩
      exact ⟨hp, hpM, ht⟩
    · rintro ⟨hp, hpM, ht⟩
      exact ⟨hp, ⟨hMH hpM, ht⟩, hpM⟩
  -- the premises of quotientPlane_lineLaws in H
  have hoff : ∀ p ∈ P, p ∉ fourLine ρ q := by
    intro p hp hpq
    have hp0 : p ≠ 0 := fun h => hP0 (h ▸ hp)
    exact hq p hp (mem_fourLine_of_mem ρ hρ hpq hp0)
  have hexch : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p' ∈ fourLine ρ q ⊔ fourLine ρ p →
      q ∈ fourLine ρ p ⊔ fourLine ρ p' :=
    fun p hp p' hp' hne h => mem_sup_of_mem_sup_fourLine ρ hρ h (hPdist p hp p' hp' hne)
  have hDP : ∀ x ∈ D, x ∈ P := by
    intro x hx
    obtain ⟨L, hL, -, rfl⟩ := hDmem x hx
    exact (hAmem L hL).1
  set D' := D.subtype (· ∈ H) with hD'
  set E' := E.subtype (· ∈ H) with hE'
  have h1 : ∀ p ∈ D', p ∉ fourLine ρ' q' := by
    intro p hp hpq
    rw [hD', mem_subtype] at hp
    exact hoff _ (hDP _ hp) ((mem_fourLine_restrict_iff ρ hH p q').1 hpq)
  have h3 : ∀ p ∈ E', p ∉ fourLine ρ' q' := by
    intro p hp hpq
    rw [hE', mem_subtype] at hp
    exact hoff _ (hEmem _ hp).1 ((mem_fourLine_restrict_iff ρ hH p q').1 hpq)
  have h2 : ∀ p ∈ D', ∀ p' ∈ D', p ≠ p' → p' ∉ fourLine ρ' q' ⊔ fourLine ρ' p := by
    intro p hp p' hp' hne hmem
    rw [hD', mem_subtype] at hp hp'
    have hmem' := (mem_sup_fourLine_restrict_iff ρ hH p' q' p).1 hmem
    have hne' : (p : W) ≠ (p' : W) := fun h => hne (Subtype.ext h)
    have hqs := hexch _ (hDP _ hp) _ (hDP _ hp') hne' hmem'
    obtain ⟨L, hL, -, hLp⟩ := hDmem _ hp
    obtain ⟨L', hL', -, hLp'⟩ := hDmem _ hp'
    have e1 := hline L hL p' (hDP _ hp') (by rw [hLp]; exact Ne.symm hne')
      (by rw [hLp]; exact hqs)
    have e2 := hline L' hL' p (hDP _ hp) (by rw [hLp']; exact hne')
      (by rw [hLp', sup_comm]; exact hqs)
    rw [hLp] at e1
    rw [hLp', sup_comm] at e2
    apply hne'
    rw [← hLp, ← hLp', e1.trans e2.symm]
  have h4 : ∀ p ∈ E', ∀ p' ∈ E', p ≠ p' → p' ∉ fourLine ρ' q' ⊔ fourLine ρ' p := by
    intro p hp p' hp' hne hmem
    rw [hE', mem_subtype] at hp hp'
    have hmem' := (mem_sup_fourLine_restrict_iff ρ hH p' q' p).1 hmem
    have hne' : (p : W) ≠ (p' : W) := fun h => hne (Subtype.ext h)
    obtain ⟨hpP, -, ht⟩ := hEmem _ hp
    exact ht _ (hEmem _ hp').1 (Ne.symm hne') (hexch _ hpP _ (hEmem _ hp').1 hne' hmem')
  have h5 : ∀ p ∈ D', ∀ p' ∈ E', p' ∉ fourLine ρ' q' ⊔ fourLine ρ' p := by
    intro p hp p' hp' hmem
    rw [hD', mem_subtype] at hp
    rw [hE', mem_subtype] at hp'
    have hmem' := (mem_sup_fourLine_restrict_iff ρ hH p' q' p).1 hmem
    obtain ⟨hp'P, -, ht⟩ := hEmem _ hp'
    obtain ⟨L, hL, -, hLp⟩ := hDmem _ hp
    obtain ⟨a1, a2, a3, a4⟩ := hAmem L hL
    have hne' : (p : W) ≠ (p' : W) := by
      intro h
      rw [← hLp] at h
      exact ht _ a2 (by rw [← h]; exact Ne.symm a3) (by rw [← h]; exact a4)
    have hqs := hexch _ (hDP _ hp) _ hp'P hne' hmem'
    rw [sup_comm] at hqs
    exact ht _ (hDP _ hp) hne' hqs
  obtain ⟨h21, hs1, hs2, hs3, hs4⟩ := quotientPlane_lineLaws ρ' hρ' hq0' hH256 h1 h2 h3 h4 h5
  obtain ⟨-, hel, -, -, -⟩ := quotientPlane_lineLaws ρ' hρ' hq0' hH256 h3 h4 (E := ∅)
    (by simp) (by simp) (by simp)
  -- the planes through q inside H
  have hplane : ∀ O ∈ planeSolids ρ' (fourLine ρ' q'),
      (∀ v ∈ (solidSpace O).map H.subtype, ρ v ∈ (solidSpace O).map H.subtype) ∧
        q ∈ (solidSpace O).map H.subtype ∧ (solidSpace O).map H.subtype ≤ H := by
    intro O hO
    refine ⟨?_, ?_, Submodule.map_subtype_le H _⟩
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hv
      have h := Submodule.mem_map_of_mem (f := H.subtype)
        (map_mem_solidSpace_of_mem_planeSolids ρ' hρ' hO hy)
      exact h
    · have h := Submodule.mem_map_of_mem (f := H.subtype)
        (le_solidSpace_of_mem_planeSolids ρ' hV' hO (mem_fourLine_self ρ' q'))
      exact h
  have hcD : D'.card = secantLinesIn ρ P q H := by
    rw [hD', card_subtype]
    exact hDM H hH hqH le_rfl
  have hcE : E'.card = tangentsIn ρ P q H := by
    rw [hE', card_subtype]
    exact hEM H le_rfl
  have hsD : ∀ O ∈ planeSolids ρ' (fourLine ρ' q'),
      solidCount D' O = secantLinesIn ρ P q ((solidSpace O).map H.subtype) := by
    intro O hO
    obtain ⟨k1, k2, k3⟩ := hplane O hO
    rw [hD', solidCount_subtype D hDH O]
    exact hDM _ k1 k2 k3
  have hsE : ∀ O ∈ planeSolids ρ' (fourLine ρ' q'),
      solidCount E' O = tangentsIn ρ P q ((solidSpace O).map H.subtype) := by
    intro O hO
    rw [hE', solidCount_subtype E hEH O]
    exact hEM _ (hplane O hO).2.2
  refine ⟨h21, ?_, ?_, ?_, ?_, ?_,
    card_filter_mem_eq_secantLinesIn_add_tangentsIn ρ hρ hPcap hq hH hqH, ?_⟩
  · rw [← hcD, ← hs1]
    exact sum_congr rfl fun O hO => (hsD O hO).symm
  · rw [← hcE, ← hel]
    exact sum_congr rfl fun O hO => (hsE O hO).symm
  · rw [← hcD, ← hs2]
    exact sum_congr rfl fun O hO => by rw [hsD O hO]
  · rw [← hcD, ← hcE, ← hs3]
    exact sum_congr rfl fun O hO => by rw [hsD O hO, hsE O hO]
  · rw [← hcE, ← hs4]
    exact sum_congr rfl fun O hO => by rw [hsE O hO]
  · intro O hO
    obtain ⟨k1, k2, k3⟩ := hplane O hO
    exact ⟨card_filter_mem_eq_secantLinesIn_add_tangentsIn ρ hρ hPcap hq k1 k2,
      secantLinesIn_mono ρ P q k3, tangentsIn_mono ρ P q k3⟩

open Classical in
/-- For a 2-saturated 22-cap P in a space of 1024 vectors, a vector q off the point base with
s = secantLineCount ρ P (vectorOrbit ρ q) secant lines and a ρ-closed H through q with
4 |H| = 1024: 2 ≤ s ≤ 11, d ≤ s, e + 2 s ≤ 22, 1 ≤ 2 d + e ≤ 10 for d, e the secant lines and
the tangent points from q inside H, and the line laws of the projection from q inside H. -/
theorem solidProjectionLaws_of_twoSaturated [Fintype W] [DecidableEq W]
    (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22) {q : W} (hQ : q ∉ pointBase ρ P)
    {H : Submodule (ZMod 2) W} (hH : ∀ v ∈ H, ρ v ∈ H) (hqH : q ∈ H)
    (hH4 : 4 * Nat.card H = 1024) [Fintype H] [Fintype (Module.Dual (ZMod 2) H)] :
    2 ≤ secantLineCount ρ P (vectorOrbit ρ q) ∧ secantLineCount ρ P (vectorOrbit ρ q) ≤ 11 ∧
      secantLinesIn ρ P q H ≤ secantLineCount ρ P (vectorOrbit ρ q) ∧
      tangentsIn ρ P q H + 2 * secantLineCount ρ P (vectorOrbit ρ q) ≤ 22 ∧
      1 ≤ 2 * secantLinesIn ρ P q H + tangentsIn ρ P q H ∧
      2 * secantLinesIn ρ P q H + tangentsIn ρ P q H ≤ 10 ∧
      SolidProjectionLaws ρ P q H hH hqH := by
  have hq : ∀ p ∈ P, q ∉ fourLine ρ p := fun p hp h => hQ (mem_pointBase_of_mem ρ hp h)
  have h0 : (0 : W) ∈ pointBase ρ P := by
    rw [pointBase]
    exact mem_insert_self _ _
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hQ h0
  have hH256 : Fintype.card H = 256 := by
    rw [← Nat.card_eq_fintype_card]
    omega
  have hL := solidProjectionLaws ρ hρ hP0 hPdist hPcap hq hq0 hH hqH hH256
  have hsplitH : (P.filter fun p => p ∈ H).card =
      2 * secantLinesIn ρ P q H + tangentsIn ρ P q H :=
    card_filter_mem_eq_secantLinesIn_add_tangentsIn ρ hρ hPcap hq hH hqH
  have hsplitTop := card_filter_mem_eq_secantLinesIn_add_tangentsIn ρ hρ hPcap hq
    (M := ⊤) (fun _ _ => Submodule.mem_top) Submodule.mem_top
  rw [filter_true_of_mem fun p _ => Submodule.mem_top, hP22] at hsplitTop
  have h479 := card_eq_two_mul_secantLineCount_add_tangents ρ hρ hPcap hq
  have hetop : tangentsIn ρ P q ⊤ + 2 * secantLineCount ρ P (vectorOrbit ρ q) = 22 := by
    rw [← hP22, h479, add_comm]
    congr 1
    unfold tangentsIn
    congr 1
    ext p
    simp only [mem_filter, Submodule.mem_top, true_and]
  have hdle := secantLinesIn_mono ρ P q (le_top : H ≤ ⊤)
  have hele := tangentsIn_mono ρ P q (le_top : H ≤ ⊤)
  have hs := two_le_secantLineCount_of_twoSaturated ρ hρ hPcap hsat hQ
  have hHt := one_le_and_le_ten_of_hyperplane ρ hρ hP0 hPdist hPcap hsat hW hP22 H hH
    (hH4.trans hW.symm)
  refine ⟨hs, by omega, by omega, by omega, by omega, by omega, hL⟩

end SolidProjection

end HadwigerAndPlane
