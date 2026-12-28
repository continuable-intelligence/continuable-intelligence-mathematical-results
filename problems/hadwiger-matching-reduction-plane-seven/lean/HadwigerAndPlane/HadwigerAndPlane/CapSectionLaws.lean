import HadwigerAndPlane.CapSectionSaturation

set_option autoImplicit false

/-!
# The laws of a 2-saturated 22-cap of PG(4, 4) on the F₄-hyperplane sections

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x and P a cap of the projective space of
W over F₄. CapLawsTwentyTwo ρ P collects the laws of a 22-cap in a space of 1024 vectors: the
moments 0, 1, 2, 3 of the section counts over the functionals, s(R) ≥ 2 at every point R off the
cap, the excess ε = ∑ (s(R) - 2) ≥ 0 over every subspace, the plane laws ∑ t = 22 + 4 a and
∑ t ^ 2 = 106 + 42 a + 2 ε ≥ 106 + 42 a over the five solids through a ρ-closed plane with a
points of the cap, and 1 ≤ t ≤ 10 on every ρ-closed solid.

* capLawsTwentyTwo_of_twoSaturated: every 2-saturated 22-cap of a space of 1024 vectors obeys
  these laws.
* exists_sectionCap_capLawsTwentyTwo: at |W| = 4096, 144 ≤ |P| ≤ 159 and
  8 cm (capGraph S) < |W × U| some f ≠ 0 cuts a section of 22 points in the space A_f of 1024
  vectors, and the section obeys these laws for every finiteness structure on A_f and its dual.
-/

namespace HadwigerAndPlane

open Finset

section SectionLaws

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

open Classical in
/-- The laws of a 22-cap P in a space W of 1024 vectors over ZMod 2 with the F₄-structure ρ:
the moments 0 to 3 of the section counts over the functionals, s(R) ≥ 2 off the cap, ε ≥ 0 over
every subspace, the plane laws over the solids through a ρ-closed plane of 64 vectors, and
1 ≤ t ≤ 10 on a ρ-closed solid of 256 vectors. -/
def CapLawsTwentyTwo [Fintype W] [DecidableEq W] [Fintype (Module.Dual (ZMod 2) W)]
    (ρ : W →ₗ[ZMod 2] W) (P : Finset W) : Prop :=
  Fintype.card (Module.Dual (ZMod 2) W) = 1024 ∧
    (∑ g : Module.Dual (ZMod 2) W, sectionCount ρ P g) * 4 = 22 * 1024 ∧
    (∑ g : Module.Dual (ZMod 2) W, sectionCount ρ P g * (sectionCount ρ P g - 1)) * 16 =
      22 * 21 * 1024 ∧
    (∑ g : Module.Dual (ZMod 2) W,
      sectionCount ρ P g * (sectionCount ρ P g - 1) * (sectionCount ρ P g - 2)) * 64 =
      22 * 21 * 20 * 1024 ∧
    (∀ Q : W, Q ∉ pointBase ρ P → 2 ≤ secantLineCount ρ P (vectorOrbit ρ Q)) ∧
    (∀ V : Submodule (ZMod 2) W,
      0 ≤ ∑ R ∈ planePointsOff ρ P V, ((secantLineCount ρ P R : ℤ) - 2)) ∧
    (∀ V : Submodule (ZMod 2) W, (∀ v ∈ V, ρ v ∈ V) → Nat.card V = 64 →
      ∑ O ∈ planeSolids ρ V, solidCount P O = 22 + 4 * (P.filter fun p => p ∈ V).card ∧
      ((∑ O ∈ planeSolids ρ V, solidCount P O ^ 2 : ℕ) : ℤ) =
        106 + 42 * ((P.filter fun p => p ∈ V).card : ℤ) +
          2 * ∑ R ∈ planePointsOff ρ P V, ((secantLineCount ρ P R : ℤ) - 2) ∧
      106 + 42 * ((P.filter fun p => p ∈ V).card : ℤ) ≤
        ((∑ O ∈ planeSolids ρ V, solidCount P O ^ 2 : ℕ) : ℤ)) ∧
    (∀ V : Submodule (ZMod 2) W, (∀ v ∈ V, ρ v ∈ V) → 4 * Nat.card V = 1024 →
      1 ≤ (P.filter fun p => p ∈ V).card ∧ (P.filter fun p => p ∈ V).card ≤ 10)

open Classical in
/-- Every 2-saturated 22-cap of a space of 1024 vectors obeys the laws CapLawsTwentyTwo. -/
theorem capLawsTwentyTwo_of_twoSaturated [Fintype W] [DecidableEq W]
    [Fintype (Module.Dual (ZMod 2) W)] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q')
    (hW : Fintype.card W = 1024) (hP22 : P.card = 22) : CapLawsTwentyTwo ρ P := by
  have m0 := card_univ_dual (W := W)
  rw [card_univ, hW] at m0
  have m1 := sum_sectionCount ρ hρ hP0
  have m2 := sum_sectionCount_pair ρ hρ hP0 hPdist
  have m3 := sum_sectionCount_triple ρ hρ hP0 hPdist hPcap
  rw [hP22, hW] at m1 m2 m3
  unfold CapLawsTwentyTwo
  refine ⟨m0, m1, m2.trans (by norm_num), m3.trans (by norm_num),
    fun Q hQ => two_le_secantLineCount_of_twoSaturated ρ hρ hPcap hsat hQ,
    fun V => zero_le_sum_secantLineCount_sub_two ρ hρ hPcap hsat V,
    fun V hV hV64 => ⟨sum_solidCount_plane_22 ρ hρ hP0 hPdist hPcap V hV hW hV64 hP22,
      sum_sq_solidCount_plane_22 ρ hρ hP0 hPdist hPcap V hV hW hV64 hP22,
      le_sum_sq_solidCount_plane_22 ρ hρ hP0 hPdist hPcap hsat V hV hW hV64 hP22⟩,
    fun V hV hV4 => one_le_and_le_ten_of_hyperplane ρ hρ hP0 hPdist hPcap hsat hW hP22 V hV
      (hV4.trans hW.symm)⟩

open Classical in
/-- At |W| = 4096, 144 ≤ |P| ≤ 159 and 8 cm (capGraph S) < |W × U| some f ≠ 0 cuts a section of
22 points in the space A_f of 1024 vectors, and the section obeys CapLawsTwentyTwo with the
restriction of ρ, for every finiteness structure on A_f and on its dual. -/
theorem exists_sectionCap_capLawsTwentyTwo [Fintype W] [DecidableEq W] {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP1 : 144 ≤ P.card) (hP2 : P.card ≤ 159)
    {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U)) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ (sectionCap ρ P f).card = 22 ∧
      Nat.card (fourHyperplane ρ f) = 1024 ∧
      ∀ [Fintype (fourHyperplane ρ f)] [Fintype (Module.Dual (ZMod 2) (fourHyperplane ρ f))],
        CapLawsTwentyTwo (fourHyperplaneMap ρ hρ f) (sectionCap ρ P f) := by
  obtain ⟨f, hf, h22, h1024, hsat⟩ :=
    exists_twoSaturated_sectionCap_twenty_two ρ hρ hP0 hPdist hPcap hW hP1 hP2 hS hC hCne hcm
  refine ⟨f, hf, h22, h1024, ?_⟩
  intro _ _
  exact capLawsTwentyTwo_of_twoSaturated (fourHyperplaneMap ρ hρ f)
    (fourHyperplaneMap_apply_apply ρ hρ f) (zero_notMem_sectionCap ρ hP0 f)
    (notMem_fourLine_of_mem_sectionCap ρ hρ hPdist f) (notMem_sup_of_mem_sectionCap ρ hρ hPcap f)
    hsat (Nat.card_eq_fintype_card.symm.trans h1024) h22

end SectionLaws

end HadwigerAndPlane
