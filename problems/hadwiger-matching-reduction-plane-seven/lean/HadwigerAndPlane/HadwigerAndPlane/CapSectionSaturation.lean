import HadwigerAndPlane.CapSectionPencil
import HadwigerAndPlane.CapPlaneExcessNonneg

set_option autoImplicit false

/-!
# Saturation of the F₄-hyperplane sections of a union of shifted graphs

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, X_P = pointBase ρ P and S = {(x, F x + c) | x ∈ X_P, c ∈ C} a union of shifted graphs
over X_P with C a nonempty cap. A functional f cuts the F₄-hyperplane
A_f = {w | f w = 0 ∧ f (ρ w) = 0}, closed under ρ; the section P ∩ A_f is read as a cap of the
space A_f with the restriction of ρ.

* exists_two_secants_of_cm_lt: if 8 cm (capGraph S) < |W × U|, every a ∈ A_f off X_P lies on two
  secants of the section given by distinct unordered pairs: at most one pair {x, x + a} of X_P
  in A_f would give |W × U| ≤ 8 cm (card_le_eight_mul_cm_of_shift_pair, A_f of index at most 4).
* twoSaturated_sectionCap_of_cm_lt: the same statement in the space A_f itself, in the form of
  the premise of two_le_secantLineCount_of_twoSaturated.
* exists_twoSaturated_sectionCap_twenty_two: at |W| = 4096 and 144 ≤ |P| ≤ 159 some f ≠ 0 cuts a
  2-saturated section of 22 points in a space of 1024 vectors.
* zero_le_sum_secantLineCount_sub_two_sectionCap: the excess of the section over every ρ-closed
  subspace of A_f is nonnegative.
-/

namespace HadwigerAndPlane

open Finset

section SectionSaturation

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The F₄-hyperplane {w | f w = 0 ∧ f (ρ w) = 0}. -/
def fourHyperplane (ρ : W →ₗ[ZMod 2] W) (f : Module.Dual (ZMod 2) W) : Submodule (ZMod 2) W :=
  LinearMap.ker (f.prod (f ∘ₗ ρ))

theorem mem_fourHyperplane (ρ : W →ₗ[ZMod 2] W) (f : Module.Dual (ZMod 2) W) (w : W) :
    w ∈ fourHyperplane ρ f ↔ f w = 0 ∧ f (ρ w) = 0 := by
  rw [fourHyperplane, LinearMap.mem_ker, Prod.ext_iff]
  exact Iff.rfl

/-- The F₄-hyperplane is closed under ρ. -/
theorem map_mem_fourHyperplane (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (f : Module.Dual (ZMod 2) W) {w : W} (hw : w ∈ fourHyperplane ρ f) :
    ρ w ∈ fourHyperplane ρ f := by
  rw [mem_fourHyperplane] at hw ⊢
  exact ⟨hw.2, by rw [hρ, map_add, hw.1, hw.2, add_zero]⟩

/-- The restriction of ρ to the F₄-hyperplane. -/
def fourHyperplaneMap (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (f : Module.Dual (ZMod 2) W) : fourHyperplane ρ f →ₗ[ZMod 2] fourHyperplane ρ f :=
  ρ.restrict fun _ hw => map_mem_fourHyperplane ρ hρ f hw

theorem coe_fourHyperplaneMap (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (f : Module.Dual (ZMod 2) W) (x : fourHyperplane ρ f) :
    (fourHyperplaneMap ρ hρ f x : W) = ρ x :=
  rfl

/-- The restriction keeps the law ρ (ρ x) = ρ x + x. -/
theorem fourHyperplaneMap_apply_apply (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (f : Module.Dual (ZMod 2) W) (x : fourHyperplane ρ f) :
    fourHyperplaneMap ρ hρ f (fourHyperplaneMap ρ hρ f x) = fourHyperplaneMap ρ hρ f x + x :=
  Subtype.ext (hρ (x : W))

open Classical in
/-- The section P ∩ A_f as a finset of the space A_f. -/
noncomputable def sectionCap (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (f : Module.Dual (ZMod 2) W) :
    Finset (fourHyperplane ρ f) :=
  P.subtype (· ∈ fourHyperplane ρ f)

theorem mem_sectionCap (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (f : Module.Dual (ZMod 2) W)
    (p : fourHyperplane ρ f) : p ∈ sectionCap ρ P f ↔ (p : W) ∈ P := by
  simp [sectionCap]

/-- The section has sectionCount ρ P f points. -/
theorem card_sectionCap (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (f : Module.Dual (ZMod 2) W) :
    (sectionCap ρ P f).card = sectionCount ρ P f := by
  classical
  rw [sectionCap, Finset.card_subtype, sectionCount]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, mem_fourHyperplane]

/-- A vector of A_f lies in a submodule of A_f iff its coercion lies in the image in W. -/
theorem mem_iff_coe_mem_map_subtype {M : Submodule (ZMod 2) W} (N : Submodule (ZMod 2) M)
    (x : M) : x ∈ N ↔ (x : W) ∈ N.map M.subtype := by
  constructor
  · exact fun h => Submodule.mem_map_of_mem h
  · intro h
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 h
    have hyx' : (y : W) = x := hyx
    rwa [← Subtype.ext hyx']

/-- The F₄-line of x in A_f is the F₄-line of x in W. -/
theorem map_fourLine_fourHyperplaneMap (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (f : Module.Dual (ZMod 2) W) (x : fourHyperplane ρ f) :
    (fourLine (fourHyperplaneMap ρ hρ f) x).map (fourHyperplane ρ f).subtype =
      fourLine ρ (x : W) := by
  rw [fourLine, fourLine, Submodule.map_span, Set.image_pair]
  rfl

theorem mem_fourLine_fourHyperplaneMap_iff (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (f : Module.Dual (ZMod 2) W) (x p : fourHyperplane ρ f) :
    x ∈ fourLine (fourHyperplaneMap ρ hρ f) p ↔ (x : W) ∈ fourLine ρ (p : W) := by
  rw [mem_iff_coe_mem_map_subtype, map_fourLine_fourHyperplaneMap]

theorem mem_sup_fourLine_fourHyperplaneMap_iff (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (f : Module.Dual (ZMod 2) W) (x p q : fourHyperplane ρ f) :
    x ∈ fourLine (fourHyperplaneMap ρ hρ f) p ⊔ fourLine (fourHyperplaneMap ρ hρ f) q ↔
      (x : W) ∈ fourLine ρ (p : W) ⊔ fourLine ρ (q : W) := by
  rw [mem_iff_coe_mem_map_subtype, Submodule.map_sup, map_fourLine_fourHyperplaneMap,
    map_fourLine_fourHyperplaneMap]

theorem zero_notMem_sectionCap (ρ : W →ₗ[ZMod 2] W) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (f : Module.Dual (ZMod 2) W) : (0 : fourHyperplane ρ f) ∉ sectionCap ρ P f := by
  rw [mem_sectionCap]
  exact hP0

/-- Distinct points of the section span distinct F₄-lines of A_f. -/
theorem notMem_fourLine_of_mem_sectionCap (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (f : Module.Dual (ZMod 2) W) :
    ∀ p ∈ sectionCap ρ P f, ∀ q ∈ sectionCap ρ P f, p ≠ q →
      q ∉ fourLine (fourHyperplaneMap ρ hρ f) p := by
  intro p hp q hq hpq hqp
  rw [mem_fourLine_fourHyperplaneMap_iff] at hqp
  exact hPdist p ((mem_sectionCap ρ P f p).1 hp) q ((mem_sectionCap ρ P f q).1 hq)
    (fun h => hpq (Subtype.ext h)) hqp

/-- The section is a cap of A_f. -/
theorem notMem_sup_of_mem_sectionCap (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) (f : Module.Dual (ZMod 2) W) :
    ∀ p ∈ sectionCap ρ P f, ∀ q ∈ sectionCap ρ P f, ∀ r ∈ sectionCap ρ P f, p ≠ q → p ≠ r →
      q ≠ r →
        r ∉ fourLine (fourHyperplaneMap ρ hρ f) p ⊔ fourLine (fourHyperplaneMap ρ hρ f) q := by
  intro p hp q hq r hr hpq hpr hqr hrs
  rw [mem_sup_fourLine_fourHyperplaneMap_iff] at hrs
  exact hPcap p ((mem_sectionCap ρ P f p).1 hp) q ((mem_sectionCap ρ P f q).1 hq) r
    ((mem_sectionCap ρ P f r).1 hr) (fun h => hpq (Subtype.ext h)) (fun h => hpr (Subtype.ext h))
    (fun h => hqr (Subtype.ext h)) hrs

/-- At |W| = 4096 the F₄-hyperplane of f ≠ 0 has 1024 vectors: (f, f ∘ ρ) is onto. -/
theorem natCard_fourHyperplane [Fintype W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {f : Module.Dual (ZMod 2) W} (hf : f ≠ 0) (hW : Fintype.card W = 4096) :
    Nat.card (fourHyperplane ρ f) = 1024 := by
  set L : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 := f.prod (f ∘ₗ ρ) with hL
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hw1 : f w = 1 := by
    rcases zmodTwo_cases (f w) with h | h
    · exact absurd h hw
    · exact h
  have hρw : f (ρ (ρ w)) = f (ρ w) + 1 := by rw [hρ, map_add, hw1]
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ LinearMap.range L := by
    rcases zmodTwo_cases (f (ρ w)) with h | h
    · exact ⟨w, by change (f w, f (ρ w)) = (1, 0); rw [hw1, h]⟩
    · exact ⟨ρ w, by change (f (ρ w), f (ρ (ρ w))) = (1, 0); rw [hρw, h]; decide⟩
  have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ LinearMap.range L := by
    rcases zmodTwo_cases (f (ρ w)) with h | h
    · exact ⟨ρ w, by change (f (ρ w), f (ρ (ρ w))) = (0, 1); rw [hρw, h, zero_add]⟩
    · refine ⟨w + ρ w, ?_⟩
      change (f (w + ρ w), f (ρ (w + ρ w))) = (0, 1)
      rw [map_add f, map_add ρ, map_add f, hρw, hw1, h]
      decide
  have htop : LinearMap.range L = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have e : v = v.1 • ((1 : ZMod 2), (0 : ZMod 2)) + v.2 • ((0 : ZMod 2), (1 : ZMod 2)) := by
      ext <;> simp
    rw [e]
    exact (LinearMap.range L).add_mem ((LinearMap.range L).smul_mem _ h10)
      ((LinearMap.range L).smul_mem _ h01)
  have hrk : Module.finrank (ZMod 2) (LinearMap.range L) +
      Module.finrank (ZMod 2) (fourHyperplane ρ f) = Module.finrank (ZMod 2) W :=
    LinearMap.finrank_range_add_finrank_ker L
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self] at hrk
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [ZMod.card, hW] at hcard
  have h12 : Module.finrank (ZMod 2) W = 12 :=
    Nat.pow_right_injective (le_refl 2) (hcard.symm.trans (by norm_num))
  have h10' : Module.finrank (ZMod 2) (fourHyperplane ρ f) = 10 := by omega
  rw [natCard_submodule_eq_two_pow, h10']
  norm_num

/-- If 8 cm (capGraph S) < |W × U|, every a ∈ A_f, a ≠ 0, off X_P lies on two secants of the
section P ∩ A_f given by distinct unordered pairs. -/
theorem exists_two_secants_of_cm_lt [Fintype W] [DecidableEq W] {U : Type} [AddCommGroup U]
    [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (f : Module.Dual (ZMod 2) W) {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U)) {a : W}
    (ha : a ∈ fourHyperplane ρ f) (ha0 : a ≠ 0) (haX : a ∉ pointBase ρ P) :
    ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ∈ fourHyperplane ρ f ∧ q ∈ fourHyperplane ρ f ∧
      p' ∈ fourHyperplane ρ f ∧ q' ∈ fourHyperplane ρ f ∧ p ≠ q ∧ p' ≠ q' ∧
        ¬ (p = p' ∧ q = q') ∧ ¬ (p = q' ∧ q = p') ∧ a ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          a ∈ fourLine ρ p' ⊔ fourLine ρ q' := by
  set M := fourHyperplane ρ f with hMdef
  have hMρ : ∀ y ∈ M, ρ y ∈ M := fun y hy => map_mem_fourHyperplane ρ hρ f hy
  have : DecidablePred (· ∈ M) := fun w => decidable_of_iff _ (mem_fourHyperplane ρ f w).symm
  set A : Finset W := univ.filter fun w => w ∈ M with hA
  have hmemA : ∀ w, w ∈ A ↔ w ∈ M := fun w => by simp [hA]
  have hA0 : (0 : W) ∈ A := (hmemA 0).2 M.zero_mem
  have hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := fun x hx y hy =>
    (hmemA _).2 (M.add_mem ((hmemA x).1 hx) ((hmemA y).1 hy))
  have hA4 : Fintype.card W ≤ 4 * A.card := by
    set L : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 := f.prod (f ∘ₗ ρ) with hL
    have hker : A.card = Nat.card M := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w => hmemA w)
    have hrk : Module.finrank (ZMod 2) (LinearMap.range L) + Module.finrank (ZMod 2) M =
        Module.finrank (ZMod 2) W := LinearMap.finrank_range_add_finrank_ker L
    have hr2 : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_prod, Module.finrank_self] at this
    rw [hker, natCard_submodule_eq_two_pow, Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
      ZMod.card, ← hrk, pow_add]
    calc 2 ^ Module.finrank (ZMod 2) (LinearMap.range L) * 2 ^ Module.finrank (ZMod 2) M
        ≤ 2 ^ 2 * 2 ^ Module.finrank (ZMod 2) M :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr2)
      _ = 4 * 2 ^ Module.finrank (ZMod 2) M := by norm_num
  have hfail : ¬ ∀ x ∈ pointBase ρ P, x ∈ A → x + a ∈ pointBase ρ P → ∀ y ∈ pointBase ρ P,
      y ∈ A → y + a ∈ pointBase ρ P → y = x ∨ y = x + a := fun hpair =>
    absurd (card_le_eight_mul_cm_of_shift_pair hS hC hCne hA0 hAadd hA4 ((hmemA a).2 ha) ha0
      haX hpair) (not_le.2 hcm)
  push Not at hfail
  obtain ⟨x, hxX, hxA, hxaX, y, hyX, hyA, hyaX, hyx, hyxa⟩ := hfail
  have hne0 : ∀ z ∈ pointBase ρ P, z + a ∈ pointBase ρ P → z ≠ 0 ∧ z + a ≠ 0 := by
    intro z hz hza
    refine ⟨fun h => haX ?_, fun h => haX ?_⟩
    · rwa [h, zero_add] at hza
    · rw [← eq_of_add_eq_zero_of_two h]
      exact hz
  obtain ⟨hx0, hxa0⟩ := hne0 x hxX hxaX
  obtain ⟨hy0, hya0⟩ := hne0 y hyX hyaX
  have hxM : x ∈ M := (hmemA x).1 hxA
  have hyM : y ∈ M := (hmemA y).1 hyA
  obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hxX hx0
  obtain ⟨q, hq, hxq⟩ := exists_of_mem_pointBase ρ hxaX hxa0
  obtain ⟨p', hp', hyp⟩ := exists_of_mem_pointBase ρ hyX hy0
  obtain ⟨q', hq', hyq⟩ := exists_of_mem_pointBase ρ hyaX hya0
  have hinM : ∀ r z : W, z ∈ M → z ∈ fourLine ρ r → z ≠ 0 → r ∈ M := fun _ _ hzM hzr hz0 =>
    fourLine_le ρ hMρ hzM (mem_fourLine_of_mem ρ hρ hzr hz0)
  have e : x + (x + a) = a := by rw [← add_assoc, add_self_zmod_two, zero_add]
  have e' : y + (y + a) = a := by rw [← add_assoc, add_self_zmod_two, zero_add]
  have hapq : a ∈ fourLine ρ p ⊔ fourLine ρ q := by
    rw [← e]
    exact Submodule.add_mem_sup hxp hxq
  have hap'q' : a ∈ fourLine ρ p' ⊔ fourLine ρ q' := by
    rw [← e']
    exact Submodule.add_mem_sup hyp hyq
  have hpq : p ≠ q := by
    intro h
    rw [h] at hxp
    exact haX (mem_pointBase_of_mem ρ hq (by rw [← e]; exact (fourLine ρ q).add_mem hxp hxq))
  have hp'q' : p' ≠ q' := by
    intro h
    rw [h] at hyp
    exact haX (mem_pointBase_of_mem ρ hq' (by rw [← e']; exact (fourLine ρ q').add_mem hyp hyq))
  have hbot : fourLine ρ p ⊓ fourLine ρ q = ⊥ := fourLine_inf_eq_bot ρ hρ (hPdist p hp q hq hpq)
  have h1 : ¬ (p = p' ∧ q = q') := by
    rintro ⟨h1, h2⟩
    rw [← h1] at hyp
    rw [← h2] at hyq
    have hm : x + y ∈ fourLine ρ p ⊓ fourLine ρ q := by
      refine Submodule.mem_inf.2 ⟨(fourLine ρ p).add_mem hxp hyp, ?_⟩
      have e2 : (x + a) + (y + a) = x + y := by
        rw [add_add_add_comm, add_self_zmod_two, add_zero]
      rw [← e2]
      exact (fourLine ρ q).add_mem hxq hyq
    rw [hbot, Submodule.mem_bot] at hm
    exact hyx (eq_of_add_eq_zero_of_two hm).symm
  have h2 : ¬ (p = q' ∧ q = p') := by
    rintro ⟨h1, h2⟩
    rw [← h1] at hyq
    rw [← h2] at hyp
    have hm : x + (y + a) ∈ fourLine ρ p ⊓ fourLine ρ q := by
      refine Submodule.mem_inf.2 ⟨(fourLine ρ p).add_mem hxp hyq, ?_⟩
      have e3 : (x + a) + y = x + (y + a) := by abel
      rw [← e3]
      exact (fourLine ρ q).add_mem hxq hyp
    rw [hbot, Submodule.mem_bot] at hm
    refine hyxa ?_
    rw [eq_of_add_eq_zero_of_two hm, add_assoc, add_self_zmod_two, add_zero]
  exact ⟨p, hp, q, hq, p', hp', q', hq', hinM p x hxM hxp hx0,
    hinM q (x + a) (M.add_mem hxM ha) hxq hxa0, hinM p' y hyM hyp hy0,
    hinM q' (y + a) (M.add_mem hyM ha) hyq hya0, hpq, hp'q', h1, h2, hapq, hap'q'⟩

/-- On the class 8 cm (capGraph S) < |W × U| the section P ∩ A_f is 2-saturated in the space A_f:
the premise of two_le_secantLineCount_of_twoSaturated at W = A_f and ρ restricted. -/
theorem twoSaturated_sectionCap_of_cm_lt [Fintype W] [DecidableEq W] {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) (f : Module.Dual (ZMod 2) W)
    {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U)) :
    ∀ x : fourHyperplane ρ f, x ≠ 0 →
      (∀ p ∈ sectionCap ρ P f, x ∉ fourLine (fourHyperplaneMap ρ hρ f) p) →
      ∃ p ∈ sectionCap ρ P f, ∃ q ∈ sectionCap ρ P f, ∃ p' ∈ sectionCap ρ P f,
        ∃ q' ∈ sectionCap ρ P f, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
          ¬ (p = q' ∧ q = p') ∧
            x ∈ fourLine (fourHyperplaneMap ρ hρ f) p ⊔ fourLine (fourHyperplaneMap ρ hρ f) q ∧
              x ∈ fourLine (fourHyperplaneMap ρ hρ f) p' ⊔
                fourLine (fourHyperplaneMap ρ hρ f) q' := by
  intro x hx0 hoff
  have hx0' : (x : W) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hxX : (x : W) ∉ pointBase ρ P := by
    intro hX
    obtain ⟨p, hp, hxp⟩ := exists_of_mem_pointBase ρ hX hx0'
    have hpM : p ∈ fourHyperplane ρ f :=
      fourLine_le ρ (fun _ hw => map_mem_fourHyperplane ρ hρ f hw) x.2
        (mem_fourLine_of_mem ρ hρ hxp hx0')
    exact hoff ⟨p, hpM⟩ ((mem_sectionCap ρ P f _).2 hp)
      ((mem_fourLine_fourHyperplaneMap_iff ρ hρ f x _).2 hxp)
  obtain ⟨p, hp, q, hq, p', hp', q', hq', hpM, hqM, hp'M, hq'M, hpq, hp'q', h1, h2, hx1, hx2⟩ :=
    exists_two_secants_of_cm_lt ρ hρ hPdist f hS hC hCne hcm x.2 hx0' hxX
  exact ⟨⟨p, hpM⟩, (mem_sectionCap ρ P f _).2 hp, ⟨q, hqM⟩, (mem_sectionCap ρ P f _).2 hq,
    ⟨p', hp'M⟩, (mem_sectionCap ρ P f _).2 hp', ⟨q', hq'M⟩, (mem_sectionCap ρ P f _).2 hq',
    fun h => hpq (congrArg Subtype.val h), fun h => hp'q' (congrArg Subtype.val h),
    fun h => h1 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩,
    fun h => h2 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩,
    (mem_sup_fourLine_fourHyperplaneMap_iff ρ hρ f x _ _).2 hx1,
    (mem_sup_fourLine_fourHyperplaneMap_iff ρ hρ f x _ _).2 hx2⟩

/-- At |W| = 4096, 144 ≤ |P| ≤ 159 and 8 cm (capGraph S) < |W × U|, some f ≠ 0 cuts a section of
exactly 22 points in a space of 1024 vectors, 2-saturated there. -/
theorem exists_twoSaturated_sectionCap_twenty_two [Fintype W] [DecidableEq W] {U : Type}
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
      ∀ x : fourHyperplane ρ f, x ≠ 0 →
        (∀ p ∈ sectionCap ρ P f, x ∉ fourLine (fourHyperplaneMap ρ hρ f) p) →
        ∃ p ∈ sectionCap ρ P f, ∃ q ∈ sectionCap ρ P f, ∃ p' ∈ sectionCap ρ P f,
          ∃ q' ∈ sectionCap ρ P f, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
            ¬ (p = q' ∧ q = p') ∧
              x ∈ fourLine (fourHyperplaneMap ρ hρ f) p ⊔ fourLine (fourHyperplaneMap ρ hρ f) q ∧
                x ∈ fourLine (fourHyperplaneMap ρ hρ f) p' ⊔
                  fourLine (fourHyperplaneMap ρ hρ f) q' := by
  have hcls : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → 22 ≤ sectionCount ρ P f := by
    intro f _
    by_contra hlt
    obtain ⟨A, hA0, hAadd, hA4, a, haA, ha0, haX, hpair⟩ :=
      exists_pair_free_of_sectionCount_le ρ hρ (P := P) f (by omega) hW
    exact absurd (card_le_eight_mul_cm_of_shift_pair hS hC hCne hA0 hAadd hA4 haA ha0 haX hpair)
      (not_le.2 hcm)
  obtain ⟨f, hf, hk⟩ := exists_sectionCount_eq_twenty_two ρ hρ hP0 hPdist hPcap hW hP1 hP2 hcls
  exact ⟨f, hf, by rw [card_sectionCap, hk], natCard_fourHyperplane ρ hρ hf hW,
    twoSaturated_sectionCap_of_cm_lt ρ hρ hPdist f hS hC hCne hcm⟩

open Classical in
/-- On the class 8 cm (capGraph S) < |W × U| the excess ∑ (s(R) - 2) of the section P ∩ A_f over
the points R off it in a ρ-closed subspace V of A_f is nonnegative. -/
theorem zero_le_sum_secantLineCount_sub_two_sectionCap [Fintype W] [DecidableEq W] {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) (f : Module.Dual (ZMod 2) W)
    {S : Finset (W × U)} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ pointBase ρ P ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U))
    (V : Submodule (ZMod 2) (fourHyperplane ρ f)) :
    0 ≤ ∑ R ∈ planePointsOff (fourHyperplaneMap ρ hρ f) (sectionCap ρ P f) V,
      ((secantLineCount (fourHyperplaneMap ρ hρ f) (sectionCap ρ P f) R : ℤ) - 2) :=
  zero_le_sum_secantLineCount_sub_two (fourHyperplaneMap ρ hρ f)
    (fourHyperplaneMap_apply_apply ρ hρ f) (notMem_sup_of_mem_sectionCap ρ hρ hPcap f)
    (twoSaturated_sectionCap_of_cm_lt ρ hρ hPdist f hS hC hCne hcm) V

end SectionSaturation

end HadwigerAndPlane
