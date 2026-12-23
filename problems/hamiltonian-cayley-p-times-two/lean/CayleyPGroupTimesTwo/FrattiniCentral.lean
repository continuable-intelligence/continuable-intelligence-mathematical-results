import CayleyPGroupTimesTwo.ClassThree
import BurnsideBasis.Frattini

set_option autoImplicit false

/-!
# The Frattini subgroup acts trivially modulo `γ₃` at the case `|P'| = p²`

* `frattini_le_of_elementary`: in a finite `p`-group `P`, the Frattini subgroup lies in every
  normal subgroup `N` with `P' ≤ N` and `g ^ p ∈ N` for all `g` (the quotient `P / N` is an
  `𝔽_p`-vector space, a nonzero vector is detected by a linear form, and the composite character
  `P → 𝔽_p` does not kill an element outside `N`; `BurnsideBasis.mem_frattini_iff_forall_hom`).
* `commutatorElement_mem_of_mem_frattini`: if `P'` has exponent `p`, every `x ∈ Φ(P)` satisfies
  `⁅g, x⁆ ∈ γ₃ = ⁅P', P⁆` for all `g` (the preimage of the centre of `P / γ₃` contains `P'` and,
  as `P' / γ₃` is central of exponent `p`, every `p`-th power).

Uniform in `p` and `P`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open Subgroup
open scoped commutatorElement

/-- A commutative group carrying a `ZMod p`-module structure on its additive form has, for every
`b ≠ 1`, a character to `Multiplicative (ZMod p)` not killing `b` (a linear form not vanishing at
`b`, `Module.Projective.exists_dual_ne_zero`). -/
theorem exists_hom_ne_one_of_module {p : ℕ} [Fact p.Prime] {B : Type} [CommGroup B]
    [Module (ZMod p) (Additive B)] {b : B} (hb : b ≠ 1) :
    ∃ φ : B →* Multiplicative (ZMod p), φ b ≠ 1 := by
  have hne : Additive.ofMul b ≠ 0 := by rwa [Ne, ofMul_eq_zero]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hne
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (f (Additive.ofMul g))) (by
    intro a c
    rw [ofMul_mul, map_add, ofAdd_add]), ?_⟩
  intro h
  apply hf
  have h2 : Multiplicative.ofAdd (f (Additive.ofMul b)) = 1 := h
  rwa [ofAdd_eq_one] at h2

/-- **Frattini subgroup below an elementary abelian quotient.** In a finite `p`-group `P`, the
Frattini subgroup lies in every normal subgroup `N` with `P' ≤ N` and `g ^ p ∈ N` for all `g`. -/
theorem frattini_le_of_elementary {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] (hcomm : commutator P ≤ N)
    (hpow : ∀ g : P, g ^ p ∈ N) : frattini P ≤ N := by
  intro x hx
  by_contra hxN
  rw [BurnsideBasis.mem_frattini_iff_forall_hom hP] at hx
  have hc : ∀ a b : P ⧸ N, a * b = b * a := by
    intro a b
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
    have h : ⁅u, v⁆ ∈ N := hcomm (commutator_mem_commutator (mem_top u) (mem_top v))
    have h' := (QuotientGroup.eq_one_iff (N := N) _).mpr h
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h'
    exact commutatorElement_eq_one_iff_mul_comm.mp (by rw [commutatorElement_def]; exact h')
  have hp1 : ∀ a : P ⧸ N, a ^ p = 1 := by
    intro a
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow u
  have hb : (x : P ⧸ N) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
  let inst : CommGroup (P ⧸ N) := { (inferInstance : Group (P ⧸ N)) with mul_comm := hc }
  obtain ⟨ψ, hψ⟩ := @exists_hom_ne_one_of_module p _ (P ⧸ N) inst
    (@AddCommGroup.zmodModule p (Additive (P ⧸ N)) (@Additive.addCommGroup _ inst) (fun a => by
      change (Additive.toMul a) ^ p = 1
      exact hp1 _)) _ hb
  exact hψ (hx (ψ.comp (QuotientGroup.mk' N)))

/-- **`Φ(P)` is central modulo `γ₃` when `P'` has exponent `p`.** -/
theorem commutatorElement_mem_of_mem_frattini {p : ℕ} [Fact p.Prime] {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (hexp : ∀ e ∈ commutator P, e ^ p = 1) {x : P}
    (hx : x ∈ frattini P) (g : P) : ⁅g, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆ := by
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  set C := (Subgroup.center (P ⧸ W)).comap (QuotientGroup.mk' W) with hCdef
  have hmemC : ∀ a : P, a ∈ C ↔ ∀ h : P, ⁅h, a⁆ ∈ W := by
    intro a
    rw [hCdef, Subgroup.mem_comap, QuotientGroup.mk'_apply, Subgroup.mem_center_iff]
    constructor
    · intro ha h
      rw [← QuotientGroup.eq_one_iff, commutatorElement_def, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
        ha (h : P ⧸ W), mul_inv_cancel_right, mul_inv_cancel]
    · intro ha b
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
      have h1 := (QuotientGroup.eq_one_iff (N := W) _).mpr (ha h)
      rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h1
      exact commutatorElement_eq_one_iff_mul_comm.mp (by rw [commutatorElement_def]; exact h1)
  -- `P'` lies in `C`
  have hP'C : commutator P ≤ C := by
    intro c hc
    rw [hmemC]
    intro h
    have h1 : ⁅c, h⁆ ∈ W := commutator_mem_commutator hc (mem_top h)
    have h2 := W.inv_mem h1
    rwa [commutatorElement_inv] at h2
  -- `p`-th powers lie in `C`
  have hpowC : ∀ g : P, g ^ p ∈ C := by
    intro g
    rw [hmemC]
    intro h
    rw [← QuotientGroup.eq_one_iff]
    set c := ⁅h, g⁆ with hcdef
    have hc : c ∈ commutator P := commutator_mem_commutator (mem_top h) (mem_top g)
    have hcomm : (c : P ⧸ W) * (g : P ⧸ W) = (g : P ⧸ W) * (c : P ⧸ W) := by
      have h1 := (hmemC c).1 (hP'C hc) g
      have h2 := (QuotientGroup.eq_one_iff (N := W) _).mpr h1
      rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h2
      exact (commutatorElement_eq_one_iff_mul_comm.mp
        (by rw [commutatorElement_def]; exact h2)).symm
    have hconj : h * g * h⁻¹ = c * g := by
      rw [hcdef, commutatorElement_def]
      group
    have hcp : (c : P ⧸ W) ^ p = 1 := by
      rw [← QuotientGroup.mk_pow, hexp c hc, QuotientGroup.mk_one]
    have hpow' : h * g ^ p * h⁻¹ * (g ^ p)⁻¹ = (h * g * h⁻¹) ^ p * (g ^ p)⁻¹ := by
      rw [conj_pow]
    rw [commutatorElement_def, hpow', hconj, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      (Commute.mul_pow hcomm p), hcp, one_mul, mul_inv_cancel]
  have : C.Normal := Subgroup.Normal.comap inferInstance _
  have hFC := frattini_le_of_elementary hP C hP'C hpowC
  exact (hmemC x).1 (hFC hx) g

end CayleyPGroupTimesTwo
