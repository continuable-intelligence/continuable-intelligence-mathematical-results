import BurnsideBasis.Maximal

/-!
# The Frattini quotient of a finite `p`-group (Burnside's basis theorem, elementary abelian form)

`frattini G` is the intersection of the maximal subgroups (mathlib, `GroupTheory/Frattini.lean`).
For a prime `p` and a finite `p`-group `G`:

* `exists_hom_ker_eq`: every maximal subgroup `M` is the kernel of a surjective homomorphism
  `G →* Multiplicative (ZMod p)` (the quotient `G ⧸ M` has prime order `p`, so it is isomorphic to
  `Multiplicative (ZMod p)` by `mulEquivOfPrimeCardEq`).
* `exists_hom_ker_eq_apply`: moreover any prescribed value `ζ ≠ 1` at any `b ∉ M` (rescale by the
  unit `ζ / φ b` of the field `ZMod p`).
* `exists_hom_of_sup_eq_top`: for a proper subgroup `H` and `b` with `H ⊔ ⟨b⟩ = G`, a surjective
  `φ : G →* Multiplicative (ZMod p)` with `H ≤ ker φ` and `φ b = ζ` (a homomorphism onto `C_p` that
  kills a proper subgroup and takes a prescribed nontrivial value at a complementing generator).
* `pow_mem_frattini`, `commutatorElement_mem_frattini`, `commutator_le_frattini`: `x ^ p` and
  `⁅x, y⁆` lie in every maximal subgroup.
* `frattini_quotient_elementary`: `G ⧸ frattini G` is commutative and every element has `a ^ p = 1`.
* `exists_hom_ne_one_of_not_mem_frattini`, `mem_frattini_iff_forall_hom`: `x ∈ frattini G` iff every
  homomorphism `G →* Multiplicative (ZMod p)` kills `x`.

Every statement is uniform in `p` and `G`; no group or subgroup is inspected case by case.
-/

namespace BurnsideBasis

open Subgroup
open scoped commutatorElement

section AnyGroup

variable {G : Type*} [Group G]

/-- An element lies in the Frattini subgroup iff it lies in every maximal subgroup. -/
theorem mem_frattini_iff {x : G} : x ∈ frattini G ↔ ∀ M : Subgroup G, IsCoatom M → x ∈ M := by
  simp [frattini, Order.radical, mem_iInf]

/-- The kernel of a homomorphism onto a group of prime order `p` that does not kill `x` is a
maximal subgroup (any group `G`). -/
theorem ker_isCoatom_of_apply_ne_one {p : ℕ} [Fact p.Prime]
    (φ : G →* Multiplicative (ZMod p)) {x : G} (hx : φ x ≠ 1) : IsCoatom φ.ker := by
  have hC : Nat.card (Multiplicative (ZMod p)) = p := by simp
  refine ⟨fun h => hx (MonoidHom.mem_ker.mp (h ▸ mem_top x)), fun L hL => ?_⟩
  obtain ⟨y, hyL, hyK⟩ := SetLike.exists_of_lt hL
  rw [MonoidHom.mem_ker] at hyK
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hC hyK (g' := φ g))
  have hgk : g * (y ^ k)⁻¹ ∈ L := hL.le (by simp [MonoidHom.mem_ker, map_zpow, hk])
  simpa using L.mul_mem hgk (L.zpow_mem hyL k)

end AnyGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- Every maximal subgroup of a finite `p`-group is the kernel of a surjective homomorphism onto
`Multiplicative (ZMod p)`. -/
theorem exists_hom_ker_eq (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ ∧ φ.ker = M := by
  have := isCoatom_normal hG hM
  have hC : Nat.card (Multiplicative (ZMod p)) = p := by simp
  let e : G ⧸ M ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (card_quotient_isCoatom hG hM) hC
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M),
    e.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  ext y
  simp

/-- As `exists_hom_ker_eq`, with a prescribed value `ζ ≠ 1` at a prescribed `b ∉ M`. -/
theorem exists_hom_ker_eq_apply (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M)
    {b : G} (hb : b ∉ M) {ζ : Multiplicative (ZMod p)} (hζ : ζ ≠ 1) :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ ∧ φ.ker = M ∧ φ b = ζ := by
  obtain ⟨ψ, hψs, hψk⟩ := exists_hom_ker_eq hG hM
  have hc : (ψ b).toAdd ≠ 0 := by
    intro h
    apply hb
    rw [← hψk, MonoidHom.mem_ker]
    exact toAdd_eq_zero.mp h
  have hz : ζ.toAdd ≠ 0 := fun h => hζ (toAdd_eq_zero.mp h)
  set u : ZMod p := ζ.toAdd / (ψ b).toAdd with hudef
  have hu : u ≠ 0 := div_ne_zero hz hc
  let σ : Multiplicative (ZMod p) →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u)
  have hσ : ∀ z, σ z = Multiplicative.ofAdd (u * z.toAdd) := fun z => rfl
  refine ⟨σ.comp ψ, fun z => ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hψs (Multiplicative.ofAdd (u⁻¹ * z.toAdd))
    refine ⟨y, ?_⟩
    rw [MonoidHom.comp_apply, hσ, hy, toAdd_ofAdd, ← mul_assoc, mul_inv_cancel₀ hu, one_mul,
      ofAdd_toAdd]
  · ext y
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hσ, ← hψk, MonoidHom.mem_ker, ← toAdd_eq_zero,
      toAdd_ofAdd, mul_eq_zero, or_iff_right hu, toAdd_eq_zero]
  · rw [MonoidHom.comp_apply, hσ, hudef, div_mul_cancel₀ _ hc, ofAdd_toAdd]

/-- For a proper subgroup `H` of a finite `p`-group and an element `b` with `H ⊔ ⟨b⟩ = ⊤`, there
is a surjective homomorphism onto `Multiplicative (ZMod p)` killing `H` and taking the prescribed
value `ζ ≠ 1` at `b`. -/
theorem exists_hom_of_sup_eq_top (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) {b : G}
    (hb : H ⊔ zpowers b = ⊤) {ζ : Multiplicative (ZMod p)} (hζ : ζ ≠ 1) :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ ∧ H ≤ φ.ker ∧ φ b = ζ := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have hbM : b ∉ M := by
    intro hbM
    apply hM.1
    rw [eq_top_iff, ← hb]
    exact sup_le hHM (zpowers_le.mpr hbM)
  obtain ⟨φ, hs, hk, hφb⟩ := exists_hom_ker_eq_apply hG hM hbM hζ
  exact ⟨φ, hs, hk ▸ hHM, hφb⟩

/-- `x ^ p` lies in every maximal subgroup of a finite `p`-group. -/
theorem pow_mem_of_isCoatom (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) (x : G) :
    x ^ p ∈ M := by
  have := isCoatom_normal hG hM
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← card_quotient_isCoatom hG hM]
  exact pow_card_eq_one'

/-- Commutators lie in every maximal subgroup of a finite `p`-group. -/
theorem commutatorElement_mem_of_isCoatom (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M)
    (x y : G) : ⁅x, y⁆ ∈ M := by
  have := isCoatom_normal hG hM
  have := isCyclic_of_prime_card (card_quotient_isCoatom hG hM)
  have hxy : (x : G ⧸ M) * y = y * x := IsMulCommutative.is_comm.comm _ _
  rw [← QuotientGroup.eq_one_iff, commutatorElement_def, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, hxy]
  group

/-- `x ^ p ∈ Φ(G)` for a finite `p`-group `G`. -/
theorem pow_mem_frattini (hG : IsPGroup p G) (x : G) : x ^ p ∈ frattini G :=
  mem_frattini_iff.mpr fun _ hM => pow_mem_of_isCoatom hG hM x

/-- `⁅x, y⁆ ∈ Φ(G)` for a finite `p`-group `G`. -/
theorem commutatorElement_mem_frattini (hG : IsPGroup p G) (x y : G) : ⁅x, y⁆ ∈ frattini G :=
  mem_frattini_iff.mpr fun _ hM => commutatorElement_mem_of_isCoatom hG hM x y

/-- The commutator subgroup of a finite `p`-group lies in its Frattini subgroup. -/
theorem commutator_le_frattini (hG : IsPGroup p G) : commutator G ≤ frattini G := by
  rw [commutator_def, commutator_le]
  intro x _ y _
  exact commutatorElement_mem_frattini hG x y

/-- **Burnside's basis theorem, elementary abelian form.** For a finite `p`-group `G`, the Frattini
quotient `G ⧸ Φ(G)` is commutative and every element satisfies `a ^ p = 1`. -/
theorem frattini_quotient_elementary (hG : IsPGroup p G) :
    (∀ a b : G ⧸ frattini G, a * b = b * a) ∧ ∀ a : G ⧸ frattini G, a ^ p = 1 := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have h := (QuotientGroup.eq_one_iff _).mpr (commutatorElement_mem_frattini hG x y)
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h
    exact commutatorElement_eq_one_iff_mul_comm.mp (by rw [commutatorElement_def]; exact h)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_mem_frattini hG x

/-- An element outside the Frattini subgroup of a finite `p`-group is not killed by some surjective
homomorphism onto `Multiplicative (ZMod p)`. -/
theorem exists_hom_ne_one_of_not_mem_frattini (hG : IsPGroup p G) {x : G}
    (hx : x ∉ frattini G) :
    ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ ∧ φ x ≠ 1 := by
  rw [mem_frattini_iff] at hx
  push Not at hx
  obtain ⟨M, hM, hxM⟩ := hx
  obtain ⟨φ, hs, hk⟩ := exists_hom_ker_eq hG hM
  exact ⟨φ, hs, fun h => hxM (hk ▸ MonoidHom.mem_ker.mpr h)⟩

/-- **Frattini subgroup of a finite `p`-group through `C_p`-characters**: `x ∈ Φ(G)` iff every
homomorphism `G →* Multiplicative (ZMod p)` kills `x`. -/
theorem mem_frattini_iff_forall_hom (hG : IsPGroup p G) {x : G} :
    x ∈ frattini G ↔ ∀ φ : G →* Multiplicative (ZMod p), φ x = 1 := by
  refine ⟨fun hx φ => ?_, fun h => ?_⟩
  · by_contra hφ
    exact hφ (MonoidHom.mem_ker.mp (frattini_le_coatom (ker_isCoatom_of_apply_ne_one φ hφ) hx))
  · by_contra hx
    obtain ⟨φ, -, hφ⟩ := exists_hom_ne_one_of_not_mem_frattini hG hx
    exact hφ (h φ)

end BurnsideBasis
