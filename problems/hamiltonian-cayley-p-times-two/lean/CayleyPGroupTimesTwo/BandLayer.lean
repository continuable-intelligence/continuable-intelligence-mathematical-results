import CayleyPGroupTimesTwo.MixedPrism

set_option autoImplicit false

/-!
# The band layer over a central subgroup of order `p²` with a supplied cycle

`hasHamiltonianCycle_of_band_layer` instantiates `hasHamiltonianCycle_of_mixed_class_pair`
(`MixedRotation.lean`) on `P × ℤ₂` for an odd prime `p` and a finite group `P`: `N₂ ≤ Z(P)` of
order `p²` and exponent `p`, `φ₂ : P × ℤ₂ → (P / N₂) × ℤ₂` the quotient map, a Hamiltonian cycle
word `u` of a subgroup `K` of `(P / N₂) × ℤ₂` (`|K| = 2k`) with labels in `S ∪ S⁻¹`, a label
`c ∈ S` with `φ₂ c` commuting with `K`'s labels and `φ₂ c ^ e ∉ K` for `0 < e < R`,
`|(P / N₂) × ℤ₂| = 2kR`, `R ≥ 3`, and three positions `j₁, j₀, j₂ < 2k` of one parity with
`twist j₁ ≠ 1` and the twists at `j₀ ≠ j₂` outside the line `⟨twist j₁⟩`.

Data built in the proof: `N₁ = ⟨(twist j₁).1⟩` (order `p`, central), `G₁ = (P / N₁) × ℤ₂`,
`ψ = prodMap (mk' N₁) id`, `θ = prodMap (map N₁ N₂ id) id` (so `θ ∘ ψ = φ₂`), `|G₁| = 2 (k p) R`.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- An element of `P × ℤ₂` with even part `1` whose first coordinate lies in the cyclic group of
the first coordinate of another such element lies in its cyclic group. -/
theorem mem_zpowers_of_fst {P : Type} [Group P] {x y : P × C2} (hx : x.2 = 1) (hy : y.2 = 1)
    (h : x.1 ∈ Subgroup.zpowers y.1) : x ∈ Subgroup.zpowers y := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
  refine Subgroup.mem_zpowers_iff.2 ⟨m, Prod.ext ?_ ?_⟩
  · change y.1 ^ m = x.1
    exact hm
  · change y.2 ^ m = x.2
    rw [hy, hx, one_zpow]

/-- A subgroup of `P` inside the center is normal. -/
theorem normal_of_le_center {P : Type} [Group P] {N : Subgroup P} (h : N ≤ Subgroup.center P) :
    N.Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.1 (h hn) g, mul_inv_cancel_right]
    exact hn⟩

/-- **Missing 1: the band layer with a supplied cycle.** Let `p` be an odd prime, `P` a finite
group, `N₂ ≤ Z(P)` of order `p²` and exponent `p`, `φ₂ = prodMap (mk' N₂) id`. Let `u` be a
Hamiltonian cycle word of `K ≤ (P / N₂) × ℤ₂` (`|K| = 2k`, labels in `S ∪ S⁻¹`), `c ∈ S` with
`φ₂ c` commuting with every `φ₂ (u j)`, `φ₂ c ^ e ∉ K` for `0 < e < R`,
`|(P / N₂) × ℤ₂| = 2kR`, `R ≥ 3`, and `j₁, j₀, j₂ < 2k` of one parity, `j₀ ≠ j₂`, with
`twist c u j₁ ≠ 1` and `twist c u j₀`, `twist c u j₂` outside `⟨twist c u j₁⟩`. Then `mulCayley S`
has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_band_layer {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (N₂ : Subgroup P) [N₂.Normal]
    (hN₂c : N₂ ≤ Subgroup.center P) (hN₂card : Nat.card N₂ = p ^ 2)
    (hN₂exp : ∀ x ∈ N₂, x ^ p = 1) (S : Set (P × C2)) {c : P × C2} (hcS : c ∈ S)
    (K : Subgroup ((P ⧸ N₂) × C2)) {k R : ℕ} (hk : 1 ≤ k) (u : ℕ → P × C2)
    (hu : ∀ j, u j ∈ S ∨ (u j)⁻¹ ∈ S) (huper : ∀ j, u (j + 2 * k) = u j)
    (huK : ∀ j, MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) (u j) ∈ K)
    (hcomm : ∀ j, MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) c *
      MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) (u j) =
      MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) (u j) *
      MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) c)
    (huclose : MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) (walkProd u (2 * k)) = 1)
    (huinj : ∀ j j', j < 2 * k → j' < 2 * k →
      MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) (walkProd u j) =
      MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) (walkProd u j') → j = j')
    (hcK : ∀ e, 0 < e → e < R →
      MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2) c ^ e ∉ K)
    (hcard : Nat.card ((P ⧸ N₂) × C2) = 2 * k * R) (hR : 3 ≤ R)
    {j₁ j₀ j₂ : ℕ} (hj₁ : j₁ < 2 * k) (hj₀ : j₀ < 2 * k) (hj₂ : j₂ < 2 * k)
    (hpar₀ : j₀ % 2 = j₁ % 2) (hpar₂ : j₂ % 2 = j₁ % 2) (h02 : j₀ ≠ j₂)
    (h1 : twist c u j₁ ≠ 1) (h0 : twist c u j₀ ∉ Subgroup.zpowers (twist c u j₁))
    (h2 : twist c u j₂ ∉ Subgroup.zpowers (twist c u j₁)) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _instP : Fintype P := Fintype.ofFinite P
  set φ₂ : P × C2 →* (P ⧸ N₂) × C2 := MonoidHom.prodMap (QuotientGroup.mk' N₂) (MonoidHom.id C2)
    with hφ₂def
  have hmem₂ : ∀ x : P × C2, φ₂ x = 1 ↔ x.1 ∈ N₂ ∧ x.2 = 1 := by
    intro x
    rw [Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  -- the twists have even part `1` and lie in `N₂`
  have htw2 : ∀ j, (twist c u j).2 = 1 := by
    intro j
    simp only [twist, Prod.snd_mul, Prod.snd_inv]
    rw [mul_comm (c.2)⁻¹ (u j).2⁻¹, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
  set d := twist c u j₁ with hd
  have hdN₂ : d.1 ∈ N₂ := ((hmem₂ d).1 (twist_mem_ker' φ₂ (hcomm j₁))).1
  have hd1 : d.1 ≠ 1 := fun h => h1 (Prod.ext h (htw2 j₁))
  have hdp : d.1 ^ p = 1 := hN₂exp _ hdN₂
  -- `N₁ = ⟨d.1⟩`, central of order `p`
  set N₁ : Subgroup P := Subgroup.zpowers d.1 with hN₁def
  have hN₁N₂ : N₁ ≤ N₂ := (Subgroup.zpowers_le).2 hdN₂
  have hN₁c : N₁ ≤ Subgroup.center P := hN₁N₂.trans hN₂c
  have : N₁.Normal := normal_of_le_center hN₁c
  have hN₁card : Nat.card N₁ = p := by rw [hN₁def, Nat.card_zpowers, orderOf_eq_prime hdp hd1]
  let _instQ₁ : Fintype (P ⧸ N₁) := Fintype.ofFinite _
  set ψ : P × C2 →* (P ⧸ N₁) × C2 := MonoidHom.prodMap (QuotientGroup.mk' N₁) (MonoidHom.id C2)
    with hψdef
  set θ : (P ⧸ N₁) × C2 →* (P ⧸ N₂) × C2 :=
    MonoidHom.prodMap (QuotientGroup.map N₁ N₂ (MonoidHom.id P) hN₁N₂) (MonoidHom.id C2)
    with hθdef
  have hθψ : ∀ x, θ (ψ x) = φ₂ x := fun x => rfl
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmem₁ : ∀ x : P × C2, x ∈ ψ.ker ↔ x.1 ∈ N₁ ∧ x.2 = 1 := by
    intro x
    rw [MonoidHom.mem_ker, Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have hcardker : Nat.card ψ.ker = p := by
    rw [← hN₁card]
    refine Nat.card_congr (Equiv.ofBijective (fun x => (⟨x.1.1, ((hmem₁ x).1 x.2).1⟩ : N₁))
      ⟨fun x y hxy => ?_, fun y => ⟨⟨(y.1, 1), (hmem₁ _).2 ⟨y.2, rfl⟩⟩, rfl⟩⟩)
    have h1' := congrArg Subtype.val hxy
    exact Subtype.ext (Prod.ext h1' (((hmem₁ x).1 x.2).2.trans ((hmem₁ y).1 y.2).2.symm))
  have hcen : ∀ x, θ (ψ x) = 1 → ∀ g : P × C2, g * x = x * g := by
    intro x hx g
    rw [hθψ, hmem₂] at hx
    exact Prod.ext (Subgroup.mem_center_iff.1 (hN₂c hx.1) g.1) (mul_comm _ _)
  have hexp : ∀ x, θ (ψ x) = 1 → x ^ p = 1 := by
    intro x hx
    rw [hθψ, hmem₂] at hx
    exact Prod.ext (by rw [Prod.pow_fst]; exact hN₂exp _ hx.1)
      (by rw [Prod.pow_snd, hx.2, one_pow]; rfl)
  -- cardinalities
  have hP₁ : Nat.card P = Nat.card (P ⧸ N₁) * p := by
    rw [← hN₁card, Subgroup.card_eq_card_quotient_mul_card_subgroup N₁]
  have hP₂ : Nat.card P = Nat.card (P ⧸ N₂) * p ^ 2 := by
    rw [← hN₂card, Subgroup.card_eq_card_quotient_mul_card_subgroup N₂]
  have hQ₂ : Nat.card ((P ⧸ N₂) × C2) = 2 * Nat.card (P ⧸ N₂) := by
    rw [Nat.card_prod, mul_comm]
    congr 1
    rw [Nat.card_eq_fintype_card]
    rfl
  have hQ₁₂ : Nat.card (P ⧸ N₁) = Nat.card (P ⧸ N₂) * p := by
    have h := hP₁.symm.trans hP₂
    rw [pow_two, ← mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have hcardG₁ : Fintype.card ((P ⧸ N₁) × C2) = 2 * (k * p) * R := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, hQ₁₂]
    have hC2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [hC2]
    have h := hcard
    rw [hQ₂] at h
    nlinarith
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [card_prod_C2, ← Nat.card_eq_fintype_card, hP₂]
    have hQpos : 0 < Nat.card (P ⧸ N₂) := Nat.card_pos
    have : 9 ≤ p ^ 2 := by
      have h3p : 3 ≤ p := by have := hp.two_le; omega
      nlinarith
    nlinarith
  -- the three positions
  have hlast : ψ (twist c u j₁) = 1 := by
    rw [← hd]
    exact (MonoidHom.mem_ker).1 ((hmem₁ d).2 ⟨Subgroup.mem_zpowers _, htw2 j₁⟩)
  have hg : ∀ j, twist c u j ∉ Subgroup.zpowers d → ψ (twist c u j) ≠ 1 := by
    intro j hj hψj
    obtain ⟨hj1, -⟩ := (hmem₁ _).1 ((MonoidHom.mem_ker).2 hψj)
    exact hj (mem_zpowers_of_fst (htw2 j) (htw2 j₁) hj1)
  refine hasHamiltonianCycle_of_mixed_class_pair ψ hψ hp hp2 hcardker θ hcen hexp S hcS K hk u hu
    huper (fun j => by rw [hθψ]; exact huK j) (fun j => by rw [hθψ, hθψ]; exact hcomm j)
    (by rw [hθψ]; exact huclose) (fun j j' hj hj' h => huinj j j' hj hj' (by
      rwa [hθψ, hθψ] at h))
    (fun e he heR => by rw [hθψ]; exact hcK e he heR) hcardG₁ hR hj₁ hj₀ hj₂ hpar₀ hpar₂ h02
    hlast h1 (hg j₀ h0) (hg j₂ h2) h3

end CayleyPGroupTimesTwo
