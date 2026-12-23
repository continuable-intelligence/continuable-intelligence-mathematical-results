import Mathlib

/-!
# Maximal subgroups of a finite `p`-group

For a prime `p`, a finite `p`-group `G` and a maximal subgroup `M` (`IsCoatom M`):

* `isCoatom_normal`: `M` is normal. A finite `p`-group is nilpotent (`IsPGroup.isNilpotent`), a
  nilpotent group satisfies the normalizer condition (`Group.normalizerCondition_of_isNilpotent`:
  a proper subgroup is strictly smaller than its normalizer), and a coatom strictly below its
  normalizer has normalizer `⊤` (`Subgroup.NormalizerCondition.normal_of_coatom`).
* `isCoatom_index`: `M.index = p`. The quotient `G ⧸ M` is a nontrivial `p`-group, so it has an
  element `g` of order `p` (Cauchy); the preimage of `⟨g⟩` lies strictly above `M`, hence is `⊤`,
  so `⟨g⟩ = G ⧸ M` and `|G ⧸ M| = orderOf g = p`.
* `isCoatom_normal_index`: both at once (every maximal subgroup is normal of index `p`).

Every statement is uniform in the prime `p` and the finite `p`-group `G`; no group or subgroup is
inspected case by case.
-/

namespace BurnsideBasis

open Subgroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- A maximal subgroup of a finite `p`-group is normal. -/
theorem isCoatom_normal (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) : M.Normal := by
  have := hG.isNilpotent
  exact NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM

/-- A maximal subgroup of a finite `p`-group has index `p`. -/
theorem isCoatom_index (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    M.index = p := by
  have := isCoatom_normal hG hM
  have hQ : IsPGroup p (G ⧸ M) := hG.to_quotient M
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  have hidx : M.index ≠ 1 := fun h => hM.1 (index_eq_one.mp h)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hidx (by rw [index_eq_card, hn, pow_zero])
  have hdvd : p ∣ Nat.card (G ⧸ M) := hn ▸ dvd_pow_self p hn0
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  set K : Subgroup G := (zpowers (x : G ⧸ M)).comap (QuotientGroup.mk' M) with hKdef
  have hMK : M < K := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun y hy => ?_, x, ?_, fun hxM => ?_⟩
    · have : ((y : G ⧸ M)) = 1 := (QuotientGroup.eq_one_iff y).mpr hy
      simp [hKdef, this]
    · simp [hKdef, mem_zpowers]
    · have h1 : ((x : G ⧸ M)) = 1 := (QuotientGroup.eq_one_iff x).mpr hxM
      rw [h1, orderOf_one] at hg
      exact (Fact.out : p.Prime).one_lt.ne hg
  have hK : K = ⊤ := hM.2 K hMK
  have htop : zpowers (x : G ⧸ M) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hy : y ∈ K := hK ▸ mem_top y
    simpa [hKdef] using hy
  rw [index_eq_card, ← card_top (G := G ⧸ M), ← htop, Nat.card_zpowers, hg]

/-- **Maximal subgroups of a finite `p`-group** (Burnside): a maximal subgroup is
normal of index `p`. -/
theorem isCoatom_normal_index (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    M.Normal ∧ M.index = p :=
  ⟨isCoatom_normal hG hM, isCoatom_index hG hM⟩

/-- The quotient of a finite `p`-group by a maximal subgroup has exactly `p` elements. -/
theorem card_quotient_isCoatom (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    Nat.card (G ⧸ M) = p := by
  rw [← index_eq_card, isCoatom_index hG hM]

end BurnsideBasis
