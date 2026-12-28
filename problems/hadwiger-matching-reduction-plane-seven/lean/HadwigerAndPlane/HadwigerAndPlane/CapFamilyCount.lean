import HadwigerAndPlane.SampleCount
import HadwigerAndPlane.CapLift
import HadwigerAndPlane.CapQuadricDoubling

set_option autoImplicit false

/-!
# The first moment over a family of caps and the size of the matchings it must exclude

For a finite family `F` of graphs `G i` on a finite vertex type `V` and `k : ℕ`, the count is
the sum, over all sets `M` of `k` finsets of vertices, of the number of members `i ∈ F` on which
`M` is a touching matching; sets `M` that are not matchings contribute nothing.

* `exists_cm_lt_of_family_count`: a count below `|F|` gives a member with connected matching
  number below `k`.
* `not_hadwigerFromSeven_of_cap_family_count`: for a family of caps with `|V| = 8 k` a count
  below `|F|` refutes `HadwigerFromSeven` (`cm < k` gives `8 cm + 4 < |V|`).
* `exists_four_mul_cm_add_four_le_of_cap_family_count`: with `|V| = 4 k` the count gives a
  member with `4 cm + 4 ≤ |V|`.
* `cm_lt_of_subset_family`: on a family of sets inside one set `S₀`, a member with `cm < k`
  gives `cm (capGraph S₀) < k`: the count over such a family certifies nothing beyond `S₀`.

No enumeration and no sample: one cover of the family by the events of the sets `M`, and the
bound of a union by the sum.
-/

namespace HadwigerAndPlane

open Finset

open scoped Classical in
/-- The first moment over a finite family of graphs: if the sum over all `k`-sets `M` of
finsets of vertices of the number of members `i ∈ F` with `M` touching in `G i` is below
`|F|`, some member has `cm (G i) < k`. -/
theorem exists_cm_lt_of_family_count {V ι : Type} [Fintype V] (F : Finset ι)
    (G : ι → SimpleGraph V) (k : ℕ)
    (hcount : ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (G i) M).card < F.card) :
    ∃ i ∈ F, connectedMatchingNumber (G i) < k := by
  by_contra hne
  have hk : ∀ i ∈ F, k ≤ connectedMatchingNumber (G i) := fun i hi => by
    by_contra h
    exact hne ⟨i, hi, by omega⟩
  have hsub : F ⊆ ((univ : Finset (Finset V)).powersetCard k).biUnion
      fun M => F.filter fun i => IsTouchingMatching (G i) M := by
    intro i hi
    obtain ⟨M, hM, hMc⟩ := exists_isTouchingMatching_card_eq (hk i hi)
    exact mem_biUnion.2 ⟨M, mem_powersetCard.2 ⟨subset_univ _, hMc⟩, mem_filter.2 ⟨hi, hM⟩⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  omega

open scoped Classical in
/-- The first moment over a family of caps at `|V| = 8 k` refutes `HadwigerFromSeven`. -/
theorem not_hadwigerFromSeven_of_cap_family_count {V ι : Type} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (F : Finset ι) (S : ι → Finset V)
    (hcap : ∀ i ∈ F, ∀ x ∈ S i, ∀ y ∈ S i, x + y ∉ S i) {k : ℕ}
    (hV : Fintype.card V = 8 * k)
    (hcount : ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card < F.card) :
    ¬ HadwigerFromSeven := by
  obtain ⟨i, hi, hlt⟩ := exists_cm_lt_of_family_count F (fun i => capGraph (S i)) k hcount
  exact not_hadwigerFromSeven_of_cap (hcap i hi) (by omega)

open scoped Classical in
/-- The first moment over a family of sets at `|V| = 4 k` gives a member with
`4 cm + 4 ≤ |V|`. -/
theorem exists_four_mul_cm_add_four_le_of_cap_family_count {V ι : Type} [AddCommGroup V]
    [Fintype V] (F : Finset ι) (S : ι → Finset V) {k : ℕ} (hV : Fintype.card V = 4 * k)
    (hcount : ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card < F.card) :
    ∃ i ∈ F, 4 * connectedMatchingNumber (capGraph (S i)) + 4 ≤ Fintype.card V := by
  obtain ⟨i, hi, hlt⟩ := exists_cm_lt_of_family_count F (fun i => capGraph (S i)) k hcount
  exact ⟨i, hi, by omega⟩

/-- On a family of sets inside one set `S₀`, a member with `cm < k` gives
`cm (capGraph S₀) < k`. -/
theorem cm_lt_of_subset_family {V ι : Type} [AddCommGroup V] [Finite V] {F : Finset ι}
    {S : ι → Finset V} {S₀ : Finset V} (hsub : ∀ i ∈ F, S i ⊆ S₀) {k : ℕ}
    (h : ∃ i ∈ F, connectedMatchingNumber (capGraph (S i)) < k) :
    connectedMatchingNumber (capGraph S₀) < k := by
  obtain ⟨i, hi, hlt⟩ := h
  exact (cm_capGraph_le_of_subset (hsub i hi)).trans_lt hlt

end HadwigerAndPlane
