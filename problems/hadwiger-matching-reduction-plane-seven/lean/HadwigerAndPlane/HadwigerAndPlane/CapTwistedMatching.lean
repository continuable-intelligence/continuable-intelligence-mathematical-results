import HadwigerAndPlane.CapCosetChain

set_option autoImplicit false

/-!
# Twisted direction matchings

For `S : Finset V` in a finite
ZMod 2-module `V`, `T_e = {s ∈ S | s + e ∈ S}` (so `T_0 = S`). A set `Z` closed under `+`, a
direction `d` and an additive map `κ : V →+ V` give the pairs `{z, z + (d + κ z)}` for
`z ∈ Z`: the blocks are the fibres of `κ` on `Z`, and the block of `z` has the direction
`d + κ z`.

* `adj_add_iff`: `{z, z + e}` is an edge of `capGraph S` iff `e ≠ 0` and `e ∉ S`.
* `touch_pair_iff`: two disjoint pairs `{x, x + e}`, `{z, z + f}` touch iff not all of
  `x + z + {0, e, f, e + f}` lie in `S`.
* `twisted_cross_iff`, `touch_twisted_iff`: for `w = z + z'` the twisted pairs of `z` and `z'`
  touch iff not both `w` and `w + d + κ z` lie in `T_(κ w)`.
* `card_le_cm_of_twisted`: the closed-form test on `Z` gives `|Z| ≤ cm (capGraph S)`;
  `card_le_cm_of_coset_twisted` is its case `κ = 0`, the premise of `card_le_cm_of_coset`.
* `two_mul_card_le_cm_of_twist`: the rank-one form on `K ∪ (c + K)` with the directions `d`
  and `d + ℓ`, `ℓ ∈ K`, as conditions on the sections of `S` on the cosets of `K`.
* `exists_twisted_conflict_of_lt`, `exists_twist_conflict_of_lt`: the necessary conditions of a
  set with `8 cm < |V|`.
* `ovoidFour`: the five points of an elliptic quadric of `PG(3, 2)` in `(ZMod 2)⁴`, a complete
  cap with no nonzero period and no straight coset family on a subgroup of index two
  (`not_coset_ovoidFour`), with a perfect touching matching from the rank-one twist
  (`eight_le_cm_ovoidFour`).

No enumeration: one family indexed by `Z`, identities in characteristic two, and `decide` on
the one fixed set `ovoidFour`.
-/

namespace HadwigerAndPlane

open Finset

section Twisted

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- `{z, z + e}` is an edge of `capGraph S` iff `e ≠ 0` and `e ∉ S`. -/
theorem adj_add_iff {S : Finset V} {z e : V} :
    (capGraph S).Adj z (z + e) ↔ e ≠ 0 ∧ e ∉ S := by
  rw [capGraph_adj, add_add_self_left]
  exact ⟨fun h => ⟨fun he => h.1 (by rw [he, add_zero]), h.2⟩,
    fun h => ⟨ne_add_of_ne_zero h.1 z, h.2⟩⟩

omit [Module (ZMod 2) V] in
/-- Two disjoint pairs `{x, x + e}` and `{z, z + f}` touch in `capGraph S` iff not all four
cross sums `x + z`, `x + z + e`, `x + z + f`, `x + z + e + f` lie in `S`. -/
theorem touch_pair_iff [DecidableEq V] {S : Finset V} {e f x z : V} (h1 : x ≠ z)
    (h2 : x ≠ z + f) (h3 : x + e ≠ z) (h4 : x + e ≠ z + f) :
    (∃ v ∈ ({x, x + e} : Finset V), ∃ w ∈ ({z, z + f} : Finset V), (capGraph S).Adj v w) ↔
      ¬ (x + z ∈ S ∧ x + z + e ∈ S ∧ x + z + f ∈ S ∧ x + z + e + f ∈ S) := by
  refine ⟨?_, exists_adj_cross_of_not_mem h1 h2 h3 h4⟩
  rintro ⟨v, hv, w, hw, hadj⟩ ⟨a1, a2, a3, a4⟩
  rw [capGraph_adj] at hadj
  simp only [mem_insert, mem_singleton] at hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw <;> rw [hv, hw] at hadj
  · exact hadj.2 a1
  · exact hadj.2 (by rw [← add_assoc]; exact a3)
  · exact hadj.2 (by rw [add_right_comm]; exact a2)
  · exact hadj.2 (by rw [← add_assoc, add_right_comm x e z]; exact a4)

/-- In characteristic two, `x + (d + a) + (d + b) = x + (a + b)`. -/
theorem add_add_add_twist (x d a b : V) : x + (d + a) + (d + b) = x + (a + b) := by
  rw [add_assoc, add_comm d a, add_comm d b, add_add_add_right_zmod_two]

/-- In characteristic two, `x + (d + b) = x + d + a + (a + b)`. -/
theorem add_twist_right (x d a b : V) : x + (d + b) = x + d + a + (a + b) := by
  rw [← add_assoc (x + d + a) a b, add_assoc (x + d) a a, add_self_zmod_two a, add_zero,
    add_assoc]

/-- The cross sums of two twisted pairs: with `w = z + z'`, the four cross sums of
`{z, z + (d + κ z)}` and `{z', z' + (d + κ z')}` lie in `S` iff `w` and `w + d + κ z` both lie
in `T_(κ w)`. -/
theorem twisted_cross_iff (κ : V →+ V) {S : Finset V} {d z z' : V} :
    (z + z' ∈ S ∧ z + z' + (d + κ z) ∈ S ∧ z + z' + (d + κ z') ∈ S ∧
      z + z' + (d + κ z) + (d + κ z') ∈ S) ↔
    ((z + z' ∈ S ∧ z + z' + κ (z + z') ∈ S) ∧
      (z + z' + d + κ z ∈ S ∧ z + z' + d + κ z + κ (z + z') ∈ S)) := by
  have e2 : z + z' + (d + κ z) = z + z' + d + κ z := (add_assoc _ _ _).symm
  have e3 : z + z' + (d + κ z') = z + z' + d + κ z + κ (z + z') := by
    rw [map_add]
    exact add_twist_right _ _ _ _
  have e4 : z + z' + (d + κ z) + (d + κ z') = z + z' + κ (z + z') := by
    rw [map_add]
    exact add_add_add_twist _ _ _ _
  rw [e4, e3, e2]
  tauto

/-- Touching test of the twisted matching in closed form: for `w = z + z'` and disjoint pairs,
`{z, z + (d + κ z)}` and `{z', z' + (d + κ z')}` touch iff not both `w` and `w + d + κ z` lie
in `T_(κ w) = {s ∈ S | s + κ w ∈ S}`. -/
theorem touch_twisted_iff [DecidableEq V] (κ : V →+ V) {S : Finset V} {d z z' : V}
    (h1 : z ≠ z') (h2 : z ≠ z' + (d + κ z')) (h3 : z + (d + κ z) ≠ z')
    (h4 : z + (d + κ z) ≠ z' + (d + κ z')) :
    (∃ v ∈ ({z, z + (d + κ z)} : Finset V), ∃ u ∈ ({z', z' + (d + κ z')} : Finset V),
      (capGraph S).Adj v u) ↔
      ¬ ((z + z' ∈ S ∧ z + z' + κ (z + z') ∈ S) ∧
        (z + z' + d + κ z ∈ S ∧ z + z' + d + κ z + κ (z + z') ∈ S)) := by
  rw [touch_pair_iff h1 h2 h3 h4, twisted_cross_iff]

/-- Twisted direction matching: for `Z` closed under `+`, an additive map `κ` and a direction
`d` with `d + κ z ∉ S ∪ Z` on `Z`, `κ w ≠ w` on `Z \ {0}`, and the closed-form test: no
`w ∈ Z \ {0}` and `z ∈ Z` with `w, w + d + κ z ∈ T_(κ w)`, the pairs `{z, z + (d + κ z)}`
(`z ∈ Z`) form a touching matching: `|Z| ≤ cm (capGraph S)`. -/
theorem card_le_cm_of_twisted [Finite V] {S Z : Finset V} {d : V}
    (κ : V →+ V) (hZadd : ∀ x ∈ Z, ∀ z ∈ Z, x + z ∈ Z) (hdZ : ∀ z ∈ Z, d + κ z ∉ Z)
    (hdS : ∀ z ∈ Z, d + κ z ∉ S) (hκ : ∀ w ∈ Z, κ w = w → w = 0)
    (hC : ∀ w ∈ Z, w ≠ 0 → ∀ z ∈ Z, ¬ ((w ∈ S ∧ w + κ w ∈ S) ∧
      (w + d + κ z ∈ S ∧ w + d + κ z + κ w ∈ S))) :
    Z.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hdisj : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → z ≠ z' + (d + κ z') ∧ z + (d + κ z) ≠ z' ∧
      z + (d + κ z) ≠ z' + (d + κ z') := by
    intro z hz z' hz' hzz
    refine ⟨fun h => hdZ z' hz' ?_, fun h => hdZ z hz ?_, fun h => hzz ?_⟩
    · rw [← add_eq_of_eq_add_zmod_two h]
      exact hZadd z hz z' hz'
    · rw [← add_eq_of_eq_add_zmod_two h.symm, add_comm]
      exact hZadd z hz z' hz'
    · have hw := hZadd z hz z' hz'
      have eid : z + (d + κ z) + (z' + (d + κ z')) = z + z' + (κ z + κ z') := by
        rw [add_add_add_comm, add_comm d (κ z), add_comm d (κ z'), add_add_add_right_zmod_two]
      have h0 : z + z' + κ (z + z') = 0 := by
        rw [map_add, ← eid, h, add_self_zmod_two]
      exact eq_of_add_eq_zero_of_two (hκ _ hw (eq_of_add_eq_zero_of_two h0).symm)
  refine card_le_connectedMatchingNumber_of_family Z
    (fun z => ({z, z + (d + κ z)} : Finset V))
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz z' hz' hzz => ?_) (fun z hz z' hz' hzz => ?_)
  · have h0 : (0 : V) ∈ Z := by
      have h := hZadd z hz z hz
      rwa [add_self_zmod_two] at h
    exact card_pair (ne_add_of_ne_zero (fun h => hdZ z hz (by rw [h]; exact h0)) z)
  · rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact hdS z hz⟩
  · obtain ⟨h2, h3, h4⟩ := hdisj z hz z' hz' hzz
    exact disjoint_pair_cross hzz h2 h3 h4
  · obtain ⟨h2, h3, h4⟩ := hdisj z hz z' hz' hzz
    have hw0 : z + z' ≠ 0 := fun h => hzz (eq_of_add_eq_zero_of_two h)
    exact (touch_twisted_iff κ hzz h2 h3 h4).2 (hC _ (hZadd z hz z' hz') hw0 z hz)

/-- At `κ = 0` the twisted test is `Z ∩ T_d = ∅`: the premise of the coset law
`card_le_cm_of_coset`. -/
theorem card_le_cm_of_coset_twisted [Finite V] {S Z : Finset V} {d : V}
    (hZadd : ∀ x ∈ Z, ∀ z ∈ Z, x + z ∈ Z) (hdS : d ∉ S) (hdZ : d ∉ Z)
    (hT : ∀ u ∈ Z, ¬ (u ∈ S ∧ u + d ∈ S)) :
    Z.card ≤ connectedMatchingNumber (capGraph S) := by
  refine card_le_cm_of_twisted (d := d) 0 hZadd (fun z _ => ?_) (fun z _ => ?_)
    (fun w _ h => ?_) (fun w hw _ z _ h => hT w hw ⟨h.1.1, ?_⟩)
  · rw [AddMonoidHom.zero_apply, add_zero]
    exact hdZ
  · rw [AddMonoidHom.zero_apply, add_zero]
    exact hdS
  · rw [AddMonoidHom.zero_apply] at h
    exact h.symm
  · have h2 := h.2.1
    rwa [AddMonoidHom.zero_apply, add_zero] at h2

/-- Rank-one twist on four sections: `K` closed under `+`, `ℓ ∈ K`, `c, d, c + d ∉ K`; the
blocks `K` and `c + K` with the directions `d` and `d + ℓ`. With `d, d + ℓ ∉ S`, no
`u ∈ K ∩ S` with `u + d ∈ S` or `u + d + ℓ ∈ S`, and no `u ∈ K` with `u + c`, `u + c + ℓ`,
`u + c + d`, `u + c + d + ℓ` all in `S`, they give `2 |K| ≤ cm (capGraph S)`. -/
theorem two_mul_card_le_cm_of_twist [Finite V] {S K : Finset V} {c d ℓ : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hℓ : ℓ ∈ K) (hc : c ∉ K) (hd : d ∉ K)
    (hcd : c + d ∉ K) (hdS : d ∉ S) (hdℓS : d + ℓ ∉ S)
    (hT : ∀ u ∈ K, u ∈ S → u + d ∉ S ∧ u + d + ℓ ∉ S)
    (hP : ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + ℓ ∈ S ∧ u + c + d ∈ S ∧ u + c + d + ℓ ∈ S)) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hsh : ∀ x : V, x + ℓ ∈ K → x ∈ K := fun x h => by
    have h' := hKadd _ h ℓ hℓ
    rwa [add_assoc, add_self_zmod_two, add_zero] at h'
  have E1 : ∀ x : V, x + d + (d + ℓ) = x + ℓ := fun x => by
    rw [add_assoc, ← add_assoc d d ℓ, add_self_zmod_two, zero_add]
  have E2 : ∀ x : V, x + (d + ℓ) + d = x + ℓ := fun x => by
    rw [add_right_comm, E1]
  have key : ∑ _a ∈ (univ : Finset Bool), K.card ≤ connectedMatchingNumber (capGraph S) := by
    refine sum_card_le_cm_of_mixed (S := S) (I := (univ : Finset Bool)) (K := fun _ => K)
      (L := fun _ _ => K) (d := fun a => cond a (d + ℓ) d) (y := fun a => cond a c 0)
      (fun _ _ => hKadd) ?_ ?_ ?_ (fun _ _ _ _ _ => hKadd)
      (fun _ _ _ _ _ => ⟨subset_rfl, subset_rfl⟩) ?_ ?_
    · intro a _
      cases a
      · exact hdS
      · exact hdℓS
    · intro a _
      cases a
      · exact hd
      · exact fun h => hd (hsh d h)
    · intro a _ u hu hS
      cases a
      · exact (hT u hu hS.1).1 hS.2
      · have h2 := hS.2
        simp only [cond_true] at h2
        exact (hT u hu hS.1).2 (by rw [← add_assoc] at h2; exact h2)
    · intro a _ b _ hab
      cases a <;> cases b
      · exact absurd rfl hab
      · simp only [cond_true, cond_false, zero_add]
        exact ⟨hc, hcd, fun h => hcd (hsh _ (by rwa [← add_assoc] at h)),
          fun h => hc (hsh c (by rwa [E1] at h))⟩
      · simp only [cond_true, cond_false, add_zero]
        exact ⟨hc, fun h => hcd (hsh _ (by rwa [← add_assoc] at h)), hcd,
          fun h => hc (hsh c (by rwa [E2] at h))⟩
      · exact absurd rfl hab
    · intro a _ b _ hab w hw
      cases a <;> cases b
      · exact absurd rfl hab
      · simp only [cond_true, cond_false, zero_add]
        rintro ⟨h1, h2, h3, h4⟩
        exact hP w hw ⟨h1, by rwa [E1] at h4, h2, by rwa [← add_assoc] at h3⟩
      · simp only [cond_true, cond_false, add_zero]
        rintro ⟨h1, h2, h3, h4⟩
        exact hP w hw ⟨h1, by rwa [E2] at h4, h3, by rwa [← add_assoc] at h2⟩
      · exact absurd rfl hab
  rw [sum_const, card_univ, Fintype.card_bool, smul_eq_mul] at key
  exact key

/-- A set with `8 cm < |V|` fails the twisted test on every twisted family with
`|V| ≤ 8 |Z|`: some `w ∈ Z \ {0}` and `z ∈ Z` have `w, w + d + κ z ∈ T_(κ w)`. -/
theorem exists_twisted_conflict_of_lt [Fintype V] {S Z : Finset V} {d : V}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) (κ : V →+ V)
    (hZadd : ∀ x ∈ Z, ∀ z ∈ Z, x + z ∈ Z) (hdZ : ∀ z ∈ Z, d + κ z ∉ Z)
    (hdS : ∀ z ∈ Z, d + κ z ∉ S) (hκ : ∀ w ∈ Z, κ w = w → w = 0)
    (hZ : Fintype.card V ≤ 8 * Z.card) :
    ∃ w ∈ Z, w ≠ 0 ∧ ∃ z ∈ Z, (w ∈ S ∧ w + κ w ∈ S) ∧
      (w + d + κ z ∈ S ∧ w + d + κ z + κ w ∈ S) := by
  by_contra hcon
  have h := card_le_cm_of_twisted κ hZadd hdZ hdS hκ
    (fun w hw hw0 z hz hwz => hcon ⟨w, hw, hw0, z, hz, hwz⟩)
  omega

/-- A set with `8 cm < |V|` fails the rank-one test on every `K` with `|V| ≤ 16 |K|`: some
`u ∈ K ∩ S` has `u + d ∈ S` or `u + d + ℓ ∈ S`, or some `u ∈ K` has `u + c`, `u + c + ℓ`,
`u + c + d`, `u + c + d + ℓ` all in `S`. -/
theorem exists_twist_conflict_of_lt [Fintype V] {S K : Finset V} {c d ℓ : V}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hℓ : ℓ ∈ K) (hc : c ∉ K) (hd : d ∉ K)
    (hcd : c + d ∉ K) (hdS : d ∉ S) (hdℓS : d + ℓ ∉ S) (hK : Fintype.card V ≤ 16 * K.card) :
    (∃ u ∈ K, u ∈ S ∧ (u + d ∈ S ∨ u + d + ℓ ∈ S)) ∨
      ∃ u ∈ K, u + c ∈ S ∧ u + c + ℓ ∈ S ∧ u + c + d ∈ S ∧ u + c + d + ℓ ∈ S := by
  by_contra hcon
  rw [not_or] at hcon
  have h := two_mul_card_le_cm_of_twist hKadd hℓ hc hd hcd hdS hdℓS
    (fun u hu huS => ⟨fun h => hcon.1 ⟨u, hu, huS, Or.inl h⟩,
      fun h => hcon.1 ⟨u, hu, huS, Or.inr h⟩⟩)
    (fun u hu h => hcon.2 ⟨u, hu, h⟩)
  omega

end Twisted

section Ovoid

/-- The space `(ZMod 2)⁴`. -/
abbrev FourSpace := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- The five points of an elliptic quadric of `PG(3, 2)`:
`e₁ + e₂, e₃, e₁ + e₃, e₃ + e₄, e₂ + e₃ + e₄`. -/
def ovoidFour : Finset FourSpace :=
  {(1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 1, 1), (0, 1, 1, 1)}

/-- The subgroup `⟨e₁, e₂⟩` of `(ZMod 2)⁴`. -/
def planeFour : Finset FourSpace := {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)}

/-- `ovoidFour` is a cap (`decide` on the fixed set `ovoidFour`). -/
theorem ovoidFour_cap : ∀ x ∈ ovoidFour, ∀ y ∈ ovoidFour, x + y ∉ ovoidFour := by decide

/-- `ovoidFour` is complete (`decide` on the fixed set `ovoidFour`). -/
theorem ovoidFour_complete :
    ∀ x : FourSpace, x ≠ 0 → x ∈ ovoidFour ∨ ∃ a ∈ ovoidFour, ∃ b ∈ ovoidFour, a + b = x := by
  decide

/-- `ovoidFour` has no nonzero period (`decide` on the fixed set `ovoidFour`). -/
theorem ovoidFour_aperiodic :
    ∀ f : FourSpace, (∀ s ∈ ovoidFour, s + f ∈ ovoidFour) → f = 0 := by
  decide

/-- The number of points of `(ZMod 2)⁴`. -/
theorem card_fourSpace : Fintype.card FourSpace = 16 := by decide

/-- No straight coset family on a subgroup of index two: for every `K ∋ 0` closed under `+`
with `16 ≤ 2 |K|` and every `d ∉ ovoidFour ∪ K`, some `u ∈ K` has `u, u + d ∈ ovoidFour`
(`not_avoid_of_section_index` with the completeness of `ovoidFour`). -/
theorem not_coset_ovoidFour {K : Finset FourSpace} {d : FourSpace}
    (hK0 : (0 : FourSpace) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hK : 16 ≤ 2 * K.card)
    (hdS : d ∉ ovoidFour) (hdK : d ∉ K) : ¬ ∀ u ∈ K, ¬ (u ∈ ovoidFour ∧ u + d ∈ ovoidFour) := by
  refine not_avoid_of_section_index (m := 16) (M := 1) ?_ hK0 hKadd (by omega) hdS hdK
  intro H _ _ hH e _ he0 heS
  have hHu : H = univ := eq_univ_of_card H (by
    have h1 := card_le_univ H
    rw [card_fourSpace] at h1 ⊢
    omega)
  rcases ovoidFour_complete e he0 with h | ⟨a, ha, b, hb, hab⟩
  · exact absurd h heS
  · refine ⟨a, ha, by rw [hHu]; exact mem_univ a, ?_⟩
    rw [← hab, add_add_self_left]
    exact hb

/-- The rank-one twist `c = e₃`, `d = e₄`, `ℓ = e₁` on `⟨e₁, e₂⟩` gives a perfect touching
matching of `capGraph ovoidFour`: `|V| = 16 ≤ 2 cm`, while straight coset families have
`|Z| ≤ |V| / 4` (`not_coset_ovoidFour`). The premises are checked by `decide` on the fixed set
`ovoidFour`. -/
theorem eight_le_cm_ovoidFour : 8 ≤ connectedMatchingNumber (capGraph ovoidFour) := by
  have h := two_mul_card_le_cm_of_twist (S := ovoidFour) (K := planeFour)
    (c := (0, 0, 1, 0)) (d := (0, 0, 0, 1)) (ℓ := (1, 0, 0, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have h4 : planeFour.card = 4 := by decide
  omega

end Ovoid

end HadwigerAndPlane
