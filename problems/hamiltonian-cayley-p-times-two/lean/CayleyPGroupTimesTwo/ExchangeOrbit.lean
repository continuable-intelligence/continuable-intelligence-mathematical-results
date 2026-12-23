import CayleyPGroupTimesTwo.ExchangeReturn

set_option autoImplicit false

/-!
# Closed-cycle obstruction for switches along reference orbits

The obstruction side of the selecting law.
Setting of `ExchangeSet.lean` and `ExchangeJump.lean`.

* `not_isOneCycle_of_mapsTo`: a map with a nonempty proper invariant finite set is not one cycle.
* **`not_isOneCycle_switchLabel_of_invariant`**: if `O ⊆ U` is nonempty, proper and invariant under
  `succMap φ κ`, the switch `switchLabel U κ ℓ` is not one cycle (on `O` it is `succMap φ κ`).
* `succMap_const_mem_orbitSet`, `succMap_revLabel_mem_orbitSet`: every coset `y ⟨φ a⟩` is invariant
  under both reference 2-factors of a label `a` (`fun _ => a` and `revLabel φ a x₀`).
* **`exists_not_mem_of_isOneCycle_const`**, **`exists_not_mem_of_isOneCycle_rev`**: for either
  reference, a set `U` with one-cycle switch omits a point of every coset `y ⟨φ a⟩` that is not the
  whole group. So no `T`-closure of a reference orbit (and no union of `T`-cycles containing one) is
  an admissible switch set.

Every statement is uniform in the groups, the labellings and the sets; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeOrbit

variable {Q : Type}

/-- A map with a nonempty proper invariant set is not one cycle. -/
theorem not_isOneCycle_of_mapsTo [Group Q] [Fintype Q] {g : Q → Q}
    (O : Finset Q) (hO : ∀ q ∈ O, g q ∈ O) {q₁ q₂ : Q} (h₁ : q₁ ∈ O) (h₂ : q₂ ∉ O) :
    ¬ IsOneCycle g := by
  classical
  intro hg
  have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hg.surjective
  have himg : O.image g = O :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hO)
      (Finset.card_image_of_injective O hinj).ge
  have hc : ∀ q, q ∉ O → g q ∉ O := by
    intro q hq hgq
    rw [← himg] at hgq
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.1 hgq
    exact hq (hinj hxq ▸ hx)
  by_cases h1 : (1 : Q) ∈ O
  · have hall : ∀ k, g^[k] 1 ∈ O := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [Function.iterate_succ_apply']; exact hO _ ih
    obtain ⟨s, -, hs⟩ := hg.exists_iterate q₂
    exact h₂ (hs ▸ hall s)
  · have hall : ∀ k, g^[k] 1 ∉ O := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [Function.iterate_succ_apply']; exact hc _ ih
    obtain ⟨s, -, hs⟩ := hg.exists_iterate q₁
    exact hall s (hs ▸ h₁)

variable {G : Type} [Group G] [Group Q]

/-- **Closed-cycle obstruction.** A switch set containing a nonempty proper set invariant under
the reference successor map does not give one cycle. -/
theorem not_isOneCycle_switchLabel_of_invariant [Fintype Q] [DecidableEq Q] (φ : G →* Q)
    (ℓ κ : Q → G) (U O : Finset Q) (hOU : O ⊆ U) (hO : ∀ q ∈ O, succMap φ κ q ∈ O) {q₁ q₂ : Q}
    (h₁ : q₁ ∈ O) (h₂ : q₂ ∉ O) : ¬ IsOneCycle (succMap φ (switchLabel U κ ℓ)) := by
  refine not_isOneCycle_of_mapsTo O (fun q hq => ?_) h₁ h₂
  have hq' : succMap φ (switchLabel U κ ℓ) q = succMap φ κ q := by
    simp only [succMap, switchLabel, hOU hq, if_true]
  rw [hq']
  exact hO q hq

/-- Every coset `y ⟨φ a⟩` is invariant under the orbit 2-factor of `a`. -/
theorem succMap_const_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (y q : Q)
    (hq : q ∈ orbitSet φ a y) : succMap φ (fun _ => a) q ∈ orbitSet φ a y := by
  have h := (mul_mem_orbitSet_iff φ a y q 1).2 hq
  rwa [zpow_one] at h

/-- Every coset `y ⟨φ a⟩` is invariant under the orbit 2-factor of `a` with one orbit reversed. -/
theorem succMap_revLabel_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (x₀ y q : Q) (hq : q ∈ orbitSet φ a y) :
    succMap φ (revLabel φ a x₀) q ∈ orbitSet φ a y := by
  unfold succMap revLabel
  split_ifs
  · have h := (mul_mem_orbitSet_iff φ a y q (-1)).2 hq
    rwa [zpow_neg_one, ← map_inv] at h
  · exact succMap_const_mem_orbitSet φ a y q hq

theorem self_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (y : Q) :
    y ∈ orbitSet φ a y := by
  rw [mem_orbitSet, inv_mul_cancel]
  exact Subgroup.one_mem _

/-- **An admissible switch set omits a point of every orbit** (reference `fun _ => a`). -/
theorem exists_not_mem_of_isOneCycle_const [Fintype Q] [DecidableEq Q] (φ : G →* Q)
    (ℓ : Q → G) (a : G) (U : Finset Q)
    (hcyc : IsOneCycle (succMap φ (switchLabel U (fun _ => a) ℓ)))
    (y q₂ : Q) (h₂ : q₂ ∉ orbitSet φ a y) : ∃ q ∈ orbitSet φ a y, q ∉ U := by
  by_contra h
  push Not at h
  exact not_isOneCycle_switchLabel_of_invariant φ ℓ (fun _ => a) U (orbitSet φ a y) h
    (succMap_const_mem_orbitSet φ a y) (self_mem_orbitSet φ a y) h₂ hcyc

/-- **An admissible switch set omits a point of every orbit** (reference `revLabel φ a x₀`). -/
theorem exists_not_mem_of_isOneCycle_rev [Fintype Q] [DecidableEq Q] (φ : G →* Q)
    (ℓ : Q → G) (a : G) (x₀ : Q) (U : Finset Q)
    (hcyc : IsOneCycle (succMap φ (switchLabel U (revLabel φ a x₀) ℓ)))
    (y q₂ : Q) (h₂ : q₂ ∉ orbitSet φ a y) : ∃ q ∈ orbitSet φ a y, q ∉ U := by
  by_contra h
  push Not at h
  exact not_isOneCycle_switchLabel_of_invariant φ ℓ (revLabel φ a x₀) U (orbitSet φ a y) h
    (succMap_revLabel_mem_orbitSet φ a x₀ y) (self_mem_orbitSet φ a y) h₂ hcyc

end ExchangeOrbit

end CayleyPGroupTimesTwo
