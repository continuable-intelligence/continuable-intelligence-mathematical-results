import CayleyPGroupTimesTwo.ExchangeSquare

set_option autoImplicit false

/-!
# The square switch as a reference 2-factor (law, parts (ii) and (iv))

Setting of `ExchangeSquare.lean`: labels
`a`, `b` with `⁅b, a⁆ ∈ ker φ` and `⁅b, a⁆ ≠ 1`, a point `q₀`, `x₀ = q₀ φ(b)`, `q₁ = q₀ φ(b) φ(a)`.

* `succMap_sqLabel`, **`bijective_succMap_sqLabel`** (part (ii)): the successor map of the square
  switch is that of `revLabel φ a x₀` composed with the transposition of `q₀` and `q₁`; so
  `sqLabel` is an oriented 2-factor.
* **`exists_factorVolt_ne_of_comm`** (part (iv)): for every central `c`, one of the two
  bijective labellings `revLabel φ a x₀`, `sqLabel φ a b q₀` has `factorVolt ≠ c`. No jump label and
  no parity of `|ker φ|` is used.
* **`exists_exchangeValue_ne_one_of_comm`**: for a one-cycle labelling `ℓ` of the quotient there
  are a reference labelling `κ` (labels `a`, `a⁻¹`, `b`, `b⁻¹`), the permutation `T` with the
  exchange relation and a `T`-cycle of ladder value `≠ 1`: the output of
  `exists_exchangeValue_ne_one_of_jump`, now without a jump label.

Every statement is uniform in the groups, the labels and the point; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeSquareRef

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative
open scoped commutatorElement

/-- The successor map of the square switch is a transposition followed by that of `revLabel`. -/
theorem succMap_sqLabel [Finite Q] [DecidableEq Q] (φ : G →* Q)
    (hker : φ.ker ≤ Subgroup.center G) (a b : G) (hc : ⁅b, a⁆ ∈ φ.ker) (hne : ⁅b, a⁆ ≠ 1)
    (q₀ : Q) :
    succMap φ (sqLabel φ a b q₀) =
      succMap φ (revLabel φ a (q₀ * φ b)) ∘ Equiv.swap q₀ (q₀ * φ b * φ a) := by
  have hcomm := map_mul_comm_of_commutatorElement_mem_ker φ hc
  have hq₁ := sq_mem_orbitSet φ a b q₀
  have hq₀ := sq_not_mem_orbitSet φ hker hne q₀
  have h01 : q₀ ≠ q₀ * φ b * φ a := by
    intro h
    apply hq₀
    have h' := hq₁
    rw [← h] at h'
    exact h'
  funext q
  simp only [Function.comp_apply, succMap]
  by_cases h1 : q = q₀ * φ b * φ a
  · rw [h1, Equiv.swap_apply_right, sqLabel, Function.update_self, revLabel, if_neg hq₀, map_inv,
      mul_assoc q₀ (φ b), hcomm]
    group
  · by_cases h0 : q = q₀
    · rw [h0, Equiv.swap_apply_left, sqLabel, Function.update_of_ne h01, Function.update_self,
        revLabel, if_pos hq₁, map_inv]
      group
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, sqLabel_apply_ne φ a b q₀ q h0 h1]

/-- **The square switch is an oriented 2-factor.** -/
theorem bijective_succMap_sqLabel [Finite Q] [DecidableEq Q] (φ : G →* Q)
    (hker : φ.ker ≤ Subgroup.center G) (a b : G) (hc : ⁅b, a⁆ ∈ φ.ker) (hne : ⁅b, a⁆ ≠ 1)
    (q₀ : Q) : Function.Bijective (succMap φ (sqLabel φ a b q₀)) := by
  rw [succMap_sqLabel φ hker a b hc hne q₀]
  exact (bijective_succMap_revLabel φ a _).comp (Equiv.swap _ _).bijective

/-- **: a commuting pair with a nontrivial commutator gives a reference 2-factor with a
prescribed voltage avoided.** -/
theorem exists_factorVolt_ne_of_comm [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a b : G)
    (hc : ⁅b, a⁆ ∈ φ.ker) (hne : ⁅b, a⁆ ≠ 1) (q₀ : Q) (c : Subgroup.center G) :
    factorVolt φ s hs hker (revLabel φ a (q₀ * φ b)) ≠ c ∨
      factorVolt φ s hs hker (sqLabel φ a b q₀) ≠ c := by
  obtain ⟨e, he, hfv⟩ := factorVolt_sqLabel φ s hs hker a b hc hne q₀
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [h1, h2, left_eq_mul] at hfv
  apply hne
  rw [← he, hfv, OneMemClass.coe_one]

/-- **The exchange step for a commuting pair.** For a one-cycle labelling `ℓ` of the quotient and
labels `a`, `b` with `⁅b, a⁆ ∈ ker φ`, `⁅b, a⁆ ≠ 1`, there are a reference labelling `κ` with
labels `a`, `a⁻¹`, `b`, `b⁻¹`, a permutation `T` with the exchange relation, and a `T`-cycle of
ladder value `≠ 1`. -/
theorem exists_exchangeValue_ne_one_of_comm [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G)
    (hcyc : IsOneCycle (succMap φ ℓ)) (a b : G) (hc : ⁅b, a⁆ ∈ φ.ker) (hne : ⁅b, a⁆ ≠ 1)
    (q₀ : Q) :
    ∃ κ : Q → G, (∀ q, κ q = a ∨ κ q = a⁻¹ ∨ κ q = b ∨ κ q = b⁻¹) ∧ ∃ T : Equiv.Perm Q,
      (∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) ∧ ∃ w, exchangeValue T κ ℓ w ≠ 1 := by
  classical
  have hf : Function.Bijective (succMap φ ℓ) :=
    Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 hcyc.surjective)
  rcases exists_factorVolt_ne_of_comm φ s hs hker a b hc hne q₀ (factorVolt φ s hs hker ℓ)
    with hne' | hne'
  · refine ⟨revLabel φ a (q₀ * φ b), fun q => ?_,
      exchangePerm φ ℓ _ hf (bijective_succMap_revLabel φ a _), exchangePerm_spec φ ℓ _ hf _, ?_⟩
    · unfold revLabel
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    exact exists_exchangeValue_ne_one φ s hs hker ℓ _ _ (exchangePerm_spec φ ℓ _ hf _) hne'
  · refine ⟨sqLabel φ a b q₀, fun q => ?_,
      exchangePerm φ ℓ _ hf (bijective_succMap_sqLabel φ hker a b hc hne q₀),
      exchangePerm_spec φ ℓ _ hf _, ?_⟩
    · simp only [sqLabel, Function.update_apply, revLabel]
      split_ifs <;> simp
    exact exists_exchangeValue_ne_one φ s hs hker ℓ _ _ (exchangePerm_spec φ ℓ _ hf _) hne'

end ExchangeSquareRef

end CayleyPGroupTimesTwo
