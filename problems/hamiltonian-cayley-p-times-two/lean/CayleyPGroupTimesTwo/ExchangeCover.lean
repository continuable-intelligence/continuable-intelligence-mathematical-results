import CayleyPGroupTimesTwo.ExchangeOrbit

set_option autoImplicit false

/-!
# The cover law for the selection of a switch set

Setting of `Exchange.lean` and
`ExchangeSet.lean`: `exchangeFactor` the vertex factors of the exchange permutation `T`,
`Π_{w ∈ Q} exchangeFactor w = factorVolt κ · (factorVolt ℓ)⁻¹` (`factorVolt_exchange`).

* **`exists_ne_one_of_cover`**: a family `𝒰` of sets and integers `c` covering every point with
  the same net multiplicity `λ`, and `(Π_{w ∈ Q} exchangeFactor w) ^ λ ≠ 1` ⟹ some `U ∈ 𝒰` has
  `Π_{w ∈ U} exchangeFactor w ≠ 1` (averaging over an integer cover; no case is tried).
* **`hasHamiltonianCycle_of_cover`**: if every `U ∈ 𝒰` is closed under `T` with one-cycle switch,
  the cover gives a Hamiltonian cycle of `mulCayley S`. The cover condition involves only the maps
  `succMap φ ℓ`, `T` and the sets: the selection of `U` is reduced to a statement without values.

Uniform in the groups, the labellings, the family and the coefficients; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeCover

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- A power with a sum exponent in a commutative group. -/
theorem zpow_finset_sum {M ι : Type} [CommGroup M] (a : M) (s : Finset ι) (k : ι → ℤ) :
    a ^ (∑ i ∈ s, k i) = ∏ i ∈ s, a ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- **Averaging over an integer cover.** -/
theorem exists_ne_one_of_cover [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G) (T : Equiv.Perm Q)
    (𝒰 : Finset (Finset Q)) (c : Finset Q → ℤ) (mult : ℤ)
    (hcov : ∀ w, ∑ U ∈ 𝒰, (if w ∈ U then c U else 0) = mult)
    (htot : (∏ w, exchangeFactor φ s hs hker ℓ κ T w) ^ mult ≠ 1) :
    ∃ U ∈ 𝒰, ∏ w ∈ U, exchangeFactor φ s hs hker ℓ κ T w ≠ 1 := by
  classical
  by_contra h
  push Not at h
  apply htot
  set e := exchangeFactor φ s hs hker ℓ κ T with he
  have key : (∏ w, e w) ^ mult = ∏ U ∈ 𝒰, (∏ w ∈ U, e w) ^ c U := by
    have h1 : ∀ U : Finset Q, (∏ w ∈ U, e w) ^ c U =
        ∏ w, e w ^ (if w ∈ U then c U else 0) := by
      intro U
      rw [← Finset.prod_zpow, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ U)]
      have hf : Finset.univ.filter (· ∈ U) = U := by ext; simp
      rw [hf]
      have h2 : ∏ w ∈ Finset.univ.filter (fun w => w ∉ U),
          e w ^ (if w ∈ U then c U else 0) = 1 :=
        Finset.prod_eq_one (fun w hw => by
          rw [Finset.mem_filter] at hw
          rw [if_neg hw.2, zpow_zero])
      rw [h2, mul_one]
      exact Finset.prod_congr rfl (fun w hw => by rw [if_pos hw])
    simp_rw [h1]
    rw [Finset.prod_comm, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [← zpow_finset_sum, hcov w]
  rw [key]
  exact Finset.prod_eq_one (fun U hU => by rw [h U hU, one_zpow])

/-- **Cover law.** An integer cover of `Q` by admissible switch sets with net multiplicity `λ`
and `(Π_{w ∈ Q} exchangeFactor w) ^ λ ≠ 1` gives a Hamiltonian cycle of `mulCayley S`. -/
theorem hasHamiltonianCycle_of_cover [Fintype G] [Fintype Q] [DecidableEq G] [DecidableEq Q]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ κ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q) (𝒰 : Finset (Finset Q))
    (h𝒰 : ∀ U ∈ 𝒰, (∀ x ∈ U, T x ∈ U) ∧ IsOneCycle (succMap φ (switchLabel U κ ℓ)))
    (c : Finset Q → ℤ) (mult : ℤ) (hcov : ∀ w, ∑ U ∈ 𝒰, (if w ∈ U then c U else 0) = mult)
    (htot : (∏ w, exchangeFactor φ s hs hker ℓ κ T w) ^ mult ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨U, hU, hZ⟩ := exists_ne_one_of_cover φ s hs hker ℓ κ T 𝒰 c mult hcov htot
  exact hasHamiltonianCycle_of_exchange_set φ hφ hker hp S s hs ℓ κ hℓ hκ hcyc₀ T U
    (h𝒰 U hU).1 (h𝒰 U hU).2 hZ h3

end ExchangeCover

end CayleyPGroupTimesTwo
