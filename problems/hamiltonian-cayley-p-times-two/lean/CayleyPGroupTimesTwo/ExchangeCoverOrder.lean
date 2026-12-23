import CayleyPGroupTimesTwo.ExchangeCover

set_option autoImplicit false

/-!
# The order of the total exchange factor

The short step before the cover.
Setting of `Exchange.lean` and `ExchangeCover.lean`: `φ: G →* Q` with central kernel, a
section `s`, labellings `ℓ`, `κ`, a permutation `T` of `Q`, and the vertex factors
`exchangeFactor`, whose product over `Q` is `factorVolt κ · (factorVolt ℓ)⁻¹`
(`factorVolt_exchange`).

* **`prod_exchangeFactor_mem_ker`**: the total factor lies in `ker φ` (every edge voltage does).
* **`orderOf_prod_exchangeFactor`**: if `|ker φ|` is a prime `p` and
  `factorVolt κ ≠ factorVolt ℓ`, the total factor has order exactly `p`.
* **`prod_exchangeFactor_zpow_ne_one`**: hence its `λ`-th power is `≠ 1` for every integer `λ`
  with `p ∤ λ`.
* **`hasHamiltonianCycle_of_cover_prime`**: the cover law `hasHamiltonianCycle_of_cover` with its
  value hypothesis replaced by `factorVolt κ ≠ factorVolt ℓ` (the output of (E)) and `p ∤ λ`: the
  cover condition is now a statement on the maps `succMap φ ℓ`, `T`, the sets and the
  integers alone.

Uniform in the groups, the labellings, the family and the coefficients; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeCoverOrder

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- Every vertex factor lies in the kernel of `φ`. -/
theorem exchangeFactor_mem_ker (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G) (T : Equiv.Perm Q) (w : Q) :
    ((exchangeFactor φ s hs hker ℓ κ T w : Subgroup.center G) : G) ∈ φ.ker := by
  rw [exchangeFactor, Subgroup.coe_mul, Subgroup.coe_inv]
  exact φ.ker.mul_mem (MonoidHom.mem_ker.2 (edgeVolt_map φ hs w (κ w)))
    (φ.ker.inv_mem (MonoidHom.mem_ker.2 (edgeVolt_map φ hs (T w) (ℓ (T w)))))

/-- The total exchange factor lies in the kernel of `φ`. -/
theorem prod_exchangeFactor_mem_ker [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) :
    ((∏ w, exchangeFactor φ s hs hker ℓ κ T w : Subgroup.center G) : G) ∈ φ.ker :=
  Finset.prod_induction _ (fun x : Subgroup.center G => (x : G) ∈ φ.ker)
    (fun a b ha hb => by rw [Subgroup.coe_mul]; exact φ.ker.mul_mem ha hb)
    (by rw [Subgroup.coe_one]; exact φ.ker.one_mem)
    (fun w _ => exchangeFactor_mem_ker φ s hs hker ℓ κ T w)

/-- Different voltages give a nontrivial total exchange factor. -/
theorem prod_exchangeFactor_ne_one [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hne : factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker ℓ) :
    ∏ w, exchangeFactor φ s hs hker ℓ κ T w ≠ 1 := by
  intro h1
  apply hne
  rw [factorVolt_exchange φ s hs hker ℓ κ T]
  change _ * ∏ w, exchangeFactor φ s hs hker ℓ κ T w = _
  rw [h1, mul_one]

/-- **Order of the total exchange factor.** With `|ker φ|` prime and different voltages, the
total factor has order `|ker φ|`. -/
theorem orderOf_prod_exchangeFactor [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hp : (Nat.card φ.ker).Prime)
    (hne : factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker ℓ) :
    orderOf (∏ w, exchangeFactor φ s hs hker ℓ κ T w) = Nat.card φ.ker := by
  set z := ∏ w, exchangeFactor φ s hs hker ℓ κ T w with hz
  have hmem : (z : G) ∈ φ.ker := prod_exchangeFactor_mem_ker φ s hs hker ℓ κ T
  have hz1 : z ≠ 1 := prod_exchangeFactor_ne_one φ s hs hker ℓ κ T hne
  have hord : orderOf z = orderOf (⟨(z : G), hmem⟩ : φ.ker) :=
    (Subgroup.orderOf_coe z).symm.trans (Subgroup.orderOf_mk (z : G) hmem).symm
  rw [hord]
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard (⟨(z : G), hmem⟩ : φ.ker)) with h | h
  · have h1 : (z : G) = 1 := congrArg Subtype.val (orderOf_eq_one_iff.1 h)
    exact (hz1 (Subtype.ext h1)).elim
  · exact h

/-- **Powers of the total exchange factor.** With `|ker φ| = p` prime, different voltages and
`p ∤ λ`, the `λ`-th power of the total factor is `≠ 1`. -/
theorem prod_exchangeFactor_zpow_ne_one [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hp : (Nat.card φ.ker).Prime)
    (hne : factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker ℓ) (mult : ℤ)
    (hm : ¬ (Nat.card φ.ker : ℤ) ∣ mult) :
    (∏ w, exchangeFactor φ s hs hker ℓ κ T w) ^ mult ≠ 1 := by
  rw [Ne, ← orderOf_dvd_iff_zpow_eq_one, orderOf_prod_exchangeFactor φ s hs hker ℓ κ T hp hne]
  exact hm

/-- **Cover law with the value hypothesis discharged.** An integer cover of `Q` by admissible
switch sets with net multiplicity `λ`, `|ker φ| ∤ λ`, and a reference `κ` of voltage different
from `factorVolt ℓ` give a Hamiltonian cycle of `mulCayley S`. -/
theorem hasHamiltonianCycle_of_cover_prime [Fintype G] [Fintype Q] [DecidableEq G]
    [DecidableEq Q] (φ : G →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (ℓ κ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S)
    (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q)
    (𝒰 : Finset (Finset Q))
    (h𝒰 : ∀ U ∈ 𝒰, (∀ x ∈ U, T x ∈ U) ∧ IsOneCycle (succMap φ (switchLabel U κ ℓ)))
    (c : Finset Q → ℤ) (mult : ℤ) (hcov : ∀ w, ∑ U ∈ 𝒰, (if w ∈ U then c U else 0) = mult)
    (hm : ¬ (Nat.card φ.ker : ℤ) ∣ mult)
    (hne : factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker ℓ) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) :=
  hasHamiltonianCycle_of_cover φ hφ hker hp S s hs ℓ κ hℓ hκ hcyc₀ T 𝒰 h𝒰 c mult hcov
    (prod_exchangeFactor_zpow_ne_one φ s hs hker ℓ κ T hp hne mult hm) h3

end ExchangeCoverOrder

end CayleyPGroupTimesTwo
