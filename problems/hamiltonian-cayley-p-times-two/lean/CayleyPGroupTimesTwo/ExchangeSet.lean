import CayleyPGroupTimesTwo.ExchangeSign

set_option autoImplicit false

/-!
# Switches along closed sets of exchange cycles (parts (i), (ii) of law)

Step (A) of the proof. Setting of `Exchange.lean`: `φ: G →* Q` with
`ker φ` central, `s: Q → G` a section, labellings `ℓ κ: Q → G`, a permutation `T` of `Q`.

* `switchLabel U κ ℓ` is `κ` on the finite set `U` and `ℓ` off `U`. When `T` is the exchange
  permutation (`w φ(κ w) = T w φ(ℓ (T w))`) and `U` is closed under `T`, its successor map is
  `succMap φ ℓ ∘ T_U` (`T` on `U`, the identity off `U`).
* `prod_exchangeFactor_of_closed`, **`factorVolt_switchLabel`** (part (i)): for `U` closed
  under `T`, `factorVolt (switchLabel U κ ℓ) = factorVolt ℓ · Π_{w ∈ U} exchangeFactor w`.
* **`hasHamiltonianCycle_of_exchange_set`** (part (ii)): `ℓ` one cycle, `U` closed under `T`,
  `switchLabel U κ ℓ` one cycle and `Π_{w ∈ U} exchangeFactor w ≠ 1` ⟹
  `HasHamiltonianCycle (mulCayley S)`.
  No hypothesis on the cyclic order of the points of `U` on the cycle of `ℓ` and none on the
  lengths of the `T`-cycles in `U`.
* **`hasHamiltonianCycle_of_switch_cycle`**: the case of one `T`-cycle: exchange relation,
  `exchangeValue T κ ℓ w ≠ 1`, and the labelling switched on the `T`-cycle of `w` one cycle ⟹
  `HasHamiltonianCycle (mulCayley S)`. It contains `hasHamiltonianCycle_of_exchange_cycle` (winding
  once) and every other one-cycle order; its length is odd by `odd_minimalPeriod_of_switch`.

Every statement is uniform in the groups, the labellings and the sets; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeSet

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- The labelling switched to `κ` on `U` and kept `ℓ` off `U`. -/
def switchLabel [DecidableEq Q] (U : Finset Q) (κ ℓ : Q → G) (q : Q) : G :=
  if q ∈ U then κ q else ℓ q

/-- On a set closed under `T` the exchange factors multiply to the voltage changes. -/
theorem prod_exchangeFactor_of_closed (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (U : Finset Q) (hU : ∀ w ∈ U, T w ∈ U) :
    ∏ w ∈ U, exchangeFactor φ s hs hker ℓ κ T w =
      ∏ w ∈ U, cVolt φ s hs hker w (κ w) * (cVolt φ s hs hker w (ℓ w))⁻¹ := by
  classical
  have himg : U.image T = U :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hU)
      (Finset.card_image_of_injective U T.injective).ge
  have hre : ∏ w ∈ U, cVolt φ s hs hker (T w) (ℓ (T w)) =
      ∏ w ∈ U, cVolt φ s hs hker w (ℓ w) := by
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun x _ y _ h => T.injective h)]
  simp only [exchangeFactor, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hre]

/-- **Voltage of a switch along a closed set** (part (i) of law). -/
theorem factorVolt_switchLabel [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (U : Finset Q) (hU : ∀ w ∈ U, T w ∈ U) :
    factorVolt φ s hs hker (switchLabel U κ ℓ) =
      factorVolt φ s hs hker ℓ * ∏ w ∈ U, exchangeFactor φ s hs hker ℓ κ T w := by
  rw [factorVolt_update φ s hs hker ℓ (switchLabel U κ ℓ) U
      (fun q hq => by simp only [switchLabel, hq, if_false]),
    prod_exchangeFactor_of_closed φ s hs hker ℓ κ T U hU]
  congr 1
  refine Finset.prod_congr rfl (fun q hq => ?_)
  simp only [switchLabel, hq, if_true]

/-- **A one-cycle switch along a closed set of exchange cycles lifts** (part (ii) of law). -/
theorem hasHamiltonianCycle_of_exchange_set [Fintype G] [Fintype Q] [DecidableEq G]
    [DecidableEq Q] (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ κ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q) (U : Finset Q)
    (hU : ∀ w ∈ U, T w ∈ U) (hcyc : IsOneCycle (succMap φ (switchLabel U κ ℓ)))
    (hZ : ∏ w ∈ U, exchangeFactor φ s hs hker ℓ κ T w ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hν : factorVolt φ s hs hker ℓ = 1
  · refine hasHamiltonianCycle_of_oneCycle φ hφ hker hp S s hs (switchLabel U κ ℓ)
      (fun q => ?_) hcyc ?_ h3
    · unfold switchLabel
      split_ifs
      · exact hκ q
      · exact hℓ q
    · rw [factorVolt_switchLabel φ s hs hker ℓ κ T U hU, hν, one_mul]
      exact hZ
  · exact hasHamiltonianCycle_of_oneCycle φ hφ hker hp S s hs ℓ hℓ hcyc₀ hν h3

/-- **A one-cycle switch along one exchange cycle of value `≠ 1` lifts**, in any cyclic order. -/
theorem hasHamiltonianCycle_of_switch_cycle [Fintype G] [Fintype Q] [DecidableEq G]
    [DecidableEq Q] (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (ℓ κ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q)
    (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (w : Q) (hZ : exchangeValue T κ ℓ w ≠ 1)
    (hcyc : IsOneCycle (succMap φ (fun q => if T.SameCycle q w then κ q else ℓ q)))
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  have hs : ∀ q, φ (Function.surjInv hφ q) = q := Function.surjInv_eq hφ
  have hU : ∀ y ∈ Finset.univ.filter (fun y => T.SameCycle y w),
      T y ∈ Finset.univ.filter (fun y => T.SameCycle y w) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact Equiv.Perm.sameCycle_apply_left.2 hy
  have hsw : switchLabel (Finset.univ.filter (fun y => T.SameCycle y w)) κ ℓ =
      fun q => if T.SameCycle q w then κ q else ℓ q := by
    funext q
    simp only [switchLabel, Finset.mem_filter, Finset.mem_univ, true_and]
  refine hasHamiltonianCycle_of_exchange_set φ hφ hker hp S (Function.surjInv hφ) hs ℓ κ hℓ hκ
    hcyc₀ T _ hU (by rw [hsw]; exact hcyc) ?_ h3
  intro h1
  apply hZ
  rw [← prod_sameCycle_exchangeFactor φ (Function.surjInv hφ) hs hker ℓ κ T hT w, h1]
  rfl

end ExchangeSet

end CayleyPGroupTimesTwo
