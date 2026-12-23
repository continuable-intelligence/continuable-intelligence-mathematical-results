import CayleyPGroupTimesTwo.CoherentLadder

set_option autoImplicit false

/-!
# The exchange-sum identity

Step "exchange law" of proof Y-Σ. Setting of
`CoherentLadder.lean`: `φ: G →* Q` with `ker φ` central, `s: Q → G` a section, labellings
`ℓ κ: Q → G`, a permutation `T` of `Q`.

* **`factorVolt_exchange`** (vertex form): for every permutation `T`,
  `factorVolt κ = factorVolt ℓ · Π_w cVolt w (κ w) · (cVolt (T w) (ℓ (T w)))⁻¹`.
  No relation between `κ`, `ℓ` and `T` is needed for the identity itself.
* `exchangeFactor` is the vertex factor of that product. Under the exchange relation
  `w φ(κ w) = T w φ(ℓ (T w))` (`T = f⁻¹ ∘ ρ_κ` when `f = succMap φ ℓ`, `ρ_κ = succMap φ κ`) it
  telescopes along every orbit of `T`: `prod_range_exchangeFactor`.
* `exchangeValue T κ ℓ w = walkProd (fun i => κ ((T ^ i) w) * (ℓ ((T ^ (i + 1)) w))⁻¹) n`,
  `n = minimalPeriod T w`: the ladder value of the ladder steps `(T ^ i) w` taken in `T`-order.
* **`prod_sameCycle_exchangeFactor`**: the product of the vertex factors over the `T`-cycle
  of `w` is `exchangeValue T κ ℓ w` (a fixed point `T w = w` is a cycle of length one, with value
  `κ w (ℓ w)⁻¹`).
* **`factorVolt_exchange_cycles`** (cycle-grouped form):
  `factorVolt κ = factorVolt ℓ · Π_{cycles C of T} Π_{w ∈ C} exchangeFactor w`, and each inner
  product is the ladder value of its cycle.
* **`exists_exchangeValue_ne_one`** (averaging, not enumeration): `factorVolt κ ≠ factorVolt ℓ`
  ⟹ some `T`-cycle has ladder value `≠ 1`.

Every statement is uniform in the groups, the labellings and the permutation;
no enumeration.
-/

namespace CayleyPGroupTimesTwo

section Exchange

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- **Exchange identity, vertex form.** For every permutation `T` of the quotient,
`factorVolt κ = factorVolt ℓ · Π_w cVolt w (κ w) · (cVolt (T w) (ℓ (T w)))⁻¹`. -/
theorem factorVolt_exchange [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G) (T : Equiv.Perm Q) :
    factorVolt φ s hs hker κ = factorVolt φ s hs hker ℓ *
      ∏ w, cVolt φ s hs hker w (κ w) * (cVolt φ s hs hker (T w) (ℓ (T w)))⁻¹ := by
  have hℓ : factorVolt φ s hs hker ℓ = ∏ w, cVolt φ s hs hker (T w) (ℓ (T w)) :=
    (Fintype.prod_equiv T (fun w => cVolt φ s hs hker (T w) (ℓ (T w)))
      (fun q => cVolt φ s hs hker q (ℓ q)) (fun _ => rfl)).symm
  rw [hℓ, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm, inv_mul_cancel_right]
  rfl

/-- The vertex factor of the exchange identity. -/
def exchangeFactor (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G) (T : Equiv.Perm Q) (w : Q) :
    Subgroup.center G :=
  cVolt φ s hs hker w (κ w) * (cVolt φ s hs hker (T w) (ℓ (T w)))⁻¹

/-- Under the exchange relation the vertex factor is `s w · κ w · (ℓ (T w))⁻¹ · (s (T w))⁻¹`. -/
theorem exchangeFactor_coe (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G) (T : Equiv.Perm Q)
    (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (w : Q) :
    (exchangeFactor φ s hs hker ℓ κ T w : G) = s w * κ w * (ℓ (T w))⁻¹ * (s (T w))⁻¹ := by
  rw [exchangeFactor, Subgroup.coe_mul, Subgroup.coe_inv, cVolt_coe, cVolt_coe, hT w]
  group

/-- The ladder value of the `T`-cycle through `w`, ladder steps in `T`-order. -/
noncomputable def exchangeValue (T : Equiv.Perm Q) (κ ℓ : Q → G) (w : Q) : G :=
  walkProd (fun i => κ ((T ^ i) w) * (ℓ ((T ^ (i + 1)) w))⁻¹) (Function.minimalPeriod T w)

/-- **Telescoping along an orbit of `T`.** -/
theorem prod_range_exchangeFactor (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G) (T : Equiv.Perm Q)
    (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (w : Q) (n : ℕ) :
    ((∏ i ∈ Finset.range n, exchangeFactor φ s hs hker ℓ κ T ((T ^ i) w) :
        Subgroup.center G) : G) =
      s w * walkProd (fun i => κ ((T ^ i) w) * (ℓ ((T ^ (i + 1)) w))⁻¹) n *
        (s ((T ^ n) w))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Subgroup.coe_mul, ih, exchangeFactor_coe φ s hs hker ℓ κ T hT,
      walkProd_succ, pow_succ' T n, Equiv.Perm.mul_apply]
    group

/-- An element whose conjugate is central is that central element. -/
theorem eq_of_conj_central {g z : G} (c : G) (hc : c ∈ Subgroup.center G)
    (h : c = g * z * g⁻¹) : z = c := by
  have h2 : z = g⁻¹ * c * g⁻¹⁻¹ := by rw [h]; group
  rw [h2, conj_central hc]

/-- The product of the vertex factors along one full period of the orbit of `w` is the ladder
value of the `T`-cycle of `w`. -/
theorem prod_period_exchangeFactor [Finite Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (w : Q) :
    ((∏ i ∈ Finset.range (Function.minimalPeriod T w),
        exchangeFactor φ s hs hker ℓ κ T ((T ^ i) w) : Subgroup.center G) : G) =
      exchangeValue T κ ℓ w := by
  have h := prod_range_exchangeFactor φ s hs hker ℓ κ T hT w (Function.minimalPeriod T w)
  rw [Equiv.Perm.coe_pow, Function.iterate_minimalPeriod] at h
  exact (eq_of_conj_central _ (SetLike.coe_mem _) h).symm

/-- The `T`-cycle of `w` is the image of `i ↦ (T ^ i) w` on `[0, minimalPeriod T w)`. -/
theorem filter_sameCycle_eq_image {α : Type} [Fintype α] [DecidableEq α] (T : Equiv.Perm α)
    (w : α) :
    Finset.univ.filter (fun y => T.SameCycle y w) =
      (Finset.range (Function.minimalPeriod T w)).image (fun i => (T ^ i) w) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.symm.exists_nat_pow_eq
    have hpos : 0 < Function.minimalPeriod T w :=
      Function.minimalPeriod_pos_of_mem_periodicPts (T.injective.mem_periodicPts w)
    refine ⟨i % Function.minimalPeriod T w, Nat.mod_lt _ hpos, ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]
  · rintro ⟨i, -, rfl⟩
    exact (Equiv.Perm.sameCycle_pow_left).2 (Equiv.Perm.SameCycle.refl T w)

/-- **The product of the vertex factors over the `T`-cycle of `w` is its ladder value.** -/
theorem prod_sameCycle_exchangeFactor [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (w : Q) :
    ((∏ y ∈ Finset.univ.filter (fun y => T.SameCycle y w),
        exchangeFactor φ s hs hker ℓ κ T y : Subgroup.center G) : G) =
      exchangeValue T κ ℓ w := by
  rw [filter_sameCycle_eq_image, Finset.prod_image (fun i hi j hj h => by
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hj) h)]
  exact prod_period_exchangeFactor φ s hs hker ℓ κ T hT w

open Classical in
/-- **Exchange identity, cycle-grouped form (F3).** The factor `factorVolt κ · (factorVolt ℓ)⁻¹`
is the product, over the cycles of `T`, of the products of the vertex factors on each cycle; by
`prod_sameCycle_exchangeFactor` each inner product is the ladder value of its cycle. -/
theorem factorVolt_exchange_cycles [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) :
    factorVolt φ s hs hker κ = factorVolt φ s hs hker ℓ *
      ∏ c ∈ Finset.univ.image (Quotient.mk (Equiv.Perm.SameCycle.setoid T)),
        ∏ y ∈ Finset.univ.filter (fun y => Quotient.mk (Equiv.Perm.SameCycle.setoid T) y = c),
          exchangeFactor φ s hs hker ℓ κ T y := by
  rw [factorVolt_exchange φ s hs hker ℓ κ T, ← Finset.prod_partition]
  rfl

/-- **Averaging (consequence of F3).** If the voltages of the two labellings differ, some cycle of
`T` has ladder value `≠ 1`. -/
theorem exists_exchangeValue_ne_one [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ κ : Q → G)
    (T : Equiv.Perm Q) (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w)))
    (hne : factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker ℓ) :
    ∃ w, exchangeValue T κ ℓ w ≠ 1 := by
  classical
  have hprod : ∏ w, exchangeFactor φ s hs hker ℓ κ T w ≠ 1 := by
    intro h1
    apply hne
    rw [factorVolt_exchange φ s hs hker ℓ κ T]
    change _ * ∏ w, exchangeFactor φ s hs hker ℓ κ T w = _
    rw [h1, mul_one]
  rw [Finset.prod_partition (R := Equiv.Perm.SameCycle.setoid T)] at hprod
  obtain ⟨c, hc, hne1⟩ := Finset.exists_ne_one_of_prod_ne_one hprod
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hc
  refine ⟨w, fun h => hne1 ?_⟩
  have hfil : Finset.univ.filter
      (fun y => Quotient.mk (Equiv.Perm.SameCycle.setoid T) y =
        Quotient.mk (Equiv.Perm.SameCycle.setoid T) w) =
      Finset.univ.filter (fun y => T.SameCycle y w) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.eq
  rw [hfil]
  apply Subtype.ext
  rw [prod_sameCycle_exchangeFactor φ s hs hker ℓ κ T hT w, h]
  rfl

end Exchange

end CayleyPGroupTimesTwo
