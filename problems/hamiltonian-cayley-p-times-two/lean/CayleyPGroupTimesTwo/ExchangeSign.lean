import CayleyPGroupTimesTwo.ExchangeJump

set_option autoImplicit false

/-!
# The sign law of a switch on one Hamiltonian cycle

Part (iii) of law of the proof, the necessity side of the
admissibility step (A)). A one-cycle successor map of a finite group (`IsOneCycle`) is, as a
permutation, a cycle whose support is the whole group; its sign is `-(-1) ^ |Q|`.

* `IsOneCycle.ne_self`, `IsOneCycle.isCycle`, `IsOneCycle.sign_eq`: a one-cycle map moves every
  point (when `2 ≤ |Q|`), is a cycle, and has sign `-(-1) ^ |Q|`.
* **`sign_switch_eq_one`**: two one-cycle permutations `e`, `e'` differ by an even permutation,
  `sign (e⁻¹ * e') = 1`.
* **`odd_minimalPeriod_of_switch`**: for the exchange permutation `T` of a one-cycle labelling `ℓ`
  and a reference labelling `κ` (`w φ(κ w) = T w φ(ℓ (T w))`), if the labelling switched to `κ`
  on the `T`-cycle of `w` (and `ℓ` elsewhere) is again one cycle, then `e⁻¹ * e' = T.cycleOf w`,
  so the length `minimalPeriod T w` of that cycle is odd. The oddness of a carrying cycle is
  forced by the sign, not chosen.

Every statement is uniform in the groups and the labellings; no enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeSign

variable {Q : Type} [Group Q]

/-- A one-cycle map on at least two points moves every point. -/
theorem IsOneCycle.ne_self [Fintype Q] {f : Q → Q} (hf : IsOneCycle f)
    (hQ : 2 ≤ Fintype.card Q) (y : Q) : f y ≠ y := by
  intro h
  obtain ⟨s, hs, rfl⟩ := hf.exists_iterate y
  have h1 : f^[s + 1] 1 = f^[s] 1 := by
    rw [Function.iterate_succ_apply']
    exact h
  by_cases hlt : s + 1 < Fintype.card Q
  · have := hf.inj _ _ hlt hs h1
    omega
  · have hsn : s + 1 = Fintype.card Q := by omega
    rw [hsn, hf.close] at h1
    have := hf.inj 0 s (by omega) hs (by simpa using h1)
    omega

/-- A one-cycle permutation on at least two points is a cycle. -/
theorem IsOneCycle.isCycle [Fintype Q] (e : Equiv.Perm Q) (he : IsOneCycle (e : Q → Q))
    (hQ : 2 ≤ Fintype.card Q) : e.IsCycle := by
  refine ⟨1, he.ne_self hQ 1, fun y _ => ?_⟩
  obtain ⟨s, -, rfl⟩ := he.exists_iterate y
  rw [← Equiv.Perm.coe_pow]
  exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl e 1)

/-- The sign of a one-cycle permutation on at least two points. -/
theorem IsOneCycle.sign_eq [Fintype Q] [DecidableEq Q] (e : Equiv.Perm Q)
    (he : IsOneCycle (e : Q → Q)) (hQ : 2 ≤ Fintype.card Q) :
    Equiv.Perm.sign e = -(-1) ^ Fintype.card Q := by
  rw [(he.isCycle e hQ).sign]
  have hsupp : e.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun y => Equiv.Perm.mem_support.2 (he.ne_self hQ y))
  rw [hsupp, Finset.card_univ]

/-- **Sign law of a switch.** Two one-cycle permutations differ by an even permutation. -/
theorem sign_switch_eq_one [Fintype Q] [DecidableEq Q] (e e' : Equiv.Perm Q)
    (he : IsOneCycle (e : Q → Q)) (he' : IsOneCycle (e' : Q → Q)) :
    Equiv.Perm.sign (e⁻¹ * e') = 1 := by
  rcases Nat.lt_or_ge (Fintype.card Q) 2 with hQ | hQ
  · have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have h1 : e⁻¹ * e' = 1 := Equiv.ext (fun _ => Subsingleton.elim _ _)
    rw [h1, map_one]
  · rw [map_mul, Equiv.Perm.sign_inv, he.sign_eq e hQ, he'.sign_eq e' hQ]
    exact Int.units_mul_self _

/-- **A switch along one exchange cycle is one cycle only if that cycle has odd length.** -/
theorem odd_minimalPeriod_of_switch [Fintype Q] [DecidableEq Q] {G : Type} [Group G]
    (φ : G →* Q) (ℓ κ : Q → G) (T : Equiv.Perm Q) (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w)))
    (w : Q) (hcyc₀ : IsOneCycle (succMap φ ℓ))
    (hcyc : IsOneCycle (succMap φ (fun q => if T.SameCycle q w then κ q else ℓ q))) :
    Odd (Function.minimalPeriod T w) := by
  have hb₀ : Function.Bijective (succMap φ ℓ) :=
    Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 hcyc₀.surjective)
  have hb : Function.Bijective (succMap φ (fun q => if T.SameCycle q w then κ q else ℓ q)) :=
    Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 hcyc.surjective)
  set e := Equiv.ofBijective _ hb₀ with he
  set e' := Equiv.ofBijective _ hb with he'
  have key : e⁻¹ * e' = T.cycleOf w := by
    ext q
    apply e.injective
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.Perm.cycleOf_apply]
    by_cases h : T.SameCycle w q
    · simp only [he, he', Equiv.ofBijective_apply, succMap, h.symm, if_true, h]
      exact hT q
    · have h' : ¬ T.SameCycle q w := fun h2 => h h2.symm
      simp only [he, he', Equiv.ofBijective_apply, succMap, h', if_false, h]
  have hsign := sign_switch_eq_one e e' hcyc₀ hcyc
  rw [key] at hsign
  by_cases hw : T w = w
  · rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 hw]
    exact odd_one
  · have hsupp : (T.cycleOf w).support = Finset.univ.filter (fun y => T.SameCycle y w) := by
      ext y
      simp only [Equiv.Perm.mem_support_cycleOf_iff, Equiv.Perm.mem_support.2 hw, and_true,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    have hcard : (T.cycleOf w).support.card = Function.minimalPeriod T w := by
      rw [hsupp, filter_sameCycle_eq_image, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj h
      simp only [Equiv.Perm.coe_pow] at h
      exact Function.iterate_injOn_Iio_minimalPeriod
        (Set.mem_Iio.2 (Finset.mem_range.1 (Finset.mem_coe.1 hi)))
        (Set.mem_Iio.2 (Finset.mem_range.1 (Finset.mem_coe.1 hj))) h
    rw [(T.isCycle_cycleOf hw).sign, hcard] at hsign
    by_contra hodd
    rw [(Nat.not_odd_iff_even.1 hodd).neg_one_pow] at hsign
    have hv := congrArg Units.val hsign
    simp at hv

end ExchangeSign

end CayleyPGroupTimesTwo
