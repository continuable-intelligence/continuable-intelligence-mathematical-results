import CayleyPGroupTimesTwo.ExchangeTransversal

set_option autoImplicit false

/-!
# The coefficient law of transversal switch sets (the transversal class of `JointCoverAt`)

Step on `r ≥ 2`, law. Setting of
`ExchangeTransversal.lean`: a multi-orbit reversal `κ_K = multiRevLabel φ a K`, a one-cycle
labelling `ℓ` and a permutation `T` with the exchange relation.

* `card_orbitSet`: a coset has `orderOf (φ a)` points.
* **`jointCoverAt_of_transversal`**: if every cycle of `T` meets every coset exactly once (the
  transversal class of `(ℓ, K)`), `V(κ_K) ≠ 1`, `a ∈ S ∪ S⁻¹` and the prime `|ker φ|` divides the
  order of `φ a`, then `JointCoverAt` holds at `ℓ`. The data are value-free: index set one coset
  `O`, for `i ∈ O` the switch set the complement of the `T`-cycle of `i`, reference `κ_K`
  (`O_i = ∅`), coefficient `1`, and `M = orderOf (φ a) - 1`; each point lies in exactly one of the
  cycles, so the net multiplicity is `M`, and `|ker φ| ∤ M`. The tension law enters only
  through the target `κ_K`. One-cycleness of each switch is the coset-return law.

Uniform in the groups, the labellings, the sets and the permutation; no
enumeration and no orbit count.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeTransversalCover

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- A coset `y ⟨φ a⟩` has `orderOf (φ a)` points. -/
theorem card_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (y : Q) :
    (orbitSet φ a y).card = orderOf (φ a) := by
  rw [orbitSet, Finset.card_image_of_injOn (fun i hi j hj h => pow_injOn_Iio_orderOf
    (Finset.mem_range.1 (Finset.mem_coe.1 hi)) (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    (mul_left_cancel h)), Finset.card_range]

/-- **Coefficient law on the transversal class.** -/
theorem jointCoverAt_of_transversal [Fintype Q] [DecidableEq Q] [DecidableEq G] (φ : G →* Q)
    (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (ℓ : Q → G) (hcyc : IsOneCycle (succMap φ ℓ)) (a : G)
    (ha : a ∈ S ∨ a⁻¹ ∈ S) (K : Finset Q) (T : Equiv.Perm Q)
    (hT : ∀ x, x * φ (multiRevLabel φ a K x) = T x * φ (ℓ (T x)))
    (hκ : factorVolt φ s hs hker (multiRevLabel φ a K) ≠ 1)
    (hpm : Nat.card φ.ker ∣ orderOf (φ a)) (y₀ : Q)
    (htr : ∀ v y, ∃! w, w ∈ orbitSet φ a y ∧ T.SameCycle v w) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  classical
  refine ⟨multiRevLabel φ a K, hκ, Q, orbitSet φ a y₀,
    fun i => Finset.univ \ Finset.univ.filter (T.SameCycle i), fun _ => ∅,
    fun _ => multiRevLabel φ a K, fun _ => 1, (orderOf (φ a) : ℤ) - 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ q
    change multiRevLabel φ a K q ∈ S ∨ (multiRevLabel φ a K q)⁻¹ ∈ S
    unfold multiRevLabel
    split_ifs
    · rw [inv_inv]
      exact ha.symm
    · exact ha
  · exact fun _ _ _ _ => rfl
  · intro i _
    refine isOneCycle_switch_transversal φ a K ℓ hcyc T hT _ (fun w hw => ?_) (fun y => ?_)
      (fun w hw w' hw' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact Equiv.Perm.sameCycle_apply_right.2 hw
    · obtain ⟨w, ⟨hwO, hwc⟩, huniq⟩ := htr i y
      refine ⟨w, ⟨by simpa using hwc, hwO⟩, fun w' hw' => huniq w' ⟨hw'.2, by simpa using hw'.1⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      exact hw.symm.trans hw'
  · intro q
    obtain ⟨w, ⟨hwO, hwc⟩, huniq⟩ := htr q y₀
    have hfilt : (orbitSet φ a y₀).filter (fun i => T.SameCycle i q) = {w} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hiO, hic⟩
        exact huniq i ⟨hiO, hic.symm⟩
      · rintro rfl
        exact ⟨hwO, hwc.symm⟩
    have hsplit : ∀ i, (if q ∈ Finset.univ \ Finset.univ.filter (T.SameCycle i) ∧
        q ∉ (∅ : Finset Q) then (1 : ℤ) else 0) = 1 - if T.SameCycle i q then 1 else 0 := by
      intro i
      by_cases h : T.SameCycle i q <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.sum_filter, hfilt, card_orbitSet]
    simp
  · intro q
    simp
  · intro q y
    simp
  · intro h
    have hm : (Nat.card φ.ker : ℤ) ∣ (orderOf (φ a) : ℤ) := Int.natCast_dvd_natCast.2 hpm
    have h1 : (Nat.card φ.ker : ℤ) ∣ 1 := by
      have := dvd_sub hm h
      simpa using this
    have h1' : Nat.card φ.ker ∣ 1 := Int.natCast_dvd_natCast.1 (by simpa using h1)
    exact hp.ne_one (Nat.dvd_one.1 h1')

end ExchangeTransversalCover

end CayleyPGroupTimesTwo
