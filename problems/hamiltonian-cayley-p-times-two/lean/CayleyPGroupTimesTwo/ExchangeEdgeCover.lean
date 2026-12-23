import CayleyPGroupTimesTwo.ExchangeCoverOrder

set_option autoImplicit false

/-!
# The edge-cover law

Setting of `CoherentLadder.lean`:
`φ: G →* Q` with central kernel, a section `s`, labellings `Q → G` and their voltages
`factorVolt` (the product over `Q` of the edge voltages `cVolt q (λ q)`).

* **`prod_zpow_eq_of_count`**: a product of powers `Π_i F (y i) ^ c i` whose coefficients add up to
  `m` at the value `k` and to `0` at every other value is `F k ^ m` (grouping by value).
* **`factorVolt_zpow_eq_of_edgeCover`**: if the labelled-edge indicators satisfy
  `Σ_i c_i [λ_i q = x] = M [κ q = x]` for all `q`, `x`, then `Π_i V(λ_i) ^ c_i = V(κ) ^ M`.
* **`hasHamiltonianCycle_of_edgeCover`**: with one-cycle labellings `λ_i` (labels in
  `S ∪ S⁻¹`) and `V(κ) ^ M ≠ 1`, some `λ_i` lifts to a Hamiltonian cycle of `mulCayley S`.
* **`hasHamiltonianCycle_of_edgeCover_prime`**: the same with `V(κ) ≠ 1` and `|ker φ| ∤ M`.

The cover law of `ExchangeCover.lean` is the special case of the switched labellings
`switchLabel U κ ℓ`
together with `ℓ`; covers that use the switched labellings of several references are
further special cases.
The edge identity involves no exchange permutation and no fixed base labelling.

Uniform in the groups, the labellings, the family and the coefficients; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeEdgeCover

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- **Grouping a product of powers by value.** -/
theorem prod_zpow_eq_of_count {X M ι : Type} [CommGroup M] [DecidableEq X] (F : X → M)
    (I : Finset ι) (y : ι → X) (c : ι → ℤ) (k : X) (m : ℤ)
    (hcount : ∀ x, ∑ i ∈ I, (if y i = x then c i else 0) = if k = x then m else 0) :
    ∏ i ∈ I, F (y i) ^ c i = F k ^ m := by
  classical
  have hinner : ∀ x, ∏ i ∈ I with y i = x, F (y i) ^ c i = F x ^ (if k = x then m else 0) := by
    intro x
    rw [← hcount x, ← Finset.sum_filter, zpow_finset_sum]
    exact Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])
  rw [← Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem y hi)]
  simp_rw [hinner]
  by_cases hk : k ∈ I.image y
  · rw [Finset.prod_eq_single k (fun x _ hx => by rw [if_neg (Ne.symm hx), zpow_zero])
      (fun h => absurd hk h), if_pos rfl]
  · have hm : m = 0 := by
      have h := hcount k
      rw [if_pos rfl] at h
      rw [← h]
      refine Finset.sum_eq_zero (fun i hi => if_neg (fun h' => hk ?_))
      rw [← h']
      exact Finset.mem_image_of_mem y hi
    rw [hm, zpow_zero]
    refine Finset.prod_eq_one (fun x hx => ?_)
    have hkx : k ≠ x := fun h' => hk (by rw [h']; exact hx)
    rw [if_neg hkx, zpow_zero]

/-- **Edge-cover identity.** An integer combination of labellings whose labelled-edge indicators
add up to `M` times the indicator of `κ` has the voltage `V(κ) ^ M`. -/
theorem factorVolt_zpow_eq_of_edgeCover [Fintype Q] [DecidableEq G] {ι : Type} (φ : G →* Q)
    (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (I : Finset ι)
    (lab : ι → Q → G) (c : ι → ℤ) (κ : Q → G) (M : ℤ)
    (hcov : ∀ q x, ∑ i ∈ I, (if lab i q = x then c i else 0) = if κ q = x then M else 0) :
    ∏ i ∈ I, factorVolt φ s hs hker (lab i) ^ c i = factorVolt φ s hs hker κ ^ M := by
  unfold factorVolt
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun q _ =>
    prod_zpow_eq_of_count (cVolt φ s hs hker q) I (fun i => lab i q) c (κ q) M (hcov q))

/-- **Edge-cover law.** One-cycle labellings whose integer combination covers `M` times the edges
of `κ`, with `V(κ) ^ M ≠ 1`, give a Hamiltonian cycle of `mulCayley S`. -/
theorem hasHamiltonianCycle_of_edgeCover [Fintype G] [Fintype Q] [DecidableEq G] {ι : Type}
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (I : Finset ι) (lab : ι → Q → G) (hlab : ∀ i ∈ I, ∀ q, lab i q ∈ S ∨ (lab i q)⁻¹ ∈ S)
    (hcyc : ∀ i ∈ I, IsOneCycle (succMap φ (lab i))) (c : ι → ℤ) (κ : Q → G) (M : ℤ)
    (hcov : ∀ q x, ∑ i ∈ I, (if lab i q = x then c i else 0) = if κ q = x then M else 0)
    (hκ : factorVolt φ s hs hker κ ^ M ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  rw [← factorVolt_zpow_eq_of_edgeCover φ s hs hker I lab c κ M hcov] at hκ
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ I, factorVolt φ s hs hker (lab i) ≠ 1 := by
    by_contra h
    push Not at h
    exact hκ (Finset.prod_eq_one (fun i hi => by rw [h i hi, one_zpow]))
  exact hasHamiltonianCycle_of_oneCycle φ hφ hker hp S s hs (lab i) (hlab i hi) (hcyc i hi) hne h3

/-- The voltage of every labelling lies in the kernel of `φ`. -/
theorem factorVolt_mem_ker [Fintype Q] (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (κ : Q → G) :
    ((factorVolt φ s hs hker κ : Subgroup.center G) : G) ∈ φ.ker :=
  Finset.prod_induction _ (fun x : Subgroup.center G => (x : G) ∈ φ.ker)
    (fun a b ha hb => by rw [Subgroup.coe_mul]; exact φ.ker.mul_mem ha hb)
    (by rw [Subgroup.coe_one]; exact φ.ker.one_mem)
    (fun q _ => MonoidHom.mem_ker.2 (edgeVolt_map φ hs q (κ q)))

/-- A nontrivial central element in a kernel of prime order `p` has `z ^ M ≠ 1` when `p ∤ M`. -/
theorem zpow_ne_one_of_mem_ker (φ : G →* Q) (hp : (Nat.card φ.ker).Prime)
    (z : Subgroup.center G) (hmem : (z : G) ∈ φ.ker) (hz1 : z ≠ 1) (M : ℤ)
    (hM : ¬ (Nat.card φ.ker : ℤ) ∣ M) : z ^ M ≠ 1 := by
  have hord : orderOf z = orderOf (⟨(z : G), hmem⟩ : φ.ker) :=
    (Subgroup.orderOf_coe z).symm.trans (Subgroup.orderOf_mk (z : G) hmem).symm
  have hz : orderOf z = Nat.card φ.ker := by
    rw [hord]
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard (⟨(z : G), hmem⟩ : φ.ker)) with h | h
    · have h1 : (z : G) = 1 := congrArg Subtype.val (orderOf_eq_one_iff.1 h)
      exact (hz1 (Subtype.ext h1)).elim
    · exact h
  rw [Ne, ← orderOf_dvd_iff_zpow_eq_one, hz]
  exact hM

/-- **Edge-cover law, prime form.** `V(κ) ≠ 1` and `|ker φ| ∤ M` suffice. -/
theorem hasHamiltonianCycle_of_edgeCover_prime [Fintype G] [Fintype Q] [DecidableEq G]
    {ι : Type} (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (I : Finset ι) (lab : ι → Q → G) (hlab : ∀ i ∈ I, ∀ q, lab i q ∈ S ∨ (lab i q)⁻¹ ∈ S)
    (hcyc : ∀ i ∈ I, IsOneCycle (succMap φ (lab i))) (c : ι → ℤ) (κ : Q → G) (M : ℤ)
    (hcov : ∀ q x, ∑ i ∈ I, (if lab i q = x then c i else 0) = if κ q = x then M else 0)
    (hκ : factorVolt φ s hs hker κ ≠ 1) (hM : ¬ (Nat.card φ.ker : ℤ) ∣ M)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) :=
  hasHamiltonianCycle_of_edgeCover φ hφ hker hp S s hs I lab hlab hcyc c κ M hcov
    (zpow_ne_one_of_mem_ker φ hp _ (factorVolt_mem_ker φ s hs hker κ) hκ M hM) h3

end ExchangeEdgeCover

end CayleyPGroupTimesTwo
