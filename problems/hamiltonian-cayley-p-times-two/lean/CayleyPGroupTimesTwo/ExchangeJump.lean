import CayleyPGroupTimesTwo.Exchange
import CayleyPGroupTimesTwo.SingleLadder

set_option autoImplicit false

/-!
# Reference 2-factors of a jump label and the exchange step

Step "(E) and the reduction of `ExchangeAdmissible` to (A)" of proof Y-Σ. Setting of
`CoherentLadder.lean` and `Exchange.lean`.

* `cVolt_inv_label`: the voltage of the edge `q → q φ(a)⁻¹` with label `a⁻¹` is the inverse of the
  voltage of the edge `q φ(a)⁻¹ → q` with label `a`.
* `orbitSet φ a x₀` is the coset `x₀ ⟨φ a⟩` (as the image of `i ↦ x₀ φ(a)^i`, `i < orderOf (φ a)`);
  `prod_orbitSet_cVolt`: the voltages of the label `a` along it multiply to `a ^ orderOf (φ a)`;
  `prod_orbitSet_cVolt_inv`: the voltages of `a⁻¹` along it multiply to the inverse.
* `revLabel φ a x₀`: the orbit 2-factor of `a` with the orbit `x₀ ⟨φ a⟩` reversed;
  `factorVolt_revLabel`: `factorVolt (revLabel) = factorVolt (fun _ => a) · ((a ^ d)⁻¹)²`.
* **`exists_factorVolt_ne_of_jump`** ((E)): if `a ^ orderOf (φ a) ≠ 1` and `|ker φ|` is odd,
  then for every central `c` one of the two bijective labellings `fun _ => a`, `revLabel φ a x₀` has
  `factorVolt ≠ c`; both have bijective successor maps (`bijective_succMap_const`,
  `bijective_succMap_revLabel`).
* `exchangePerm`: `T = f⁻¹ ∘ ρ` for bijective successor maps `f`, `ρ`, with the exchange relation.
* **`exists_exchangeValue_ne_one_of_jump`**: for a one-cycle labelling `ℓ` of the quotient and a
  jump label `a`, there are a reference labelling `κ` (labels `a`, `a⁻¹`) and the permutation `T`
  with the exchange relation and a `T`-cycle of ladder value `≠ 1`; no case split on `factorVolt ℓ`.
* **`hasHamiltonianCycle_of_exchange_cycle`** ((A) consumed): a `T`-cycle of ladder value `≠ 1`
  that is admissible (odd length, its points in `T`-order winding once round the cycle of `ℓ`) lifts
  to a Hamiltonian cycle of `mulCayley S` through `hasHamiltonianCycle_of_odd_ladder`.

Every statement is uniform in the groups, the labellings and the labels; no
enumeration and no orbit count.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeJump

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- The voltage of the reversed edge. -/
theorem cVolt_inv_label (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (q : Q) (a : G) :
    cVolt φ s hs hker q a⁻¹ = (cVolt φ s hs hker (q * φ a⁻¹) a)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_inv, cVolt_coe, cVolt_coe, map_inv, inv_mul_cancel_right]
  group

/-- The coset `x₀ ⟨φ a⟩`, written as the orbit of `x₀` under right multiplication by `φ a`. -/
noncomputable def orbitSet [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ : Q) : Finset Q :=
  (Finset.range (orderOf (φ a))).image (fun i => x₀ * φ a ^ i)

theorem mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ q : Q) :
    q ∈ orbitSet φ a x₀ ↔ x₀⁻¹ * q ∈ Subgroup.zpowers (φ a) := by
  rw [mem_zpowers_iff_mem_range_orderOf, orbitSet, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by group⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by rw [h]; group⟩

theorem mul_mem_orbitSet_iff [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ q : Q)
    (k : ℤ) : q * φ a ^ k ∈ orbitSet φ a x₀ ↔ q ∈ orbitSet φ a x₀ := by
  rw [mem_orbitSet, mem_orbitSet, ← mul_assoc]
  exact Subgroup.mul_mem_cancel_right _ (Subgroup.zpow_mem_zpowers _ k)

/-- The voltages of the label `a` along the orbit multiply to `a ^ orderOf (φ a)`. -/
theorem prod_orbitSet_cVolt [Finite Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a : G) (x₀ : Q) :
    ((∏ q ∈ orbitSet φ a x₀, cVolt φ s hs hker q a : Subgroup.center G) : G) =
      a ^ orderOf (φ a) := by
  rw [orbitSet, Finset.prod_image (fun i hi j hj h => pow_injOn_Iio_orderOf
    (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (mul_left_cancel h))]
  have h := edgeVolt_telescope φ s hs hker (fun _ => a) x₀ (orderOf (φ a))
  simp only [walkProd_const, map_pow, pow_orderOf_eq_one, mul_one] at h
  exact (eq_of_conj_central _ (SetLike.coe_mem _) h.symm).symm

/-- The voltages of the label `a⁻¹` along the orbit multiply to the inverse. -/
theorem prod_orbitSet_cVolt_inv [Finite Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a : G) (x₀ : Q) :
    ∏ q ∈ orbitSet φ a x₀, cVolt φ s hs hker q a⁻¹ =
      (∏ q ∈ orbitSet φ a x₀, cVolt φ s hs hker q a)⁻¹ := by
  simp_rw [cVolt_inv_label φ s hs hker _ a]
  rw [Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_nbij' (fun q => q * φ a⁻¹) (fun q => q * φ a) (fun q hq => ?_)
    (fun q hq => ?_) (fun q _ => by simp) (fun q _ => by simp) (fun q _ => rfl)
  · rw [map_inv, ← zpow_neg_one]
    exact (mul_mem_orbitSet_iff φ a x₀ q (-1)).2 hq
  · rw [← zpow_one (φ a)]
    exact (mul_mem_orbitSet_iff φ a x₀ q 1).2 hq

/-- The orbit 2-factor of `a` with the orbit `x₀ ⟨φ a⟩` reversed. -/
noncomputable def revLabel [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ q : Q) : G :=
  if q ∈ orbitSet φ a x₀ then a⁻¹ else a

/-- **The voltage of the reversed-orbit 2-factor.** -/
theorem factorVolt_revLabel [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a : G) (x₀ : Q) :
    factorVolt φ s hs hker (revLabel φ a x₀) = factorVolt φ s hs hker (fun _ => a) *
      ((∏ q ∈ orbitSet φ a x₀, cVolt φ s hs hker q a)⁻¹) ^ 2 := by
  rw [factorVolt_update φ s hs hker (fun _ => a) (revLabel φ a x₀) (orbitSet φ a x₀)
    (fun q hq => by rw [revLabel, if_neg hq])]
  congr 1
  have e : ∏ q ∈ orbitSet φ a x₀,
      cVolt φ s hs hker q (revLabel φ a x₀ q) * (cVolt φ s hs hker q a)⁻¹ =
      ∏ q ∈ orbitSet φ a x₀, cVolt φ s hs hker q a⁻¹ * (cVolt φ s hs hker q a)⁻¹ :=
    Finset.prod_congr rfl (fun q hq => by rw [revLabel, if_pos hq])
  rw [e, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    prod_orbitSet_cVolt_inv φ s hs hker a x₀, pow_two]

/-- The successor map of a constant label is bijective. -/
theorem bijective_succMap_const [Finite Q] (φ : G →* Q) (a : G) :
    Function.Bijective (succMap φ (fun _ => a)) :=
  Finite.injective_iff_bijective.1 (fun _ _ h => mul_right_cancel h)

theorem mul_inv_mem_orbitSet_iff [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ q : Q) :
    q * φ a⁻¹ ∈ orbitSet φ a x₀ ↔ q ∈ orbitSet φ a x₀ := by
  have h := mul_mem_orbitSet_iff φ a x₀ q (-1)
  rwa [zpow_neg_one, ← map_inv] at h

theorem mul_self_mem_orbitSet_iff [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ q : Q) :
    q * φ a ∈ orbitSet φ a x₀ ↔ q ∈ orbitSet φ a x₀ := by
  have h := mul_mem_orbitSet_iff φ a x₀ q 1
  rwa [zpow_one] at h

/-- The successor map of the reversed-orbit 2-factor is bijective. -/
theorem bijective_succMap_revLabel [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) (x₀ : Q) :
    Function.Bijective (succMap φ (revLabel φ a x₀)) := by
  refine Finite.injective_iff_bijective.1 (fun q q' h => ?_)
  simp only [succMap, revLabel] at h
  by_cases hq : q ∈ orbitSet φ a x₀
  · by_cases hq' : q' ∈ orbitSet φ a x₀
    · rw [if_pos hq, if_pos hq'] at h
      exact mul_right_cancel h
    · rw [if_pos hq, if_neg hq'] at h
      exfalso
      apply hq'
      rw [← mul_self_mem_orbitSet_iff φ a x₀ q', ← h, mul_inv_mem_orbitSet_iff]
      exact hq
  · by_cases hq' : q' ∈ orbitSet φ a x₀
    · rw [if_neg hq, if_pos hq'] at h
      exfalso
      apply hq
      rw [← mul_self_mem_orbitSet_iff φ a x₀ q, h, mul_inv_mem_orbitSet_iff]
      exact hq'
    · rw [if_neg hq, if_neg hq'] at h
      exact mul_right_cancel h

/-- An element of the kernel of odd order whose square is `1` is `1`. -/
theorem eq_one_of_sq_eq_one_of_odd (φ : G →* Q) (hodd : Odd (Nat.card φ.ker)) {x : G}
    (hx : x ∈ φ.ker) (h2 : x ^ 2 = 1) : x = 1 := by
  set k : φ.ker := ⟨x, hx⟩
  have hk2 : k ^ 2 = 1 := Subtype.ext (by simpa using h2)
  have hdvd : orderOf k ∣ Nat.gcd 2 (Nat.card φ.ker) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk2) (orderOf_dvd_natCard k)
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 hodd.coprime_two_right), Nat.dvd_one,
    orderOf_eq_one_iff] at hdvd
  exact congrArg Subtype.val hdvd

/-- **(E): a jump label gives a reference 2-factor with a prescribed voltage avoided.** -/
theorem exists_factorVolt_ne_of_jump [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hodd : Odd (Nat.card φ.ker)) (a : G) (hjump : a ^ orderOf (φ a) ≠ 1) (x₀ : Q)
    (c : Subgroup.center G) :
    factorVolt φ s hs hker (fun _ => a) ≠ c ∨ factorVolt φ s hs hker (revLabel φ a x₀) ≠ c := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hrev := factorVolt_revLabel φ s hs hker a x₀
  rw [h1, h2, left_eq_mul, inv_pow, inv_eq_one] at hrev
  have hcoe := congrArg (fun z : Subgroup.center G => (z : G)) hrev
  simp only [Subgroup.coe_pow, prod_orbitSet_cVolt, OneMemClass.coe_one] at hcoe
  apply hjump
  refine eq_one_of_sq_eq_one_of_odd φ hodd ?_ hcoe
  rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]

/-- The permutation `T = f⁻¹ ∘ ρ` of two bijective successor maps, with the exchange relation. -/
noncomputable def exchangePerm (φ : G →* Q) (ℓ κ : Q → G)
    (hf : Function.Bijective (succMap φ ℓ)) (hρ : Function.Bijective (succMap φ κ)) :
    Equiv.Perm Q :=
  (Equiv.ofBijective _ hρ).trans (Equiv.ofBijective _ hf).symm

theorem exchangePerm_spec (φ : G →* Q) (ℓ κ : Q → G) (hf : Function.Bijective (succMap φ ℓ))
    (hρ : Function.Bijective (succMap φ κ)) (w : Q) :
    w * φ (κ w) = exchangePerm φ ℓ κ hf hρ w * φ (ℓ (exchangePerm φ ℓ κ hf hρ w)) := by
  have h := (Equiv.ofBijective _ hf).apply_symm_apply (Equiv.ofBijective _ hρ w)
  exact h.symm

/-- **The exchange step for a jump label.** For a one-cycle labelling `ℓ` of the quotient and a
jump label `a` (`|ker φ|` odd) there are a reference labelling `κ` with labels `a`, `a⁻¹`, a
permutation `T` with the exchange relation, and a `T`-cycle of ladder value `≠ 1`. -/
theorem exists_exchangeValue_ne_one_of_jump [Fintype Q] (φ : G →* Q)
    (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hodd : Odd (Nat.card φ.ker)) (ℓ : Q → G) (hcyc : IsOneCycle (succMap φ ℓ)) (a : G)
    (hjump : a ^ orderOf (φ a) ≠ 1) (x₀ : Q) :
    ∃ κ : Q → G, (∀ q, κ q = a ∨ κ q = a⁻¹) ∧ ∃ T : Equiv.Perm Q,
      (∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) ∧ ∃ w, exchangeValue T κ ℓ w ≠ 1 := by
  classical
  have hf : Function.Bijective (succMap φ ℓ) :=
    Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 hcyc.surjective)
  rcases exists_factorVolt_ne_of_jump φ s hs hker hodd a hjump x₀ (factorVolt φ s hs hker ℓ)
    with hne | hne
  · refine ⟨fun _ => a, fun _ => Or.inl rfl, exchangePerm φ ℓ _ hf (bijective_succMap_const φ a),
      exchangePerm_spec φ ℓ _ hf _, ?_⟩
    exact exists_exchangeValue_ne_one φ s hs hker ℓ _ _ (exchangePerm_spec φ ℓ _ hf _) hne
  · refine ⟨revLabel φ a x₀, fun q => ?_,
      exchangePerm φ ℓ _ hf (bijective_succMap_revLabel φ a x₀), exchangePerm_spec φ ℓ _ hf _, ?_⟩
    · unfold revLabel
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact exists_exchangeValue_ne_one φ s hs hker ℓ _ _ (exchangePerm_spec φ ℓ _ hf _) hne

/-- **(A) consumed: an admissible `T`-cycle of ladder value `≠ 1` lifts.** The `T`-cycle of `w`
has odd length `m = minimalPeriod T w` and its points in `T`-order are `f^[α i] 1` for a strictly
increasing `α` with `α (i + m) = α i + |Q|` (`f = succMap φ ℓ`): then the odd coherent ladder with
ladder steps `(T ^ i) w` and labels `κ ((T ^ i) w)` on the cycle of `ℓ` lifts. -/
theorem hasHamiltonianCycle_of_exchange_cycle [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (ℓ κ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hκ : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S)
    (hcyc₀ : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q)
    (hT : ∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) (w : Q) (hZ : exchangeValue T κ ℓ w ≠ 1)
    (hodd : Odd (Function.minimalPeriod T w)) (α : ℕ → ℕ) (hα : StrictMono α)
    (hαm : ∀ i, α (i + Function.minimalPeriod T w) = α i + Fintype.card Q)
    (hpos : ∀ i, (T ^ i) w = (succMap φ ℓ)^[α i] 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  set m := Function.minimalPeriod T w with hmdef
  set C : Finset Q := (Finset.range m).image (fun i => (T ^ i) w) with hC
  refine hasHamiltonianCycle_of_odd_ladder φ hφ hker hp S ℓ
    (fun q => if q ∈ C then κ q else ℓ q) hℓ hcyc₀ m hodd.pos hodd α hα hαm
    (fun i => κ ((T ^ i) w)) (fun i => ?_) (fun i hi => ?_) (fun q hq => ?_) (fun q => ?_) ?_ h3
  · rw [← hpos i, ← hpos (i + 1), hT ((T ^ i) w), pow_succ', Equiv.Perm.mul_apply]
  · have hmem : (succMap φ ℓ)^[α i] 1 ∈ C := by
      rw [← hpos i]
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    simp only [hmem, if_true, hpos i]
  · have hnot : q ∉ C := by
      intro hqC
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hqC
      exact hq i (Finset.mem_range.1 hi) (hpos i).symm
    simp only [hnot, if_false]
  · by_cases hqC : q ∈ C
    · simp only [hqC, if_true]
      exact hκ q
    · simp only [hqC, if_false]
      exact hℓ q
  · have e : (fun i => κ ((T ^ i) w) * (ℓ ((succMap φ ℓ)^[α (i + 1)] 1))⁻¹) =
        (fun i => κ ((T ^ i) w) * (ℓ ((T ^ (i + 1)) w))⁻¹) := by
      funext i
      rw [hpos (i + 1)]
    rw [e]
    exact hZ

end ExchangeJump

end CayleyPGroupTimesTwo
