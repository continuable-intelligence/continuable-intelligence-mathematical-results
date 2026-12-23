import CayleyPGroupTimesTwo.ExchangeJoint
import CayleyPGroupTimesTwo.ExchangeOrbit

set_option autoImplicit false

/-!
# Multi-orbit reversals of a jump label: tension law and one-cycle law

Step. Setting of `ExchangeJump.lean`,
`ExchangeOrbit.lean` and `ExchangeJoint.lean`: `φ: G →* Q` with central kernel, `s` a section,
`a` a label, the cosets `orbitSet φ a x = x ⟨φ a⟩`.

* `revSet φ a K`, `multiRevLabel φ a K`: the orbit 2-factor of `a` with the cosets of the points of
  `K` reversed (`a⁻¹` there, `a` elsewhere).
* `jumpW φ hker a`: the central element `((a ^ orderOf (φ a)) ^ 2)⁻¹`.
* **`factorVolt_multiRev`** (tension law): for `K` with pairwise disjoint cosets,
  `V(κ_K) = V(κ_0) · jumpW ^ |K|`.
* **`orderOf_jumpW`**, **`factorVolt_multiRev_eq_iff`**: for a jump label (`a ^ orderOf (φ a) ≠ 1`)
  and `|ker φ|` an odd prime `p`, `jumpW` has order `p`, and `V(κ_K) = V(κ_K')` iff
  `|K| ≡ |K'| (mod p)`: exactly one residue class of `|K|` carries each value.
* `succMap_multiRev_mem_orbitSet`, **`not_isOneCycle_multiRev`**,
  **`exists_not_mem_of_isOneCycle_multiRev`** (one-cycle law): every coset `y ⟨φ a⟩` is
  invariant under `succMap φ κ_K`; so `κ_K` is one cycle only when `⟨φ a⟩` is the whole quotient,
  and a one-cycle switch of `κ_K` omits a point of every proper coset.
* `iterate_succMap_const`, **`isOneCycle_succMap_const_of_generates`**,
  **`jointCoverAt_of_generates`** (the class `r = 1`): when `φ a` generates `Q`, the joint
  cover of `JointCoverAt` exists at every one-cycle base labelling.

Every statement is uniform in the groups, the labellings and the sets; no
enumeration and no orbit count.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeMultiRev

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- The union of the cosets `x ⟨φ a⟩`, `x ∈ K`. -/
noncomputable def revSet [DecidableEq Q] (φ : G →* Q) (a : G) (K : Finset Q) : Finset Q :=
  K.biUnion (orbitSet φ a)

/-- The orbit 2-factor of `a` with the cosets of the points of `K` reversed. -/
noncomputable def multiRevLabel [DecidableEq Q] (φ : G →* Q) (a : G) (K : Finset Q) (q : Q) :
    G :=
  if q ∈ revSet φ a K then a⁻¹ else a

/-- The central element `((a ^ orderOf (φ a)) ^ 2)⁻¹`. -/
noncomputable def jumpW (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G) (a : G) :
    Subgroup.center G :=
  ⟨((a ^ orderOf (φ a)) ^ 2)⁻¹, hker (by
    rw [MonoidHom.mem_ker, map_inv, map_pow, map_pow, pow_orderOf_eq_one, one_pow, inv_one])⟩

theorem jumpW_coe (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G) (a : G) :
    (jumpW φ hker a : G) = ((a ^ orderOf (φ a)) ^ 2)⁻¹ := rfl

/-- One reversed coset contributes `jumpW`. -/
theorem prod_orbitSet_rev_change [Finite Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a : G) (x : Q) :
    ∏ q ∈ orbitSet φ a x, cVolt φ s hs hker q a⁻¹ * (cVolt φ s hs hker q a)⁻¹ =
      jumpW φ hker a := by
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, prod_orbitSet_cVolt_inv φ s hs hker a x]
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_inv, prod_orbitSet_cVolt, jumpW_coe]
  group

/-- **Tension law of multi-orbit reversals.** -/
theorem factorVolt_multiRev [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (a : G) (K : Finset Q)
    (hK : (K : Set Q).PairwiseDisjoint (orbitSet φ a)) :
    factorVolt φ s hs hker (multiRevLabel φ a K) =
      factorVolt φ s hs hker (fun _ => a) * jumpW φ hker a ^ K.card := by
  rw [factorVolt_update φ s hs hker (fun _ => a) (multiRevLabel φ a K) (revSet φ a K)
    (fun q hq => by rw [multiRevLabel, if_neg hq])]
  congr 1
  have e : ∏ q ∈ revSet φ a K,
      cVolt φ s hs hker q (multiRevLabel φ a K q) * (cVolt φ s hs hker q a)⁻¹ =
      ∏ q ∈ revSet φ a K, cVolt φ s hs hker q a⁻¹ * (cVolt φ s hs hker q a)⁻¹ :=
    Finset.prod_congr rfl (fun q hq => by rw [multiRevLabel, if_pos hq])
  rw [e, revSet, Finset.prod_biUnion hK,
    Finset.prod_congr rfl (fun x _ => prod_orbitSet_rev_change φ s hs hker a x),
    Finset.prod_const]

/-- For a jump label and a kernel of odd prime order, `jumpW` has order `|ker φ|`. -/
theorem orderOf_jumpW (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (hodd : Odd (Nat.card φ.ker)) (a : G)
    (hjump : a ^ orderOf (φ a) ≠ 1) : orderOf (jumpW φ hker a) = Nat.card φ.ker := by
  have hmem : (jumpW φ hker a : G) ∈ φ.ker := by
    rw [jumpW_coe, MonoidHom.mem_ker, map_inv, map_pow, map_pow, pow_orderOf_eq_one, one_pow,
      inv_one]
  have hord : orderOf (jumpW φ hker a) = orderOf (⟨(jumpW φ hker a : G), hmem⟩ : φ.ker) :=
    (Subgroup.orderOf_coe _).symm.trans (Subgroup.orderOf_mk _ hmem).symm
  rw [hord]
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard (⟨(jumpW φ hker a : G), hmem⟩ : φ.ker))
    with h | h
  · exfalso
    have h1 : (jumpW φ hker a : G) = 1 := congrArg Subtype.val (orderOf_eq_one_iff.1 h)
    rw [jumpW_coe, inv_eq_one] at h1
    apply hjump
    refine eq_one_of_sq_eq_one_of_odd φ hodd ?_ h1
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  · exact h

/-- **The residue law of the targets.** For a jump label and a kernel of odd prime order `p`,
two multi-orbit reversals have the same voltage iff their numbers of reversed cosets agree
mod `p`. -/
theorem factorVolt_multiRev_eq_iff [Fintype Q] [DecidableEq Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime)
    (hodd : Odd (Nat.card φ.ker)) (a : G) (hjump : a ^ orderOf (φ a) ≠ 1) (K K' : Finset Q)
    (hK : (K : Set Q).PairwiseDisjoint (orbitSet φ a))
    (hK' : (K' : Set Q).PairwiseDisjoint (orbitSet φ a)) :
    factorVolt φ s hs hker (multiRevLabel φ a K) =
        factorVolt φ s hs hker (multiRevLabel φ a K') ↔
      K.card ≡ K'.card [MOD Nat.card φ.ker] := by
  rw [factorVolt_multiRev φ s hs hker a K hK, factorVolt_multiRev φ s hs hker a K' hK',
    mul_right_inj, pow_eq_pow_iff_modEq, orderOf_jumpW φ hker hp hodd a hjump]

/-- Every coset `y ⟨φ a⟩` is invariant under a multi-orbit reversal. -/
theorem succMap_multiRev_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) (y q : Q) (hq : q ∈ orbitSet φ a y) :
    succMap φ (multiRevLabel φ a K) q ∈ orbitSet φ a y := by
  unfold succMap multiRevLabel
  split_ifs
  · have h := (mul_mem_orbitSet_iff φ a y q (-1)).2 hq
    rwa [zpow_neg_one, ← map_inv] at h
  · exact succMap_const_mem_orbitSet φ a y q hq

/-- **One-cycle law of the references.** A multi-orbit reversal is not one cycle when some
coset `y ⟨φ a⟩` is proper. -/
theorem not_isOneCycle_multiRev [Fintype Q] [DecidableEq Q] (φ : G →* Q) (a : G) (K : Finset Q)
    (y q₂ : Q) (h₂ : q₂ ∉ orbitSet φ a y) : ¬ IsOneCycle (succMap φ (multiRevLabel φ a K)) :=
  not_isOneCycle_of_mapsTo (orbitSet φ a y) (succMap_multiRev_mem_orbitSet φ a K y)
    (self_mem_orbitSet φ a y) h₂

/-- **An admissible switch set of a multi-orbit reversal omits a point of every proper coset.** -/
theorem exists_not_mem_of_isOneCycle_multiRev [Fintype Q] [DecidableEq Q] (φ : G →* Q)
    (ℓ : Q → G) (a : G) (K U : Finset Q)
    (hcyc : IsOneCycle (succMap φ (switchLabel U (multiRevLabel φ a K) ℓ)))
    (y q₂ : Q) (h₂ : q₂ ∉ orbitSet φ a y) : ∃ q ∈ orbitSet φ a y, q ∉ U := by
  by_contra h
  push Not at h
  exact not_isOneCycle_switchLabel_of_invariant φ ℓ (multiRevLabel φ a K) U (orbitSet φ a y) h
    (succMap_multiRev_mem_orbitSet φ a K y) (self_mem_orbitSet φ a y) h₂ hcyc

theorem iterate_succMap_const (φ : G →* Q) (b : G) (i : ℕ) :
    (succMap φ (fun _ => b))^[i] 1 = φ b ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rfl

/-- A constant label whose image generates the quotient is one cycle. -/
theorem isOneCycle_succMap_const_of_generates [Fintype Q] (φ : G →* Q) (b : G)
    (hgen : ∀ q, q ∈ Subgroup.zpowers (φ b)) : IsOneCycle (succMap φ (fun _ => b)) := by
  have hcard : orderOf (φ b) = Fintype.card Q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card]
  refine ⟨fun i j hi hj h => ?_, ?_⟩
  · rw [iterate_succMap_const, iterate_succMap_const] at h
    rw [← hcard] at hi hj
    exact pow_injOn_Iio_orderOf hi hj h
  · rw [iterate_succMap_const, ← hcard, pow_orderOf_eq_one]

/-- **The class `r = 1`.** When the image of a jump label `a ∈ S ∪ S⁻¹` generates the
quotient and `|ker φ|` is an odd prime, the joint cover exists at every one-cycle base
labelling: `κ_0` or the reversal of the single coset is one cycle with voltage `≠ 1`. -/
theorem jointCoverAt_of_generates [Fintype Q] [DecidableEq Q] [DecidableEq G] (φ : G →* Q)
    (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (hodd : Odd (Nat.card φ.ker)) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ)) (a : G)
    (ha : a ∈ S ∨ a⁻¹ ∈ S) (hjump : a ^ orderOf (φ a) ≠ 1)
    (hgen : ∀ q, q ∈ Subgroup.zpowers (φ a)) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  rw [jointCoverAt_iff φ S s hs hker hp ℓ hℓ hcyc]
  rcases exists_factorVolt_ne_of_jump φ s hs hker hodd a hjump 1 1 with hne | hne
  · exact ⟨fun _ => a, fun _ => ha, isOneCycle_succMap_const_of_generates φ a hgen, hne⟩
  · have hrev : revLabel φ a 1 = fun _ => a⁻¹ := funext fun q => by
      rw [revLabel, if_pos ((mem_orbitSet φ a 1 q).2 (by simpa using hgen q))]
    have hgen' : ∀ q, q ∈ Subgroup.zpowers (φ a⁻¹) := fun q => by
      rw [map_inv, Subgroup.zpowers_inv]
      exact hgen q
    refine ⟨fun _ => a⁻¹, fun _ => by rw [inv_inv]; exact ha.symm,
      isOneCycle_succMap_const_of_generates φ a⁻¹ hgen', ?_⟩
    rw [← hrev]
    exact hne

end ExchangeMultiRev

end CayleyPGroupTimesTwo
