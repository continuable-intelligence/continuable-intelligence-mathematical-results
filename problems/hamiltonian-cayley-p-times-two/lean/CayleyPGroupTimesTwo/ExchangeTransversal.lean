import CayleyPGroupTimesTwo.ExchangeMultiRev
import CayleyPGroupTimesTwo.ParallelLadder

set_option autoImplicit false

/-!
# Transversal switch sets of a multi-orbit reversal: coset-return law and coefficient law

Step on `r ≥ 2`. Setting of
`ExchangeMultiRev.lean`: `φ: G →* Q`, a label `a`, the cosets `orbitSet φ a y = y ⟨φ a⟩`, the
multi-orbit reversal `κ_K = multiRevLabel φ a K`, a one-cycle labelling `ℓ` and a permutation `T`
with the exchange relation `x φ(κ_K x) = T x φ(ℓ (T x))`. A switch set is written by its
complement `W`: the labelling `switchLabel (univ \ W) κ_K ℓ` is `ℓ` on `W` and `κ_K` off `W`.

* `exists_pow_of_mem_orbitSet`, `mem_revSet_iff_of_mem_orbitSet`, `iterate_multiRev_of_not_mem`,
  `iterate_multiRev_of_mem`, `exists_iterate_multiRev_eq`: inside one coset the successor map of
  `κ_K` is the step `φ a` or `(φ a)⁻¹` and runs from any point to any other.
* **`isOneCycle_switch_transversal`** (coset-return law): if `W` is closed under `T`, meets
  every coset in exactly one point, and its points lie in one cycle of `T`, then the switch is one
  cycle. The switch set `univ \ W` meets every coset in a proper part, as the one-cycle law
  forces; no hypothesis on the cyclic order of `W` along `ℓ`.

Every statement is uniform in the groups, the labellings, the sets and the
permutation; no enumeration and no orbit count.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeTransversal

variable {G Q : Type} [Group G] [Group Q]

/-- Two points of one coset differ by a power of `φ a` below its order. -/
theorem exists_pow_of_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G) {y x w : Q}
    (hx : x ∈ orbitSet φ a y) (hw : w ∈ orbitSet φ a y) :
    ∃ i, i < orderOf (φ a) ∧ w = x * φ a ^ i := by
  rw [mem_orbitSet] at hx hw
  have h : x⁻¹ * w ∈ Subgroup.zpowers (φ a) := by
    have e : x⁻¹ * w = (y⁻¹ * x)⁻¹ * (y⁻¹ * w) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hw
  rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at h
  obtain ⟨i, hi, hiw⟩ := h
  exact ⟨i, Finset.mem_range.1 hi, by rw [hiw]; group⟩

/-- Membership in the reversed set is constant on a coset. -/
theorem mem_revSet_iff_of_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) {y x : Q} (hx : x ∈ orbitSet φ a y) :
    x ∈ revSet φ a K ↔ y ∈ revSet φ a K := by
  have key : ∀ k : Q, x ∈ orbitSet φ a k ↔ y ∈ orbitSet φ a k := by
    intro k
    rw [mem_orbitSet] at hx
    rw [mem_orbitSet, mem_orbitSet]
    constructor
    · intro h
      have e : k⁻¹ * y = (k⁻¹ * x) * (y⁻¹ * x)⁻¹ := by group
      rw [e]
      exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ hx)
    · intro h
      have e : k⁻¹ * x = (k⁻¹ * y) * (y⁻¹ * x) := by group
      rw [e]
      exact Subgroup.mul_mem _ h hx
  simp only [revSet, Finset.mem_biUnion, key]

/-- On a coset outside the reversed set the reference runs by `φ a`. -/
theorem iterate_multiRev_of_not_mem [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) (y : Q) (hy : y ∉ revSet φ a K) (x : Q) (hx : x ∈ orbitSet φ a y) (d : ℕ) :
    (succMap φ (multiRevLabel φ a K))^[d] x = x * φ a ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmem : x * φ a ^ d ∈ orbitSet φ a y := by
      have h := (mul_mem_orbitSet_iff φ a y x (d : ℤ)).2 hx
      rwa [zpow_natCast] at h
    rw [Function.iterate_succ_apply', ih, succMap, multiRevLabel,
      if_neg (fun h => hy ((mem_revSet_iff_of_mem_orbitSet φ a K hmem).1 h)), pow_succ,
      mul_assoc]

/-- On a reversed coset the reference runs by `(φ a)⁻¹`. -/
theorem iterate_multiRev_of_mem [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) (y : Q) (hy : y ∈ revSet φ a K) (x : Q) (hx : x ∈ orbitSet φ a y) (d : ℕ) :
    (succMap φ (multiRevLabel φ a K))^[d] x = x * (φ a)⁻¹ ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmem : x * (φ a)⁻¹ ^ d ∈ orbitSet φ a y := by
      have h := (mul_mem_orbitSet_iff φ a y x (-(d : ℤ))).2 hx
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at h
    rw [Function.iterate_succ_apply', ih, succMap, multiRevLabel,
      if_pos ((mem_revSet_iff_of_mem_orbitSet φ a K hmem).2 hy), map_inv, pow_succ, mul_assoc]

/-- Inside one coset the reference runs from any point to any other. -/
theorem exists_iterate_multiRev_eq [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) {y x w : Q} (hx : x ∈ orbitSet φ a y) (hw : w ∈ orbitSet φ a y) :
    ∃ d, (succMap φ (multiRevLabel φ a K))^[d] x = w := by
  obtain ⟨i, hi, rfl⟩ := exists_pow_of_mem_orbitSet φ a hx hw
  by_cases hy : y ∈ revSet φ a K
  · refine ⟨orderOf (φ a) - i, ?_⟩
    rw [iterate_multiRev_of_mem φ a K y hy x hx, inv_pow]
    congr 1
    have h1 : φ a ^ i * φ a ^ (orderOf (φ a) - i) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le, pow_orderOf_eq_one]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  · exact ⟨i, iterate_multiRev_of_not_mem φ a K y hy x hx i⟩

/-- The iterates of the reference stay in the coset. -/
theorem iterate_multiRev_mem_orbitSet [Finite Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) (y x : Q) (hx : x ∈ orbitSet φ a y) (d : ℕ) :
    (succMap φ (multiRevLabel φ a K))^[d] x ∈ orbitSet φ a y := by
  induction d with
  | zero => simpa using hx
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact succMap_multiRev_mem_orbitSet φ a K y _ ih

/-- **Coset-return law.** A switch of a multi-orbit reversal whose complement `W` is closed
under the exchange permutation, meets every coset in exactly one point and lies in one cycle of
`T` is one cycle. -/
theorem isOneCycle_switch_transversal [Fintype Q] [DecidableEq Q] (φ : G →* Q) (a : G)
    (K : Finset Q) (ℓ : Q → G) (hcyc : IsOneCycle (succMap φ ℓ)) (T : Equiv.Perm Q)
    (hT : ∀ x, x * φ (multiRevLabel φ a K x) = T x * φ (ℓ (T x))) (W : Finset Q)
    (hW : ∀ w ∈ W, T w ∈ W) (htr : ∀ y, ∃! w, w ∈ W ∧ w ∈ orbitSet φ a y)
    (hone : ∀ w ∈ W, ∀ w' ∈ W, T.SameCycle w w') :
    IsOneCycle (succMap φ (switchLabel (Finset.univ \ W) (multiRevLabel φ a K) ℓ)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = succMap φ (switchLabel (Finset.univ \ W) (multiRevLabel φ a K) ℓ) :=
    ⟨_, rfl⟩
  rw [← hg]
  have hgoff : ∀ q, q ∉ W → g q = succMap φ (multiRevLabel φ a K) q := by
    intro q hq
    simp only [hg, succMap, switchLabel, Finset.mem_sdiff, Finset.mem_univ, true_and, hq,
      not_false_eq_true, if_true]
  have hgon : ∀ q, q ∈ W → g q = succMap φ ℓ q := by
    intro q hq
    simp only [hg, succMap, switchLabel, Finset.mem_sdiff, Finset.mem_univ, true_and, hq,
      not_true_eq_false, if_false]
  -- `g` is surjective, hence injective
  have hsurj : Function.Surjective g := by
    intro t
    obtain ⟨x, rfl⟩ := hcyc.surjective t
    by_cases hx : x ∈ W
    · exact ⟨x, hgon x hx⟩
    · refine ⟨T.symm x, ?_⟩
      have hxW : T.symm x ∉ W := fun h => hx (by simpa using hW _ h)
      rw [hgoff _ hxW, succMap, hT, Equiv.apply_symm_apply]
      rfl
  have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hsurj
  have htrans : ∀ a b c', (∃ n, g^[n] a = b) → (∃ n, g^[n] b = c') → ∃ n, g^[n] a = c' := by
    rintro a b c' ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₂ + n₁, Function.iterate_add_apply g n₂ n₁ a⟩
  have hsymm : ∀ a b, (∃ n, g^[n] a = b) → ∃ n, g^[n] b = a := by
    rintro a b ⟨n, rfl⟩
    set p := Function.minimalPeriod g a with hp
    have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts a)
    refine ⟨p * n - n, ?_⟩
    rw [← Function.iterate_add_apply, show p * n - n + n = p * n by
      have : n ≤ p * n := Nat.le_mul_of_pos_left n hpos
      omega]
    exact ((Function.isPeriodicPt_minimalPeriod g a).mul_const n).eq
  -- inside one coset every point reaches the point of `W`
  have hreach : ∀ y x, x ∈ orbitSet φ a y → ∀ w ∈ W, w ∈ orbitSet φ a y → ∃ n, g^[n] x = w := by
    intro y x hx w hwW hwO
    have hex : ∃ d, (succMap φ (multiRevLabel φ a K))^[d] x ∈ W := by
      obtain ⟨d, hd⟩ := exists_iterate_multiRev_eq φ a K hx hwO
      exact ⟨d, hd ▸ hwW⟩
    have heq : ∀ i, i ≤ Nat.find hex →
        g^[i] x = (succMap φ (multiRevLabel φ a K))^[i] x := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
          hgoff _ (Nat.find_min hex (by omega))]
    refine ⟨Nat.find hex, ?_⟩
    rw [heq _ le_rfl]
    obtain ⟨w₀, -, huniq⟩ := htr y
    rw [huniq _ ⟨Nat.find_spec hex, iterate_multiRev_mem_orbitSet φ a K y x hx _⟩,
      huniq _ ⟨hwW, hwO⟩]
  -- a point of `W` is reached from its image under `T`, hence reaches it
  have hstep : ∀ v ∈ W, ∃ n, g^[n] v = T v := by
    intro v hv
    refine hsymm _ _ ?_
    have h1 : g (T v) = succMap φ (multiRevLabel φ a K) v := by
      rw [hgon _ (hW v hv), succMap, succMap, hT]
    obtain ⟨n, hn⟩ := hreach v (g (T v)) (by
      rw [h1]
      exact succMap_multiRev_mem_orbitSet φ a K v v (self_mem_orbitSet φ a v)) v hv
      (self_mem_orbitSet φ a v)
    exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
  have hpow : ∀ v ∈ W, ∀ k : ℕ, (T ^ k) v ∈ W ∧ ∃ n, g^[n] v = (T ^ k) v := by
    intro v hv k
    induction k with
    | zero => exact ⟨by simpa using hv, 0, by simp⟩
    | succ k ih =>
      obtain ⟨hkW, hk⟩ := ih
      refine ⟨?_, htrans _ _ _ hk ?_⟩
      · rw [pow_succ', Equiv.Perm.mul_apply]
        exact hW _ hkW
      · rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep _ hkW
  have hWW : ∀ w ∈ W, ∀ w' ∈ W, ∃ n, g^[n] w = w' := by
    intro w hw w' hw'
    obtain ⟨k, hk⟩ := (hone w hw w' hw').exists_nat_pow_eq
    rw [← hk]
    exact (hpow w hw k).2
  refine isOneCycle_of_periodic_reach g (hinj.mem_periodicPts 1) (fun q => ?_)
  obtain ⟨w₁, ⟨hw₁W, hw₁O⟩, -⟩ := htr 1
  obtain ⟨wq, ⟨hwqW, hwqO⟩, -⟩ := htr q
  exact htrans _ _ _ (hreach 1 1 (self_mem_orbitSet φ a 1) w₁ hw₁W hw₁O)
    (htrans _ _ _ (hWW w₁ hw₁W wq hwqW)
      (hsymm _ _ (hreach q q (self_mem_orbitSet φ a q) wq hwqW hwqO)))

end ExchangeTransversal

end CayleyPGroupTimesTwo
