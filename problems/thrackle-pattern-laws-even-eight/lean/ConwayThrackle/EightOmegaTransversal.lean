import ConwayThrackle.EightOmegaN3H

set_option autoImplicit false

/-!
# The transversal law: the B-cycle instances of (K2) do not see which A-edge cuts them

* `omg_tvMeets`: the leg condition `MeetsLeg` of two B-edges at the cut `A_y` is the same for every
  `A_y` off the hub;
* `omg_tvTerm`: so is every (K2) term of two B-edges;
* `omg_transversal` (the transversal law): with (K2), the right side of the B-cycle instance at `z =
  b_l`, `w = b_k` (`l, k ≠ 0`, `l ≠ k`), `(B_{l-1}, B_l)`, `(B_{k-1}, B_k)`, is one number for all
  A-edges off the hub: the arc pattern of the B-leg ends along `A_y` is a law of `B`.

Every size `m, n ≥ 3`; no parity enters.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

/-- The leg condition of two B-edges at a cut `A_y` off the hub does not depend on `y`. -/
theorem omg_tvMeets {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_S xfc_T) {y y' : Fin m} (hy : ¬ AtHub y) (hy' : ¬ AtHub y')
    (j t : Fin n) (z : Fin m ⊕ Fin n) :
    MeetsLeg P (.inl y) (.inr j) z (.inr t) ↔ MeetsLeg P (.inl y') (.inr j) z (.inr t) := by
  have i1 : (eight hm hn).Indep (.inr j) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  have i2 : (eight hm hn).Indep (.inr j) (.inl y') := (indep_rl _ _).mpr (fun h => hy' h.1)
  unfold MeetsLeg
  simp only [i1, i2, not_true_eq_false, false_or]
  by_cases hjt : (eight hm hn).Indep (.inr j) (.inr t)
  · have e1 : P.lt (.inr j) (.inr t) (.inl y) = P.lt (.inr j) (.inr t) (.inl y') :=
      block_side' P hB ⟨j, rfl⟩ ⟨y, rfl⟩ ⟨y', rfl⟩ ⟨t, rfl⟩ i1 i2 hjt (by simp) (by simp)
    have e2 : P.lt (.inr j) (.inl y) (.inr t) = P.lt (.inr j) (.inl y') (.inr t) :=
      block_side P hB ⟨j, rfl⟩ ⟨y, rfl⟩ ⟨y', rfl⟩ ⟨t, rfl⟩ i1 i2 hjt (by simp) (by simp)
    rw [e1, e2]
  · have f1 : ∀ x : Fin m, P.lt (.inr j) (.inr t) (.inl x) = false := fun x => by
      cases h : P.lt (.inr j) (.inr t) (.inl x)
      · rfl
      · exact absurd (P.lt_dom _ _ _ h).1 hjt
    have f2 : ∀ x : Fin m, P.lt (.inr j) (.inl x) (.inr t) = false := fun x => by
      cases h : P.lt (.inr j) (.inl x) (.inr t)
      · rfl
      · exact absurd (P.lt_dom _ _ _ h).2 hjt
    simp only [f1, f2]

/-- Every (K2) term of two B-edges at a cut `A_y` off the hub does not depend on `y`. -/
theorem omg_tvTerm {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_S xfc_T) {y y' : Fin m} (hy : ¬ AtHub y) (hy' : ¬ AtHub y')
    (j t : Fin n) (z w : Fin m ⊕ Fin n) (a b : ℤ) :
    term P (.inl y) z w (.inr j) (.inr t) a b = term P (.inl y') z w (.inr j) (.inr t) a b := by
  unfold term
  have key := and_congr (Iff.refl ((eight hm hn).Indep (.inr j) (.inr t)))
    (and_congr (omg_tvMeets P hB hy hy' j t z) (omg_tvMeets P hB hy hy' t j w))
  by_cases h : (eight hm hn).Indep (.inr j) (.inr t) ∧ MeetsLeg P (.inl y) (.inr j) z (.inr t) ∧
      MeetsLeg P (.inl y) (.inr t) w (.inr j)
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]

/-- **The transversal law**: on a pattern with (K2) whose B-edges see the A-edges as one block, the
 right side of the B-cycle instance at `z = b_l`, `w = b_k` (`l, k ≠ 0`, `l ≠ k`), `(B_{l-1}, B_l)`,
 `(B_{k-1}, B_k)`, is the same at every cut `A_y` off the hub. -/
theorem omg_transversal (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_S xfc_T) {y y' : Fin m} (hy : ¬ AtHub y) (hy' : ¬ AtHub y')
    (l k : Fin n) (hl : l.val ≠ 0) (hk : k.val ≠ 0) (hlk : l ≠ k) :
    omg_bet P (.inl y) (.inr l) (.inr k) (.inr (prv l)) (.inr l) (.inr (prv k)) -
        omg_bet P (.inl y) (.inr l) (.inr k) (.inr (prv l)) (.inr l) (.inr k) =
      omg_bet P (.inl y') (.inr l) (.inr k) (.inr (prv l)) (.inr l) (.inr (prv k)) -
        omg_bet P (.inl y') (.inr l) (.inr k) (.inr (prv l)) (.inr l) (.inr k) := by
  have hn2 : 2 ≤ n := by omega
  have hdl : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have htl : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have hdk : (eight hm hn).hd (.inr (prv k)) = .inr k := by
    change vB _ (nxt (prv k)) = _
    rw [nxt_prv, vB_of_ne _ hk]
  have htk : (eight hm hn).tl (.inr k) = .inr k := by
    change vB _ k = _
    rw [vB_of_ne _ hk]
  have nl : (.inr (prv l) : Fin m ⊕ Fin n) ≠ .inr l := fun h =>
    prv_ne_self hn2 l (Sum.inr.inj h)
  have nk : (.inr (prv k) : Fin m ⊕ Fin n) ≠ .inr k := fun h =>
    prv_ne_self hn2 k (Sum.inr.inj h)
  have zw : (.inr l : Fin m ⊕ Fin n) ≠ .inr k := fun h => hlk (Sum.inr.inj h)
  have off : ∀ (x : Fin m) (j : Fin n),
      (.inr j : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inl x) ∧
        (.inr j : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inl x) := fun x j =>
    ⟨fun h => (by simp [eight, tlE] at h), fun h => (by simp [eight, hdE] at h)⟩
  have h1 := hK (.inl y) (.inr l) (.inr k) zw (off y l).1 (off y l).2 (off y k).1 (off y k).2
    (.inr (prv l)) (.inr l) (.inr (prv k)) (.inr k) nl (Or.inr hdl.symm) (Or.inl htl.symm)
    nk (Or.inr hdk.symm) (Or.inl htk.symm)
  have h2 := hK (.inl y') (.inr l) (.inr k) zw (off y' l).1 (off y' l).2 (off y' k).1
    (off y' k).2 (.inr (prv l)) (.inr l) (.inr (prv k)) (.inr k) nl (Or.inr hdl.symm)
    (Or.inl htl.symm) nk (Or.inr hdk.symm) (Or.inl htk.symm)
  simp only [omg_tvTerm P hB hy hy'] at h1
  unfold omg_bet
  linarith

end ConwayThrackle.Gen.EightHub
