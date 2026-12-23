import CayleyPGroupTimesTwo.ExchangeSquareRef

set_option autoImplicit false

/-!
# An admissible kernel from a central commutator of order `p` (law, the choice of `N`)

The square switch of `ExchangeSquareRef.lean`
needs a central `N` of order `p`, `N ≠ P`, with `⁅b, a⁆ ∈ N × 1`. A pair of labels whose commutator
in `P` is central of order `p` gives it: `N = ⟨⁅b.1, a.1⁆⟩`.

* `zpowers_commutator_admissible`: `⁅b, a⁆` central, `≠ 1`, `⁅b, a⁆ ^ p = 1` (`p` prime) ⟹
  `⟨⁅b, a⁆⟩ ≤ Z(P)`, `|⟨⁅b, a⁆⟩| = p`, `⟨⁅b, a⁆⟩ ≠ ⊤`.
* `commutatorElement_mem_prod_bot`: in `P × C` with `C` commutative, `⁅b.1, a.1⁆ ∈ N` ⟹
  `⁅b, a⁆ ∈ N × 1`.

Every statement is uniform in the groups and the labels; no enumeration.
-/

namespace CayleyPGroupTimesTwo

section ExchangeSquareN

open scoped commutatorElement

/-- **A central commutator of prime order generates an admissible kernel.** -/
theorem zpowers_commutator_admissible {p : ℕ} (hp : p.Prime) {P : Type} [Group P] {a b : P}
    (hc : ⁅b, a⁆ ∈ Subgroup.center P) (hne : ⁅b, a⁆ ≠ 1) (hpow : ⁅b, a⁆ ^ p = 1) :
    Subgroup.zpowers ⁅b, a⁆ ≤ Subgroup.center P ∧ Nat.card (Subgroup.zpowers ⁅b, a⁆) = p ∧
      Subgroup.zpowers ⁅b, a⁆ ≠ ⊤ := by
  have := Fact.mk hp
  refine ⟨(Subgroup.zpowers_le).2 hc, ?_, fun htop => hne ?_⟩
  · rw [Nat.card_zpowers, orderOf_eq_prime hpow hne]
  · set c := ⁅b, a⁆ with hcdef
    have ha : a ∈ Subgroup.zpowers c := htop ▸ Subgroup.mem_top a
    have hb : b ∈ Subgroup.zpowers c := htop ▸ Subgroup.mem_top b
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 ha
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hb
    have key : b * a = a * b := by
      rw [← hi, ← hj]
      exact (Commute.zpow_zpow_self c j i).eq
    exact commutatorElement_eq_one_iff_mul_comm.2 key

/-- The commutator of two elements of `P × C` (`C` commutative) lies in `N × 1` when that of their
first coordinates lies in `N`. -/
theorem commutatorElement_mem_prod_bot {P C : Type} [Group P] [CommGroup C] (N : Subgroup P)
    (a b : P × C) (h : ⁅b.1, a.1⁆ ∈ N) : ⁅b, a⁆ ∈ N.prod ⊥ := by
  rw [Subgroup.mem_prod, Subgroup.mem_bot]
  refine ⟨?_, ?_⟩
  · simpa only [commutatorElement_def, Prod.fst_mul, Prod.fst_inv] using h
  · simp only [commutatorElement_def, Prod.snd_mul, Prod.snd_inv]
    rw [mul_comm b.2 a.2]
    group

end ExchangeSquareN

end CayleyPGroupTimesTwo
