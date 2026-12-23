import CayleyPGroupTimesTwo.TranslateCycle

set_option autoImplicit false

/-!
# A non-cyclic commutator subgroup outside the small class has order at least `p³`

For a finite `p`-group `P` whose commutator subgroup `P'` is not cyclic and is not of order at
most `p²` with exponent `p`, the order of `P'` is at least `p³`
(**`pow_three_le_card_commutator`**). These are the hypotheses on `P'` of `NoLiftRemainderMin`
together with a non-cyclic `P'`; a group with `|P'| = p²` (such as `C3 ≀ C3`) never meets them.

Uniform in `p` and `P`.
-/

namespace CayleyPGroupTimesTwo

/-- **A non-cyclic commutator subgroup outside the small class has order at least `p³`.** -/
theorem pow_three_le_card_commutator {p : ℕ} (hp : p.Prime) (P : Type) [Group P] [Finite P]
    (hP : IsPGroup p P) (hnc : ¬ IsCyclic (commutator P))
    (hsmall : ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1)) :
    p ^ 3 ≤ Nat.card (commutator P) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup (commutator P)).exists_card_eq
  by_contra hlt
  rw [hk] at hlt
  have hk2 : k ≤ 2 := by
    by_contra h
    exact hlt (Nat.pow_le_pow_right hp.pos (by omega))
  refine hsmall ⟨by rw [hk]; exact Nat.pow_le_pow_right hp.pos hk2, fun e he => ?_⟩
  have hd := orderOf_dvd_natCard (⟨e, he⟩ : commutator P)
  rw [hk] at hd
  obtain ⟨i, hik, hi⟩ := (Nat.dvd_prime_pow hp).1 hd
  rcases Nat.lt_or_ge i k with h | h
  · have hdvd : orderOf (⟨e, he⟩ : commutator P) ∣ p := by
      rw [hi]
      exact (pow_dvd_pow p (by omega : i ≤ 1)).trans (pow_one p).dvd
    have h1 := congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.1 hdvd)
    simpa using h1
  · exact absurd (isCyclic_of_orderOf_eq_card _ (by rw [hi, hk, show i = k by omega])) hnc

end CayleyPGroupTimesTwo
