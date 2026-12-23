import CayleyPGroupTimesTwo.TwoCosets
import CayleyPGroupTimesTwo.LargeCommutator
import BurnsideBasis.Frattini

set_option autoImplicit false

/-!
# The class, and the remainder of `LargeCommutatorResidual`

* `TwoCosetConfig p P S`: an odd label `(a₁, ζ) ∈ S` and a set `T` of first coordinates of even
  labels with `⟨T⟩ = P`, `s₁ ∈ T`, `⟨T \ {s₁}⟩ ≠ P`, such that `c = [a₁, s₁]` is central, `c ≠ 1`,
  `c ^ p = 1`.
* `hasHamiltonianCycle_of_twoCosetConfig`: in this class `mulCayley S` is Hamiltonian
  (`hasHamiltonianCycle_of_two_cosets` with `N = ⟨c⟩`; the cut `⟨T \ {s₁}⟩N ≠ P` follows from
  `⟨T \ {s₁}⟩ ≠ P` because `c ∈ Φ(P)` is a non-generator).
* `TwoCosetRemainder`: `LargeCommutatorResidual` with the extra hypothesis
  `¬ TwoCosetConfig p P S`; `statement_iff_twoCosetRemainder: Statement ↔ TwoCosetRemainder`.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

/-- **The class.** -/
def TwoCosetConfig (p : ℕ) (P : Type) [Group P] (S : Set (P × C2)) : Prop :=
  ∃ (a₁ s₁ : P) (T : Set P), (a₁, zeta) ∈ S ∧ ⁅a₁, s₁⁆ ∈ Subgroup.center P ∧ ⁅a₁, s₁⁆ ≠ 1 ∧
    ⁅a₁, s₁⁆ ^ p = 1 ∧ (∀ t ∈ T, (t, (1 : C2)) ∈ S) ∧ s₁ ∈ T ∧ Subgroup.closure T = ⊤ ∧
    Subgroup.closure (T \ {s₁}) ≠ ⊤

/-- **In intrinsic form.** -/
theorem hasHamiltonianCycle_of_twoCosetConfig {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2))
    (h : TwoCosetConfig p P S) : HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a₁, s₁, T, ha, hcZ, hc1, hcp, hTS, hs₁, hgen, hcut⟩ := h
  have hNc : Subgroup.zpowers ⁅a₁, s₁⁆ ≤ Subgroup.center P := (Subgroup.zpowers_le).2 hcZ
  have hNp : Nat.card (Subgroup.zpowers ⁅a₁, s₁⁆) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hcp hc1]
  refine hasHamiltonianCycle_of_two_cosets hp hp2 hP (Subgroup.zpowers ⁅a₁, s₁⁆) hNc hNp S ha
    (Subgroup.mem_zpowers _) hc1 T hTS hs₁ (by rw [hgen, top_sup_eq]) ?_
  intro htop
  apply hcut
  apply frattini_nongenerating
  rw [eq_top_iff, ← htop]
  exact sup_le_sup_left
    ((Subgroup.zpowers_le).2 (BurnsideBasis.commutatorElement_mem_frattini hP a₁ s₁)) _

/-- **The remainder of `LargeCommutatorResidual` outside the class.** -/
def TwoCosetRemainder : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      (∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2)) →
      3 ≤ Fintype.card (P × C2) →
      ∀ S : Set (P × C2), (mulCayley S).Connected → ((1 : P), zeta) ∉ S →
        Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤ →
        (∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) →
        ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1) →
        ¬ TwoCosetConfig p P S →
        HasHamiltonianCycle (mulCayley S)

/-- `LargeCommutatorResidual` from its remainder outside the class. -/
theorem largeCommutatorResidual_of_twoCosetRemainder (h : TwoCosetRemainder) :
    LargeCommutatorResidual := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD
  by_cases hT : TwoCosetConfig p P S
  · exact hasHamiltonianCycle_of_twoCosetConfig hp hp2 hP S hT
  · exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hT

/-- **`Statement` from the remainder outside the class.** -/
theorem statement_of_twoCosetRemainder (h : TwoCosetRemainder) : Statement :=
  statement_of_largeCommutatorResidual (largeCommutatorResidual_of_twoCosetRemainder h)

/-- The converse: `TwoCosetRemainder` is a case of `Statement`. -/
theorem twoCosetRemainder_of_statement (h : Statement) : TwoCosetRemainder := by
  intro p hp hp2 P _ _ _ hP _ h3 S hconn _ _ _ _ _
  exact h p hp hp2 P hP h3 S hconn

/-- **`Statement` is equivalent to its remainder outside the class.** -/
theorem statement_iff_twoCosetRemainder : Statement ↔ TwoCosetRemainder :=
  ⟨twoCosetRemainder_of_statement, statement_of_twoCosetRemainder⟩

end CayleyPGroupTimesTwo
