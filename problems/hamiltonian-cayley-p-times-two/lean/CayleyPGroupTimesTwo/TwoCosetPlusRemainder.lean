import CayleyPGroupTimesTwo.TwoCosetsPlus
import CayleyPGroupTimesTwo.TwoCosetRemainder

set_option autoImplicit false

/-!
# The classes ⁺ and "cut square", and the remainder of `LargeCommutatorResidual`

* `CutSquareConfig p P S`: a central `N` of order `p`, first coordinates `T` of even labels with
  `⟨T⟩N = P`, a cut label `σ ∈ T` (`⟨T \ {σ}⟩N ≠ P`) and odd labels `a`, `b` with
  `a₁ σ b₁ σ⁻¹ ∈ N \ {1}` (`hasHamiltonianCycle_of_cut_square`).
* `TwoCosetPlusConfig p P S`: the same data with two cut labels `σ`, `τ` and four odd labels whose
  square values `a₁ τ b₁ σ⁻¹`, `a'₁ τ b'₁ σ⁻¹` lie in `N` and differ
  (`hasHamiltonianCycle_of_two_cosets_plus`⁺).
* `cutSquareConfig_of_twoCosetConfig`: the class lies in `CutSquareConfig`
  (`N = ⟨[a₁, s₁]⟩`, `b = a⁻¹`), so the remainder below is a part of `TwoCosetRemainder`.
* `TwoCosetPlusRemainder`: `LargeCommutatorResidual` with the extra hypotheses
  `¬ CutSquareConfig p P S` and `¬ TwoCosetPlusConfig p P S`;
  `statement_iff_twoCosetPlusRemainder: Statement ↔ TwoCosetPlusRemainder`.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

/-- **The class of `hasHamiltonianCycle_of_cut_square`.** -/
def CutSquareConfig (p : ℕ) (P : Type) [Group P] (S : Set (P × C2)) : Prop :=
  ∃ (N : Subgroup P) (T : Set P) (σ : P) (a b : P × C2),
    N ≤ Subgroup.center P ∧ Nat.card N = p ∧ (∀ t ∈ T, (t, (1 : C2)) ∈ S) ∧ σ ∈ T ∧
    Subgroup.closure T ⊔ N = ⊤ ∧ Subgroup.closure (T \ {σ}) ⊔ N ≠ ⊤ ∧
    (a ∈ S ∨ a⁻¹ ∈ S) ∧ (b ∈ S ∨ b⁻¹ ∈ S) ∧ a.2 = zeta ∧ b.2 = zeta ∧
    a.1 * σ * b.1 * σ⁻¹ ∈ N ∧ a.1 * σ * b.1 * σ⁻¹ ≠ 1

/-- **The class ⁺.** -/
def TwoCosetPlusConfig (p : ℕ) (P : Type) [Group P] (S : Set (P × C2)) : Prop :=
  ∃ (N : Subgroup P) (T : Set P) (σ τ : P) (a b a' b' : P × C2),
    N ≤ Subgroup.center P ∧ Nat.card N = p ∧ (∀ t ∈ T, (t, (1 : C2)) ∈ S) ∧ σ ∈ T ∧
    Subgroup.closure T ⊔ N = ⊤ ∧ Subgroup.closure (T \ {σ}) ⊔ N ≠ ⊤ ∧
    Subgroup.closure (T \ {τ}) ⊔ N ≠ ⊤ ∧
    (a ∈ S ∨ a⁻¹ ∈ S) ∧ (b ∈ S ∨ b⁻¹ ∈ S) ∧ (a' ∈ S ∨ a'⁻¹ ∈ S) ∧ (b' ∈ S ∨ b'⁻¹ ∈ S) ∧
    a.2 = zeta ∧ b.2 = zeta ∧ a'.2 = zeta ∧ b'.2 = zeta ∧
    a.1 * τ * b.1 * σ⁻¹ ∈ N ∧ a'.1 * τ * b'.1 * σ⁻¹ ∈ N ∧
    a'.1 * τ * b'.1 * σ⁻¹ ≠ a.1 * τ * b.1 * σ⁻¹

/-- **Step "cut square" in intrinsic form.** -/
theorem hasHamiltonianCycle_of_cutSquareConfig {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2))
    (h : CutSquareConfig p P S) : HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨N, T, σ, a, b, hNc, hNp, hTS, hσ, hgen, hcut, ha, hb, ha2, hb2, hc, hc1⟩ := h
  exact hasHamiltonianCycle_of_cut_square hp hp2 hP N hNc hNp S T hTS hσ hgen hcut ha hb ha2 hb2
    hc hc1

/-- **⁺ in intrinsic form.** -/
theorem hasHamiltonianCycle_of_twoCosetPlusConfig {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2))
    (h : TwoCosetPlusConfig p P S) : HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨N, T, σ, τ, a, b, a', b', hNc, hNp, hTS, hσ, hgen, hcutσ, hcutτ, ha, hb, ha', hb',
    ha2, hb2, ha'2, hb'2, hc, hc', hne⟩ := h
  exact hasHamiltonianCycle_of_two_cosets_plus hp hp2 hP N hNc hNp S T hTS hσ hgen hcutσ hcutτ
    ha hb ha' hb' ha2 hb2 ha'2 hb'2 hc hc' hne

/-- **The class lies in the class "cut square"** (`N = ⟨[a₁, s₁]⟩`, `b = a⁻¹`; the
cut `⟨T \ {s₁}⟩N ≠ P` because `[a₁, s₁] ∈ Φ(P)`). -/
theorem cutSquareConfig_of_twoCosetConfig {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (S : Set (P × C2)) (h : TwoCosetConfig p P S) :
    CutSquareConfig p P S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a₁, s₁, T, ha, hcZ, hc1, hcp, hTS, hs₁, hgen, hcut⟩ := h
  have hNc : Subgroup.zpowers ⁅a₁, s₁⁆ ≤ Subgroup.center P := (Subgroup.zpowers_le).2 hcZ
  have hNp : Nat.card (Subgroup.zpowers ⁅a₁, s₁⁆) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hcp hc1]
  have hzinv : (((a₁, zeta) : P × C2)⁻¹).2 = zeta := by
    rw [Prod.snd_inv]
    exact inv_eq_of_mul_eq_one_right zeta_mul_zeta
  have hval : ((a₁, zeta) : P × C2).1 * s₁ * (((a₁, zeta) : P × C2)⁻¹).1 * s₁⁻¹ = ⁅a₁, s₁⁆ := by
    rw [Prod.fst_inv, commutatorElement_def]
  refine ⟨Subgroup.zpowers ⁅a₁, s₁⁆, T, s₁, (a₁, zeta), (a₁, zeta)⁻¹, hNc, hNp, hTS, hs₁,
    by rw [hgen, top_sup_eq], ?_, Or.inl ha, Or.inr (by rw [inv_inv]; exact ha), rfl, hzinv,
    by rw [hval]; exact Subgroup.mem_zpowers _, by rw [hval]; exact hc1⟩
  intro htop
  apply hcut
  apply frattini_nongenerating
  rw [eq_top_iff, ← htop]
  exact sup_le_sup_left
    ((Subgroup.zpowers_le).2 (BurnsideBasis.commutatorElement_mem_frattini hP a₁ s₁)) _

/-- **The remainder of `LargeCommutatorResidual` outside the classes "cut square" and "two
cosets".** -/
def TwoCosetPlusRemainder : Prop :=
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
        ¬ CutSquareConfig p P S → ¬ TwoCosetPlusConfig p P S →
        HasHamiltonianCycle (mulCayley S)

/-- `LargeCommutatorResidual` from its remainder outside the two classes. -/
theorem largeCommutatorResidual_of_twoCosetPlusRemainder (h : TwoCosetPlusRemainder) :
    LargeCommutatorResidual := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD
  by_cases hC : CutSquareConfig p P S
  · exact hasHamiltonianCycle_of_cutSquareConfig hp hp2 hP S hC
  by_cases hT : TwoCosetPlusConfig p P S
  · exact hasHamiltonianCycle_of_twoCosetPlusConfig hp hp2 hP S hT
  exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT

/-- **`Statement` from the remainder outside the classes "cut square" and "two cosets".** -/
theorem statement_of_twoCosetPlusRemainder (h : TwoCosetPlusRemainder) : Statement :=
  statement_of_largeCommutatorResidual (largeCommutatorResidual_of_twoCosetPlusRemainder h)

/-- The converse: `TwoCosetPlusRemainder` is a case of `Statement`. -/
theorem twoCosetPlusRemainder_of_statement (h : Statement) : TwoCosetPlusRemainder := by
  intro p hp hp2 P _ _ _ hP _ h3 S hconn _ _ _ _ _ _
  exact h p hp hp2 P hP h3 S hconn

/-- **`Statement` is equivalent to its remainder outside the classes "cut square" and "two
cosets".** -/
theorem statement_iff_twoCosetPlusRemainder : Statement ↔ TwoCosetPlusRemainder :=
  ⟨twoCosetPlusRemainder_of_statement, statement_of_twoCosetPlusRemainder⟩

/-- The new remainder lies inside `TwoCosetRemainder`: its hypotheses exclude the class. -/
theorem not_twoCosetConfig_of_not_cutSquareConfig {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (S : Set (P × C2)) (h : ¬ CutSquareConfig p P S) :
    ¬ TwoCosetConfig p P S :=
  fun hT => h (cutSquareConfig_of_twoCosetConfig hp hP S hT)

end CayleyPGroupTimesTwo
