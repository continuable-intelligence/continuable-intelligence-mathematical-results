import CayleyPGroupTimesTwo.ParallelLadder
import CayleyPGroupTimesTwo.TwoCosetPlusRemainder

set_option autoImplicit false

/-!
# The class of the parallel ladder and the remainder of `TwoCosetPlusRemainder` outside it

* `ParallelLadderConfig P S`: a central quotient `φ: P × ℤ₂ → Q` with kernel of prime order and a
  parallel ladder on a 2-factor of two closed words of `Cay(Q; φ S)` (`n ≥ 1`, `¬ 3 ∣ n`) whose
  total voltage `(Π u)(Π v) · Π_i r i (ℓ (w (i + 1)))⁻¹` is `≠ 1`. It contains the ladder on the
  coset factor (`cosetFactor`) and the ladder on a section factor: both are 2-factors of two
  closed words (`labelOfTwo`).
* `hasHamiltonianCycle_of_parallelLadderConfig`: the class lifts
  (`hasHamiltonianCycle_of_parallel_ladder`).
* `LadderRemainder`: `TwoCosetPlusRemainder` with the extra hypothesis `¬ ParallelLadderConfig P S`;
  **`statement_iff_ladderRemainder: Statement ↔ LadderRemainder`**.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **The class of the parallel ladder**. -/
def ParallelLadderConfig (P : Type) [Group P] (S : Set (P × C2)) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (φ : P × C2 →* Q) (x y : Q) (u v : ℕ → P × C2)
    (k n : ℕ) (α β : ℕ → ℕ) (ℓ' : Q → P × C2) (r : ℕ → P × C2),
    Function.Surjective φ ∧ φ.ker ≤ Subgroup.center (P × C2) ∧ (Nat.card φ.ker).Prime ∧
    (∀ i j, i < k → j < k → wordVert φ x u i = wordVert φ x u j → i = j) ∧
    (∀ i j, i < k → j < k → wordVert φ y v i = wordVert φ y v j → i = j) ∧
    (∀ i j, i < k → j < k → wordVert φ x u i ≠ wordVert φ y v j) ∧
    φ (walkProd u k) = 1 ∧ φ (walkProd v k) = 1 ∧ k + k = Fintype.card Q ∧
    1 ≤ n ∧ ¬ 3 ∣ n ∧ StrictMono α ∧ StrictMono β ∧
    (∀ j, α (j + n) = α j + k) ∧ (∀ j, β (j + n) = β j + k) ∧
    (∀ i, parW (succMap φ (labelOfTwo φ x y u v k k)) x y α β i * φ (r i) =
      succMap φ (labelOfTwo φ x y u v k k)
        (parW (succMap φ (labelOfTwo φ x y u v k k)) x y α β (i + 1))) ∧
    (∀ i, i < 2 * n → ℓ' (parW (succMap φ (labelOfTwo φ x y u v k k)) x y α β i) = r i) ∧
    (∀ q, (∀ i, i < 2 * n → parW (succMap φ (labelOfTwo φ x y u v k k)) x y α β i ≠ q) →
      ℓ' q = labelOfTwo φ x y u v k k q) ∧
    (∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S) ∧
    walkProd u k * walkProd v k *
      walkProd (fun i => r i * (labelOfTwo φ x y u v k k
        (parW (succMap φ (labelOfTwo φ x y u v k k)) x y α β (i + 1)))⁻¹) (2 * n) ≠ 1

/-- **The parallel ladder class lifts**. -/
theorem hasHamiltonianCycle_of_parallelLadderConfig {P : Type} [Group P] [Fintype P]
    [DecidableEq P] (S : Set (P × C2)) (h3 : 3 ≤ Fintype.card (P × C2))
    (h : ParallelLadderConfig P S) : HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨Q, _, _, φ, x, y, u, v, k, n, α, β, ℓ', r, hφ, hker, hp, hinju, hinjv, hdisj, hcu, hcv,
    hcard, hn, h3n, hα, hβ, hαn, hβn, hrung, hℓw, hℓoff, hℓ', hν⟩ := h
  exact hasHamiltonianCycle_of_parallel_ladder φ hφ hker hp S (Function.surjInv hφ)
    (Function.surjInv_eq hφ) x y u v k hinju hinjv hdisj hcu hcv hcard n hn h3n α β hα hβ hαn hβn
    _ ℓ' rfl r hrung hℓw hℓoff hℓ' hν h3

/-- **The remainder of `TwoCosetPlusRemainder` outside the parallel ladder class.** -/
def LadderRemainder : Prop :=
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
        ¬ CutSquareConfig p P S → ¬ TwoCosetPlusConfig p P S → ¬ ParallelLadderConfig P S →
        HasHamiltonianCycle (mulCayley S)

/-- `TwoCosetPlusRemainder` from its remainder outside the parallel ladder class. -/
theorem twoCosetPlusRemainder_of_ladderRemainder (h : LadderRemainder) :
    TwoCosetPlusRemainder := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT
  by_cases hL : ParallelLadderConfig P S
  · exact hasHamiltonianCycle_of_parallelLadderConfig S h3 hL
  exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL

/-- The converse: `LadderRemainder` is a case of `Statement`. -/
theorem ladderRemainder_of_statement (h : Statement) : LadderRemainder := by
  intro p hp hp2 P _ _ _ hP _ h3 S hconn _ _ _ _ _ _ _
  exact h p hp hp2 P hP h3 S hconn

/-- **`Statement` is equivalent to its remainder outside the parallel ladder class.** -/
theorem statement_iff_ladderRemainder : Statement ↔ LadderRemainder :=
  ⟨ladderRemainder_of_statement, fun h =>
    statement_of_twoCosetPlusRemainder (twoCosetPlusRemainder_of_ladderRemainder h)⟩

end CayleyPGroupTimesTwo
