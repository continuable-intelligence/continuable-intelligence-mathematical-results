import DepolarizingThreshold.LiftedSOSMono
import DepolarizingThreshold.Tensor

/-! The second lifting level is a down-set in the number of uses.

For a trace-preserving Kraus family `K` the Heisenberg map of `K^{⊗(n+1)}` sends `1 ⊗ L` to
`1 ⊗ Φ_{K^{⊗n}}(L)` (`adjointMap_padFirst`). Evaluated on the input `|a₀⟩ ⊗ x` (`padVec`) the
Schwarz value of `n + 1` uses at `1 ⊗ L` is the Schwarz value of `n` uses at `(x, L)`
(`schwarzValue_padFirst`), the norm is kept (`star_padVec_dot`), and both second-level vectors
of `n + 1` uses are images of those of `n` uses under one fixed matrix `padSecond`
(`secondVec_padVec`, `secondVecB_padVec`). A second-level certificate `(P, Q)` on `n + 1` uses
therefore gives the certificate `(Bᴴ P B, Bᴴ Q B)` on `n` uses
(`levelTwoSOS_krausPow_of_succ`): the square of `L = 1` on the added site, the law of
`schwarzTest_krausPow_of_succ` on the second level. Hence the class is a down-set in the number
of uses (`levelTwoSOS_krausPow_mono`); with its monotonicity in the noise
(`levelTwoSOS_depolarizing_mono`) the second-level threshold is nondecreasing in `m`
(`levelTwoSOS_depolarizing_of_le_of_le`), and a cofinal family of numbers of uses gives zero
capacity (`zeroCapacity_of_levelTwoSOS_cofinal`).
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Ladder

variable {κ α β : Type*}

/-- The input of `n` sites placed on `n + 1` sites with the first site at `a₀`. -/
def padVec [DecidableEq α] (a0 : α) {n : ℕ} (x : (Fin n → α) → ℂ) : (Fin (n + 1) → α) → ℂ :=
  fun a => if a 0 = a0 then x (Fin.tail a) else 0

/-- The weight of a second-level index of `n + 1` sites under the padding: the first site of both
copies of the input at `a₀`, the first site of `L` on the diagonal. -/
def padWeight [DecidableEq α] [DecidableEq β] (a0 : α) {n : ℕ}
    (s : (Fin (n + 1) → α) × (Fin (n + 1) → α) × (Fin (n + 1) → β) × (Fin (n + 1) → β)) : ℂ :=
  (if s.1 0 = a0 then 1 else 0) * (if s.2.1 0 = a0 then 1 else 0) *
    (1 : Matrix β β ℂ) (s.2.2.1 0) (s.2.2.2 0)

/-- The embedding of the second-level vectors of `n` sites into those of `n + 1` sites. -/
def padSecond [DecidableEq α] [DecidableEq β] (a0 : α) (n : ℕ) :
    Matrix ((Fin (n + 1) → α) × (Fin (n + 1) → α) × (Fin (n + 1) → β) × (Fin (n + 1) → β))
      ((Fin n → α) × (Fin n → α) × (Fin n → β) × (Fin n → β)) ℂ :=
  of fun s t => if t = (Fin.tail s.1, Fin.tail s.2.1, Fin.tail s.2.2.1, Fin.tail s.2.2.2) then
    padWeight a0 s else 0

theorem padSecond_mulVec [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (a0 : α)
    {n : ℕ} (z : (Fin n → α) × (Fin n → α) × (Fin n → β) × (Fin n → β) → ℂ)
    (s : (Fin (n + 1) → α) × (Fin (n + 1) → α) × (Fin (n + 1) → β) × (Fin (n + 1) → β)) :
    (padSecond a0 n *ᵥ z) s =
      padWeight a0 s * z (Fin.tail s.1, Fin.tail s.2.1, Fin.tail s.2.2.1, Fin.tail s.2.2.2) := by
  simp only [mulVec, dotProduct, padSecond, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem secondVec_padVec [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (a0 : α)
    {n : ℕ} (x : (Fin n → α) → ℂ) (L : Matrix (Fin n → β) (Fin n → β) ℂ) :
    secondVec (padVec a0 x) (padFirst L) = padSecond a0 n *ᵥ secondVec x L := by
  ext s
  rw [padSecond_mulVec]
  simp only [secondVec, liftVec, padVec, padFirst_apply, padWeight, star_mul', star_one_apply]
  split_ifs <;> ring

theorem secondVecB_padVec [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (a0 : α)
    {n : ℕ} (x : (Fin n → α) → ℂ) (L : Matrix (Fin n → β) (Fin n → β) ℂ) :
    secondVecB (padVec a0 x) (padFirst L) = padSecond a0 n *ᵥ secondVecB x L := by
  ext s
  rw [padSecond_mulVec]
  simp only [secondVecB, liftVecB, padVec, padFirst_apply, padWeight]
  split_ifs <;> ring

theorem star_padVec_dot [DecidableEq α] [Fintype α] (a0 : α) {n : ℕ} (x : (Fin n → α) → ℂ) :
    star (padVec a0 x) ⬝ᵥ padVec a0 x = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_cons, Finset.sum_eq_single a0]
  · simp [padVec]
  · intro c _ hc
    simp [padVec, hc]
  · simp

theorem mulVec_padFirst_padVec [DecidableEq α] [Fintype α] (a0 : α) {n : ℕ}
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) (x : (Fin n → α) → ℂ) (a : Fin (n + 1) → α) :
    (padFirst M *ᵥ padVec a0 x) a = (if a 0 = a0 then 1 else 0) * (M *ᵥ x) (Fin.tail a) := by
  simp only [mulVec, dotProduct, padFirst_apply]
  rw [sum_cons, Finset.sum_eq_single a0]
  · simp only [padVec, Fin.cons_zero, Fin.tail_cons, if_true, one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · intro c _ hc
    simp [padVec, hc]
  · simp

theorem dot_padFirst_padVec [DecidableEq α] [Fintype α] (a0 : α) {n : ℕ}
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) (x : (Fin n → α) → ℂ) :
    star (padVec a0 x) ⬝ᵥ (padFirst M *ᵥ padVec a0 x) = star x ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, mulVec_padFirst_padVec]
  rw [sum_cons, Finset.sum_eq_single a0]
  · simp [padVec]
  · intro c _ hc
    simp [padVec, hc]
  · simp

/-- The Schwarz value of `n + 1` uses at `(|a₀⟩ ⊗ x, 1 ⊗ L)` is the Schwarz value of `n` uses at
`(x, L)`. -/
theorem schwarzValue_padFirst [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) (a0 : α) {n : ℕ}
    (x : (Fin n → α) → ℂ) (L : Matrix (Fin n → β) (Fin n → β) ℂ) :
    schwarzValue (krausPow K (n + 1)) (padVec a0 x) (padFirst L) =
      schwarzValue (krausPow K n) x L := by
  have hM : adjointMap (krausPow K (n + 1))
        (padFirst L * (padFirst L)ᴴ + (padFirst L)ᴴ * padFirst L) -
      (2 : ℂ) • (adjointMap (krausPow K (n + 1)) (padFirst L) *
        (adjointMap (krausPow K (n + 1)) (padFirst L))ᴴ) =
      padFirst (adjointMap (krausPow K n) (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap (krausPow K n) L * (adjointMap (krausPow K n) L)ᴴ)) := by
    rw [padFirst_conjTranspose, padFirst_mul, padFirst_mul, ← padFirst_add, adjointMap_padFirst hK,
      adjointMap_padFirst hK, padFirst_conjTranspose, padFirst_mul, ← padFirst_smul,
      ← padFirst_sub]
  unfold schwarzValue
  rw [hM, dot_padFirst_padVec]

/-- The second level on `n + 1` uses gives the second level on `n` uses. -/
theorem levelTwoSOS_krausPow_of_succ [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty α] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) {n : ℕ}
    (h : LevelTwoSOS (krausPow K (n + 1))) : LevelTwoSOS (krausPow K n) := by
  classical
  obtain ⟨a0⟩ := ‹Nonempty α›
  obtain ⟨P, Q, hP, hQ, hid⟩ := h
  refine ⟨(padSecond a0 n)ᴴ * P * padSecond a0 n, (padSecond a0 n)ᴴ * Q * padSecond a0 n,
    hP.conjTranspose_mul_mul_same _, hQ.conjTranspose_mul_mul_same _, fun x L => ?_⟩
  have e := hid (padVec a0 x) (padFirst L)
  rw [schwarzValue_padFirst hK, star_padVec_dot, secondVec_padVec, secondVecB_padVec] at e
  rw [congruence_quadratic_form, congruence_quadratic_form]
  exact e

/-- The second level is a down-set in the number of uses. -/
theorem levelTwoSOS_krausPow_mono [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty α] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) {m n : ℕ}
    (hmn : m ≤ n) (h : LevelTwoSOS (krausPow K n)) : LevelTwoSOS (krausPow K m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (levelTwoSOS_krausPow_of_succ hK h)

end Ladder

/-- The second level of `D_p` passes from `(n, p)` to every `(m, p')` with `m ≤ n` and
`p ≤ p' ≤ 3/4`. -/
theorem levelTwoSOS_depolarizing_of_le_of_le {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p')
    (hp' : p' ≤ 3 / 4) {m n : ℕ} (hmn : m ≤ n) (h : LevelTwoSOS (krausPow (depolarizing p) n)) :
    LevelTwoSOS (krausPow (depolarizing p') m) :=
  levelTwoSOS_depolarizing_mono h0 hpp' hp'
    (levelTwoSOS_krausPow_mono (depolarizing_isTracePreserving h0 (by linarith)) hmn h)

/-- A cofinal family of numbers of uses in the second level gives zero capacity. -/
theorem zeroCapacity_of_levelTwoSOS_cofinal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : ∀ m : ℕ, ∃ n, m ≤ n ∧ LevelTwoSOS (krausPow (depolarizing p) n)) : ZeroCapacity p :=
  zeroCapacity_of_levelTwoSOS h0 h1 fun m => by
    obtain ⟨n, hmn, hn⟩ := h m
    exact levelTwoSOS_krausPow_mono (depolarizing_isTracePreserving h0 h1) hmn hn

end DepolarizingThreshold
