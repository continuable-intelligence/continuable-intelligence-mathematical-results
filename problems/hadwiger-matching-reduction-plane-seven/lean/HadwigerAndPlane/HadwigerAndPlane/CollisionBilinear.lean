import Mathlib
import HadwigerAndPlane.CollisionCharacters
import HadwigerAndPlane.CollisionSplit

set_option autoImplicit false

/-!
# Characters of tested cross Gram entries in the bilinear model

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7 (tested primal-channel entries of the two cross Gram blocks,
coefficient tensors, quotient by pins and keys, rank factorization with separated phases, agreement
on a retained cell pair). Definitions and proofs are ours, from mathlib alone; the Lean code of the
claim is not used.

Model: a unit `x` of side A carries nominal vectors `uA x a ∈ 𝔽₂^n` (`a : IA`), a unit `y` of
side B carries `vB y b`; the tested entry `i` is the cross pairing `uA x (α i) ⬝ vB y (β i)` plus
its target bit `τ i`.

* `coeffMat`, `character_phase_eq`: the phase of the character `S` is
  `∑ a, ∑ b, C_S a b (uA x a ⬝ vB y b) + ∑ i ∈ S, τ i` (its coefficient tensor, Section 7).
* `concatImg`, `dot_concatImg`: the images `(X_1, ..., X_t)` in `𝔽₂^(t n)`.
* `bilinear_phase_split`: `C = ∑_j p_j ⊗ q_j + E_A + E_B` with frozen parts whose column (row)
  combinations are constant on the cell gives the phase `imgA x ⬝ imgB y + hA x + hB y` (Section 7).
* `bilinear_phase_split_hyps_witness`: a fixed instance (regression guard, not evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

section Bilinear

variable {XA XB IA IB : Type*} [Fintype IA] [Fintype IB] {n : ℕ}

/-- The coefficient matrix of the character `S`: the number (mod 2) of tested entries of `S`
that pair the nominal slots `a` and `b`. -/
def coeffMat {ι : Type*} [DecidableEq IA] [DecidableEq IB] (α : ι → IA) (β : ι → IB)
    (S : Finset ι) (a : IA) (b : IB) : ZMod 2 :=
  ∑ i ∈ S, if α i = a ∧ β i = b then 1 else 0

theorem character_phase_eq {ι : Type*} [DecidableEq IA] [DecidableEq IB] (α : ι → IA)
    (β : ι → IB) (τ : ι → ZMod 2) (S : Finset ι) (u : IA → Fin n → ZMod 2)
    (v : IB → Fin n → ZMod 2) :
    ∑ i ∈ S, (u (α i) ⬝ᵥ v (β i) + τ i) =
      ∑ a, ∑ b, coeffMat α β S a b * (u a ⬝ᵥ v b) + ∑ i ∈ S, τ i := by
  rw [Finset.sum_add_distrib]
  congr 1
  unfold coeffMat
  simp only [Finset.sum_mul]
  calc ∑ i ∈ S, u (α i) ⬝ᵥ v (β i)
      = ∑ i ∈ S, ∑ a, ∑ b, (if α i = a ∧ β i = b then (1 : ZMod 2) else 0) * (u a ⬝ᵥ v b) := by
        refine sum_congr rfl fun i _ => ?_
        simp [ite_and]
    _ = ∑ a, ∑ i ∈ S, ∑ b, (if α i = a ∧ β i = b then (1 : ZMod 2) else 0) * (u a ⬝ᵥ v b) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i ∈ S, (if α i = a ∧ β i = b then (1 : ZMod 2) else 0) * (u a ⬝ᵥ v b) :=
        sum_congr rfl fun a _ => Finset.sum_comm

/-- The concatenated images `(X_1, ..., X_t)` with `X_j = ∑ a, p j a • u x a`. -/
def concatImg {X I : Type*} [Fintype I] {t : ℕ} (p : Fin t → I → ZMod 2)
    (u : X → I → Fin n → ZMod 2) (x : X) : Fin (t * n) → ZMod 2 :=
  fun k => (∑ a, p (finProdFinEquiv.symm k).1 a • u x a) (finProdFinEquiv.symm k).2

theorem dot_concatImg {t : ℕ} (p : Fin t → IA → ZMod 2) (q : Fin t → IB → ZMod 2)
    (uA : XA → IA → Fin n → ZMod 2) (vB : XB → IB → Fin n → ZMod 2) (x : XA) (y : XB) :
    concatImg p uA x ⬝ᵥ concatImg q vB y =
      ∑ j, (∑ a, p j a • uA x a) ⬝ᵥ (∑ b, q j b • vB y b) := by
  unfold concatImg dotProduct
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

/-- Section 7: a coefficient matrix `C = ∑_j p_j ⊗ q_j + E_A + E_B` whose frozen part `E_A` has
column combinations constant (`fA`) on the cell `cA` and `E_B` row combinations constant (`fB`) on
`cB` gives, on `cA × cB`, the phase `imgA x ⬝ imgB y + hA x + hB y`. -/
theorem bilinear_phase_split {t : ℕ} (uA : XA → IA → Fin n → ZMod 2)
    (vB : XB → IB → Fin n → ZMod 2) (C : IA → IB → ZMod 2) (p : Fin t → IA → ZMod 2)
    (q : Fin t → IB → ZMod 2) (EA EB : IA → IB → ZMod 2)
    (hC : ∀ a b, C a b = ∑ j, p j a * q j b + EA a b + EB a b) (cA : Finset XA)
    (cB : Finset XB) (fA : IB → Fin n → ZMod 2) (fB : IA → Fin n → ZMod 2)
    (hEA : ∀ x ∈ cA, ∀ b, ∑ a, EA a b • uA x a = fA b)
    (hEB : ∀ y ∈ cB, ∀ a, ∑ b, EB a b • vB y b = fB a) :
    ∀ x ∈ cA, ∀ y ∈ cB, ∑ a, ∑ b, C a b * (uA x a ⬝ᵥ vB y b) =
      concatImg p uA x ⬝ᵥ concatImg q vB y + (∑ a, uA x a ⬝ᵥ fB a) +
        ∑ b, fA b ⬝ᵥ vB y b := by
  intro x hx y hy
  have hP : ∑ a, ∑ b, (∑ j, p j a * q j b) * (uA x a ⬝ᵥ vB y b) =
      concatImg p uA x ⬝ᵥ concatImg q vB y := by
    rw [dot_concatImg]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    calc ∑ a, ∑ b, ∑ j, p j a * q j b * (uA x a ⬝ᵥ vB y b)
        = ∑ a, ∑ j, ∑ b, p j a * q j b * (uA x a ⬝ᵥ vB y b) :=
          sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, p j a * q j b * (uA x a ⬝ᵥ vB y b) := Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, q j b * (p j a * (uA x a ⬝ᵥ vB y b)) :=
          sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = ∑ j, ∑ b, ∑ a, q j b * (p j a * (uA x a ⬝ᵥ vB y b)) :=
          sum_congr rfl fun j _ => Finset.sum_comm
  have hA : ∑ a, ∑ b, EA a b * (uA x a ⬝ᵥ vB y b) = ∑ b, fA b ⬝ᵥ vB y b := by
    simp_rw [← hEA x hx, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    exact Finset.sum_comm
  have hB : ∑ a, ∑ b, EB a b * (uA x a ⬝ᵥ vB y b) = ∑ a, uA x a ⬝ᵥ fB a := by
    simp_rw [← hEB y hy, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simp_rw [hC, add_mul, Finset.sum_add_distrib]
  rw [hP, hA, hB]
  ring

end Bilinear

/-- The hypotheses of `bilinear_phase_split` hold on `Unit` cells with `n = 1`, `t = 1`,
`C = p = q = 1`, `E_A = E_B = 0` and `fA = fB = 0` (regression guard, not evidence). -/
theorem bilinear_phase_split_hyps_witness :
    (∀ (_a : Unit) (_b : Unit), (1 : ZMod 2) =
        ∑ _j : Fin 1, (1 : ZMod 2) * 1 + 0 + 0) ∧
      (∀ x ∈ (univ : Finset Unit), ∀ b : Unit,
        ∑ _a : Unit, (0 : ZMod 2) • (fun (_ : Unit) (_ : Unit) => (1 : Fin 1 → ZMod 2)) x b =
          (0 : Fin 1 → ZMod 2)) := by
  refine ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

end HadwigerAndPlane
