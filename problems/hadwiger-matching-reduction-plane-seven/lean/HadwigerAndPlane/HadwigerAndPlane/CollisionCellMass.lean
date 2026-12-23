import Mathlib
import HadwigerAndPlane.CollisionLedger
import HadwigerAndPlane.CollisionGram

set_option autoImplicit false

/-!
# The point masses of a retained cell law

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7, image entropy inside a retained cell and the Gram characters,
with eq:final-leaf-minentropy of Section 4. Definitions and proofs are ours, from mathlib alone; the
Lean code of the claim is not used.

* `cellLaw σ c img`: the law of the image `img` under the normalized law `σ` on the cell `c`;
  `cellLaw_nonneg`, `sum_cellLaw`: it is a probability law.
* `cellLaw_le`: if every image fibre of the cell lies in the exact-image event `E v` of the
  combined tuple, and `E v` satisfies eq:final-leaf-minentropy at rank `k + t` on the leaf
  support `S` while the cell has mass at least `τ_n = 2 ^ (-(k + .01) N)` of the leaf, every
  point mass of the cell law is at most `2 ^ (-.95 t N)` (`cell_pmax_le`, the hypothesis `hp`).
* `cell_gram_character_le`: two such cell laws, independent, with bounded weights: the
  character mean is at most `2 ^ (-.45 N)` in absolute value (`gram_character_mean_le`).
* `cellLaw_le_hyps_witness`: a fixed instance (regression guard, not evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

section CellLaw

variable {X V : Type*} [DecidableEq V]

/-- The law of the image `img` under the normalized restriction of `σ` to the cell `c`. -/
noncomputable def cellLaw (σ : X → ℝ) (c : Finset X) (img : X → V) (v : V) : ℝ :=
  (∑ x ∈ c.filter (fun x => img x = v), σ x) / ∑ x ∈ c, σ x

theorem cellLaw_nonneg (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x) (c : Finset X) (img : X → V) (v : V) :
    0 ≤ cellLaw σ c img v :=
  div_nonneg (Finset.sum_nonneg fun x _ => hσ x) (Finset.sum_nonneg fun x _ => hσ x)

theorem sum_cellLaw [Fintype V] (σ : X → ℝ) (c : Finset X) (img : X → V)
    (hc : 0 < ∑ x ∈ c, σ x) : ∑ v, cellLaw σ c img v = 1 := by
  unfold cellLaw
  rw [← Finset.sum_div, Finset.sum_fiberwise c img σ]
  exact div_self hc.ne'

/-- Section 7: eq:final-leaf-minentropy at rank `k + t` for the exact-image events `E v` of the
combined tuple, a cell of mass at least `τ_n` of the leaf and image fibres of the cell inside `E v`
give every point mass of the cell law at most `2 ^ (-.95 t N)`. -/
theorem cellLaw_le [DecidableEq X] (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x) (S c : Finset X) (img : X → V)
    (E : V → Finset X) {kmax k t N : ℝ} (hkmax : 1 ≤ kmax) (hk : k ≤ kmax) (ht : 1 ≤ t)
    (hN : 0 ≤ N) (hS : 0 < ∑ x ∈ S, σ x)
    (hE : ∀ v, c.filter (fun x => img x = v) ⊆ S ∩ E v)
    (hfin : ∀ v, ∑ x ∈ S ∩ E v, σ x ≤
      2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (k + t) * N) * ∑ x ∈ S, σ x)
    (hcell : 2 ^ (-((k + 1 / 100) * N)) * ∑ x ∈ S, σ x ≤ ∑ x ∈ c, σ x) (v : V) :
    cellLaw σ c img v ≤ 2 ^ (-(95 / 100) * t * N) := by
  have hnum : ∑ x ∈ c.filter (fun x => img x = v), σ x ≤ ∑ x ∈ S ∩ E v, σ x :=
    Finset.sum_le_sum_of_subset_of_nonneg (hE v) fun x _ _ => hσ x
  have hp : (∑ x ∈ c.filter (fun x => img x = v), σ x) / ∑ x ∈ S, σ x ≤
      2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (k + t) * N) := by
    rw [div_le_iff₀ hS]
    exact hnum.trans (hfin v)
  have hm : (2 : ℝ) ^ (-((k + 1 / 100) * N)) ≤ (∑ x ∈ c, σ x) / ∑ x ∈ S, σ x := by
    rw [le_div_iff₀ hS]
    exact hcell
  have h := cell_pmax_le hkmax hk ht hN hp hm
  rwa [div_div_div_cancel_right₀ hS.ne'] at h

end CellLaw

/-- Section 7 on two retained cells: the two cell laws of the images in `𝔽₂^(t N)`, each with the
hypotheses of `cellLaw_le`, and weights of absolute value at most one give a character mean of
absolute value at most `2 ^ (-.45 N)`. -/
theorem cell_gram_character_le {XA XB : Type*} [DecidableEq XA] [DecidableEq XB] (t n : ℕ)
    (ht : 1 ≤ t)
    (σA : XA → ℝ) (σB : XB → ℝ) (hσA : ∀ x, 0 ≤ σA x) (hσB : ∀ x, 0 ≤ σB x)
    (SA cA : Finset XA) (SB cB : Finset XB) (imgA : XA → Fin (t * n) → ZMod 2)
    (imgB : XB → Fin (t * n) → ZMod 2) (EA : (Fin (t * n) → ZMod 2) → Finset XA)
    (EB : (Fin (t * n) → ZMod 2) → Finset XB) {kmax kA kB : ℝ} (hkmax : 1 ≤ kmax)
    (hkA : kA ≤ kmax) (hkB : kB ≤ kmax) (hSA : 0 < ∑ x ∈ SA, σA x)
    (hSB : 0 < ∑ x ∈ SB, σB x)
    (hEA : ∀ v, cA.filter (fun x => imgA x = v) ⊆ SA ∩ EA v)
    (hEB : ∀ v, cB.filter (fun x => imgB x = v) ⊆ SB ∩ EB v)
    (hfinA : ∀ v, ∑ x ∈ SA ∩ EA v, σA x ≤
      2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (kA + t) * n) * ∑ x ∈ SA, σA x)
    (hfinB : ∀ v, ∑ x ∈ SB ∩ EB v, σB x ≤
      2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (kB + t) * n) * ∑ x ∈ SB, σB x)
    (hcellA : 2 ^ (-((kA + 1 / 100) * n)) * ∑ x ∈ SA, σA x ≤ ∑ x ∈ cA, σA x)
    (hcellB : 2 ^ (-((kB + 1 / 100) * n)) * ∑ x ∈ SB, σB x ≤ ∑ x ∈ cB, σB x)
    (a b : (Fin (t * n) → ZMod 2) → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ y, |b y| ≤ 1) :
    |∑ x, ∑ y, cellLaw σA cA imgA x * a x * (cellLaw σB cB imgB y * b y) * chi2 (x ⬝ᵥ y)| ≤
      2 ^ (-(45 / 100) * (n : ℝ)) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hcA : 0 < ∑ x ∈ cA, σA x := lt_of_lt_of_le (by positivity) hcellA
  have hcB : 0 < ∑ x ∈ cB, σB x := lt_of_lt_of_le (by positivity) hcellB
  exact gram_character_mean_le t n ht _ _ a b (cellLaw_nonneg σA hσA cA imgA)
    (sum_cellLaw σA cA imgA hcA)
    (cellLaw_le σA hσA SA cA imgA EA hkmax hkA ht' (Nat.cast_nonneg n) hSA hEA hfinA hcellA)
    (cellLaw_nonneg σB hσB cB imgB) (sum_cellLaw σB cB imgB hcB)
    (cellLaw_le σB hσB SB cB imgB EB hkmax hkB ht' (Nat.cast_nonneg n) hSB hEB hfinB hcellB)
    ha hb

/-- The hypotheses of `cellLaw_le` hold on `Unit` with `σ = 1`, `S = c = E v = univ`,
`k_max = k = t = 1` and `N = 0` (regression guard, not evidence). -/
theorem cellLaw_le_hyps_witness :
    (0 : ℝ) < ∑ _x ∈ (univ : Finset Unit), (1 : ℝ) ∧
      (∀ v : Unit, (univ : Finset Unit).filter (fun x => id x = v) ⊆ univ ∩ univ) ∧
      (∀ _v : Unit, ∑ _x ∈ (univ : Finset Unit) ∩ univ, (1 : ℝ) ≤
        2 ^ (-(1 - 2 * (1 / (1000 * (1 : ℝ)))) * (1 + 1) * 0) * ∑ _x ∈ (univ : Finset Unit), 1) ∧
      (2 : ℝ) ^ (-((1 + 1 / 100) * (0 : ℝ))) * ∑ _x ∈ (univ : Finset Unit), (1 : ℝ) ≤
        ∑ _x ∈ (univ : Finset Unit), 1 := by
  refine ⟨by simp, fun v x _ => by simp, fun _ => by simp, by simp⟩

end HadwigerAndPlane
