import Mathlib
import HadwigerAndPlane.CollisionCharacters
import HadwigerAndPlane.CollisionCellMass

set_option autoImplicit false

/-!
# The phase of a nonzero-quotient character on a retained cell pair

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7 (separated phases absorbed into bounded weights, the Walsh
bound). Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `fiberWeight`, `abs_fiberWeight_le`, `sum_fiberWeight`: a phase `chi2 (h x)` of one side, averaged
  over the fibre of the image, is a weight of absolute value at most one (Section 7).
* `character_mean_le_of_split`: a phase `imgA x ⬝ imgB y + hA x + hB y + c` on a retained cell pair,
  with the hypotheses of `cellLaw_le` on both sides, has character mean at most `2 ^ (-.45 n)` times
  the cell pair mass (Section 7).
* `character_split_hyps_witness`: the split hypothesis at a fixed instance (regression guard,
  not evidence); the other hypotheses are those of `cellLaw_le` (`cellLaw_le_hyps_witness`).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

section Fiber

variable {X V : Type*} [DecidableEq V]

/-- The weight of the phase `chi2 ∘ h` on the fibre of `v` under the cell law. -/
noncomputable def fiberWeight (σ : X → ℝ) (c : Finset X) (img : X → V) (h : X → ZMod 2)
    (v : V) : ℝ :=
  (∑ x ∈ c.filter (fun x => img x = v), σ x * chi2 (h x)) /
    ∑ x ∈ c.filter (fun x => img x = v), σ x

theorem abs_fiberWeight_le (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x) (c : Finset X) (img : X → V)
    (h : X → ZMod 2) (v : V) : |fiberWeight σ c img h v| ≤ 1 := by
  unfold fiberWeight
  have hd : 0 ≤ ∑ x ∈ c.filter (fun x => img x = v), σ x := sum_nonneg fun x _ => hσ x
  rw [abs_div, abs_of_nonneg hd]
  refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) hd
  refine sum_congr rfl fun x _ => ?_
  rw [abs_mul, abs_chi2, mul_one, abs_of_nonneg (hσ x)]

theorem sum_fiberWeight [Fintype V] (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x) (c : Finset X)
    (img : X → V) (h : X → ZMod 2) (hc : 0 < ∑ x ∈ c, σ x) (F : V → ℝ) :
    ∑ x ∈ c, σ x * chi2 (h x) * F (img x) =
      (∑ x ∈ c, σ x) * ∑ v, cellLaw σ c img v * fiberWeight σ c img h v * F v := by
  rw [← Finset.sum_fiberwise c img (fun x => σ x * chi2 (h x) * F (img x)), Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have e : ∑ x ∈ c.filter (fun x => img x = v), σ x * chi2 (h x) * F (img x) =
      (∑ x ∈ c.filter (fun x => img x = v), σ x * chi2 (h x)) * F v := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  rw [e]
  unfold cellLaw fiberWeight
  by_cases hm : ∑ x ∈ c.filter (fun x => img x = v), σ x = 0
  · have hz : ∑ x ∈ c.filter (fun x => img x = v), σ x * chi2 (h x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [(sum_eq_zero_iff_of_nonneg fun y _ => hσ y).1 hm x hx, zero_mul]
    rw [hz, hm]
    simp
  · field_simp

end Fiber

/-- Section 7 on a retained cell pair: a phase `imgA x ⬝ imgB y + hA x + hB y + c₀` with images in
`𝔽₂^(t n)`, `t ≥ 1`, and the hypotheses of `cellLaw_le` on both sides has character mean at most
`2 ^ (-.45 n)` times the cell pair mass. -/
theorem character_mean_le_of_split {XA XB : Type*} [DecidableEq XA] [DecidableEq XB] (t n : ℕ)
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
    (φ : XA → XB → ZMod 2) (hA : XA → ZMod 2) (hB : XB → ZMod 2) (c₀ : ZMod 2)
    (hsplit : ∀ x ∈ cA, ∀ y ∈ cB, φ x y = imgA x ⬝ᵥ imgB y + hA x + hB y + c₀) :
    |∑ x ∈ cA, ∑ y ∈ cB, σA x * σB y * chi2 (φ x y)| ≤
      2 ^ (-(45 / 100) * (n : ℝ)) * ∑ x ∈ cA, ∑ y ∈ cB, σA x * σB y := by
  have hmA : 0 < ∑ x ∈ cA, σA x := lt_of_lt_of_le (by positivity) hcellA
  have hmB : 0 < ∑ x ∈ cB, σB x := lt_of_lt_of_le (by positivity) hcellB
  set T := ∑ v, ∑ w, cellLaw σA cA imgA v * fiberWeight σA cA imgA hA v *
    (cellLaw σB cB imgB w * fiberWeight σB cB imgB hB w) * chi2 (v ⬝ᵥ w) with hT
  have hTle : |T| ≤ 2 ^ (-(45 / 100) * (n : ℝ)) :=
    cell_gram_character_le t n ht σA σB hσA hσB SA cA SB cB imgA imgB EA EB hkmax hkA hkB hSA
      hSB hEA hEB hfinA hfinB hcellA hcellB _ _ (abs_fiberWeight_le σA hσA cA imgA hA)
      (abs_fiberWeight_le σB hσB cB imgB hB)
  have key : ∑ x ∈ cA, ∑ y ∈ cB, σA x * σB y * chi2 (φ x y) =
      chi2 c₀ * ((∑ x ∈ cA, σA x) * (∑ y ∈ cB, σB y)) * T := by
    calc ∑ x ∈ cA, ∑ y ∈ cB, σA x * σB y * chi2 (φ x y)
        = chi2 c₀ * ∑ x ∈ cA, σA x * chi2 (hA x) *
            ∑ y ∈ cB, σB y * chi2 (hB y) * chi2 (imgA x ⬝ᵥ imgB y) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun x hx => ?_
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun y hy => ?_
          rw [hsplit x hx y hy, chi2_add, chi2_add, chi2_add]
          ring
      _ = chi2 c₀ * ((∑ x ∈ cA, σA x) * ∑ v, cellLaw σA cA imgA v *
            fiberWeight σA cA imgA hA v * ((∑ y ∈ cB, σB y) * ∑ w, cellLaw σB cB imgB w *
              fiberWeight σB cB imgB hB w * chi2 (v ⬝ᵥ w))) := by
          congr 1
          refine (sum_fiberWeight σA hσA cA imgA hA hmA
            (fun v => ∑ y ∈ cB, σB y * chi2 (hB y) * chi2 (v ⬝ᵥ imgB y))).trans ?_
          congr 1
          refine sum_congr rfl fun v _ => ?_
          congr 1
          exact sum_fiberWeight σB hσB cB imgB hB hmB (fun w => chi2 (v ⬝ᵥ w))
      _ = chi2 c₀ * ((∑ x ∈ cA, σA x) * (∑ y ∈ cB, σB y)) * T := by
          rw [hT]
          generalize (∑ y ∈ cB, σB y) = mB
          generalize (∑ x ∈ cA, σA x) = mA
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
          ring
  rw [key, abs_mul, abs_mul, abs_chi2, one_mul, ← Finset.sum_mul_sum,
    abs_of_pos (mul_pos hmA hmB), mul_comm]
  exact mul_le_mul_of_nonneg_right hTle (mul_pos hmA hmB).le

/-- The split hypothesis of `character_mean_le_of_split` holds on `Unit` with `t = 1`, `n = 0`,
zero images, zero phases and `c₀ = 0` (regression guard, not evidence). -/
theorem character_split_hyps_witness :
    ∀ x ∈ (univ : Finset Unit), ∀ y ∈ (univ : Finset Unit),
      (fun _ _ => (0 : ZMod 2)) x y =
        (fun _ => (0 : Fin (1 * 0) → ZMod 2)) x ⬝ᵥ (fun _ => (0 : Fin (1 * 0) → ZMod 2)) y +
          (fun _ => (0 : ZMod 2)) x + (fun _ => (0 : ZMod 2)) y + 0 := by
  intro x _ y _
  simp

end HadwigerAndPlane
