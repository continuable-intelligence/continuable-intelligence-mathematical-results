import HadwigerAndPlane.CapSectionWeight

set_option autoImplicit false

/-!
# The residues of the sections of a cap of size `147`

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x`, `P` a cap of the
projective space of `W` over `F₄` and `k f = sectionCount ρ P f`. At `|P| = 147` the four
sections of a pencil through a section `g` have the sum `147 - k g + 4 t`, so a section of
residue `r` modulo `4` carries pencils of sum `3 - r`; `k 0 = 147` has the residue `3`.

* `residueWeightSumThree`: the weight `0, 3, -1, 2` at the residues `0, 1, 2, 3`,
  nonnegative on every four residues with sum `3` (`residueWeightSumThree_sum_nonneg_of_mod`),
  below the cubic `(k - 22)(k - 38)(159 k - 6315) - 1620` off the residue `3`
  (`residueWeightSumThree_le_cubic`).
* `residueWeightSumThreeOffOne`: the weight `5, -3, 1` at the residues `0, 2, 3`,
  nonnegative on four residues off `1` with sum `3`, below
  `(k - 22)(k - 38)(62 k - 2334) - 1071` off the residue `1`.
* `zero_le_cubic_of_mod_four_eq_one_or_two`: `(k - 22)(k - 38)(k - 41) ≥ 0` at the
  residues `1, 2`.
* `sectionCount_residues_of_card_eq_one_forty_seven`: at `|W| = 4096` a cap with
  `|P| = 147` all of whose sections of functionals `f ≠ 0` have at least `22` points has a
  section of residue `3`, and a section of residue `0` forces a section of residue `1`.
  The pointwise bounds are proved by Bernstein coefficients on the left piece and Taylor
  coefficients at the right end, all nonnegative.
-/

namespace HadwigerAndPlane

open Finset

section SectionResidueThree

/-- The weight `0, 3, -1, 2` at the residues `0, 1, 2, 3` modulo `4`. -/
def residueWeightSumThree (k : ℕ) : ℤ :=
  if k % 4 = 0 then 0 else if k % 4 = 1 then 3 else if k % 4 = 2 then -1 else 2

/-- The weight `5, -3, 1` at the residues `0, 2, 3` modulo `4` (and `1` at the residue `1`). -/
def residueWeightSumThreeOffOne (k : ℕ) : ℤ :=
  if k % 4 = 0 then 5 else if k % 4 = 2 then -3 else 1

/-- Four residues with sum `3 (mod 4)` have nonnegative weight sum. -/
theorem residueWeightSumThree_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ}
    (h : (k₁ + k₂ + k₃ + k₄) % 4 = 3) :
    0 ≤ residueWeightSumThree k₁ + residueWeightSumThree k₂ + residueWeightSumThree k₃ +
      residueWeightSumThree k₄ := by
  unfold residueWeightSumThree
  split_ifs <;> omega

/-- Four residues off `1` with sum `3 (mod 4)` are `0, 0, 0, 3`, `0, 2, 2, 3` or `2, 3, 3, 3`:
weight sums `16, 0, 0`. -/
theorem residueWeightSumThreeOffOne_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ}
    (h : (k₁ + k₂ + k₃ + k₄) % 4 = 3) (h₁ : k₁ % 4 ≠ 1) (h₂ : k₂ % 4 ≠ 1) (h₃ : k₃ % 4 ≠ 1)
    (h₄ : k₄ % 4 ≠ 1) :
    0 ≤ residueWeightSumThreeOffOne k₁ + residueWeightSumThreeOffOne k₂ +
      residueWeightSumThreeOffOne k₃ + residueWeightSumThreeOffOne k₄ := by
  unfold residueWeightSumThreeOffOne
  split_ifs <;> omega

/-- `(k - 22)(k - 38)(k - 41) ≥ 0` at every integer `k ≥ 22` of residue `1` or `2`: no such `k` lies
strictly between `38` and `41`. -/
theorem zero_le_cubic_of_mod_four_eq_one_or_two {k : ℕ} (hk : 22 ≤ k)
    (h : k % 4 = 1 ∨ k % 4 = 2) :
    0 ≤ ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 41) := by
  rcases (show k ≤ 38 ∨ 41 ≤ k by omega) with h1 | h1
  · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
    have a2 : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
    have a3 : (0 : ℤ) ≤ 41 - (k : ℤ) := by omega
    nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]
  · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
    have a2 : (0 : ℤ) ≤ (k : ℤ) - 38 := by omega
    have a3 : (0 : ℤ) ≤ (k : ℤ) - 41 := by omega
    nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]

/-- `1620 w k ≤ (k - 22)(k - 38)(159 k - 6315) - 1620` at every integer `k ≥ 22` off the
residue `3`, with equality at `22, 37, 38, 40`. -/
theorem residueWeightSumThree_le_cubic {k : ℕ} (hk : 22 ≤ k) (h3 : k % 4 ≠ 3) :
    1620 * residueWeightSumThree k ≤
      ((k : ℤ) - 22) * ((k : ℤ) - 38) * (159 * (k : ℤ) - 6315) - 1620 := by
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 by omega) with h | h | h
  · rw [show residueWeightSumThree k = 0 by simp [residueWeightSumThree, h]]
    rcases (show k ≤ 36 ∨ 40 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 24 := by omega
      have hb : (0 : ℤ) ≤ 36 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 40 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [show residueWeightSumThree k = 3 by simp [residueWeightSumThree, h]]
    rcases (show k ≤ 37 ∨ 41 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 25 := by omega
      have hb : (0 : ℤ) ≤ 37 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 41 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [show residueWeightSumThree k = -1 by simp [residueWeightSumThree, h]]
    rcases (show k ≤ 38 ∨ 42 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have hb : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 42 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]

/-- `357 w k ≤ (k - 22)(k - 38)(62 k - 2334) - 1071` at every integer `k ≥ 22` off the residue `1`,
with equality at `22, 36, 38, 39`. -/
theorem residueWeightSumThreeOffOne_le_cubic {k : ℕ} (hk : 22 ≤ k) (h1 : k % 4 ≠ 1) :
    357 * residueWeightSumThreeOffOne k ≤
      ((k : ℤ) - 22) * ((k : ℤ) - 38) * (62 * (k : ℤ) - 2334) - 1071 := by
  rcases (show k % 4 = 0 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h
  · rw [show residueWeightSumThreeOffOne k = 5 by simp [residueWeightSumThreeOffOne, h]]
    rcases (show k ≤ 36 ∨ 40 ≤ k by omega) with h2 | h2
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 24 := by omega
      have hb : (0 : ℤ) ≤ 36 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 40 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [show residueWeightSumThreeOffOne k = -3 by simp [residueWeightSumThreeOffOne, h]]
    rcases (show k ≤ 34 ∨ 38 ≤ k by omega) with h2 | h2
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have hb : (0 : ℤ) ≤ 34 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 38 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [show residueWeightSumThreeOffOne k = 1 by simp [residueWeightSumThreeOffOne, h]]
    rcases (show k ≤ 35 ∨ 39 ≤ k by omega) with h2 | h2
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 23 := by omega
      have hb : (0 : ℤ) ≤ 35 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 39 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

/-- At `|W| = 4096` (the space of `PG(5, 4)`): a cap `P` with `|P| = 147` all of whose sections
of functionals `f ≠ 0` have at least `22` points has a section with `k f ≡ 3 (mod 4)`, and a
section with `k f ≡ 0` forces a section with `k f ≡ 1`. -/
theorem sectionCount_residues_of_card_eq_one_forty_seven (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP : P.card = 147)
    (hcls : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → 22 ≤ sectionCount ρ P f) :
    (∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 3) ∧
      ((∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 0) →
        ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 1) := by
  refine ⟨?_, ?_⟩
  · by_contra h3
    push Not at h3
    by_cases h0 : ∃ g : Module.Dual (ZMod 2) W, g ≠ 0 ∧ sectionCount ρ P g % 4 = 0
    · obtain ⟨g, -, hg⟩ := h0
      obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap g
        (fun k => 1620 * residueWeightSumThree k)
        (fun k => ((k : ℤ) - 22) * ((k : ℤ) - 38) * (159 * (k : ℤ) - 6315) - 1620)
        159 (-15378) 496128 (-5280960) 22
        (fun h => by
          have hp := sectionCount_pencil_add ρ hρ P g h
          have := residueWeightSumThree_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
            (k₂ := sectionCount ρ P (h + g)) (k₃ := sectionCount ρ P (h + g ∘ₗ ρ))
            (k₄ := sectionCount ρ P (h + (g + g ∘ₗ ρ))) (by omega)
          linarith)
        (fun k => by ring)
        (fun f hf hm => by
          have := residueWeightSumThree_le_cubic hm (h3 f hf)
          linarith)
        (by rw [hW, hP]; norm_num [residueWeightSumThree])
      have := hcls f hf
      omega
    · push Not at h0
      obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap 0
        (fun _ => 0)
        (fun k => ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 41))
        1 (-98) 3196 (-34276) 22
        (fun _ => by norm_num)
        (fun k => by ring)
        (fun f hf hm => zero_le_cubic_of_mod_four_eq_one_or_two hm (by
          have a0 := h0 f hf
          have a3 := h3 f hf
          omega))
        (by rw [hW, hP]; norm_num)
      have := hcls f hf
      omega
  · rintro ⟨g, -, hg⟩
    by_contra h1
    push Not at h1
    have hK0 : sectionCount ρ P 0 = P.card := by
      simp only [sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem, implies_true]
    have hr : ∀ f : Module.Dual (ZMod 2) W, sectionCount ρ P f % 4 ≠ 1 := by
      intro f
      by_cases hf : f = 0
      · rw [hf, hK0, hP]
        omega
      · exact h1 f hf
    obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap g
      (fun k => 357 * residueWeightSumThreeOffOne k)
      (fun k => ((k : ℤ) - 22) * ((k : ℤ) - 38) * (62 * (k : ℤ) - 2334) - 1071)
      62 (-5868) 185880 (-1952295) 22
      (fun h => by
        have hp := sectionCount_pencil_add ρ hρ P g h
        have := residueWeightSumThreeOffOne_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
          (k₂ := sectionCount ρ P (h + g)) (k₃ := sectionCount ρ P (h + g ∘ₗ ρ))
          (k₄ := sectionCount ρ P (h + (g + g ∘ₗ ρ))) (by omega) (hr _) (hr _) (hr _) (hr _)
        linarith)
      (fun k => by ring)
      (fun f _ hm => by
        have := residueWeightSumThreeOffOne_le_cubic hm (hr f)
        linarith)
      (by rw [hW, hP]; norm_num [residueWeightSumThreeOffOne])
    have := hcls f hf
    omega

end SectionResidueThree

end HadwigerAndPlane
