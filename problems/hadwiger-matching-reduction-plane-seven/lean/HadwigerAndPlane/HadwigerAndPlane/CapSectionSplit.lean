import HadwigerAndPlane.CapSectionSumLaw

set_option autoImplicit false

/-!
# The split law of the pencil sums and the cap size `146`

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x`, `P` a cap of the projective space
of `W` over `F₄` and `k f = sectionCount ρ P f`. At `|W| = 4096` and `|P| = 146`, with every
section of a functional `f ≠ 0` of at least `22` points, the four sections of a pencil through a
`22`-section have `k₁ + k₂ + k₃ + k₄ = 124 + 4 t`, `t ≤ 22`, every `k_i ≥ 22` off the residue `0`.

* `splitGauge k = splitCubic k - 505 w k`: the cubic `274 d^3 + 2396 d^2 - 17520 d`, `d = k - 36`,
  minus `505` times the ray `w = (9, -3, 1)` of the weights of a residue-`3` section.
* Support lines of the convex minorant of `splitGauge` on `k ≥ 23`: through `23, 37`
  (`splitGauge_lineOne`), through `37, 38, 39` (`splitGauge_lineTwo`), through `39, 41` with the
  gap `15408` off `{39, 41}` (`splitGauge_lineThree`).
* Split law (`splitPsi_le_sum_of_le_eight`): at `t ≤ 8` the entries equal to `22` are split off
  and the other entries are bounded by one support line; at `t = 4` three entries off `22` have
  the sum `118`, which is no sum of three of `39, 41`, so the gap enters (`splitGauge_triple`).
* Tangent law (`four_mul_splitCubic_le_sum`): at a mean `m ≥ 40` the cubic lies above its
  tangent at every `k ≥ 22`, so four entries with the mean `m` give at least `4` times its value.
* `exists_sectionCount_le_twenty_one_of_card_eq_one_forty_six`: at `|W| = 4096` every cap with
  `|P| = 146` has a section of a functional `f ≠ 0` with at most `21` points, through
  `sum_pencil_section_le` at a `22`-section, `sum_weight_nonneg_of_pencil` at a residue-`3`
  section and `exists_sectionCount_lt_of_sum`, with `-23600125952 < -23226220544`.
-/

namespace HadwigerAndPlane

open Finset

section SectionSplit

/-- The cubic `274 (x - 36)^3 + 2396 (x - 36)^2 - 17520 (x - 36)`. -/
def splitCubic (x : ℤ) : ℤ := 274 * (x - 36) ^ 3 + 2396 * (x - 36) ^ 2 - 17520 * (x - 36)

/-- The ray `(9, -3, 1)` of the weights of a residue-`3` section at the residues `1, 2, 3`
modulo `4`, and `0` at the residue `0`. -/
def residueRayThree (k : ℕ) : ℤ :=
  if k % 4 = 1 then 9 else if k % 4 = 2 then -3 else if k % 4 = 3 then 1 else 0

/-- The cubic minus `505` times the residue ray. -/
def splitGauge (k : ℕ) : ℤ := splitCubic k - 505 * residueRayThree k

/-- The weight of the split law: the gauge, lowered by `389005656` at `146`. -/
def splitWeight (k : ℕ) : ℤ := splitGauge k - if k = 146 then 389005656 else 0

/-- The cubic in `t`: `-73300 - 5136 (t - 5)^2 + 856 (t - 5)^3`. -/
def splitPsi (t : ℕ) : ℤ := -73300 - 5136 * ((t : ℤ) - 5) ^ 2 + 856 * ((t : ℤ) - 5) ^ 3

theorem residueRayThree_of_one {k : ℕ} (h : k % 4 = 1) : residueRayThree k = 9 := by
  simp [residueRayThree, h]

theorem residueRayThree_of_two {k : ℕ} (h : k % 4 = 2) : residueRayThree k = -3 := by
  simp [residueRayThree, h]

theorem residueRayThree_of_three {k : ℕ} (h : k % 4 = 3) : residueRayThree k = 1 := by
  simp [residueRayThree, h]

theorem residueRayThree_le (k : ℕ) : residueRayThree k ≤ 9 := by
  unfold residueRayThree
  split_ifs <;> norm_num

/-- Four residues off `0` with sum `3 (mod 4)` are `1, 2, 2, 2`, `1, 1, 2, 3` or `2, 3, 3, 3`:
the ray sum is `0`, `16` or `0`. -/
theorem residueRayThree_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ} (h : (k₁ + k₂ + k₃ + k₄) % 4 = 3)
    (h₁ : k₁ % 4 ≠ 0) (h₂ : k₂ % 4 ≠ 0) (h₃ : k₃ % 4 ≠ 0) (h₄ : k₄ % 4 ≠ 0) :
    0 ≤ residueRayThree k₁ + residueRayThree k₂ + residueRayThree k₃ + residueRayThree k₄ := by
  unfold residueRayThree
  split_ifs <;> omega

/-- The support line through `23` and `37`: `781761 - 24798 k ≤ 7 splitGauge k` at `k ≥ 23`
off the residue `0`. -/
theorem splitGauge_lineOne {k : ℕ} (hk : 23 ≤ k) (h0 : k % 4 ≠ 0) :
    781761 - 24798 * (k : ℤ) ≤ 7 * splitGauge k := by
  unfold splitGauge splitCubic
  rcases (show k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h
  · rw [residueRayThree_of_one h]
    rcases (show k ≤ 37 ∨ 41 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 25 := by omega
      have hb : (0 : ℤ) ≤ 37 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 41 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [residueRayThree_of_two h]
    rcases (show k ≤ 38 ∨ 42 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 26 := by omega
      have hb : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 42 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [residueRayThree_of_three h]
    rcases (show k ≤ 35 ∨ 39 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 23 := by omega
      have hb : (0 : ℤ) ≤ 35 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 39 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]

/-- The support line through `37, 38, 39`: `67703 - 2354 k ≤ splitGauge k` at `k ≥ 23` off the
residue `0`. -/
theorem splitGauge_lineTwo {k : ℕ} (hk : 23 ≤ k) (h0 : k % 4 ≠ 0) :
    67703 - 2354 * (k : ℤ) ≤ splitGauge k := by
  unfold splitGauge splitCubic
  rcases (show k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h
  · rw [residueRayThree_of_one h]
    rcases (show k ≤ 37 ∨ 41 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 25 := by omega
      have hb : (0 : ℤ) ≤ 37 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 41 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [residueRayThree_of_two h]
    rcases (show k ≤ 38 ∨ 42 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 26 := by omega
      have hb : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 42 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [residueRayThree_of_three h]
    rcases (show k ≤ 35 ∨ 39 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 23 := by omega
      have hb : (0 : ℤ) ≤ 35 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 39 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]

/-- The support line through `39, 41`, `-533209 + 13054 k ≤ splitGauge k` at `k ≥ 23` off the
residue `0`, with the gap `15408` off `{39, 41}`. -/
theorem splitGauge_lineThree {k : ℕ} (hk : 23 ≤ k) (h0 : k % 4 ≠ 0) :
    -533209 + 13054 * (k : ℤ) ≤ splitGauge k ∧
      (k = 39 ∨ k = 41 ∨ -517801 + 13054 * (k : ℤ) ≤ splitGauge k) := by
  suffices hg : k = 39 ∨ k = 41 ∨ -517801 + 13054 * (k : ℤ) ≤ splitGauge k by
    refine ⟨?_, hg⟩
    rcases hg with rfl | rfl | hg
    · norm_num [splitGauge, splitCubic, residueRayThree]
    · norm_num [splitGauge, splitCubic, residueRayThree]
    · linarith
  unfold splitGauge splitCubic
  rcases (show k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h
  · rw [residueRayThree_of_one h]
    rcases (show k ≤ 37 ∨ k = 41 ∨ 45 ≤ k by omega) with h1 | h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 25 := by omega
      have hb : (0 : ℤ) ≤ 37 - (k : ℤ) := by omega
      right; right
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · exact Or.inr (Or.inl h1)
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 45 := by omega
      right; right
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [residueRayThree_of_two h]
    right; right
    rcases (show k ≤ 38 ∨ 42 ≤ k by omega) with h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 26 := by omega
      have hb : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 42 := by omega
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]
  · rw [residueRayThree_of_three h]
    rcases (show k ≤ 35 ∨ k = 39 ∨ 43 ≤ k by omega) with h1 | h1 | h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 23 := by omega
      have hb : (0 : ℤ) ≤ 35 - (k : ℤ) := by omega
      right; right
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
        mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]
    · exact Or.inl h1
    · have ha : (0 : ℤ) ≤ (k : ℤ) - 43 := by omega
      right; right
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha]

/-- An entry `k ≥ 22` off the residue `0` is `22` or lies above the three support lines. -/
theorem splitGauge_cases {k : ℕ} (hk : 22 ≤ k) (h0 : k % 4 ≠ 0) :
    k = 22 ∨ (23 ≤ k ∧ 781761 - 24798 * (k : ℤ) ≤ 7 * splitGauge k ∧
      67703 - 2354 * (k : ℤ) ≤ splitGauge k ∧ -533209 + 13054 * (k : ℤ) ≤ splitGauge k) := by
  rcases (show k = 22 ∨ 23 ≤ k by omega) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, splitGauge_lineOne h h0, splitGauge_lineTwo h h0,
      (splitGauge_lineThree h h0).1⟩

/-- Three entries `≥ 23` off the residue `0` with the sum `118`: not all three lie in
`{39, 41}`, so the gap gives `-43847 ≤` the sum of the gauges. -/
theorem splitGauge_triple {a b c : ℕ} (ha : 23 ≤ a) (hb : 23 ≤ b) (hc : 23 ≤ c)
    (ra : a % 4 ≠ 0) (rb : b % 4 ≠ 0) (rc : c % 4 ≠ 0) (hs : a + b + c = 118) :
    -43847 ≤ splitGauge a + splitGauge b + splitGauge c := by
  obtain ⟨A, A'⟩ := splitGauge_lineThree ha ra
  obtain ⟨B, B'⟩ := splitGauge_lineThree hb rb
  obtain ⟨C, C'⟩ := splitGauge_lineThree hc rc
  have hsZ : (a : ℤ) + b + c = 118 := by exact_mod_cast hs
  rcases A' with h₁ | h₁ | h₁ <;> rcases B' with h₂ | h₂ | h₂ <;>
    rcases C' with h₃ | h₃ | h₃ <;> omega

/-- Split law at `t ≤ 8`: the pencil inequality `splitPsi t ≤` the sum of the gauges. -/
theorem splitPsi_le_sum_of_le_eight {k₁ k₂ k₃ k₄ t : ℕ} (h₁ : 22 ≤ k₁) (h₂ : 22 ≤ k₂)
    (h₃ : 22 ≤ k₃) (h₄ : 22 ≤ k₄) (r₁ : k₁ % 4 ≠ 0) (r₂ : k₂ % 4 ≠ 0) (r₃ : k₃ % 4 ≠ 0)
    (r₄ : k₄ % 4 ≠ 0) (ht : t ≤ 8) (hs : k₁ + k₂ + k₃ + k₄ = 124 + 4 * t) :
    splitPsi t ≤ splitGauge k₁ + splitGauge k₂ + splitGauge k₃ + splitGauge k₄ := by
  have g22 : splitGauge 22 = -35445 := by norm_num [splitGauge, splitCubic, residueRayThree]
  have T₁ : 23 ≤ k₂ → 23 ≤ k₃ → 23 ≤ k₄ → k₂ + k₃ + k₄ = 118 →
      -43847 ≤ splitGauge k₂ + splitGauge k₃ + splitGauge k₄ :=
    fun a b c d => splitGauge_triple a b c r₂ r₃ r₄ d
  have T₂ : 23 ≤ k₁ → 23 ≤ k₃ → 23 ≤ k₄ → k₁ + k₃ + k₄ = 118 →
      -43847 ≤ splitGauge k₁ + splitGauge k₃ + splitGauge k₄ :=
    fun a b c d => splitGauge_triple a b c r₁ r₃ r₄ d
  have T₃ : 23 ≤ k₁ → 23 ≤ k₂ → 23 ≤ k₄ → k₁ + k₂ + k₄ = 118 →
      -43847 ≤ splitGauge k₁ + splitGauge k₂ + splitGauge k₄ :=
    fun a b c d => splitGauge_triple a b c r₁ r₂ r₄ d
  have T₄ : 23 ≤ k₁ → 23 ≤ k₂ → 23 ≤ k₃ → k₁ + k₂ + k₃ = 118 →
      -43847 ≤ splitGauge k₁ + splitGauge k₂ + splitGauge k₃ :=
    fun a b c d => splitGauge_triple a b c r₁ r₂ r₃ d
  have hsZ : (k₁ : ℤ) + k₂ + k₃ + k₄ = 124 + 4 * (t : ℤ) := by exact_mod_cast hs
  unfold splitPsi
  interval_cases t <;>
  rcases splitGauge_cases h₁ r₁ with rfl | ⟨a₁, b₁, c₁, d₁⟩ <;>
  rcases splitGauge_cases h₂ r₂ with rfl | ⟨a₂, b₂, c₂, d₂⟩ <;>
  rcases splitGauge_cases h₃ r₃ with rfl | ⟨a₃, b₃, c₃, d₃⟩ <;>
  rcases splitGauge_cases h₄ r₄ with rfl | ⟨a₄, b₄, c₄, d₄⟩ <;>
  push_cast at hsZ ⊢ <;>
  omega

/-- Tangent law: at a mean `m ≥ 40` of four entries `≥ 22`, `4 splitCubic m ≤` their sum. -/
theorem four_mul_splitCubic_le_sum {k₁ k₂ k₃ k₄ : ℕ} {m : ℤ} (hm : 40 ≤ m) (h₁ : 22 ≤ k₁)
    (h₂ : 22 ≤ k₂) (h₃ : 22 ≤ k₃) (h₄ : 22 ≤ k₄) (hs : (k₁ : ℤ) + k₂ + k₃ + k₄ = 4 * m) :
    4 * splitCubic m ≤ splitCubic k₁ + splitCubic k₂ + splitCubic k₃ + splitCubic k₄ := by
  have tan : ∀ x : ℤ, 22 ≤ x → splitCubic m +
      (822 * (m - 36) ^ 2 + 4792 * (m - 36) - 17520) * (x - m) ≤ splitCubic x := by
    intro x hx
    have e : splitCubic x - splitCubic m -
        (822 * (m - 36) ^ 2 + 4792 * (m - 36) - 17520) * (x - m) =
        (x - m) ^ 2 * (2396 + 274 * (x + 2 * m - 108)) := by
      unfold splitCubic
      ring
    have : 0 ≤ (x - m) ^ 2 * (2396 + 274 * (x + 2 * m - 108)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have t₁ := tan k₁ (by exact_mod_cast h₁)
  have t₂ := tan k₂ (by exact_mod_cast h₂)
  have t₃ := tan k₃ (by exact_mod_cast h₃)
  have t₄ := tan k₄ (by exact_mod_cast h₄)
  have hD : (822 * (m - 36) ^ 2 + 4792 * (m - 36) - 17520) *
      (((k₁ : ℤ) - m) + ((k₂ : ℤ) - m) + ((k₃ : ℤ) - m) + ((k₄ : ℤ) - m)) = 0 := by
    rw [show ((k₁ : ℤ) - m) + ((k₂ : ℤ) - m) + ((k₃ : ℤ) - m) + ((k₄ : ℤ) - m) = 0 by linarith,
      mul_zero]
  linarith

/-- The pencil inequality of the split law: `splitPsi t ≤` the sum of the weights of four entries
`22 ≤ k_i ≤ 146` off the residue `0` with `k₁ + k₂ + k₃ + k₄ = 124 + 4 t`, `t ≤ 22`. -/
theorem splitPsi_le_sum {k₁ k₂ k₃ k₄ t : ℕ} (h₁ : 22 ≤ k₁) (h₂ : 22 ≤ k₂) (h₃ : 22 ≤ k₃)
    (h₄ : 22 ≤ k₄) (r₁ : k₁ % 4 ≠ 0) (r₂ : k₂ % 4 ≠ 0) (r₃ : k₃ % 4 ≠ 0) (r₄ : k₄ % 4 ≠ 0)
    (ht : t ≤ 22) (hs : k₁ + k₂ + k₃ + k₄ = 124 + 4 * t) :
    splitPsi t ≤ splitWeight k₁ + splitWeight k₂ + splitWeight k₃ + splitWeight k₄ := by
  by_cases hbig : k₁ = 146 ∨ k₂ = 146 ∨ k₃ = 146 ∨ k₄ = 146
  · have e₁ : k₁ = 22 ∨ k₁ = 146 := by omega
    have e₂ : k₂ = 22 ∨ k₂ = 146 := by omega
    have e₃ : k₃ = 22 ∨ k₃ = 146 := by omega
    have e₄ : k₄ = 22 ∨ k₄ = 146 := by omega
    have et : t = 22 := by omega
    subst et
    rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;> rcases e₃ with rfl | rfl <;>
      rcases e₄ with rfl | rfl <;>
      first
        | omega
        | norm_num [splitWeight, splitGauge, splitCubic, residueRayThree, splitPsi]
  · push Not at hbig
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hbig
    have w : ∀ k : ℕ, k ≠ 146 → splitWeight k = splitGauge k := fun k hk => by
      simp [splitWeight, hk]
    rw [w k₁ n₁, w k₂ n₂, w k₃ n₃, w k₄ n₄]
    rcases le_or_gt t 8 with hsmall | hlarge
    · exact splitPsi_le_sum_of_le_eight h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄ hsmall hs
    · have hm : (40 : ℤ) ≤ 31 + (t : ℤ) := by omega
      have hsZ : (k₁ : ℤ) + k₂ + k₃ + k₄ = 4 * (31 + (t : ℤ)) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hs
        push_cast at this
        linarith
      have key := four_mul_splitCubic_le_sum hm h₁ h₂ h₃ h₄ hsZ
      have v₁ := residueRayThree_le k₁
      have v₂ := residueRayThree_le k₂
      have v₃ := residueRayThree_le k₃
      have v₄ := residueRayThree_le k₄
      have hu : (0 : ℤ) ≤ (t : ℤ) - 9 := by omega
      have hpsi : splitPsi t ≤ 4 * splitCubic (31 + (t : ℤ)) - 18180 := by
        unfold splitPsi splitCubic
        nlinarith [mul_nonneg (mul_nonneg hu hu) hu, mul_nonneg hu hu]
      unfold splitGauge
      linarith

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

/-- At `|W| = 4096` (the space of `PG(5, 4)`): every cap `P` with `|P| = 146` has a section of a
functional `f ≠ 0` with at most `21` points. -/
theorem exists_sectionCount_le_twenty_one_of_card_eq_one_forty_six (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP : P.card = 146) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f ≤ 21 := by
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  have hcls : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → 22 ≤ sectionCount ρ P f :=
    fun f hf => hno f hf
  obtain ⟨h0, -, g₃, -, hg₃⟩ :=
    sectionCount_residues_of_card_eq_one_forty_six ρ hρ hP0 hPdist hPcap hW hP hcls
  obtain ⟨g, -, hg⟩ :=
    exists_sectionCount_eq_twenty_two ρ hρ hP0 hPdist hPcap hW (by omega) (by omega) hcls
  have hK0 : sectionCount ρ P 0 = P.card := by
    simp only [sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem, implies_true]
  have hent : ∀ f : Module.Dual (ZMod 2) W,
      22 ≤ sectionCount ρ P f ∧ sectionCount ρ P f % 4 ≠ 0 := by
    intro f
    by_cases hf : f = 0
    · rw [hf, hK0, hP]
      omega
    · exact ⟨hcls f hf, h0 f hf⟩
  have hpen := sum_pencil_section_le ρ hρ hP0 hPdist hPcap g splitWeight splitPsi
    856 (-15408) 98440 (-308700) (fun t => by unfold splitPsi; ring) (fun h => by
      have hp := sectionCount_pencil_add_section ρ hρ P g h
      have ht : sectionCount ρ (P.filter fun p => g p = 0 ∧ g (ρ p) = 0) h ≤ 22 := by
        have := card_filter_le (P.filter fun p => g p = 0 ∧ g (ρ p) = 0)
          (fun p => h p = 0 ∧ h (ρ p) = 0)
        unfold sectionCount at hg ⊢
        omega
      exact splitPsi_le_sum (hent _).1 (hent _).1 (hent _).1 (hent _).1 (hent _).2 (hent _).2
        (hent _).2 (hent _).2 ht (by omega))
  have hV := sum_weight_nonneg_of_pencil ρ P g₃ (fun k => 505 * residueRayThree k) (fun h => by
      have hp := sectionCount_pencil_add ρ hρ P g₃ h
      have := residueRayThree_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
        (k₂ := sectionCount ρ P (h + g₃)) (k₃ := sectionCount ρ P (h + g₃ ∘ₗ ρ))
        (k₄ := sectionCount ρ P (h + (g₃ + g₃ ∘ₗ ρ))) (by omega) (hent _).2 (hent _).2
        (hent _).2 (hent _).2
      linarith)
  have hpen' : (4096 : ℤ) * (856 * 22 * 21 * 20 + 4 * (-15408) * 22 * 21 + 16 * 98440 * 22 +
      64 * (-308700)) ≤ 256 * ∑ f : Module.Dual (ZMod 2) W, splitWeight (sectionCount ρ P f) := by
    rw [hW, hg] at hpen
    push_cast at hpen
    linarith
  obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_sum ρ hρ hP0 hPdist hPcap
    (fun k => splitWeight k + 505 * residueRayThree k) (fun k => splitCubic k)
    274 (-26374) 848358 (-9047808)
    (4096 * (856 * 22 * 21 * 20 + 4 * (-15408) * 22 * 21 + 16 * 98440 * 22 + 64 * (-308700))) 22
    (by
      rw [sum_add_distrib]
      linarith)
    (fun k => by unfold splitCubic; ring)
    (fun f _ _ => by
      unfold splitWeight splitGauge
      split_ifs <;> linarith)
    (by
      rw [hW, hP]
      norm_num [splitWeight, splitGauge, splitCubic, residueRayThree])
  have := hno f hf
  omega

end SectionSplit

end HadwigerAndPlane
