import Mathlib

set_option autoImplicit false

/-!
# The one-orbit system of an interface six-cycle is satisfiable

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 8, excludes the label
cycles of lengths three, four and five supplied by its Proposition 7.1. The five-cycle (Proposition
8.2) is excluded on a single orbit `e, Re, ..., R⁵e` of the rotation `R` by `κ = π/3`. Its data, in
the words of Sec. 8.1:

> At `e ∉ B`, give edge `j` sign `+` or `−` according as `e · v_j` is positive or negative. Let
> `O(e)` be the set of labels remaining after the endpoints of every positive edge are removed, and
> let `I(e)` be the set remaining after the endpoints of every negative edge are removed.

Edge `j` joins labels `j` and `j + 1`. For a cycle with no outside label, a label lies in `I(e)`
exactly when its two incident edges are positive and in `O(e)` exactly when both are negative
(Sec. 8.2, first sentence of the proof). The constraints used on one orbit are: almost every palette
has at most two labels (Prop. 5.6), meets `I(e)` and `O(e)` (Lemma 8.1, (8.1)), and palettes one
`R`-step apart are disjoint (Cor. 5.4, (5.7)). For five labels these constraints are contradictory.

For an interface cycle of length six on six labels (no outside label), which is the case a
six-label version of Sec. 7 would add, the same constraints are satisfiable: the six limiting
directions `v_k` at angles `(k + 1)π/3`, the direction `e` at angle `0`, and the palettes
`P_j = {j, j + 2}` at `R^j e` (`orbitSystem_six`). So an exclusion of the six-cycle needs input
beyond one `R`-orbit. The palettes here are pairs, which is the bound of Prop. 5.6 for five labels;
the model takes that bound as given and records no claim about its six-label form.
-/

namespace HadwigerNelsonSeven

open Real

/-- The value `e_j · v_k = cos(θ + jπ/3 − φ_k)` for the orbit position `R^j e` (angle `θ + jπ/3`)
and the limiting direction `v_k` of edge `k` (angle `φ_k`); edges and labels are indexed by
`ZMod 6`. -/
noncomputable def orbitDot (φ : ZMod 6 → ℝ) (θ : ℝ) (j k : ZMod 6) : ℝ :=
  cos (θ + (j.val : ℝ) * (π / 3) - φ k)

/-- Label `i` lies in `I(R^j e)`: both incident edges `i − 1` and `i` are positive. -/
def InInner (φ : ZMod 6 → ℝ) (θ : ℝ) (j i : ZMod 6) : Prop :=
  0 < orbitDot φ θ j (i - 1) ∧ 0 < orbitDot φ θ j i

/-- Label `i` lies in `O(R^j e)`: both incident edges `i − 1` and `i` are negative. -/
def InOuter (φ : ZMod 6 → ℝ) (θ : ℝ) (j i : ZMod 6) : Prop :=
  orbitDot φ θ j (i - 1) < 0 ∧ orbitDot φ θ j i < 0

/-- The one-orbit system of Sec. 8.2 for an interface six-cycle with no outside label: no orbit
position is perpendicular to a limiting direction, every palette is a pair meeting `I` and `O`, and
palettes one `R`-step apart (including the step from position five to position zero) are
disjoint. -/
def OrbitSystem (φ : ZMod 6 → ℝ) (θ : ℝ) (P : ZMod 6 → Finset (ZMod 6)) : Prop :=
  (∀ j k, orbitDot φ θ j k ≠ 0) ∧
  ∀ j, (P j).card = 2 ∧ (∃ i ∈ P j, InInner φ θ j i) ∧ (∃ i ∈ P j, InOuter φ θ j i) ∧
    Disjoint (P j) (P (j + 1))

/-- The cosine at integer multiples of `π/3` depends only on the residue modulo six. -/
theorem cos_int_mul_pi_div_three (n : ℤ) :
    cos ((n : ℝ) * (π / 3)) = cos ((((n : ZMod 6).val : ℕ) : ℝ) * (π / 3)) := by
  have hv : (((n : ZMod 6).val : ℕ) : ℤ) = n % 6 := ZMod.val_intCast n
  have hn : n = n % 6 + 6 * (n / 6) := (Int.emod_add_mul_ediv n 6).symm
  have hr : (((n : ZMod 6).val : ℕ) : ℝ) = ((n % 6 : ℤ) : ℝ) := by exact_mod_cast hv
  rw [hr]
  have : (n : ℝ) * (π / 3) = ((n % 6 : ℤ) : ℝ) * (π / 3) + ((n / 6 : ℤ) : ℝ) * (2 * π) := by
    conv_lhs => rw [hn]
    push_cast
    ring
  rw [this, cos_add_int_mul_two_pi]

/-- `cos(rπ/3)` is positive for the residues `0, 1, 5`. -/
theorem cos_residue_pos (r : ZMod 6) (hr : r = 0 ∨ r = 1 ∨ r = 5) :
    0 < cos (((r.val : ℕ) : ℝ) * (π / 3)) := by
  rcases hr with rfl | rfl | rfl
  · simp
  · rw [show ZMod.val (1 : ZMod 6) = 1 from rfl, Nat.cast_one, one_mul, cos_pi_div_three]
    norm_num
  · have h5 : ((ZMod.val (5 : ZMod 6) : ℕ) : ℝ) * (π / 3) = 2 * π - π / 3 := by
      rw [show ZMod.val (5 : ZMod 6) = 5 from rfl]
      push_cast
      ring
    rw [h5, cos_two_pi_sub, cos_pi_div_three]
    norm_num

/-- `cos(rπ/3)` is negative for the residues `2, 3, 4`. -/
theorem cos_residue_neg (r : ZMod 6) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    cos (((r.val : ℕ) : ℝ) * (π / 3)) < 0 := by
  rcases hr with rfl | rfl | rfl
  · have h2 : ((ZMod.val (2 : ZMod 6) : ℕ) : ℝ) * (π / 3) = π - π / 3 := by
      rw [show ZMod.val (2 : ZMod 6) = 2 from rfl]
      push_cast
      ring
    rw [h2, cos_pi_sub, cos_pi_div_three]
    norm_num
  · have h3 : ((ZMod.val (3 : ZMod 6) : ℕ) : ℝ) * (π / 3) = π := by
      rw [show ZMod.val (3 : ZMod 6) = 3 from rfl]
      push_cast
      ring
    rw [h3, cos_pi]
    norm_num
  · have h4 : ((ZMod.val (4 : ZMod 6) : ℕ) : ℝ) * (π / 3) = π / 3 + π := by
      rw [show ZMod.val (4 : ZMod 6) = 4 from rfl]
      push_cast
      ring
    rw [h4, cos_add_pi, cos_pi_div_three]
    norm_num

/-- `cos(rπ/3)` never vanishes. -/
theorem cos_residue_ne_zero (r : ZMod 6) : cos (((r.val : ℕ) : ℝ) * (π / 3)) ≠ 0 := by
  have : r = 0 ∨ r = 1 ∨ r = 5 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by revert r; decide
  rcases this with h | h | h | h | h | h
  · exact (cos_residue_pos r (Or.inl h)).ne'
  · exact (cos_residue_pos r (Or.inr (Or.inl h))).ne'
  · exact (cos_residue_pos r (Or.inr (Or.inr h))).ne'
  · exact (cos_residue_neg r (Or.inl h)).ne
  · exact (cos_residue_neg r (Or.inr (Or.inl h))).ne
  · exact (cos_residue_neg r (Or.inr (Or.inr h))).ne

/-- The limiting directions of the witness: `v_k` at angle `(k + 1)π/3`. -/
noncomputable def hexDirections (k : ZMod 6) : ℝ := ((k.val : ℝ) + 1) * (π / 3)

/-- For the witness, `e_j · v_k = cos((j − k − 1)π/3)`. -/
theorem orbitDot_hex (j k : ZMod 6) :
    orbitDot hexDirections 0 j k = cos ((((j - k - 1 : ZMod 6).val : ℕ) : ℝ) * (π / 3)) := by
  have e : (0 : ℝ) + (j.val : ℝ) * (π / 3) - hexDirections k =
      (((j.val : ℤ) - (k.val : ℤ) - 1 : ℤ) : ℝ) * (π / 3) := by
    simp only [hexDirections]
    push_cast
    ring
  rw [orbitDot, e, cos_int_mul_pi_div_three]
  congr 4
  push_cast
  simp

/-- The witness palettes: `P_j = {j, j + 2}`. -/
def hexPalette (j : ZMod 6) : Finset (ZMod 6) := {j, j + 2}

/-- The one-orbit system of Sec. 8.2 has a solution for an interface six-cycle with no outside
label. -/
theorem orbitSystem_six : ∃ φ θ P, OrbitSystem φ θ P := by
  refine ⟨hexDirections, 0, hexPalette, ?_, ?_⟩
  · intro j k
    rw [orbitDot_hex]
    exact cos_residue_ne_zero _
  · intro j
    have h6 : (6 : ZMod 6) = 0 := by decide
    refine ⟨?_, ⟨j, by simp [hexPalette], ?_, ?_⟩, ⟨j + 2, by simp [hexPalette], ?_, ?_⟩, ?_⟩
    · have hne : j ≠ j + 2 := by
        intro h
        have : (2 : ZMod 6) = 0 := by linear_combination -h
        exact absurd this (by decide)
      simp [hexPalette, Finset.card_pair hne]
    · rw [orbitDot_hex]
      exact cos_residue_pos _ (Or.inl (by ring))
    · rw [orbitDot_hex]
      exact cos_residue_pos _ (Or.inr (Or.inr (by linear_combination -h6)))
    · rw [orbitDot_hex]
      exact cos_residue_neg _ (Or.inr (Or.inr (by linear_combination -h6)))
    · rw [orbitDot_hex]
      exact cos_residue_neg _ (Or.inr (Or.inl (by linear_combination -h6)))
    · rw [hexPalette, hexPalette, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have : (1 : ZMod 6) = 0 := by linear_combination -h
          exact absurd this (by decide)
        · have : (3 : ZMod 6) = 0 := by linear_combination -h
          exact absurd this (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have : (1 : ZMod 6) = 0 := by linear_combination h
          exact absurd this (by decide)
        · have : (1 : ZMod 6) = 0 := by linear_combination -h
          exact absurd this (by decide)

end HadwigerNelsonSeven
