import Mathlib

set_option autoImplicit false

namespace BThreeBlockLaw

/-- A set of natural numbers is a `B₃` set if the sum of three elements, repetitions allowed,
determines the multiset of the summands (the condition `NtupleCondition A 3` of Erdős Problem 41
in formal-conjectures). -/
def IsBThree (A : Set ℕ) : Prop :=
  ∀ I J : Multiset ℕ, (∀ i ∈ I, i ∈ A) → (∀ j ∈ J, j ∈ A) → I.card = 3 → J.card = 3 →
    I.sum = J.sum → I = J

/-- The normalised counting function `|A ∩ [1, N]| / N ^ (1/3)`. -/
noncomputable def ratio (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)

/-- The lower limit `l = liminf_N |A ∩ [1, N]| / N ^ (1/3)` (the quantity of Erdős Problem 41). -/
noncomputable def lowerLimit (A : Set ℕ) : ℝ :=
  Filter.liminf (ratio A) Filter.atTop

/-- The upper limit `L = limsup_N |A ∩ [1, N]| / N ^ (1/3)`. -/
noncomputable def upperLimit (A : Set ℕ) : ℝ :=
  Filter.limsup (ratio A) Filter.atTop

/-- The block profile `h_r(i) = max(0, (i + 1) ^ (1/3) - r i ^ (1/3))`. For a set whose normalised
count lies between `l` and `r l` at all large scales, `l h_r(i) ℓ ^ (1/3)` is, up to `o(ℓ ^ (1/3))`,
a lower bound for the number of its elements in the block `[i ℓ, (i + 1) ℓ)`. -/
noncomputable def blockProfile (r : ℝ) (i : ℕ) : ℝ :=
  max 0 (((i : ℝ) + 1) ^ (1 / 3 : ℝ) - r * (i : ℝ) ^ (1 / 3 : ℝ))

/-- The truncated block sum `S_I(r) = ∑_{1 ≤ i, j ≤ I} h_r(i) h_r(j) h_r(i + j)`. -/
noncomputable def blockSum (r : ℝ) (I : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 I, ∑ j ∈ Finset.Icc 1 I,
    blockProfile r i * blockProfile r j * blockProfile r (i + j)

/-- The block law of an infinite `B₃` set: with `l` the lower and `L` the upper limit of
`|A ∩ [1, N]| / N ^ (1/3)`, every truncation obeys `l ^ 3 S_I(L / l) ≤ 6`. -/
def Statement : Prop :=
  ∀ A : Set ℕ, IsBThree A → A.Infinite →
    ∀ I : ℕ, lowerLimit A ^ 3 * blockSum (upperLimit A / lowerLimit A) I ≤ 6

/-- The block sums at ratio `1` are unbounded: `sup_I S_I(1) = ∞`. With `Statement` and
`lowerLimit_le_upperLimit` this gives Helm's disjunction `l = 0 ∨ l < L` (`helm_of_statements`). -/
def DivergenceStatement : Prop :=
  ∀ M : ℝ, ∃ I : ℕ, M < blockSum 1 I

end BThreeBlockLaw
