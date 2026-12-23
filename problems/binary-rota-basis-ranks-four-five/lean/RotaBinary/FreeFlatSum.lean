import Mathlib

/-!
# The F₂ entry of the Y-law on a free flat

After a the greedy X-choice pair fixes `P = span x ⊓ span w` (finrank 3 at `N = 5`),
the three Y-columns are good iff the restrictions `ν_2, ν_3, ν_4` of their normals to `P` are
independent. Over `𝔽₂` three distinct nonzero vectors are independent iff their sum is nonzero:
three distinct planes of `P` fail exactly when they form the full pencil of a line. Over `𝔽₄` the
statement is false (a pencil has five planes; three distinct projective points can be collinear
with nonzero sum), so this lemma tells `𝔽₂` from `𝔽₄`.

* `add_self_zmod_two`, `eq_of_add_eq_zero_zmod_two`: in a `ZMod 2`-module `v + v = 0`, and
  `a + b = 0` gives `a = b`.
* **`linearIndependent_three_iff_sum_ne`**: for `u, v, w` nonzero and pairwise distinct,
  `LinearIndependent (ZMod 2) ![u, v, w] ↔ u + v + w ≠ 0`.

## decide sites

None. `fin_cases` only on one coefficient `a : ZMod 2` (two values) and on an index `i : Fin 3`
of a fixed three-term family.
-/

set_option autoImplicit false

namespace RotaBinary

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- In a `ZMod 2`-module every vector is its own negative. -/
theorem add_self_zmod_two (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v]
  exact (show (2 : ZMod 2) = 0 from rfl) ▸ zero_smul (ZMod 2) v

/-- In a `ZMod 2`-module `a + b = 0` gives `a = b`. -/
theorem eq_of_add_eq_zero_zmod_two {a b : V} (h : a + b = 0) : a = b := by
  have hb : b + b = 0 := add_self_zmod_two b
  calc a = a + b + b := by rw [add_assoc, hb, add_zero]
    _ = b := by rw [h, zero_add]

/-- **The `𝔽₂` criterion.** Three nonzero pairwise distinct vectors over `ZMod 2` are linearly
independent iff their sum is nonzero. -/
theorem linearIndependent_three_iff_sum_ne {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    LinearIndependent (ZMod 2) ![u, v, w] ↔ u + v + w ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h hsum
    have := h (fun _ => 1) (by simpa [Fin.sum_univ_three] using hsum) 0
    exact one_ne_zero this
  · intro hsum g hg i
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
      intro a
      fin_cases a
      exacts [Or.inl rfl, Or.inr rfl]
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
    rcases h01 (g 0) with h0 | h0 <;> rcases h01 (g 1) with h1 | h1 <;>
      rcases h01 (g 2) with h2 | h2 <;>
      simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hg
    all_goals first
      | exact absurd hg hu
      | exact absurd hg hv
      | exact absurd hg hw
      | exact absurd (eq_of_add_eq_zero_zmod_two hg) huv
      | exact absurd (eq_of_add_eq_zero_zmod_two hg) huw
      | exact absurd (eq_of_add_eq_zero_zmod_two hg) hvw
      | exact absurd hg hsum
      | (fin_cases i <;> simp [h0, h1, h2])

end RotaBinary
