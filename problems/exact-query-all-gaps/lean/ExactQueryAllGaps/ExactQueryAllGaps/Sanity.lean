import ExactQueryAllGaps.Statement

/-!
# Checks of the definitions

* `statement_witness`: the hypotheses of `Statement` hold together at `(n, k, l) = (2, 0, 2)`
  (gap `d = 2`).
* `deutsch`: `ComputesExactly` is satisfiable at that instance, and at the value of the
  statement: `EXACT^2_{0,2}` (the two bits are equal) is computed exactly with one query by
  Deutsch's algorithm (a Hadamard step on the two query states, one query, the same Hadamard step;
  workspace `Unit`). With `max {2 - 0, 2} - 1 = 1` this is `deutsch_mem`, the membership half
  of `Statement` at `(2, 0, 2)` (a fixed instance, a regression guard, not evidence).
* `not_computesExactly_zero`: the predicate is not automatic: no algorithm without queries
  computes `EXACT^2_{0,2}` exactly (its final state does not depend on the input, and the function
  is not constant).
* `exactFn_two`: `EXACT^2_{0,2}` is the equality of the two bits.

Every instance here is one fixed object; no statement here is evidence for `Statement`.
-/

set_option autoImplicit false

namespace ExactQueryAllGaps

open Matrix

/-- The hypotheses of `Statement` hold together: `(n, k, l) = (2, 0, 2)`. -/
theorem statement_witness : ∃ (n k l : ℕ) (_ : k < l) (_ : l ≤ n) (_ : 2 ≤ l - k), True :=
  ⟨2, 0, 2, by norm_num, le_rfl, le_rfl, trivial⟩

/-- `EXACT^2_{0,2}` accepts exactly the inputs whose two bits are equal. -/
theorem exactFn_two (x : Input 2) : exactFn 2 0 2 x = (x 0 == x 1) := by
  unfold exactFn weight
  rw [Finset.card_filter, Fin.sum_univ_two]
  cases x 0 <;> cases x 1 <;> simp

/-- `1 / √2`. -/
noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  rw [invSqrtTwo, Complex.star_def, Complex.conj_ofReal]

/-- The entries of the Hadamard step: the identity on the state `0` (`none`), the Hadamard
matrix `(1/√2) [[1, 1], [1, -1]]` on the query states `1`, `2` (`some 0`, `some 1`). -/
noncomputable def hEntry : Option (Fin 2) → Option (Fin 2) → ℂ
  | none, none => 1
  | some i, some j => if i = 1 ∧ j = 1 then -invSqrtTwo else invSqrtTwo
  | _, _ => 0

/-- The Hadamard step on the register `Option (Fin 2) × Unit`. -/
noncomputable def hadamard : Matrix (Option (Fin 2) × Unit) (Option (Fin 2) × Unit) ℂ :=
  of fun p q => hEntry p.1 q.1

theorem star_hadamard : star hadamard = hadamard := by
  ext ⟨a, u⟩ ⟨b, v⟩
  rw [star_eq_conjTranspose, conjTranspose_apply]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [hadamard, hEntry]
  · simp [hadamard, hEntry]
  · simp [hadamard, hEntry]
  · fin_cases a <;> fin_cases b <;> simp [hadamard, hEntry, star_invSqrtTwo]

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  cases u
  cases v
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_option, Fin.sum_univ_two]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [hadamard, hEntry]
  · simp [hadamard, hEntry]
  · simp [hadamard, hEntry]
  · fin_cases a <;> fin_cases b <;>
      simp [hadamard, hEntry, one_apply, invSqrtTwo_mul_self] <;> norm_num

theorem hadamard_mem : hadamard ∈ unitaryGroup (Option (Fin 2) × Unit) ℂ := by
  rw [mem_unitaryGroup_iff', star_hadamard, hadamard_mul_self]

/-- Deutsch's algorithm: one query computes `EXACT^2_{0,2}` exactly. -/
theorem deutsch : ComputesExactly (exactFn 2 0 2) 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => hadamard, (some 0, ()),
    fun p => decide (p.1 = some 0), fun _ => hadamard_mem, ?_⟩
  intro x ⟨a, u⟩ hp
  cases u
  rw [exactFn_two]
  simp only [finalState, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
    Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton] at hp
  rcases a with _ | a
  · simp [hadamard, hEntry] at hp
  · cases h0 : x 0 <;> cases h1 : x 1 <;> fin_cases a <;>
      simp [hadamard, hEntry, phase, h0, h1] at hp ⊢

/-- The membership half of `Statement` at `(n, k, l) = (2, 0, 2)`: `max {2 - 0, 2} - 1 = 1`
queries suffice. -/
theorem deutsch_mem : max (2 - 0) 2 - 1 ∈ {T | ComputesExactly (exactFn 2 0 2) T} :=
  deutsch

/-- No algorithm without queries computes `EXACT^2_{0,2}` exactly. -/
theorem not_computesExactly_zero : ¬ ComputesExactly (exactFn 2 0 2) 0 := by
  rintro ⟨W, _, _, U, start, out, hU, h⟩
  have hv : U 0 *ᵥ Pi.single start 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v => star (U 0) *ᵥ v) h0
    simp only [mulVec_mulVec, (mem_unitaryGroup_iff').1 (hU 0), one_mulVec, mulVec_zero] at h1
    have := congrFun h1 start
    simp at this
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hv
  have a : out p = true := by simpa [exactFn_two] using h (fun _ => false) p hp
  have b : out p = false := by simpa [exactFn_two] using h ![true, false] p hp
  rw [a] at b
  exact Bool.noConfusion b

end ExactQueryAllGaps
