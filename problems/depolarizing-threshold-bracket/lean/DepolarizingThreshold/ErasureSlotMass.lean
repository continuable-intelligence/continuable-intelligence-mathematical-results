import DepolarizingThreshold.ErasureSeparableStep

/-! The slot `T2` of the erasure site read at `L = 1`, `x = |0⟩`.

Applied to the identity of the slot `T2`, the functional `evOne` (the value of the form at
`L = 1`, `x = |0⟩`, with `evOne e₂ = 1`) gives a scalar identity for the values
`y_i = evOne (E₂ i)` of the generators: for a valued step,
`tableTwo η k = Σ R_ik y_i + Σ nq_k evOne (ne)` (`evOne_slot_two_of_step`); for a valued
recursion certificate, `tableTwo η k y_j = Σ ρ_jik y_i + Σ nq_jk evOne (ne_j)`
(`evOne_slot_two_of_certificate`). The mass of the qubit tables (`mass tableTwo = 1`) turns the
second one into `y_j = Σ mass (ρ_ji) y_i + Σ mass (nq_j) evOne (ne_j)`, with nonnegative
coefficients (`mass_slot_two_of_certificate`).

At `p < 1/4` every certificate has a generator with `y_i < 0` and every node has a nonnegative
coordinate `26` (`negative_slot_of_certificate`), so these two conditions cut out no subclass of
the certificates. At a generator `j` of least `y_j`, which is negative, the mass identity forces
`Σ_i mass (ρ_ji) ≥ 1` (`exists_mass_row_of_certificate`): the qubit tables of that generator with
one use less carry total mass at least `1`.

Tactic marks: `decide`: none; `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-- The slot `T2` of a valued step of the erasure site at `L = 1`, `x = |0⟩`. -/
theorem evOne_slot_two_of_step {η : ℝ}
    (S : ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree η) (k : Fin 5) :
    tableTwo η k = ∑ i, S.R i k * evOne (S.E₂ i) + ∑ j, ∑ r, S.nq j r k * evOne (S.ne j r) := by
  have h := congrArg evOne (S.slot_two k)
  simp only [map_smul, evOne_eTwo, smul_eq_mul, mul_one, map_add, map_sum] at h
  exact h

/-- The slot `T2` of a generator of a valued recursion certificate at `L = 1`, `x = |0⟩`. -/
theorem evOne_slot_two_of_certificate {η : ℝ}
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η) (j : Fin C.K)
    (k : Fin 5) :
    tableTwo η k * evOne (C.E₂ j) =
      ∑ i, C.ρ j i k * evOne (C.E₂ i) + ∑ r, C.nq j r k * evOne (C.ne j r) := by
  have h := congrArg evOne (C.slot_two j k)
  simp only [map_smul, smul_eq_mul, map_add, map_sum] at h
  exact h

/-- The mass of the slot `T2` of a generator:
`y_j = Σ mass (ρ_ji) y_i + Σ mass (nq_j) evOne (ne_j)`. -/
theorem mass_slot_two_of_certificate {η : ℝ}
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η) (j : Fin C.K) :
    evOne (C.E₂ j) =
      ∑ i, mass (C.ρ j i) * evOne (C.E₂ i) + ∑ r, mass (C.nq j r) * evOne (C.ne j r) := by
  have hv : evOne (C.E₂ j) • tableTwo η =
      ∑ i, evOne (C.E₂ i) • C.ρ j i + ∑ r, evOne (C.ne j r) • C.nq j r := by
    funext k
    have h := evOne_slot_two_of_certificate C j k
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    rw [mul_comm, h]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hm := congrArg mass hv
  simp only [map_smul, map_add, map_sum, mass_tableTwo, smul_eq_mul, mul_one] at hm
  rw [hm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- At `p < 1/4` every valued recursion certificate of the erasure site has a generator whose
slot `T2` is negative at `L = 1`, and the coordinate `26` of every node is nonnegative. -/
theorem negative_slot_of_certificate {p : ℝ} (hp : p < 1 / 4)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :
    (∃ i, evOne (C.E₂ i) < 0) ∧ ∀ i, 0 ≤ (C.E₁ i + C.E₂ i - C.E₃ i) 26 :=
  ⟨exists_evOne_neg_of_certificate hp C, fun i => coord_nonneg_of_flagNode (C.node i)⟩

/-- At `p < 1/4` a generator of least value `evOne (E₂ j)` has that value negative, and its qubit
tables `ρ_ji` with one use less have total mass at least `1`. -/
theorem exists_mass_row_of_certificate {p : ℝ} (hp : p < 1 / 4)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :
    ∃ j, evOne (C.E₂ j) < 0 ∧ (∀ i, evOne (C.E₂ j) ≤ evOne (C.E₂ i)) ∧
      1 ≤ ∑ i, mass (C.ρ j i) := by
  obtain ⟨i₀, hi₀⟩ := exists_evOne_neg_of_certificate hp C
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => evOne (C.E₂ i))
    ⟨i₀, Finset.mem_univ i₀⟩
  have hmin : ∀ i, evOne (C.E₂ j) ≤ evOne (C.E₂ i) := fun i => hj i (Finset.mem_univ i)
  have hneg : evOne (C.E₂ j) < 0 := lt_of_le_of_lt (hmin i₀) hi₀
  refine ⟨j, hneg, hmin, ?_⟩
  have hρ : ∑ i, mass (C.ρ j i) * evOne (C.E₂ j) ≤ ∑ i, mass (C.ρ j i) * evOne (C.E₂ i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hmin i) (SideP.mass_nonneg (C.ρ_mem j i).1)
  have hn : 0 ≤ ∑ r, mass (C.nq j r) * evOne (C.ne j r) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (SideQ.mass_nonneg (C.n_mem j r).1) (evOne_nonneg_of_flagQ (C.n_mem j r).2)
  have he := mass_slot_two_of_certificate C j
  rw [← Finset.sum_mul] at hρ
  by_contra h
  rw [not_le] at h
  nlinarith

end

end HalfErasure

end DepolarizingThreshold
