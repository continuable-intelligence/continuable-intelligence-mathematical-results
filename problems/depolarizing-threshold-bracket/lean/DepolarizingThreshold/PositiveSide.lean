import DepolarizingThreshold.ZeroSide

/-! The positive side of the threshold is downward closed, and conjunct (A) of `Statement` reduces
to one sequence of noise values tending to `1/4`. In the parameter `η = 1 - 4p/3` composition of
depolarizing channels multiplies `η`: for `0 ≤ p' ≤ p ≤ 3/4`, `D_p = D_q ∘ D_{p'}` with
`η_q = η_p / η_{p'}`. A code for `D_p` with decoder `D` is then a code for `D_{p'}` with decoder
`D ∘ D_q^{⊗m}` and the same entanglement fidelity, since the entanglement fidelity depends on a
Kraus family only through its Heisenberg-picture map (`entanglementFidelity_congr`). The labels
of the new decoder are renumbered by `Fintype.equivFin`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The entanglement fidelity depends only on the map -/

section Congr

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

/-- `∑_k ‖tr K_k‖² = ∑_{a b} χ_K(a, b, a, b)`: the Kraus form of the fidelity read off the
single-site kernel of the Heisenberg-picture map. -/
theorem sum_norm_trace_sq_eq_heisKernel (N : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    (((∑ k, ‖(N k).trace‖ ^ 2 : ℝ)) : ℂ) = ∑ a, ∑ b, heisKernel N a b a b := by
  rw [Complex.ofReal_sum]
  simp only [heisKernel]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((‖(N k).trace‖ ^ 2 : ℝ) : ℂ) = star ((N k).trace) * (N k).trace := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, Complex.star_def]
  rw [hk]
  simp only [trace, diag, Fin.sum_univ_two, star_add]
  ring

/-- The entanglement fidelity of a qubit channel depends on its Kraus family only through the
Heisenberg-picture map. -/
theorem entanglementFidelity_congr {N : κ → Matrix (Fin 2) (Fin 2) ℂ}
    {N' : μ → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ X, adjointMap N X = adjointMap N' X) :
    entanglementFidelity N = entanglementFidelity N' := by
  rw [entanglementFidelity_eq, entanglementFidelity_eq]
  congr 1
  apply Complex.ofReal_injective
  rw [sum_norm_trace_sq_eq_heisKernel, sum_norm_trace_sq_eq_heisKernel,
    heisKernel_eq_of_adjointMap h]

end Congr

/-! ### Renumbering the Kraus labels -/

section Reindex

variable {κ α β : Type*} [Fintype κ] [Fintype β]

/-- A Kraus family with its labels renumbered by `Fintype.equivFin`. -/
noncomputable def finKraus (K : κ → Matrix β α ℂ) : Fin (Fintype.card κ) → Matrix β α ℂ :=
  fun i => K ((Fintype.equivFin κ).symm i)

theorem adjointMap_finKraus (K : κ → Matrix β α ℂ) (X : Matrix β β ℂ) :
    adjointMap (finKraus K) X = adjointMap K X := by
  simp only [adjointMap, finKraus]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm fun k => (K k)ᴴ * X * K k

theorem isTracePreserving_finKraus [DecidableEq α] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) :
    IsTracePreserving (finKraus K) := by
  rw [IsTracePreserving] at hK ⊢
  simp only [finKraus]
  rw [Equiv.sum_comp (Fintype.equivFin κ).symm fun k => (K k)ᴴ * K k]
  exact hK

end Reindex

/-! ### Downward closure of the positive side -/

/-- `D_p^{⊗m} = D_q^{⊗m} ∘ D_{p'}^{⊗m}` in the Heisenberg picture when `η_p = η_{p'} η_q`. -/
theorem adjointMap_krausPow_depolarizing_comp {p p' q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : 1 - 4 * p / 3 = (1 - 4 * p' / 3) * (1 - 4 * q / 3)) (m : ℕ)
    (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    adjointMap (krausPow (depolarizing p) m) X =
      adjointMap (krausPow (depolarizing p') m) (adjointMap (krausPow (depolarizing q) m) X) := by
  rw [← adjointMap_krausPow_comp]
  exact adjointMap_krausPow_congr (fun Y => (adjointMap_depolarizing_comp hp'0 hp'1 hq0 hq1 hp0
    hp1 h Y).symm) m X

/-- Positive capacity is downward closed on `[0, 3/4]`: a code for `D_p` followed by `D_q^{⊗m}`
before its decoder is a code for `D_{p'}` with the same entanglement fidelity. -/
theorem positiveCapacity_anti {p p' : ℝ} (h0 : 0 ≤ p') (hle : p' ≤ p) (hp : p ≤ 3 / 4)
    (hP : PositiveCapacity p) : PositiveCapacity p' := by
  rcases eq_or_lt_of_le (le_trans hle hp) with hp' | hp'
  · have : p' = p := by linarith
    rw [this]
    exact hP
  intro ε hε
  obtain ⟨m, r, s, E, D, hE, hD, hF⟩ := hP ε hε
  have hη : 0 < 1 - 4 * p' / 3 := by linarith
  set q := 3 / 4 * (1 - (1 - 4 * p / 3) / (1 - 4 * p' / 3)) with hq
  have hρ0 : 0 ≤ (1 - 4 * p / 3) / (1 - 4 * p' / 3) := div_nonneg (by linarith) hη.le
  have hρ1 : (1 - 4 * p / 3) / (1 - 4 * p' / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hq1 : q ≤ 1 := by rw [hq]; linarith
  have hrel : 1 - 4 * p / 3 = (1 - 4 * p' / 3) * (1 - 4 * q / 3) := by
    have hc : (1 - 4 * p' / 3) * ((1 - 4 * p / 3) / (1 - 4 * p' / 3)) = 1 - 4 * p / 3 :=
      mul_div_cancel₀ _ hη.ne'
    rw [hq]
    linear_combination -hc
  have hDq : IsTracePreserving (krausPow (depolarizing q) m) :=
    isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m
  refine ⟨m, r, Fintype.card (Fin s × (Fin m → Fin 4)), E,
    finKraus (comp D (krausPow (depolarizing q) m)), hE,
    isTracePreserving_finKraus (isTracePreserving_comp hD hDq), ?_⟩
  rw [entanglementFidelity_congr (N' := comp D (comp (krausPow (depolarizing p) m) E))
    fun X => ?_]
  · exact hF
  simp only [adjointMap_comp, adjointMap_finKraus]
  rw [adjointMap_krausPow_depolarizing_comp (by linarith) (by linarith) h0 (by linarith) hq0 hq1
      hrel]

/-! ### Conjunct (A) reduces to one sequence tending to `1/4` -/

/-- With conjunct (B) in the kernel and positive capacity downward closed, `Statement` is
positive capacity along the sequence `p_k = 1/4 - 1/(k + 4)`, `k ∈ ℕ`, which tends to `1/4`
from below. -/
theorem statement_iff_seq :
    Statement ↔ ∀ k : ℕ, PositiveCapacity (1 / 4 - 1 / ((k : ℝ) + 4)) := by
  rw [statement_iff_positiveCapacity]
  constructor
  · intro h k
    have hk : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    refine h _ ?_ ?_
    · rw [sub_nonneg, div_le_div_iff₀ hk (by norm_num)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · have : 0 < 1 / ((k : ℝ) + 4) := by positivity
      linarith
  · intro h p h0 h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 / 4 - p by linarith)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hn1 (by linarith)
    refine positiveCapacity_anti h0 ?_ ?_ (h n)
    · linarith
    · have : 0 < 1 / ((n : ℝ) + 4) := by positivity
      linarith

end DepolarizingThreshold
