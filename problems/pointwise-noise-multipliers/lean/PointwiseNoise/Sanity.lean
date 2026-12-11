import PointwiseNoise.Main

set_option autoImplicit false

/-!
# Sanity checks

The linear matrix inequality always implies informativity, degenerate data, the number of samples of
data with independent columns and with full row rank, and witnesses that the statements quantify
over nonempty families.
-/

namespace PointwiseNoise

open Matrix

/-- For scalar state the quadratic inequality of a system says that the closed loop is stable. -/
theorem stable_iff {P x : ℝ} (hP : 0 < P) : 0 < P - x * P * x ↔ |x| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  constructor
  · intro h
    have : 0 < P * (1 - x ^ 2) := by linarith
    linarith [pos_of_mul_pos_right this hP.le]
  · intro h
    have : 0 < P * (1 - x ^ 2) := mul_pos hP (by linarith)
    linarith

/-- Informativity in terms of the closed loop. -/
theorem informative_iff {m T : ℕ} (D : Data m T) (ε : ℝ) :
    Informative D ε ↔ ∃ K : Fin m → ℝ, ∀ A B, Compatible D ε A B → |A + B ⬝ᵥ K| < 1 := by
  constructor
  · rintro ⟨P, K, hP, hK⟩
    exact ⟨K, fun A B h => (stable_iff hP).1 (hK A B h)⟩
  · rintro ⟨K, hK⟩
    exact ⟨1, K, one_pos, fun A B h => (stable_iff one_pos).2 (hK A B h)⟩

/-- Without samples nothing is informative. -/
theorem not_informative_zero {m : ℕ} (D : Data m 0) (ε : ℝ) : ¬ Informative D ε := by
  rw [informative_iff]
  rintro ⟨K, hK⟩
  have := hK 1 0 ⟨0, fun t => t.elim0, fun t => t.elim0⟩
  rw [zero_dotProduct, add_zero, abs_one] at this
  exact lt_irrefl _ this

/-- Independent columns: at most `m + 1` samples. -/
theorem card_le_of_independent {m T : ℕ} {D : Data m T}
    (h : LinearIndependent ℝ (regressor D)) : T ≤ m + 1 := by
  have := h.fintype_card_le_finrank
  simpa [add_comm] using this

/-- Full row rank: at least `m + 1` samples, and with `m + 1` samples the columns are independent.
So among data of full row rank a gap needs `m + 2` samples, and occurs there. -/
theorem full_rank {m T : ℕ} {D : Data m T}
    (h : Submodule.span ℝ (Set.range (regressor D)) = ⊤) :
    m + 1 ≤ T ∧ (T = m + 1 → LinearIndependent ℝ (regressor D)) := by
  have hd : Module.finrank ℝ (Fin 1 ⊕ Fin m → ℝ) = m + 1 := by simp [add_comm]
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (regressor D))) = m + 1 := by
    rw [h, finrank_top, hd]
  refine ⟨?_, fun hT => ?_⟩
  · have := finrank_range_le_card (R := ℝ) (regressor D)
    rw [Set.finrank, h1, Fintype.card_fin] at this
    exact this
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h1, Fintype.card_fin, hT]

/-- The columns of the two data sets of the gap statement are linearly dependent. -/
theorem dependent_two (m : ℕ) : ¬ LinearIndependent ℝ (regressor (dataTwo m)) := by
  intro h
  exact not_hasMultipliers_two m le_rfl
    ((main.1 m 2 (dataTwo m) 1 zero_le_one h).1 (informative_two m (by norm_num)))

theorem dependent_full (m : ℕ) : ¬ LinearIndependent ℝ (regressor (dataFull m)) := by
  intro h
  have := card_le_of_independent h
  omega

/-- Data with one input, two samples and independent columns: `x = 1, 0, 0` and `u = 0, 1`. -/
noncomputable def dataOne : Data 1 2 where
  x := ![1, 0, 0]
  u := ![![0], ![1]]

theorem independent_one : LinearIndependent ℝ (regressor dataOne) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 = 0 := by simpa [regressor, dataOne] using congrFun hg (Sum.inl 0)
  have h1 : g 1 = 0 := by simpa [regressor, dataOne] using congrFun hg (Sum.inr 0)
  exact Fin.forall_fin_two.2 ⟨h0, h1⟩

theorem compatible_one : Compatible dataOne (1 / 4) 0 0 := by
  rw [compatible_iff]
  have h0 : residual dataOne 0 1 0 0 = 0 := by simp [residual, dataOne]
  have h1 : residual dataOne 1 1 0 0 = 0 := by simp [residual, dataOne]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- These data are informative: `|A| ≤ 1/2` for all compatible systems. -/
theorem informative_one : Informative dataOne (1 / 4) := by
  rw [informative_iff]
  refine ⟨0, fun A B h => ?_⟩
  rw [compatible_iff] at h
  have h0 : A ^ 2 ≤ 1 / 4 := by simpa [residual, dataOne] using h 0
  rw [dotProduct_zero, add_zero, ← sq_lt_one_iff_abs_lt_one]
  linarith

/-- The hypotheses of the first statement have models; the model is informative and has a compatible
system (`informative_one`, `compatible_one`). -/
theorem statement_witness :
    (∃ (m T : ℕ) (D : Data m T) (ε : ℝ) (_ : 0 ≤ ε) (_ : LinearIndependent ℝ (regressor D)),
      True) ∧
    ∃ (m : ℕ) (D : Data m 1) (ε : ℝ) (_ : ∃ A B, Compatible D ε A B), True := by
  refine ⟨⟨1, 2, dataOne, 1 / 4, by norm_num, independent_one, trivial⟩,
    0, ⟨![1, 0], ![0]⟩, 1 / 4, ⟨0, 0, ![0], fun t => by simp, fun t => ?_⟩, trivial⟩
  rw [Subsingleton.elim t 0]
  simp

/-- The gap statement quantifies over the number of inputs only; the noise bounds inside it range
over the nonempty interval `1 ≤ ε < 25/16`. -/
theorem gap_witness : ∃ _ : ℕ, True := ⟨0, trivial⟩

theorem gap_interval : ∃ ε : ℝ, 1 ≤ ε ∧ ε < 25 / 16 := ⟨1, le_rfl, by norm_num⟩

end PointwiseNoise
