import KSMeasure.Main

/-! # Checks of the definition -/

set_option autoImplicit false

namespace KSMeasure

open MeasureTheory Metric Set

/-- A set without orthogonal points is a non-KS set. -/
theorem isNonKS_of_no_orthogonal {A : Set S2} (hA : MeasurableSet A)
    (h : ∀ m ∈ A, ∀ n ∈ A, inner ℝ (m : E3) (n : E3) ≠ 0) : IsNonKS A := by
  refine ⟨hA, fun _ => 0, fun _ _ => Or.inl rfl, fun _ _ _ => rfl, fun s _ _ => by simp,
    fun s hs ho hc => ?_⟩
  obtain ⟨m, hm, n, hn, hmn⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  exact absurd (ho m hm n hn hmn) (h m (hs m hm) n (hs n hn))

/-- The spherical cap `x₀ > 3/4`. -/
def cap : Set S2 := {w | 3 / 4 < (w : E3) 0}

theorem measurableSet_cap : MeasurableSet cap := by
  have hc : Continuous fun w : S2 => (w : E3) 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  exact (isOpen_lt continuous_const hc).measurableSet

theorem cap_inner {m n : S2} (hm : m ∈ cap) (hn : n ∈ cap) :
    inner ℝ (m : E3) (n : E3) ≠ 0 := by
  have hs : ∀ w : S2, (w : E3) 0 * (w : E3) 0 + (w : E3) 1 * (w : E3) 1 +
      (w : E3) 2 * (w : E3) 2 = 1 := by
    intro w
    have h1 := real_inner_self_eq_norm_sq (w : E3)
    rw [mem_sphere_zero_iff_norm.1 w.2, inner_eq_sum, Fin.sum_univ_three] at h1
    linarith
  have hm' : 3 / 4 < (m : E3) 0 := hm
  have hn' : 3 / 4 < (n : E3) 0 := hn
  have h1 := hs m
  have h2 := hs n
  rw [inner_eq_sum, Fin.sum_univ_three]
  intro h0
  nlinarith [mul_self_nonneg ((m : E3) 1 + (n : E3) 1), mul_self_nonneg ((m : E3) 2 + (n : E3) 2),
    mul_pos (sub_pos.2 hm') (sub_pos.2 hn')]

/-- The class of the theorem contains a nonempty open cap. -/
theorem isNonKS_cap : IsNonKS cap :=
  isNonKS_of_no_orthogonal measurableSet_cap fun _ hm _ hn => cap_inner hm hn

theorem cap_nonempty : cap.Nonempty := by
  refine ⟨pole, ?_⟩
  have h : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3) 0 = 1 := by simp
  change 3 / 4 < (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3) 0
  rw [h]
  norm_num

/-- The hypothesis is satisfiable. -/
theorem statement_witness : ∃ (A : Set S2) (_ : IsNonKS A), True := ⟨cap, isNonKS_cap, trivial⟩

/-- The whole sphere is not a non-KS set: its measure is positive. -/
theorem surface_univ_pos : 0 < surface Set.univ := by
  have h : surface ≠ 0 := by
    unfold surface
    exact Measure.toSphere_ne_zero volume
  exact (Measure.measure_univ_pos).2 h

/-- The theorem of Kochen and Specker: the whole sphere has no valuation. -/
theorem not_isNonKS_univ : ¬IsNonKS (Set.univ : Set S2) := by
  intro h
  have h1 := main _ h
  have hfin : IsFiniteMeasure surface := by
    unfold surface
    infer_instance
  have h2 : surface (Set.univ : Set S2) ≠ ⊤ := measure_ne_top _ _
  have h3 : ENNReal.ofReal (24 / 25) * surface Set.univ < 1 * surface Set.univ := by
    refine ENNReal.mul_lt_mul_left surface_univ_pos.ne' h2 ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  rw [one_mul] at h3
  exact absurd h1 (not_le.2 h3)

end KSMeasure
