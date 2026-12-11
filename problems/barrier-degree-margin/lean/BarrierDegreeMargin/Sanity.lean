import BarrierDegreeMargin.Main

set_option autoImplicit false

/-!
# Checks on the definitions
-/

namespace BarrierDegreeMargin

open Real Set MvPolynomial

/-- The unsafe arc lies in the state set for `δ ≤ 1`. -/
theorem unsafeArc_subset {lam a δ : ℝ} (hl : 0 < lam) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    unsafeArc lam a δ ⊆ stateSet := by
  rintro ⟨x, y⟩ ⟨hx, hx1, hy⟩
  simp only at hx hx1 hy
  rw [hy]
  exact arc_mem_stateSet hl ha hδ hδ1 ⟨hx, hx1⟩

/-- The trajectory lies in the state set. -/
theorem trajectory_subset {lam : ℝ} (hl : 0 ≤ lam) : trajectory lam ⊆ stateSet := by
  rintro _ ⟨t, ht, rfl⟩
  exact mem_stateSet_of_trajectory hl ht

/-- The trajectory is the curve `y = x ^ lam`, `0 < x ≤ 1`. -/
theorem trajectory_eq (lam : ℝ) :
    trajectory lam = {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = p.1 ^ lam} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, ht, h⟩
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨exp_pos _, exp_le_one_iff.2 (by linarith), ?_⟩
    simp only
    rw [← exp_mul]
    congr 1
    ring
  · rintro ⟨hx, hx1, hy⟩
    simp only at hx hx1 hy
    rw [hy]
    exact mem_trajectory hx hx1

/-- For a positive margin the unsafe arc does not meet the trajectory: the problem is safe. -/
theorem disjoint_unsafeArc {lam a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Disjoint (trajectory lam) (unsafeArc lam a δ) := by
  rw [disjoint_left, trajectory_eq]
  rintro ⟨x, y⟩ ⟨_, _, hy⟩ ⟨hx, _, hy'⟩
  simp only at hx hy hy'
  have h : 0 < x ^ lam := rpow_pos_of_pos (ha.trans_le hx) _
  nlinarith

/-- Degenerate margin: at `δ = 0` nothing separates. -/
theorem not_separates_zero {lam a : ℝ} (ha1 : a ≤ 1) (B : ℝ × ℝ → ℝ) :
    ¬ Separates lam a 0 B := by
  intro h
  have h1 := h.1 (1, 1) ⟨0, le_rfl, by simp⟩
  have h2 := h.2 (1, 1) ⟨ha1, le_rfl, by simp⟩
  linarith

/-- Degenerate arc: if the arc reached the origin (`a = 0`), no function continuous on the plane
would separate, at any margin. This is why `0 < a`. -/
theorem not_separates_of_arc_through_origin {lam δ : ℝ} (hl : 0 < lam) (B : ℝ × ℝ → ℝ)
    (hB : Continuous B) : ¬ Separates lam 0 δ B := by
  intro h
  have h0 : 0 < B (0, 0) := h.2 _ ⟨le_rfl, zero_le_one, by simp [zero_rpow hl.ne']⟩
  have h1 : Filter.Tendsto (fun t : ℝ => B (exp (-t), exp (-(lam * t)))) Filter.atTop
      (nhds (B (0, 0))) := by
    refine (hB.tendsto (0, 0)).comp (Filter.Tendsto.prodMk_nhds ?_ ?_)
    · exact tendsto_exp_neg_atTop_nhds_zero
    · exact tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hl)
  have h2 : B (0, 0) ≤ 0 := le_of_tendsto h1
    (Filter.eventually_atTop.2 ⟨0, fun t ht => h.1 _ ⟨t, ht, rfl⟩⟩)
  linarith

/-- A constant does not separate, so a separating polynomial has degree at least one. -/
theorem one_le_totalDegree_of_separates {lam a δ : ℝ} (ha1 : a ≤ 1)
    (B : MvPolynomial (Fin 2) ℝ) (h : Separates lam a δ (polyFun B)) : 1 ≤ B.totalDegree := by
  by_contra hc
  have h0 : B.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0] at h
  have h1 := h.1 (1, 1) ⟨0, le_rfl, by simp⟩
  have h2 := h.2 (1, 1 + δ) ⟨ha1, le_rfl, by simp⟩
  simp only [polyFun, eval_C] at h1 h2
  linarith

/-- The span of `1`, `y`, `x ^ lam` fails exactly the condition on the arc: it contains
`y - x ^ lam`, which vanishes on the arc and not on the state set. All its elements are
continuous. -/
theorem span_fails {lam a : ℝ} (hl : 0 < lam) :
    (∀ B ∈ Submodule.span ℝ
      {fun _ : ℝ × ℝ => (1 : ℝ), fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.1 ^ lam},
      ContinuousOn B stateSet) ∧
    ∃ B ∈ Submodule.span ℝ
      {fun _ : ℝ × ℝ => (1 : ℝ), fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.1 ^ lam},
      (∀ x : ℝ, a ≤ x → x ≤ 1 → B (x, x ^ lam) = 0) ∧ ¬ EqOn B 0 stateSet := by
  refine ⟨fun B hB => ?_, (fun p : ℝ × ℝ => p.2) - fun p : ℝ × ℝ => p.1 ^ lam,
    Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)),
    fun x _ _ => by simp, fun h => ?_⟩
  · induction hB using Submodule.span_induction with
    | mem f hf =>
      simp only [mem_insert_iff, mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact continuousOn_const
      · exact continuous_snd.continuousOn
      · exact (continuous_fst.rpow_const fun _ => Or.inr hl.le).continuousOn
    | zero => exact continuousOn_const
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.const_smul c
  · have h1 := h (show ((0 : ℝ), (1 : ℝ)) ∈ stateSet from ⟨by simp, by norm_num⟩)
    simp [zero_rpow hl.ne'] at h1

/-- Model of the hypotheses of `Statement`: `lam = √2 - 1`, `a = 1/2`. -/
theorem statement_witness : ∃ lam a : ℝ, ∃ (_ : 0 < lam) (_ : lam < 1) (_ : 0 < a) (_ : a < 1)
    (_ : Irrational lam) (_ : ¬ Liouville lam), True := by
  have h1 : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  exact ⟨√2 - 1, 1 / 2, by linarith, by linarith, by norm_num, by norm_num,
    irrational_sqrt_two_sub_one, not_liouville_sqrt_two_sub_one, trivial⟩

/-- Model of the hypotheses of `StatementClass`: the line of constants. -/
theorem class_witness : ∃ lam a : ℝ, ∃ (_ : 0 < lam) (_ : 0 < a) (_ : a < 1),
    (∃ V : Submodule ℝ (ℝ × ℝ → ℝ), ∃ (_ : FiniteDimensional ℝ V)
      (_ : ∀ B ∈ V, ContinuousOn B stateSet)
      (_ : ∀ B ∈ V, (∀ x : ℝ, a ≤ x → x ≤ 1 → B (x, x ^ lam) = 0) → EqOn B 0 stateSet), True) ∧
    ∃ δ : ℝ, ∃ _ : 0 < δ, True := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num,
    ⟨Submodule.span ℝ {fun _ : ℝ × ℝ => (1 : ℝ)}, ?_, ?_, ?_, trivial⟩, 1, by norm_num, trivial⟩
  · exact FiniteDimensional.span_of_finite ℝ (finite_singleton _)
  · intro B hB
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact continuousOn_const
  · intro B hB h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hB
    intro p _
    simpa using h 1 (by norm_num) le_rfl

/-- Model of the hypotheses of `StatementIrrational`: `lam = 1 / 2`, `p = 1`, `q = 2`. -/
theorem irrational_witness : ∃ lam a : ℝ, ∃ (_ : 0 < lam) (_ : 0 < a) (_ : a < 1),
    ∃ p q : ℕ, ∃ (_ : 0 < p) (_ : 0 < q) (_ : lam = p / q), ∃ δ : ℝ, ∃ _ : 0 < δ,
      (∃ x : ℝ × ℝ, ∃ _ : x ∈ unsafeArc lam a δ, True) ∧ ∃ x : ℝ × ℝ, ∃ _ : x ∈ stateSet, True :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, 1, 2, by norm_num, by norm_num,
    by norm_num, 1, by norm_num,
    ⟨(1, 2), ⟨by norm_num, by norm_num, by norm_num⟩, trivial⟩,
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, trivial⟩⟩

end BarrierDegreeMargin
