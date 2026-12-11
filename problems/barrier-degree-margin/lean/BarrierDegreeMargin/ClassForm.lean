import BarrierDegreeMargin.Statement

set_option autoImplicit false

/-!
# Finite-dimensional classes of functions
-/

namespace BarrierDegreeMargin

open Real Set Filter Topology

theorem arc_mem_stateSet {lam a δ x : ℝ} (hl : 0 < lam) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Icc a 1) : (x, (1 + δ) * x ^ lam) ∈ stateSet := by
  have hx0 : 0 ≤ x := ha.le.trans hx.1
  have h0 : 0 ≤ x ^ lam := rpow_nonneg hx0 _
  have h1 : x ^ lam ≤ 1 := rpow_le_one hx0 hx.2 hl.le
  exact ⟨⟨hx0, hx.2⟩, by positivity, by
    change (1 + δ) * x ^ lam ≤ 2
    nlinarith⟩

theorem not_separates_of_finiteDimensional {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (V : Submodule ℝ (ℝ × ℝ → ℝ)) (hV : FiniteDimensional ℝ V)
    (hc : ∀ B ∈ V, ContinuousOn B stateSet)
    (hinj : ∀ B ∈ V, (∀ x : ℝ, a ≤ x → x ≤ 1 → B (x, x ^ lam) = 0) → EqOn B 0 stateSet) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ B ∈ V, ¬ Separates lam a δ B := by
  have harc : ∀ x ∈ Icc a 1, (x, x ^ lam) ∈ stateSet := by
    intro x hx
    simpa using arc_mem_stateSet hl ha le_rfl zero_le_one hx
  have hcont : Continuous fun x : Icc a 1 => ((x : ℝ), (x : ℝ) ^ lam) :=
    continuous_subtype_val.prodMk (continuous_subtype_val.rpow_const fun _ => Or.inr hl.le)
  -- restriction to the arc
  let ρ : V →ₗ[ℝ] C(Icc a 1, ℝ) :=
    { toFun := fun B => ⟨fun x => (B : ℝ × ℝ → ℝ) (x, (x : ℝ) ^ lam),
        (hc B B.2).comp_continuous hcont fun x => harc x x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hρ : ∀ (B : V) (x : Icc a 1), ρ B x = (B : ℝ × ℝ → ℝ) (x, (x : ℝ) ^ lam) :=
    fun _ _ => rfl
  let r := Module.finBasis ℝ (LinearMap.range ρ)
  set n := Module.finrank ℝ (LinearMap.range ρ)
  have hlift : ∀ k : Fin n, ∃ B : V, ρ B = (r k : C(Icc a 1, ℝ)) := fun k => (r k).2
  choose b hb using hlift
  let φ := LinearMap.toContinuousLinearMap (r.equivFun : LinearMap.range ρ →ₗ[ℝ] (Fin n → ℝ))
  set K := ‖φ‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  have hφ : ∀ g : LinearMap.range ρ, ∀ k, |r.equivFun g k| ≤ K * ‖g‖ := by
    intro g k
    have h1 : ‖r.equivFun g‖ ≤ K * ‖g‖ := φ.le_opNorm g
    exact (norm_le_pi_norm (r.equivFun g) k).trans h1
  set ε : ℝ := 1 / (2 * (n * K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hcpt : IsCompact stateSet := isCompact_Icc.prod isCompact_Icc
  -- uniform continuity
  have hunif : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k : Fin n, ∀ x ∈ Icc a 1,
      |(b k : ℝ × ℝ → ℝ) (x, (1 + δ) * x ^ lam) - (b k : ℝ × ℝ → ℝ) (x, x ^ lam)| ≤ ε := by
    rw [Filter.eventually_all]
    intro k
    have hu := hcpt.uniformContinuousOn_of_continuous (hc (b k) (b k).2)
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨θ, hθ, hu⟩ := hu ε hε0
    filter_upwards [Ioo_mem_nhdsGT (lt_min hθ one_pos)] with δ hδ x hx
    have hδ1 : δ < θ := hδ.2.trans_le (min_le_left _ _)
    have hδ2 : δ ≤ 1 := (hδ.2.trans_le (min_le_right _ _)).le
    have hx0 : 0 ≤ x := ha.le.trans hx.1
    have h0 : 0 ≤ x ^ lam := rpow_nonneg hx0 _
    have h1 : x ^ lam ≤ 1 := rpow_le_one hx0 hx.2 hl.le
    have hdist : dist (x, (1 + δ) * x ^ lam) (x, x ^ lam) < θ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      have : (1 + δ) * x ^ lam - x ^ lam = δ * x ^ lam := by ring
      rw [this, norm_of_nonneg (mul_nonneg hδ.1.le h0)]
      refine max_lt hθ (lt_of_le_of_lt ?_ hδ1)
      exact mul_le_of_le_one_right hδ.1.le h1
    exact (hu _ (arc_mem_stateSet hl ha hδ.1.le hδ2 hx) _ (harc x hx) hdist).le
  obtain ⟨δ₀, hδ₀, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hunif.and (Ioo_mem_nhdsGT one_pos))
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ B hB hsep => ?_⟩
  obtain ⟨hu, hδ1⟩ := hall ⟨hδ, hδδ⟩
  set g : LinearMap.range ρ := ⟨ρ ⟨B, hB⟩, LinearMap.mem_range_self ρ _⟩ with hg
  set c := r.equivFun g with hcdef
  -- `B` agrees on the state set with the combination of the lifts
  have hker : ρ (⟨B, hB⟩ - ∑ k, c k • b k) = 0 := by
    rw [map_sub, map_sum]
    have h1 : (∑ k, c k • r k : LinearMap.range ρ) = g := r.sum_equivFun g
    have h2 : (∑ k, c k • (r k : C(Icc a 1, ℝ))) = ρ ⟨B, hB⟩ := by
      have h3 := congrArg (Subtype.val) h1
      rw [hg] at h3
      simpa using h3
    rw [← h2, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hb]
  have heq : EqOn (((⟨B, hB⟩ - ∑ k, c k • b k : V)) : ℝ × ℝ → ℝ) 0 stateSet := by
    refine hinj _ (Subtype.property _) fun x hx hx1 => ?_
    have := DFunLike.congr_fun hker (⟨x, hx, hx1⟩ : Icc a 1)
    rwa [hρ] at this
  have hBeq : ∀ p ∈ stateSet, B p = ∑ k, c k * (b k : ℝ × ℝ → ℝ) p := by
    intro p hp
    have h1 := heq hp
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    linarith
  -- the values on the arc are small
  have hsmall : ∀ x ∈ Icc a 1, |B (x, x ^ lam)| ≤ n * (K * ‖g‖ * ε) := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have h1 : B (x, x ^ lam) ≤ 0 := by
      refine hsep.1 _ ⟨-log x, by linarith [log_nonpos hx0.le hx.2], ?_⟩
      rw [neg_neg, exp_log hx0, rpow_def_of_pos hx0]
      congr 2
      ring
    have h2 : 0 < B (x, (1 + δ) * x ^ lam) := hsep.2 _ ⟨hx.1, hx.2, rfl⟩
    have h3 : B (x, (1 + δ) * x ^ lam) - B (x, x ^ lam) ≤ n * (K * ‖g‖ * ε) := by
      rw [hBeq _ (arc_mem_stateSet hl ha hδ.le hδ1.2.le hx), hBeq _ (harc x hx),
        ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ _k : Fin n, K * ‖g‖ * ε := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← mul_sub]
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul (hφ g k) (hu k x hx) (abs_nonneg _)
              (mul_nonneg hK0 (norm_nonneg _))
        _ = _ := by simp
    rw [abs_of_nonpos h1]
    linarith
  have hnorm : ‖g‖ ≤ n * (K * ‖g‖ * ε) := by
    change ‖ρ ⟨B, hB⟩‖ ≤ _
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    exact hsmall x x.2
  have hg0 : ‖g‖ = 0 := by
    have h1 : n * (K * ‖g‖ * ε) ≤ 1 / 2 * ‖g‖ := by
      have h2 : n * K * ε ≤ 1 / 2 := by
        rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have := mul_le_mul_of_nonneg_right h2 (norm_nonneg g)
      linarith
    linarith [norm_nonneg g]
  have hB0 : EqOn B 0 stateSet := by
    refine hinj B hB fun x hx hx1 => ?_
    have := hsmall x ⟨hx, hx1⟩
    rw [hg0] at this
    simpa using this
  have h1 : (1 : ℝ) ∈ Icc a 1 := ⟨ha1.le, le_rfl⟩
  have h2 : 0 < B (1, (1 + δ) * 1 ^ lam) := hsep.2 _ ⟨ha1.le, le_rfl, rfl⟩
  have h3 := hB0 (arc_mem_stateSet hl ha hδ.le hδ1.2.le h1)
  rw [h3] at h2
  exact lt_irrefl _ h2

/-- The span of `1`, `y`, `x ^ lam` separates at every margin. -/
theorem span_separates {lam a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ B ∈ Submodule.span ℝ
      {fun _ : ℝ × ℝ => (1 : ℝ), fun p : ℝ × ℝ => p.2, fun p : ℝ × ℝ => p.1 ^ lam},
      Separates lam a δ B := by
  refine ⟨(fun p : ℝ × ℝ => p.2) - (1 + δ / 2) • fun p : ℝ × ℝ => p.1 ^ lam,
    Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← exp_mul]
    have h := exp_pos (-(lam * t))
    have e : -t * lam = -(lam * t) := by ring
    rw [e]
    nlinarith
  · rintro ⟨x, y⟩ ⟨hx, _, hy⟩
    simp only at hx hy
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy]
    have h : 0 < x ^ lam := rpow_pos_of_pos (ha.trans_le hx) _
    nlinarith

end BarrierDegreeMargin
