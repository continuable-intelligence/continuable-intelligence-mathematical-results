import LaplacianSignedForts.Statement

set_option autoImplicit false

/-!
# An anti-maximum principle for the graph Laplacian

Let `L` be the Laplacian of a finite graph and let `E ≥ 0`. For all small `μ > 0` the equation
`E + L y = μ y` has a solution which is positive on every connected component on which `E` does
not vanish identically: after multiplication by `μ` it is close to the mean value of `E` on the
component.
-/

namespace LaplacianSignedForts

open Matrix Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A symmetric operator on a finite-dimensional space, applied to the orthogonal complement `R` of
its kernel: there are `M` and `δ > 0` such that `e + T r = μ r` has a solution of norm at most `M`
for all `μ` with `0 < μ < δ`. -/
theorem exists_bounded_solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {e : E}
    (he : e ∈ (LinearMap.ker T)ᗮ) :
    ∃ M : ℝ, ∃ δ > 0, ∀ μ : ℝ, 0 < μ → μ < δ → ∃ r : E, ‖r‖ ≤ M ∧ e + T r = μ • r := by
  set R := (LinearMap.ker T)ᗮ with hR
  have hinv : ∀ x ∈ R, T x ∈ R := fun x _ => by
    rw [hR, Submodule.mem_orthogonal]
    intro k hk
    rw [← hT, LinearMap.mem_ker.1 hk, inner_zero_left]
  have hinj : LinearMap.ker (T.restrict hinv) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h0 : T x = 0 := by simpa using congrArg Subtype.val hx
    have := (Submodule.mem_orthogonal _ _).1 x.2 x (LinearMap.mem_ker.2 h0)
    exact Subtype.ext (inner_self_eq_zero.1 this)
  obtain ⟨K, hK0, hK⟩ := (T.restrict hinv).exists_antilipschitzWith hinj
  have hbound : ∀ x : R, ‖x‖ ≤ K * ‖T.restrict hinv x‖ := fun x => by
    have := hK.le_mul_dist x 0
    simpa using this
  have hKpos : (0 : ℝ) < K := hK0
  refine ⟨2 * K * ‖e‖, 1 / (2 * K), by positivity, fun μ hμ hμδ => ?_⟩
  have hμK : μ * K ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hμδ
    linarith
  let N : R →ₗ[ℝ] R := μ • LinearMap.id - T.restrict hinv
  have hN : ∀ x : R, ‖x‖ ≤ 2 * K * ‖N x‖ := fun x => by
    have h1 : T.restrict hinv x = μ • x - N x := by simp [N]
    have h2 : ‖T.restrict hinv x‖ ≤ μ * ‖x‖ + ‖N x‖ := by
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hμ.le]
    have h3 := (hbound x).trans (mul_le_mul_of_nonneg_left h2 hKpos.le)
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_right hμK (norm_nonneg x)]
  have hNinj : Function.Injective N := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hN x
    rw [hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective.1 hNinj) ⟨e, he⟩
  refine ⟨r, ?_, ?_⟩
  · have := hN r
    rw [hr] at this
    exact this
  · have h1 : μ • (r : E) - T r = e := by simpa [N] using congrArg Subtype.val hr
    rw [← h1, sub_add_cancel]

/-- **The anti-maximum principle.** For `E ≥ 0` there are `μ > 0` and `y` with `E + L y = μ y` such
that `y` is positive at every vertex that is joined in `H` to some vertex with `E > 0`. -/
theorem exists_positive_solution (H : SimpleGraph V) [DecidableRel H.Adj] {E : V → ℝ}
    (hE : 0 ≤ E) :
    ∃ μ > 0, ∃ y : V → ℝ, (∀ v, E v + (H.lapMatrix ℝ *ᵥ y) v = μ * y v) ∧
      ∀ v, (∃ u, H.Reachable v u ∧ 0 < E u) → 0 < y v := by
  have hT : ((H.lapMatrix ℝ).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (H.isHermitian_lapMatrix ℝ)
  obtain ⟨k, hk, e, he, hke⟩ := (LinearMap.ker (H.lapMatrix ℝ).toEuclideanLin)
    |>.exists_add_mem_mem_orthogonal (WithLp.toLp 2 E)
  have hkL : H.lapMatrix ℝ *ᵥ (WithLp.ofLp k) = 0 := by
    simpa using congrArg WithLp.ofLp (LinearMap.mem_ker.1 hk)
  have hkconst := H.lapMatrix_mulVec_eq_zero_iff_forall_reachable.1 hkL
  have hEke : ∀ v, E v = k v + e v := fun v => congrFun (congrArg WithLp.ofLp hke) v
  -- the kernel part is positive where the component of `v` meets the support of `E`
  have hkpos : ∀ v, (∃ u, H.Reachable v u ∧ 0 < E u) → 0 < k v := by
    classical
    rintro v ⟨u, hvu, hu⟩
    let c : V → ℝ := fun i => if H.Reachable v i then 1 else 0
    have hc : H.lapMatrix ℝ *ᵥ c = 0 := by
      rw [H.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      intro i j hij
      have : H.Reachable v i ↔ H.Reachable v j :=
        ⟨fun h => h.trans hij, fun h => h.trans hij.symm⟩
      simp only [c, this]
    have hcmem : WithLp.toLp 2 c ∈ LinearMap.ker (H.lapMatrix ℝ).toEuclideanLin := by
      rw [LinearMap.mem_ker]
      ext i
      simpa using congrFun hc i
    have horth : ∑ i, e i * c i = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 he _ hcmem
      simpa [PiLp.inner_apply] using this
    have hsum : ∑ i, E i * c i = k v * ∑ i, c i := by
      have h1 : ∀ i, E i * c i = k v * c i + e i * c i := fun i => by
        by_cases hi : H.Reachable v i
        · rw [hEke i, hkconst v i hi]
          ring
        · simp [c, hi]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, horth, add_zero,
        Finset.mul_sum]
    have hc0 : ∀ i, 0 ≤ c i := fun i => by
      simp only [c]
      split_ifs <;> norm_num
    have hpos : 0 < ∑ i, E i * c i :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hE i) (hc0 i))
        ⟨u, Finset.mem_univ u, by simpa [c, hvu] using hu⟩
    rw [hsum] at hpos
    exact pos_of_mul_pos_left hpos (Finset.sum_nonneg fun i _ => hc0 i)
  obtain ⟨M, δ, hδ, hsol⟩ := exists_bounded_solution hT he
  -- one small `μ` serves all vertices
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ v, 0 < k v → μ * (M + 1) < k v := by
    rw [eventually_all]
    intro v
    by_cases hv : 0 < k v
    · have hcont : Tendsto (fun μ : ℝ => μ * (M + 1)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun μ : ℝ => μ * (M + 1)) (𝓝 0) (𝓝 (0 * (M + 1))) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [hcont.eventually (eventually_lt_nhds hv)] with μ hμ _ using hμ
    · exact Eventually.of_forall fun μ h => absurd h hv
  have hsmall : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < δ :=
    nhdsWithin_le_nhds (eventually_lt_nhds hδ)
  obtain ⟨μ, ⟨hμall, hμδ⟩, hμ0⟩ :=
    ((hev.and hsmall).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have hμ : 0 < μ := hμ0
  obtain ⟨r, hrM, hr⟩ := hsol μ hμ hμδ
  refine ⟨μ, hμ, fun v => k v / μ + r v, fun v => ?_, fun v hv => ?_⟩
  · have hLr : e v + (H.lapMatrix ℝ *ᵥ (WithLp.ofLp r)) v = μ * r v := by
      simpa using congrFun (congrArg WithLp.ofLp hr) v
    have hsplit : (fun v => k v / μ + r v) = μ⁻¹ • WithLp.ofLp k + WithLp.ofLp r := by
      ext i
      simp [div_eq_inv_mul]
    have hLy : (H.lapMatrix ℝ *ᵥ fun v => k v / μ + r v) v =
        (H.lapMatrix ℝ *ᵥ (WithLp.ofLp r)) v := by
      rw [hsplit, mulVec_add, mulVec_smul, hkL, smul_zero, zero_add]
    rw [hLy, hEke v, add_assoc, hLr, mul_add, mul_div_cancel₀ _ hμ.ne']
  · have h1 := hμall v (hkpos v hv)
    have h2 : |r v| ≤ M := by
      have := PiLp.norm_apply_le r v
      rw [Real.norm_eq_abs] at this
      exact this.trans hrM
    have h3 : M + 1 < k v / μ := by
      rw [lt_div_iff₀ hμ]
      linarith
    have := neg_abs_le (r v)
    linarith

end LaplacianSignedForts
