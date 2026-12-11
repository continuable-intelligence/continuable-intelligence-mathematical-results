import NuclearBiasDimension.TrivialCases

set_option autoImplicit false

/-!
# The span of the measurement matrices is a line

`A_i = c_i B`. Along the flow the part of `X` on an eigenvector of `B` is a power of the part on a
top eigenvector, so the limit lives on the top eigenspace.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix
open scoped Matrix.Norms.Frobenius

variable {n m : ℕ} {A : Fin m → Mat n} {y : Fin m → ℝ} {B : Mat n} {c : Fin m → ℝ} {b : ℝ}

theorem IsFlow.hasDeriv {X₀ : Mat n} {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt X (force A y (X t) * X t + X t * force A y (X t)) (Ici 0) t :=
  hasDeriv_mat.2 (hX.2 t ht)

theorem line_force (hA : ∀ i, A i = c i • B) (hy : ∀ i, y i = c i * b) (Z : Mat n) :
    force A y Z = ((∑ i, c i ^ 2) * (b - (B * Z).trace)) • B := by
  simp only [force, observe, hA, hy, smul_mul, trace_smul, smul_eq_mul, smul_smul]
  rw [← Finset.sum_smul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Along the flow of a line the sign of the residual is preserved. -/
theorem line_residual_pos (hA : ∀ i, A i = c i • B) (hy : ∀ i, y i = c i * b) {X₀ : Mat n}
    {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) (h0 : (B * X₀).trace < b) {t : ℝ} (ht : 0 ≤ t) :
    (B * X t).trace < b := by
  have hcont : ContinuousOn X (Ici 0) := fun s hs => (hX.hasDeriv hs).continuousWithinAt
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => b - (B * X s).trace)
      (-((∑ i, c i ^ 2) * (B * (B * X s + X s * B)).trace) * (b - (B * X s).trace)) (Ici 0) s :=
    fun s hs => by
      refine ((hasDeriv_trace ((hX.hasDeriv hs).const_mul B)).const_sub b).congr_deriv ?_
      rw [line_force hA hy, smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_smul, trace_smul,
        smul_eq_mul]
      ring
  have hg : ContinuousOn (fun s => b - (B * X s).trace) (Ici 0) :=
    fun s hs => (hd s hs).continuousWithinAt
  by_contra hcon
  obtain ⟨t₀, ht₀, hz⟩ := intermediate_value_Icc' ht (hg.mono fun s hs => hs.1)
    (show (0 : ℝ) ∈ Icc (b - (B * X t).trace) (b - (B * X 0).trace) from
      ⟨by linarith, by rw [hX.1]; linarith⟩)
  have hf : Continuous fun Y : Mat n => -((∑ i, c i ^ 2) * (B * (B * Y + Y * B)).trace) :=
    (continuous_const.mul (traceL.continuous.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).add (continuous_id.mul continuous_const))))).neg
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn (hf.norm.comp_continuousOn
    (hcont.mono fun s (hs : s ∈ Icc 0 t₀) => hs.1))).bddAbove
  have h1 := zero_left (z := fun s => b - (B * X s).trace) (K := K) ht₀.1
    (hg.mono fun s hs => hs.1)
    (fun s hs => (hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) (fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ ⟨hs.1.le, hs.2⟩))
        (norm_nonneg _)) hz
  simp only [hX.1] at h1
  linarith

/-- The flow stays positive definite. -/
theorem flow_pos (hA : ∀ i, (A i).IsSymm) {X₀ : Mat n} (h0 : X₀.PosDef) {X : ℝ → Mat n}
    (hX : IsFlow A y X₀ X) {t : ℝ} (ht : 0 ≤ t) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (X t *ᵥ v) := by
  obtain ⟨U₀, rfl⟩ := exists_root h0.posSemidef
  obtain ⟨U, hU, hXU⟩ := flow_root hA hX
  have hU0 : ∀ w, w ≠ 0 → U₀ *ᵥ w ≠ 0 := fun w hw hw0 => by
    have h1 : U₀.det = 0 := exists_mulVec_eq_zero_iff.1 ⟨w, hw, hw0⟩
    have h2 := h0.det_pos
    rw [det_mul, h1, zero_mul] at h2
    exact lt_irrefl _ h2
  have hne : v ᵥ* U t ≠ 0 := fun h1 => by
    obtain ⟨w, hw, hw0⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨v, hv, h1⟩)
    exact hU.mulVec_ne_zero ht (hU0 w hw) hw0
  rw [hXU t ht, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fun h1 => hne (dotProduct_self_eq_zero.1 h1.symm)

/-- The quadratic form on an eigenvector. -/
theorem line_quad_deriv (hA : ∀ i, A i = c i • B) (hy : ∀ i, y i = c i * b) (hB : B.IsSymm)
    {X₀ : Mat n} {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) {v : Fin n → ℝ} {β : ℝ}
    (hv : B *ᵥ v = β • v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => v ⬝ᵥ (X s *ᵥ v))
      (2 * ((∑ i, c i ^ 2) * (b - (B * X t).trace)) * β * (v ⬝ᵥ (X t *ᵥ v))) (Ici 0) t := by
  have h1 : ∀ Y : Mat n, v ⬝ᵥ (Y *ᵥ v) = (vecMulVec v v * Y).trace := fun Y => by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  simp only [h1]
  refine (hasDeriv_trace ((hX.hasDeriv ht).const_mul (vecMulVec v v))).congr_deriv ?_
  have hv' : v ᵥ* B = β • v := by rw [← hv, ← mulVec_transpose, hB.eq]
  rw [line_force hA hy, smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_smul, trace_smul,
    mul_add, trace_add, ← mul_assoc, vecMulVec_mul, hv', ← mul_assoc, trace_mul_comm _ B,
    ← mul_assoc, mul_vecMulVec, hv, vecMulVec_smul, smul_vecMulVec, smul_mul, trace_smul,
    smul_eq_mul, smul_eq_mul]
  ring

theorem const_of_deriv_zero {f : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : f t = f 0 := by
  have h1 := le_add_of_deriv_le (h := f) (h' := fun _ => 0) (T := t) (c := 0)
    (fun s hs => (h s hs.1).mono fun r hr => hr.1) (fun _ _ => le_rfl) t ⟨ht, le_rfl⟩
  have h2 := le_add_of_deriv_le (h := fun s => -f s) (h' := fun _ => -0) (T := t) (c := 0)
    (fun s hs => ((h s hs.1).mono fun r hr => hr.1).neg) (fun _ _ => by simp) t ⟨ht, le_rfl⟩
  linarith

/-- The part on an eigenvector is a power of the part on the top eigenvector. -/
theorem line_invariant (hA : ∀ i, A i = c i • B) (hy : ∀ i, y i = c i * b) (hB : B.IsSymm)
    {X₀ : Mat n} (h0 : X₀.PosDef) {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) {v e : Fin n → ℝ}
    {β β₁ : ℝ} (hv : B *ᵥ v = β • v) (he : B *ᵥ e = β₁ • e) (hv0 : v ≠ 0) (he0 : e ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    β₁ * Real.log (v ⬝ᵥ (X t *ᵥ v)) - β * Real.log (e ⬝ᵥ (X t *ᵥ e)) =
      β₁ * Real.log (v ⬝ᵥ (X₀ *ᵥ v)) - β * Real.log (e ⬝ᵥ (X₀ *ᵥ e)) := by
  have hAs : ∀ i, (A i).IsSymm := fun i => by
    rw [hA i, IsSymm, transpose_smul, hB.eq]
  have h1 := const_of_deriv_zero (f := fun s => β₁ * Real.log (v ⬝ᵥ (X s *ᵥ v)) -
    β * Real.log (e ⬝ᵥ (X s *ᵥ e))) (fun s hs => ?_) ht
  · simpa only [hX.1] using h1
  · have hq := flow_pos hAs h0 hX hs hv0
    have hp := flow_pos hAs h0 hX hs he0
    refine (((line_quad_deriv hA hy hB hX hv hs).log hq.ne').const_mul β₁ |>.sub
      (((line_quad_deriv hA hy hB hX he hs).log hp.ne').const_mul β)).congr_deriv ?_
    field_simp
    ring

/-- The part on a top eigenvector does not decrease. -/
theorem line_top_mono (hA : ∀ i, A i = c i • B) (hy : ∀ i, y i = c i * b) (hB : B.IsSymm)
    {X₀ : Mat n} (h0 : X₀.PosDef) {X : ℝ → Mat n} (hX : IsFlow A y X₀ X)
    (hb : (B * X₀).trace < b) {e : Fin n → ℝ} {β₁ : ℝ} (hβ : 0 < β₁) (he : B *ᵥ e = β₁ • e)
    (he0 : e ≠ 0) {t : ℝ} (ht : 0 ≤ t) : e ⬝ᵥ (X₀ *ᵥ e) ≤ e ⬝ᵥ (X t *ᵥ e) := by
  have hAs : ∀ i, (A i).IsSymm := fun i => by
    rw [hA i, IsSymm, transpose_smul, hB.eq]
  have h1 := le_add_of_deriv_le (h := fun s => -(e ⬝ᵥ (X s *ᵥ e))) (T := t) (c := 0)
    (fun s hs => ((line_quad_deriv hA hy hB hX he hs.1).mono fun r hr => hr.1).neg)
    (fun s hs => by
      have h2 := flow_pos hAs h0 hX hs.1 he0
      have h3 := line_residual_pos hA hy hX hb hs.1
      have h4 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h5 : 0 ≤ b - (B * X s).trace := by linarith
      simp only [Left.neg_nonpos_iff]
      positivity) t ⟨ht, le_rfl⟩
  simp only [hX.1] at h1
  linarith

/-- The trace in an orthonormal eigenbasis. -/
theorem trace_basis (hB : B.IsHermitian) (Y : Mat n) :
    Y.trace = ∑ j, (hB.eigenvectorBasis j : Fin n → ℝ) ⬝ᵥ
      (Y *ᵥ (hB.eigenvectorBasis j : Fin n → ℝ)) := by
  set O : Mat n := (hB.eigenvectorUnitary : Mat n) with hO
  have h1 : O * Oᵀ = 1 := by
    have := Unitary.coe_mul_star_self hB.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
  have h2 : Y.trace = (Oᵀ * (Y * O)).trace := by
    rw [trace_mul_comm, mul_assoc, h1, mul_one]
  rw [h2, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

variable {Xinit : Mat n} {X : ℝ → ℝ → Mat n} {Xinf : ℝ → Mat n} {Xhat : Mat n}

theorem continuous_quad (v : Fin n → ℝ) : Continuous fun Y : Mat n => v ⬝ᵥ (Y *ᵥ v) :=
  continuous_const.dotProduct (mulVecL v).continuous

/-- The limit does not see eigenvectors below the top. -/
theorem BiasData.line_low (h : BiasData A y Xinit X Xinf Xhat) (hA : ∀ i, A i = c i • B)
    (hy : ∀ i, y i = c i * b) (hB : B.IsSymm) (hb : 0 < b) {v e : Fin n → ℝ} {β β₁ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β < β₁) (hv : B *ᵥ v = β • v) (he : B *ᵥ e = β₁ • e) (hv0 : v ≠ 0)
    (he0 : e ≠ 0) : v ⬝ᵥ (Xhat *ᵥ v) ≤ 0 := by
  have hq0 : 0 < v ⬝ᵥ (Xinit *ᵥ v) := by simpa using h.init.dotProduct_mulVec_pos hv0
  have hp0 : 0 < e ⬝ᵥ (Xinit *ᵥ e) := by simpa using h.init.dotProduct_mulVec_pos he0
  set q₀ := v ⬝ᵥ (Xinit *ᵥ v)
  set p₀ := e ⬝ᵥ (Xinit *ᵥ e)
  set P := e ⬝ᵥ (Xhat *ᵥ e) + 1 with hP
  have hP0 : 0 < P := by
    have := h.psd_hat.dotProduct_mulVec_nonneg e
    simp only [star_trivial] at this
    linarith
  set k := max 0 (β * Real.log P) + β₁ * Real.log q₀ + max 0 (-(β * Real.log p₀)) with hk
  have hlogα : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero
  -- the bound of the part on `v`
  have hmin : 0 < min β₁ (β₁ - β) := lt_min hβ₁ (by linarith)
  have hcT : Tendsto (fun α : ℝ => Real.exp ((min β₁ (β₁ - β) * Real.log α + k) / β₁)) (𝓝[>] 0)
      (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (Tendsto.atBot_div_const hβ₁ ?_)
    exact tendsto_atBot_add_const_right _ k (hlogα.const_mul_atBot hmin)
  refine h.le_of_flow (continuous_quad v) hcT ?_
  have hsmall : ∀ᶠ α in 𝓝[>] (0 : ℝ), (B * (α • Xinit)).trace < b := by
    have h1 : Tendsto (fun α : ℝ => (B * (α • Xinit)).trace) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun α : ℝ => α * (B * Xinit).trace := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h3
    exact h1.eventually_lt_const hb
  have hp : ∀ᶠ α in 𝓝[>] (0 : ℝ), e ⬝ᵥ (Xinf α *ᵥ e) < P :=
    (((continuous_quad e).tendsto _).comp h.limHat).eventually_lt_const (by linarith)
  have hα1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [hsmall, hp, h.lim, self_mem_nhdsWithin, hα1] with α h1 h2 h3 hα h4
  have hα' : 0 < α := hα
  have hdef : (α • Xinit).PosDef := h.init.smul hα'
  filter_upwards [(((continuous_quad e).tendsto _).comp h3).eventually_lt_const h2,
    eventually_ge_atTop 0] with t h5 ht
  simp only [Function.comp_apply] at h5
  have hX := h.flow α hα'
  have hinv := line_invariant hA hy hB hdef hX hv he hv0 he0 ht
  have hmono := line_top_mono hA hy hB hdef hX h1 hβ₁ he he0 ht
  have hqt := flow_pos h.symm hdef hX ht hv0
  have hpt := flow_pos h.symm hdef hX ht he0
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Real.log_mul hα'.ne' hq0.ne', Real.log_mul hα'.ne' hp0.ne'] at hinv
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hmono
  have hL1 := Real.log_le_log (by positivity) hmono
  rw [Real.log_mul hα'.ne' hp0.ne'] at hL1
  have hL2 := Real.log_le_log hpt h5.le
  have hLα : Real.log α ≤ 0 := Real.log_nonpos hα'.le h4.le
  rw [← Real.exp_log hqt, Real.exp_le_exp, le_div_iff₀ hβ₁]
  have k1 := le_max_left 0 (β * Real.log P)
  have k2 := le_max_right 0 (β * Real.log P)
  have k3 := le_max_left 0 (-(β * Real.log p₀))
  have k4 := le_max_right 0 (-(β * Real.log p₀))
  rcases le_total 0 β with hβ0 | hβ0
  · rw [min_eq_right (by linarith)]
    have h6 := mul_le_mul_of_nonneg_left hL2 hβ0
    linarith
  · rw [min_eq_left (by linarith)]
    have h6 := mul_le_mul_of_nonpos_left hL1 hβ0
    linarith

/-- **The span is a line.** -/
theorem BiasData.of_line_pos (h : BiasData A y Xinit X Xinf Xhat) (hA : ∀ i, A i = c i • B)
    (hy : ∀ i, y i = c i * b) (hB : B.IsSymm) (hb : 0 < b) (hfit : (B * Xhat).trace = b)
    (hc : ∃ i, c i ≠ 0) : LeastNorm A y Xhat := by
  have hBh : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hB
  set v : Fin n → Fin n → ℝ := fun j => (hBh.eigenvectorBasis j : Fin n → ℝ) with hv
  set l := hBh.eigenvalues
  have hBv : ∀ j, B *ᵥ v j = l j • v j := fun j => hBh.mulVec_eigenvectorBasis j
  have hv0 : ∀ j, v j ≠ 0 := fun j h0 => by
    have h1 := hBh.eigenvectorBasis.orthonormal.ne_zero j
    apply h1
    ext i
    exact congrFun h0 i
  have htr : ∀ Y : Mat n, Y.trace = ∑ j, v j ⬝ᵥ (Y *ᵥ v j) := trace_basis hBh
  have htrB : ∀ Y : Mat n, (B * Y).trace = ∑ j, l j * (v j ⬝ᵥ (Y *ᵥ v j)) := fun Y => by
    rw [trace_mul_comm, htr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec, hBv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hnn : ∀ Y : Mat n, Y.PosSemidef → ∀ j, 0 ≤ v j ⬝ᵥ (Y *ᵥ v j) := fun Y hY j => by
    simpa using hY.dotProduct_mulVec_nonneg (v j)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, l j ≤ l j₀ := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exfalso
      have h1 := htrB Xhat
      rw [hfit, Finset.univ_eq_empty, Finset.sum_empty] at h1
      linarith
    · exact Finite.exists_max l
  have hpos : 0 < l j₀ := by
    by_contra hcon
    have h1 := htrB Xhat
    have h2 : ∑ j, l j * (v j ⬝ᵥ (Xhat *ᵥ v j)) ≤ 0 := Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg ((hj₀ j).trans (not_lt.1 hcon)) (hnn _ h.psd_hat j)
    linarith
  have hZ : ∀ Z : Mat n, Z.PosSemidef → (B * Z).trace ≤ l j₀ * Z.trace := fun Z hZ => by
    rw [htrB, htr Z, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hj₀ j) (hnn Z hZ j)
  have hhat : (B * Xhat).trace = l j₀ * Xhat.trace := by
    rw [htrB, htr Xhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (hj₀ j).lt_or_eq with h1 | h1
    · have h2 := h.line_low hA hy hB hb hpos h1 (hBv j) (hBv j₀) (hv0 j) (hv0 j₀)
      rw [le_antisymm h2 (hnn _ h.psd_hat j), mul_zero, mul_zero]
    · rw [h1]
  refine h.of_trace fun Z hZp hZf => ?_
  obtain ⟨i, hi⟩ := hc
  have h1 : (B * Z).trace = b := by
    have h2 := congrFun hZf i
    simp only [observe] at h2
    rw [hA, hy, smul_mul, trace_smul, smul_eq_mul] at h2
    exact mul_left_cancel₀ hi h2
  have h2 := hZ Z hZp
  rw [h1, ← hfit, hhat] at h2
  exact le_of_mul_le_mul_left h2 hpos

/-- **The span is at most a line.** -/
theorem BiasData.of_line (h : BiasData A y Xinit X Xinf Xhat) (hB : B.IsSymm)
    (hA : ∀ i, A i = c i • B) : LeastNorm A y Xhat := by
  set b := (B * Xhat).trace with hb
  have hy : ∀ i, y i = c i * b := fun i => by
    rw [← h.fit, observe, hA, smul_mul, trace_smul, smul_eq_mul]
  by_cases hc : ∃ i, c i ≠ 0
  · rcases lt_trichotomy b 0 with h1 | h1 | h1
    · refine h.of_line_pos (B := -B) (c := fun i => -c i) (b := -b) (fun i => ?_) (fun i => ?_)
        ?_ (by linarith) ?_ ?_
      · rw [hA, neg_smul, smul_neg, neg_neg]
      · rw [hy]
        ring
      · rw [IsSymm, transpose_neg, hB.eq]
      · rw [neg_mul, trace_neg]
      · obtain ⟨i, hi⟩ := hc
        exact ⟨i, neg_ne_zero.2 hi⟩
    · exact h.of_zero (funext fun i => by rw [hy, h1, mul_zero]; rfl)
    · exact h.of_line_pos hA hy hB h1 hb.symm hc
  · push Not at hc
    exact h.of_zero (funext fun i => by rw [hy, hc, zero_mul]; rfl)

/-- The conjecture is true for matrices of size one. -/
theorem conjecture_one : NuclearConjecture 1 :=
  nuclearConjecture_of fun m A y Xinit X Xinf Xhat h =>
    h.of_line (B := 1) (c := fun i => A i 0 0) (by rw [IsSymm, transpose_one]) fun i => by
      ext j k
      rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
      simp

end NuclearBiasDimension
