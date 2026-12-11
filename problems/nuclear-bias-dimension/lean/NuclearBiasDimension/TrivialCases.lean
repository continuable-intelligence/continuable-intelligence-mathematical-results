import NuclearBiasDimension.FlowMat

set_option autoImplicit false

/-!
# The trivial cases, in every dimension

`y = 0`; the identity is in the span of the `A_i`; the span of the `A_i` is at most a line.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ}

/-- The hypotheses of the conjecture. -/
structure BiasData (A : Fin m → Mat n) (y : Fin m → ℝ) (Xinit : Mat n) (X : ℝ → ℝ → Mat n)
    (Xinf : ℝ → Mat n) (Xhat : Mat n) : Prop where
  symm : ∀ i, (A i).IsSymm
  init : Xinit.PosDef
  flow : ∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)
  lim : ∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (X α) atTop (𝓝 (Xinf α))
  limHat : Tendsto Xinf (𝓝[>] (0 : ℝ)) (𝓝 Xhat)
  fit : observe A Xhat = y

/-- The conclusion of the conjecture. -/
def LeastNorm (A : Fin m → Mat n) (y : Fin m → ℝ) (Xhat : Mat n) : Prop :=
  Xhat.PosSemidef ∧ ∀ Z : Mat n, Z.PosSemidef → observe A Z = y → nuclearNorm Xhat ≤ nuclearNorm Z

/-- The conjecture for matrices of size `n`, written with `BiasData`. -/
theorem nuclearConjecture_of (h : ∀ (m : ℕ) (A : Fin m → Mat n) (y : Fin m → ℝ) (Xinit : Mat n)
    (X : ℝ → ℝ → Mat n) (Xinf : ℝ → Mat n) (Xhat : Mat n),
    BiasData A y Xinit X Xinf Xhat → LeastNorm A y Xhat) : NuclearConjecture n :=
  fun m A y hA Xinit hX0 X Xinf Xhat h1 h2 h3 h4 =>
    h m A y Xinit X Xinf Xhat ⟨hA, hX0, h1, h2, h3, h4⟩

theorem isClosed_posSemidef : IsClosed {X : Mat n | X.PosSemidef} := by
  have h1 : {X : Mat n | X.PosSemidef} =
      {X | X.IsHermitian} ∩ ⋂ v : Fin n → ℝ, {X | 0 ≤ star v ⬝ᵥ (X *ᵥ v)} := by
    ext X
    simp only [mem_ofPred_eq, posSemidef_iff_dotProduct_mulVec, mem_inter_iff, mem_iInter]
  rw [h1]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter fun v =>
    isClosed_le continuous_const ?_)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

theorem continuous_observe (A : Fin m → Mat n) (i : Fin m) :
    Continuous fun X : Mat n => observe A X i :=
  (continuous_const.matrix_mul continuous_id).matrix_trace

section Data

variable {A : Fin m → Mat n} {y : Fin m → ℝ} {Xinit : Mat n} {X : ℝ → ℝ → Mat n}
  {Xinf : ℝ → Mat n} {Xhat : Mat n}

theorem BiasData.start (h : BiasData A y Xinit X Xinf Xhat) {α : ℝ} (hα : 0 < α) :
    (α • Xinit).PosSemidef := (h.init.smul hα).posSemidef

theorem BiasData.psd (h : BiasData A y Xinit X Xinf Xhat) {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : 0 ≤ t) : (X α t).PosSemidef :=
  (h.flow α hα).posSemidef h.symm (h.start hα) ht

theorem BiasData.psd_inf (h : BiasData A y Xinit X Xinf Xhat) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), (Xinf α).PosSemidef := by
  filter_upwards [h.lim, self_mem_nhdsWithin] with α h1 hα
  refine isClosed_posSemidef.mem_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact h.psd hα ht

theorem BiasData.psd_hat (h : BiasData A y Xinit X Xinf Xhat) : Xhat.PosSemidef :=
  isClosed_posSemidef.mem_of_tendsto h.limHat h.psd_inf

/-- It suffices to compare the traces. -/
theorem BiasData.of_trace (h : BiasData A y Xinit X Xinf Xhat)
    (ht : ∀ Z : Mat n, Z.PosSemidef → observe A Z = y → Xhat.trace ≤ Z.trace) :
    LeastNorm A y Xhat :=
  ⟨h.psd_hat, fun Z hZ hy => by
    rw [nuclearNorm_eq_trace h.psd_hat, nuclearNorm_eq_trace hZ]
    exact ht Z hZ hy⟩

/-- A closed bound along all flows holds in the limit. -/
theorem BiasData.le_of_flow (h : BiasData A y Xinit X Xinf Xhat) {g : Mat n → ℝ}
    (hg : Continuous g) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᶠ t in atTop, g (X α t) ≤ c α) : g Xhat ≤ 0 := by
  refine le_of_tendsto_of_tendsto ((hg.tendsto _).comp h.limHat) hc ?_
  filter_upwards [h.lim, hle] with α h1 h2
  exact le_of_tendsto ((hg.tendsto _).comp h1) h2

/-- **The case `y = 0`.** -/
theorem BiasData.of_zero (h : BiasData A y Xinit X Xinf Xhat) (hy : y = 0) :
    LeastNorm A y Xhat := by
  refine h.of_trace fun Z hZ _ => le_trans ?_ hZ.trace_nonneg
  refine h.le_of_flow (g := Matrix.trace) continuous_id.matrix_trace
    (c := fun α => α * Xinit.trace) ?_ ?_
  · have h1 : Continuous fun α : ℝ => α * Xinit.trace := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with α hα
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨U₀, hU₀⟩ := exists_root (h.start hα)
    have h1 := h.flow α hα
    rw [hU₀] at h1
    obtain ⟨U, hU, hX⟩ := flow_root h.symm h1
    have h2 := hU.normSq_le le_rfl ht
    have h3 : (α • Xinit).trace = α * Xinit.trace := by rw [trace_smul, smul_eq_mul]
    rw [hX t ht, trace_mul_transpose_self, ← h3, hU₀, trace_mul_transpose_self]
    simpa [hy, hU.1] using h2

/-- **The identity is in the span.** -/
theorem BiasData.of_one_mem (h : BiasData A y Xinit X Xinf Xhat)
    (h1 : (1 : Mat n) ∈ Submodule.span ℝ (Set.range A)) : LeastNorm A y Xhat := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  have htr : ∀ Z : Mat n, Z.trace = ∑ i, c i * observe A Z i := fun Z => by
    conv_lhs => rw [← one_mul Z, ← hc]
    simp [Finset.sum_mul, trace_sum, observe]
  refine h.of_trace fun Z _ hZ => le_of_eq ?_
  rw [htr, htr, h.fit, hZ]

end Data

end NuclearBiasDimension
