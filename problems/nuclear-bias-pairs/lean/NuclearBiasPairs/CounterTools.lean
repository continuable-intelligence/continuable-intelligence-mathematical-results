import NuclearBiasPairs.FirstPhaseMain
import NuclearBiasPairs.StabilityConv
import NuclearBiasPairs.Embed

set_option autoImplicit false

/-!
# Counterexamples: the general form, zero rows and zero measurements
-/

namespace NuclearBiasPairs

open Filter Topology Set Matrix

variable {n m : ℕ}

section Conj

open scoped Matrix.Norms.Frobenius

variable {A : Fin m → Mat n} {y : Fin m → ℝ}

/-- An involution that permutes the measurements is a symmetry of the flow. -/
theorem flow_conj_perm {J : Mat n} (hJ : J * J = 1) (σ : Equiv.Perm (Fin m))
    (hc : ∀ i, J * A i * J = A (σ i)) (hy : ∀ i, y (σ i) = y i) {X₀ : Mat n}
    (h0 : J * X₀ * J = X₀) {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) {t : ℝ} (ht : 0 ≤ t) :
    J * X t * J = X t := by
  refine (flow_unique (A := A) (y := y) (X₀ := X₀) (X := X) (Z := fun t => J * X t * J) hX
    ⟨by simp only [hX.1, h0], fun s hs => ?_⟩ ht).symm
  refine hasDeriv_mat.1 (((hasDeriv_mat.2 (hX.2 s hs)).const_mul J |>.mul_const J).congr_deriv ?_)
  have hJJ : ∀ B : Mat n, J * (J * B) = B := fun B => by rw [← mul_assoc, hJ, one_mul]
  have hobs : ∀ i, observe A (J * X s * J) i = observe A (X s) (σ i) := fun i => by
    rw [observe, observe, ← hc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]
  have hσ : ∀ i, A (σ (σ i)) = A i := fun i => by
    rw [← hc, ← hc]
    simp only [mul_assoc, hJ, mul_one, hJJ]
  have hF : force A y (J * X s * J) = J * force A y (X s) * J := by
    have h1 : J * force A y (X s) * J = ∑ i, (y i - observe A (X s) i) • A (σ i) := by
      simp only [force, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, smul_mul, hc]
    rw [h1, ← Equiv.sum_comp σ, force]
    exact Finset.sum_congr rfl fun i _ => by rw [hobs, hy, hσ]
  have h1 : force A y (J * X s * J) * (J * X s * J) = J * (force A y (X s) * X s) * J := by
    rw [hF]
    simp only [mul_assoc, hJJ]
  have h2 : J * X s * J * force A y (J * X s * J) = J * (X s * force A y (X s)) * J := by
    rw [hF]
    simp only [mul_assoc, hJJ]
  rw [h1, h2, mul_add, add_mul]

end Conj

/-- Functions whose derivatives are bounded below while all of them are nonnegative stay
positive. -/
theorem pos_of_deriv_ge {ι : Type*} [Finite ι] {f f' : ι → ℝ → ℝ} {S K : ℝ}
    (hd : ∀ i t, HasDerivAt (f i) (f' i t) t) (h0 : ∀ i, 0 < f i S)
    (hle : ∀ t, S ≤ t → (∀ i, 0 ≤ f i t) → ∀ i, -K * f i t ≤ f' i t) {t : ℝ} (ht : S ≤ t) (i : ι) :
    0 < f i t := by
  have hc : ∀ i, Continuous (f i) := fun i =>
    continuous_iff_continuousAt.2 fun t => (hd i t).continuousAt
  by_contra hcon
  have hcl : IsClosed (⋃ i, {t | f i t ≤ 0}) :=
    isClosed_iUnion_of_finite fun i => isClosed_le (hc i) continuous_const
  obtain ⟨t₁, ⟨ht₁, hmem⟩, hleast⟩ := (isCompact_Icc.inter_right hcl).exists_isLeast
    ⟨t, ⟨ht, le_rfl⟩, mem_iUnion.2 ⟨i, not_lt.1 hcon⟩⟩
  have hpos : ∀ s ∈ Ico S t₁, ∀ j, 0 < f j s := fun s hs j => by
    by_contra h
    exact absurd (hleast ⟨⟨hs.1, hs.2.le.trans ht₁.2⟩, mem_iUnion.2 ⟨j, not_lt.1 h⟩⟩)
      (not_le.2 hs.2)
  obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
  have hk' : f k t₁ ≤ 0 := hk
  have hS : S < t₁ := lt_of_le_of_ne ht₁.1 fun h => by
    rw [← h] at hk'
    exact absurd (h0 k) (not_lt.2 hk')
  have hnn : ∀ s ∈ Icc S t₁, ∀ j, 0 ≤ f j s := fun s hs j => by
    rcases hs.2.lt_or_eq with h | h
    · exact (hpos s ⟨hs.1, h⟩ j).le
    · rw [h]
      refine ge_of_tendsto (((hc j).tendsto t₁).mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[<] t₁) _) ?_
      filter_upwards [Ico_mem_nhdsLT hS] with r hr
      exact (hpos r hr j).le
  have h1 := exp_growth (f := f k) (g := fun s => -K * s) (g' := fun _ => -K) (a := S) (b := t₁)
    (fun s _ => (hd k s).hasDerivWithinAt)
    (fun s => by simpa using (hasDerivAt_id s).const_mul (-K))
    (fun s hs => hle s hs.1 (hnn s hs) k) ⟨le_rfl, hS.le⟩ ⟨hS.le, le_rfl⟩ hS.le
  have h2 := h0 k
  have h3 := mul_nonpos_of_nonpos_of_nonneg hk' (Real.exp_pos (-K * S - -K * t₁)).le
  linarith

/-- If every trajectory that leaves the origin converges to an attracting solution `E` which does
not have the least trace, the conjecture fails. `P` is a closed set that contains the flows from
multiples of the identity. -/
theorem not_conjectureAt {A : Fin m → Mat n} {y : Fin m → ℝ} {e : Fin n → ℝ} {μ₁ μ₂ : ℝ}
    (h : TopEig A y e μ₁ μ₂) {P : Set (Mat n)} (hP : IsClosed P)
    (hXP : ∀ α : ℝ, 0 < α → ∀ X, IsFlow A y (α • (1 : Mat n)) X → ∀ t, 0 ≤ t → X t ∈ P)
    {E : Mat n} (hE : E.PosSemidef) (hEy : observe A E = y) (hatt : AttractsAt A y E)
    (htraj : ∀ x, VecTraj A y e x → (∀ s, vecMulVec (x s) (x s) ∈ P) →
      Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 E))
    {Z : Mat n} (hZ : Z.PosSemidef) (hZy : observe A Z = y) (hlt : Z.trace < E.trace) :
    ¬ ConjectureAt A y := by
  intro hconj
  have hpd : ∀ α : ℝ, 0 < α → (α • (1 : Mat n)).PosSemidef := fun α hα =>
    (PosDef.one.smul hα).posSemidef
  have hex : ∀ α : ℝ, ∃ X, 0 < α → IsFlow A y (α • (1 : Mat n)) X := fun α => by
    by_cases hα : 0 < α
    · obtain ⟨X, hX⟩ := flow_exists h.symm y (hpd α hα)
      exact ⟨X, fun _ => hX⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose X hX using hex
  have hlim : ∀ N ∈ 𝓝 E, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ L ∈ N, Tendsto (X α) atTop (𝓝 L) := by
    intro N hN
    obtain ⟨N', hN', hN2⟩ := hatt N hN
    have hreach := first_phase_reaches h PosDef.one hX hP
      (fun α hα t ht => hXP α hα _ (hX α hα) t ht) (N := N')
      fun x hx hB => ((htraj x hx hB).eventually (eventually_mem_nhds_iff.2 hN')).exists
    filter_upwards [hreach, self_mem_nhdsWithin] with α ⟨t, ht, htN⟩ hα
    have hα' : 0 < α := hα
    obtain ⟨L, hL, hT, -⟩ := hN2 _ htN ((hX α hα').posSemidef h.symm (hpd α hα') ht) _
      ((hX α hα').shift ht)
    refine ⟨L, hL, ?_⟩
    have h1 : Tendsto (fun s => X α (t + (s - t))) atTop (𝓝 L) :=
      hT.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)
    simpa using h1
  have hex2 : ∀ α : ℝ, ∃ L, (∃ L, Tendsto (X α) atTop (𝓝 L)) → Tendsto (X α) atTop (𝓝 L) :=
    fun α => by
      by_cases h : ∃ L, Tendsto (X α) atTop (𝓝 L)
      · obtain ⟨L, hL⟩ := h
        exact ⟨L, fun _ => hL⟩
      · exact ⟨0, fun h1 => absurd h1 h⟩
  choose Xinf hXinf using hex2
  have h1 := (hconj 1 PosDef.one X Xinf E hX (by
    filter_upwards [hlim univ univ_mem] with α ⟨L, _, hL⟩
    exact hXinf α ⟨L, hL⟩) (tendsto_def.2 fun N hN => by
    filter_upwards [hlim N hN] with α ⟨L, hL, hT⟩
    rw [mem_preimage, tendsto_nhds_unique (hXinf α ⟨L, hT⟩) hT]
    exact hL) hEy).2 Z hZ hZy
  rw [nuclearNorm_eq_trace hE, nuclearNorm_eq_trace hZ] at h1
  linarith

/-- A zero row and column. -/
theorem conjectureAt_of_emb {A : Fin m → Mat n} {y : Fin m → ℝ}
    (h : ConjectureAt (fun i => emb 0 (A i)) y) : ConjectureAt A y := by
  intro Xinit hX0 X Xinf Xhat hX hXinf hXhat hy
  have hpos0 : (emb 1 Xinit).PosDef := by
    rw [(emb_posSemidef zero_le_one hX0.posSemidef).posDef_iff_det_ne_zero, emb,
      det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
    simpa using hX0.det_pos.ne'
  have key := h (emb 1 Xinit) hpos0
    (fun α t => emb α (X α t)) (fun α => emb α (Xinf α)) (emb 0 Xhat) ?_ ?_ ?_ ?_
  · obtain ⟨h1, h2⟩ := key
    have hp := posSemidef_of_emb h1
    refine ⟨hp, fun Z hZ hZy => ?_⟩
    have h3 := h2 (emb 0 Z) (emb_posSemidef le_rfl hZ) (by rw [observe_emb, hZy])
    rw [nuclearNorm_eq_trace h1, nuclearNorm_eq_trace (emb_posSemidef le_rfl hZ), emb_trace,
      emb_trace] at h3
    rw [nuclearNorm_eq_trace hp, nuclearNorm_eq_trace hZ]
    linarith
  · intro α hα
    refine ⟨?_, fun t ht i j => ?_⟩
    · beta_reduce
      rw [(hX α hα).1, emb_smul, mul_one]
    · rw [force_emb, emb_mul, emb_mul, emb_add, zero_mul, mul_zero, add_zero]
      exact emb_deriv (c := α) ((hX α hα).2 t ht) i j
  · filter_upwards [hXinf] with α hα
    exact ((continuous_emb (n := n)).comp (Continuous.prodMk_right α)).continuousAt.tendsto.comp hα
  · have h1 : Tendsto (fun α : ℝ => ((α, Xinf α) : ℝ × Mat n)) (𝓝[>] 0) (𝓝 (0, Xhat)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hXhat
    exact ((continuous_emb (n := n)).tendsto _).comp h1
  · rw [observe_emb, hy]

/-- A zero measurement of the value zero. -/
theorem conjectureAt_of_snoc {A : Fin m → Mat n} {y : Fin m → ℝ}
    (h : ConjectureAt (Fin.snoc A 0 : Fin (m + 1) → Mat n) (Fin.snoc y 0 : Fin (m + 1) → ℝ)) :
    ConjectureAt A y := by
  have hobs : ∀ Z : Mat n, observe (Fin.snoc A 0 : Fin (m + 1) → Mat n) Z =
      (Fin.snoc (observe A Z) 0 : Fin (m + 1) → ℝ) := fun Z => by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [observe]
    · simp [observe]
  have hforce : ∀ Z : Mat n, force (Fin.snoc A 0 : Fin (m + 1) → Mat n)
      (Fin.snoc y 0 : Fin (m + 1) → ℝ) Z = force A y Z := fun Z => by
    rw [force, Fin.sum_univ_castSucc, hobs]
    simp [force]
  have hflow : ∀ X₀ X, IsFlow A y X₀ X → IsFlow (Fin.snoc A 0 : Fin (m + 1) → Mat n)
      (Fin.snoc y 0 : Fin (m + 1) → ℝ) X₀ X := fun X₀ X hX => ⟨hX.1, fun t ht i j => by
    rw [hforce]
    exact hX.2 t ht i j⟩
  intro Xinit hX0 X Xinf Xhat hX hXinf hXhat hy
  obtain ⟨h1, h2⟩ := h Xinit hX0 X Xinf Xhat (fun α hα => hflow _ _ (hX α hα)) hXinf hXhat
    (by rw [hobs, hy])
  exact ⟨h1, fun Z hZ hZy => h2 Z hZ (by rw [hobs, hZy])⟩

end NuclearBiasPairs
