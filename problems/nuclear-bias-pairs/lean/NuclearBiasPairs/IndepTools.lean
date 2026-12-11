import NuclearBiasPairs.CounterTools
import NuclearBiasPairs.Counter3

set_option autoImplicit false

/-!
# Counterexamples with linearly independent measurements

The data of a counterexample can be extended by a measurement that vanishes along the flow, and by
a coordinate on which the diagonal entry is measured or not.
-/

namespace NuclearBiasPairs

open Filter Topology Set Matrix

variable {n m : ℕ}

/-- The data of a counterexample with linearly independent measurements and `Xinit = 1`. -/
structure Counter (A : Fin m → Mat n) (y : Fin m → ℝ) (X : ℝ → ℝ → Mat n) (Xinf : ℝ → Mat n)
    (E Z : Mat n) : Prop where
  symm : ∀ i, (A i).IsSymm
  indep : LinearIndependent ℝ A
  flow : ∀ α : ℝ, 0 < α → IsFlow A y (α • (1 : Mat n)) (X α)
  lim : ∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (X α) atTop (𝓝 (Xinf α))
  limE : Tendsto Xinf (𝓝[>] (0 : ℝ)) (𝓝 E)
  fitE : observe A E = y
  psdE : E.PosSemidef
  fitZ : observe A Z = y
  psdZ : Z.PosSemidef
  lt : Z.trace < E.trace

theorem Counter.not_indep {A : Fin m → Mat n} {y : Fin m → ℝ} {X : ℝ → ℝ → Mat n}
    {Xinf : ℝ → Mat n} {E Z : Mat n} (h : Counter A y X Xinf E Z) :
    ¬ NuclearConjectureIndep n m := fun hc => by
  have h1 := (hc A y h.symm h.indep 1 PosDef.one X Xinf E h.flow h.lim h.limE h.fitE).2 Z h.psdZ
    h.fitZ
  rw [nuclearNorm_eq_trace h.psdE, nuclearNorm_eq_trace h.psdZ] at h1
  linarith [h.lt]

/-- Every trajectory that leaves the origin converges to an attracting solution `E` which does not
have the least trace: the data of a counterexample. `P` is a closed set that contains the flows from
multiples of the identity. -/
theorem exists_counter {A : Fin m → Mat n} {y : Fin m → ℝ} {e : Fin n → ℝ} {μ₁ μ₂ : ℝ}
    (h : TopEig A y e μ₁ μ₂) (hind : LinearIndependent ℝ A) {P : Set (Mat n)} (hP : IsClosed P)
    (hXP : ∀ α : ℝ, 0 < α → ∀ X, IsFlow A y (α • (1 : Mat n)) X → ∀ t, 0 ≤ t → X t ∈ P)
    {E : Mat n} (hE : E.PosSemidef) (hEy : observe A E = y)
    (hatt : ∀ N ∈ 𝓝 E, ∃ N' ∈ 𝓝 E, ∀ X₀ ∈ N', X₀.PosSemidef → X₀ ∈ P → ∀ X, IsFlow A y X₀ X →
      ∃ L ∈ N, Tendsto X atTop (𝓝 L) ∧ observe A L = y)
    (htraj : ∀ x, VecTraj A y e x → (∀ s, vecMulVec (x s) (x s) ∈ P) →
      Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 E))
    {Z : Mat n} (hZ : Z.PosSemidef) (hZy : observe A Z = y) (hlt : Z.trace < E.trace) :
    ∃ (X : ℝ → ℝ → Mat n) (Xinf : ℝ → Mat n), Counter A y X Xinf E Z := by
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
    obtain ⟨L, hL, hT, -⟩ := hN2 _ htN ((hX α hα').posSemidef h.symm (hpd α hα') ht)
      (hXP α hα' _ (hX α hα') t ht) _ ((hX α hα').shift ht)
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
  refine ⟨X, Xinf, h.symm, hind, hX, ?_, tendsto_def.2 fun N hN => ?_, hEy, hE, hZy, hZ, hlt⟩
  · filter_upwards [hlim univ univ_mem] with α ⟨L, _, hL⟩
    exact hXinf α ⟨L, hL⟩
  · filter_upwards [hlim N hN] with α ⟨L, hL, hT⟩
    rw [mem_preimage, tendsto_nhds_unique (hXinf α ⟨L, hT⟩) hT]
    exact hL

/-! ## One more measurement -/

theorem observe_snoc (A : Fin m → Mat n) (B Z : Mat n) :
    observe (Fin.snoc A B : Fin (m + 1) → Mat n) Z =
      (Fin.snoc (observe A Z) (B * Z).trace : Fin (m + 1) → ℝ) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [observe]
  · simp [observe]

theorem force_snoc (A : Fin m → Mat n) (y : Fin m → ℝ) (B Z : Mat n) :
    force (Fin.snoc A B : Fin (m + 1) → Mat n) (Fin.snoc y 0 : Fin (m + 1) → ℝ) Z =
      force A y Z + (-(B * Z).trace) • B := by
  rw [force, Fin.sum_univ_castSucc, observe_snoc]
  simp [force]

/-- A matrix with a nonzero entry at which the family vanishes is not in its span. -/
theorem notMem_span {A : Fin m → Mat n} {B : Mat n} {a b : Fin n} (hA : ∀ i, A i a b = 0)
    (hB : B a b ≠ 0) : B ∉ Submodule.span ℝ (Set.range A) := fun h => by
  have h1 : Submodule.span ℝ (Set.range A) ≤ LinearMap.ker (Matrix.entryLinearMap ℝ ℝ a b) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hA i
  exact hB (h1 h)

/-- A measurement that vanishes along the flow. -/
theorem Counter.snoc {A : Fin m → Mat n} {y : Fin m → ℝ} {X : ℝ → ℝ → Mat n}
    {Xinf : ℝ → Mat n} {E Z : Mat n} (h : Counter A y X Xinf E Z) {B : Mat n} (hB : B.IsSymm)
    (hBs : B ∉ Submodule.span ℝ (Set.range A))
    (hX : ∀ α : ℝ, 0 < α → ∀ t, 0 ≤ t → (B * X α t).trace = 0) (hE : (B * E).trace = 0)
    (hZ : (B * Z).trace = 0) :
    Counter (Fin.snoc A B : Fin (m + 1) → Mat n) (Fin.snoc y 0 : Fin (m + 1) → ℝ) X Xinf E Z where
  symm := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hB
    · rw [Fin.snoc_castSucc]
      exact h.symm i
  indep := linearIndependent_finSnoc.2 ⟨h.indep, hBs⟩
  flow := fun α hα => ⟨(h.flow α hα).1, fun t ht i j => by
    rw [force_snoc, hX α hα t ht, neg_zero, zero_smul, add_zero]
    exact (h.flow α hα).2 t ht i j⟩
  lim := h.lim
  limE := h.limE
  fitE := by rw [observe_snoc, hE, h.fitE]
  psdE := h.psdE
  fitZ := by rw [observe_snoc, hZ, h.fitZ]
  psdZ := h.psdZ
  lt := h.lt

/-! ## One more coordinate -/

theorem emb_castSucc (c : ℝ) (X : Mat n) (i j : Fin n) :
    emb c X i.castSucc j.castSucc = X i j := by
  have h : ∀ i : Fin n, finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin n ⊕ Fin 1) :=
    fun i => finSumFinEquiv_symm_apply_castAdd i
  rw [emb, submatrix_apply, h, h, fromBlocks_apply₁₁]

theorem emb_last_castSucc (c : ℝ) (X : Mat n) (j : Fin n) :
    emb c X (Fin.last n) j.castSucc = 0 := by
  have h : finSumFinEquiv.symm (Fin.last n) = (Sum.inr 0 : Fin n ⊕ Fin 1) :=
    finSumFinEquiv_symm_apply_natAdd 0
  have h' : finSumFinEquiv.symm j.castSucc = (Sum.inl j : Fin n ⊕ Fin 1) :=
    finSumFinEquiv_symm_apply_castAdd j
  rw [emb, submatrix_apply, h, h', fromBlocks_apply₂₁]
  rfl

theorem emb_castSucc_last (c : ℝ) (X : Mat n) (i : Fin n) :
    emb c X i.castSucc (Fin.last n) = 0 := by
  have h := emb_last_castSucc c Xᵀ i
  rwa [← emb_transpose] at h

theorem emb_last_last (c : ℝ) (X : Mat n) : emb c X (Fin.last n) (Fin.last n) = c := by
  have h : finSumFinEquiv.symm (Fin.last n) = (Sum.inr 0 : Fin n ⊕ Fin 1) :=
    finSumFinEquiv_symm_apply_natAdd 0
  rw [emb, submatrix_apply, h, fromBlocks_apply₂₂]
  simp

theorem emb_indep {A : Fin m → Mat n} (hA : LinearIndependent ℝ A) :
    LinearIndependent ℝ fun i => emb 0 (A i) := by
  let f : Mat n →ₗ[ℝ] Mat (n + 1) :=
    { toFun := fun X => emb 0 X
      map_add' := fun X Z => by rw [emb_add, add_zero]
      map_smul' := fun c X => by rw [RingHom.id_apply, emb_smul, mul_zero] }
  refine hA.map' f (LinearMap.ker_eq_bot.2 fun X Z h => ?_)
  ext i j
  have h1 : emb 0 X i.castSucc j.castSucc = emb 0 Z i.castSucc j.castSucc :=
    congrFun (congrFun h i.castSucc) j.castSucc
  rwa [emb_castSucc, emb_castSucc] at h1

theorem emb_deriv_diag {X : ℝ → Mat n} {X' : Mat n} {d : ℝ → ℝ} {d' : ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun r => X r i j) (X' i j) s t)
    (hd : HasDerivWithinAt d d' s t) (i j : Fin (n + 1)) :
    HasDerivWithinAt (fun r => emb (d r) (X r) i j) (emb d' X' i j) s t := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [emb_last_last]
      exact hd
    · simp only [emb_last_castSucc]
      exact hasDerivWithinAt_const _ _ _
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [emb_castSucc_last]
      exact hasDerivWithinAt_const _ _ _
    · simp only [emb_castSucc]
      exact h i j

section Emb

variable {A : Fin m → Mat n} {y : Fin m → ℝ} {X : ℝ → ℝ → Mat n} {Xinf : ℝ → Mat n} {E Z : Mat n}

theorem tendsto_emb {ι : Type*} {l : Filter ι} {c : ι → ℝ} {W : ι → Mat n} {c₀ : ℝ} {W₀ : Mat n}
    (hc : Tendsto c l (𝓝 c₀)) (hW : Tendsto W l (𝓝 W₀)) :
    Tendsto (fun i => emb (c i) (W i)) l (𝓝 (emb c₀ W₀)) :=
  ((continuous_emb (n := n)).tendsto (c₀, W₀)).comp (hc.prodMk_nhds hW)

/-- A new coordinate that is not measured. -/
theorem Counter.emb (h : Counter A y X Xinf E Z) :
    Counter (fun i => emb 0 (A i)) y (fun α t => emb α (X α t)) (fun α => emb α (Xinf α))
      (emb 0 E) (emb 0 Z) where
  symm := fun i => by rw [IsSymm, emb_transpose, (h.symm i).eq]
  indep := emb_indep h.indep
  flow := fun α hα => by
    refine ⟨?_, fun t ht i j => ?_⟩
    · beta_reduce
      rw [(h.flow α hα).1, ← emb_one, emb_smul, mul_one]
    · rw [force_emb, emb_mul, emb_mul, emb_add, zero_mul, mul_zero, add_zero]
      exact emb_deriv (c := α) ((h.flow α hα).2 t ht) i j
  lim := by
    filter_upwards [h.lim] with α hα
    exact tendsto_emb tendsto_const_nhds hα
  limE := tendsto_emb (tendsto_id.mono_left nhdsWithin_le_nhds) h.limE
  fitE := by rw [observe_emb, h.fitE]
  psdE := emb_posSemidef le_rfl h.psdE
  fitZ := by rw [observe_emb, h.fitZ]
  psdZ := emb_posSemidef le_rfl h.psdZ
  lt := by
    rw [emb_trace, emb_trace]
    linarith [h.lt]

/-- The new diagonal entry of the flow if it is measured. -/
noncomputable def decay (α t : ℝ) : ℝ := α / (1 + 2 * α * t)

theorem decay_deriv {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    HasDerivWithinAt (decay α) (-decay α t * decay α t + decay α t * -decay α t) (Ici 0) t := by
  have h0 : 1 + 2 * α * t ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t => 1 + 2 * α * t) (2 * α) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * α)).const_add 1
  have h2 := (hasDerivAt_const t α).div h1 h0
  refine h2.hasDerivWithinAt.congr_deriv ?_
  rw [decay]
  field_simp
  ring

theorem decay_tendsto {α : ℝ} (hα : 0 < α) : Tendsto (decay α) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
    ((tendsto_const_mul_atTop_of_pos (by positivity)).2 tendsto_id))

/-- A new coordinate whose diagonal entry is measured. -/
theorem Counter.emb_diag (h : Counter A y X Xinf E Z) :
    Counter (Fin.snoc (fun i => NuclearBiasPairs.emb 0 (A i)) (NuclearBiasPairs.emb 1 0) :
        Fin (m + 1) → Mat (n + 1)) (Fin.snoc y 0 : Fin (m + 1) → ℝ)
      (fun α t => NuclearBiasPairs.emb (decay α t) (X α t))
      (fun α => NuclearBiasPairs.emb 0 (Xinf α))
      (NuclearBiasPairs.emb 0 E) (NuclearBiasPairs.emb 0 Z) where
  symm := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, IsSymm, emb_transpose, transpose_zero]
    · rw [Fin.snoc_castSucc, IsSymm, emb_transpose, (h.symm i).eq]
  indep := linearIndependent_finSnoc.2 ⟨emb_indep h.indep,
    notMem_span (a := Fin.last n) (b := Fin.last n) (fun i => emb_last_last 0 _) (by
      rw [emb_last_last]
      exact one_ne_zero)⟩
  flow := fun α hα => by
    have hF : ∀ t, force (Fin.snoc (fun i => NuclearBiasPairs.emb 0 (A i))
        (NuclearBiasPairs.emb 1 0) : Fin (m + 1) → Mat (n + 1)) (Fin.snoc y 0 : Fin (m + 1) → ℝ)
        (NuclearBiasPairs.emb (decay α t) (X α t)) =
          NuclearBiasPairs.emb (-decay α t) (force A y (X α t)) := fun t => by
      rw [force_snoc, force_emb, emb_mul, emb_trace, zero_mul, trace_zero, one_mul, zero_add,
        emb_smul, smul_zero, mul_one, emb_add, zero_add, add_zero]
    refine ⟨?_, fun t ht i j => ?_⟩
    · have h1 : decay α 0 = α := by simp [decay]
      beta_reduce
      rw [(h.flow α hα).1, h1, ← emb_one, emb_smul, mul_one]
    · rw [hF, emb_mul, emb_mul, emb_add]
      exact emb_deriv_diag ((h.flow α hα).2 t ht) (decay_deriv hα ht) i j
  lim := by
    filter_upwards [h.lim, self_mem_nhdsWithin] with α hα hpos
    exact tendsto_emb (decay_tendsto hpos) hα
  limE := tendsto_emb tendsto_const_nhds h.limE
  fitE := by
    rw [observe_snoc, observe_emb, h.fitE, emb_mul, emb_trace]
    simp
  psdE := emb_posSemidef le_rfl h.psdE
  fitZ := by
    rw [observe_snoc, observe_emb, h.fitZ, emb_mul, emb_trace]
    simp
  psdZ := emb_posSemidef le_rfl h.psdZ
  lt := by
    rw [emb_trace, emb_trace]
    linarith [h.lt]

end Emb

/-! ## Vanishing entries of the last column -/

theorem trace_entry_of_zero {X : Mat n} {a b : Fin n} (h1 : X a b = 0) (h2 : X b a = 0) :
    (entryMatrix a b * X).trace = 0 := by
  rw [trace_entryMatrix_mul, h1, h2]
  norm_num

theorem entryMatrix_self {a b : Fin n} (hab : a ≠ b) : entryMatrix a b a b = 1 / 2 := by
  simp [entryMatrix, hab.symm]

/-- Measurements of vanishing entries of the last column, up to the first `k` rows. -/
theorem Counter.add_column {A : Fin m → Mat (n + 1)} {y : Fin m → ℝ} {X : ℝ → ℝ → Mat (n + 1)}
    {Xinf : ℝ → Mat (n + 1)} {E Z : Mat (n + 1)} (h : Counter A y X Xinf E Z)
    (hA : ∀ i (a : Fin n), A i a.castSucc (Fin.last n) = 0)
    (hX : ∀ α : ℝ, 0 < α → ∀ t, 0 ≤ t → ∀ a : Fin n, X α t a.castSucc (Fin.last n) = 0 ∧
      X α t (Fin.last n) a.castSucc = 0)
    (hE : ∀ a : Fin n, E a.castSucc (Fin.last n) = 0 ∧ E (Fin.last n) a.castSucc = 0)
    (hZ : ∀ a : Fin n, Z a.castSucc (Fin.last n) = 0 ∧ Z (Fin.last n) a.castSucc = 0) (k : ℕ)
    (hk : k ≤ n) : ∃ (A' : Fin (m + k) → Mat (n + 1)) (y' : Fin (m + k) → ℝ),
      Counter A' y' X Xinf E Z ∧
      ∀ i (a : Fin n), k ≤ (a : ℕ) → A' i a.castSucc (Fin.last n) = 0 := by
  induction k with
  | zero => exact ⟨A, y, h, fun i a _ => hA i a⟩
  | succ k ih =>
    obtain ⟨A', y', h', hA'⟩ := ih (by omega)
    set a : Fin n := ⟨k, by omega⟩ with ha
    have hne : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
    refine ⟨Fin.snoc A' (entryMatrix a.castSucc (Fin.last n)), Fin.snoc y' 0,
      h'.snoc (entryMatrix_isSymm _ _) (notMem_span (fun i => hA' i a le_rfl) (by
        rw [entryMatrix_self hne]
        norm_num))
      (fun α hα t ht => trace_entry_of_zero (hX α hα t ht a).1 (hX α hα t ht a).2)
      (trace_entry_of_zero (hE a).1 (hE a).2) (trace_entry_of_zero (hZ a).1 (hZ a).2),
      fun i b hb => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hab : a ≠ b := fun h => by
        have := congrArg Fin.val h
        simp only [ha] at this
        omega
      have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective n h)
      rw [Fin.snoc_last]
      simp [entryMatrix, hab]
    · rw [Fin.snoc_castSucc]
      exact hA' i b (by omega)

end NuclearBiasPairs
