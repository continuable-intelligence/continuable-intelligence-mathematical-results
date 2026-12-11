import SwitchedMinimal.Statement

/-!
# Invariant subspaces, the exponential and integrals

A subspace of `E × F` that is invariant under two generators is preserved by the two flows.
-/

set_option autoImplicit false

namespace SwitchedMinimal

open MeasureTheory Set

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_unobs {a : E →L[ℝ] E} {V : Submodule ℝ E} {x : E} :
    x ∈ unobs a V ↔ ∀ j : ℕ, (a ^ j) x ∈ V := by
  simp only [unobs, Submodule.mem_iInf]
  rfl

theorem reach_le {a : E →L[ℝ] E} {V L : Submodule ℝ E} :
    reach a V ≤ L ↔ ∀ x ∈ V, ∀ j : ℕ, (a ^ j) x ∈ L := by
  simp only [reach, iSup_le_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h x hx j => h j hx, fun h j x hx => h x hx j⟩

theorem pow_mem_reach {a : E →L[ℝ] E} {V : Submodule ℝ E} {x : E} (hx : x ∈ V) (j : ℕ) :
    (a ^ j) x ∈ reach a V :=
  reach_le.1 le_rfl x hx j

theorem le_reach (a : E →L[ℝ] E) (V : Submodule ℝ E) : V ≤ reach a V := fun x hx => by
  simpa using pow_mem_reach (a := a) hx 0

theorem reach_invariant {a : E →L[ℝ] E} {V : Submodule ℝ E} {x : E} (hx : x ∈ reach a V) :
    a x ∈ reach a V := by
  have : reach a V ≤ (reach a V).comap a.toLinearMap := reach_le.2 fun y hy j => by
    have := pow_mem_reach (a := a) hy (j + 1)
    rw [pow_succ'] at this
    exact this
  exact this hx

theorem unobs_le (a : E →L[ℝ] E) (V : Submodule ℝ E) : unobs a V ≤ V := fun x hx => by
  simpa using mem_unobs.1 hx 0

theorem unobs_invariant {a : E →L[ℝ] E} {V : Submodule ℝ E} {x : E} (hx : x ∈ unobs a V) :
    a x ∈ unobs a V := by
  rw [mem_unobs] at hx ⊢
  intro j
  have := hx (j + 1)
  rw [pow_succ] at this
  exact this

theorem pow_mem_of_invariant {a : E →L[ℝ] E} {V : Submodule ℝ E} (h : ∀ x ∈ V, a x ∈ V) (j : ℕ) :
    ∀ x ∈ V, (a ^ j) x ∈ V := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ']; exact h _ (ih x hx)

theorem reach_le_of_invariant {a : E →L[ℝ] E} {V L : Submodule ℝ E} (hV : V ≤ L)
    (h : ∀ x ∈ L, a x ∈ L) : reach a V ≤ L :=
  reach_le.2 fun x hx j => pow_mem_of_invariant h j x (hV hx)

theorem le_unobs_of_invariant {a : E →L[ℝ] E} {V L : Submodule ℝ E} (hV : L ≤ V)
    (h : ∀ x ∈ L, a x ∈ L) : L ≤ unobs a V := fun x hx =>
  mem_unobs.2 fun j => hV (pow_mem_of_invariant h j x hx)

/-- The image of an invariant hull under an intertwining map. -/
theorem map_reach {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E →L[ℝ] E}
    {b : F →L[ℝ] F} (f : E →L[ℝ] F) (h : ∀ x, f (a x) = b (f x)) (V : Submodule ℝ E) :
    (reach a V).map f.toLinearMap = reach b (V.map f.toLinearMap) := by
  have hp : ∀ (j : ℕ) x, f ((a ^ j) x) = (b ^ j) (f x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih => 
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine reach_le.2 fun x hx j => ?_
    have hm : f ((a ^ j) x) ∈ reach b (V.map f.toLinearMap) := by
      rw [hp]
      exact pow_mem_reach (Submodule.mem_map_of_mem hx) j
    exact hm
  · refine reach_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩ j
    exact ⟨_, pow_mem_reach hx j, hp j x⟩

variable [FiniteDimensional ℝ E]

instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem exp_mem {a : E →L[ℝ] E} {V : Submodule ℝ E} (h : ∀ x ∈ V, a x ∈ V) (t : ℝ) {x : E}
    (hx : x ∈ V) : NormedSpace.exp (t • a) x ∈ V := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • a)).mapL
    (ContinuousLinearMap.apply ℝ E x)
  refine (Submodule.closed_of_finiteDimensional V).mem_of_tendsto hs
    (Filter.Eventually.of_forall fun s => ?_)
  refine V.sum_mem fun j _ => ?_
  simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_pow]
  exact V.smul_mem _ (V.smul_mem _ (pow_mem_of_invariant h j x hx))

theorem exp_neg_exp (a : E →L[ℝ] E) (t : ℝ) (x : E) :
    NormedSpace.exp ((-t) • a) (NormedSpace.exp (t • a) x) = x := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h := NormedSpace.exp_add_of_commute (𝔸 := E →L[ℝ] E)
    (((Commute.refl a).smul_left (-t)).smul_right t)
  rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero] at h
  exact (congrArg (fun f : E →L[ℝ] E => f x) h).symm

theorem exp_exp_neg (a : E →L[ℝ] E) (t : ℝ) (x : E) :
    NormedSpace.exp (t • a) (NormedSpace.exp ((-t) • a) x) = x := by
  simpa using exp_neg_exp a (-t) x

theorem exp_mem_iff {a : E →L[ℝ] E} {V : Submodule ℝ E} (h : ∀ x ∈ V, a x ∈ V) (t : ℝ) {x : E} :
    NormedSpace.exp (t • a) x ∈ V ↔ x ∈ V :=
  ⟨fun hx => exp_neg_exp a t x ▸ exp_mem h (-t) hx, exp_mem h t⟩

theorem hasDerivAt_exp_apply (a : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • a) x) (NormedSpace.exp (t • a) (a x)) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) a t).clm_apply (hasDerivAt_const t x)
  simpa using h

theorem continuous_exp_smul (a : E →L[ℝ] E) : Continuous fun r : ℝ => NormedSpace.exp (r • a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) a t).continuousAt

/-- An orbit that lies in a subspace for times of an interval generates an invariant subspace of it:
every power maps into the subspace. -/
theorem pow_mem_of_exp_mem {a : E →L[ℝ] E} {V : Submodule ℝ E} {α β : ℝ} (hαβ : α < β) {x : E}
    (h : ∀ t ∈ Ioo α β, NormedSpace.exp (t • a) x ∈ V) : ∀ j : ℕ, (a ^ j) x ∈ V := by
  -- the functional picture: derivatives stay in the closed subspace `V`
  have key : ∀ (j : ℕ), ∀ t ∈ Ioo α β, NormedSpace.exp (t • a) ((a ^ j) x) ∈ V := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      intro t ht
      rw [pow_succ']
      have hd := hasDerivAt_exp_apply a ((a ^ j) x) t
      rw [hasDerivAt_iff_tendsto_slope] at hd
      refine (Submodule.closed_of_finiteDimensional V).mem_of_tendsto hd ?_
      have hn : Ioo α β ∈ nhdsWithin t {t}ᶜ := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
      filter_upwards [hn] with r hr
      rw [slope_def_module]
      exact V.smul_mem _ (V.sub_mem (ih r hr) (ih t ht))
  -- hence the span of the orbit of one time is invariant and contained in `V`
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hαβ
  set y := NormedSpace.exp (t • a) x with hy
  have hcomm : ∀ (j : ℕ) z, NormedSpace.exp (t • a) ((a ^ j) z) =
      (a ^ j) (NormedSpace.exp (t • a) z) := by
    intro j z
    have hc : Commute (NormedSpace.exp (t • a)) (a ^ j) :=
      (((Commute.refl a).smul_left t).exp_left).pow_right j
    exact congrArg (fun f : E →L[ℝ] E => f z) hc.eq
  have hyV : reach a (Submodule.span ℝ {y}) ≤ V := by
    refine reach_le.2 fun z hz j => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul, hy, ← hcomm]
    exact V.smul_mem _ (key j t ht)
  have hx : x ∈ reach a (Submodule.span ℝ {y}) := by
    have := exp_mem (a := a) (V := reach a (Submodule.span ℝ {y})) (fun z hz => reach_invariant hz)
      (-t) (le_reach _ _ (Submodule.mem_span_singleton_self y))
    rwa [hy, exp_neg_exp] at this
  intro j
  exact hyV (pow_mem_of_invariant (fun z hz => reach_invariant hz) j x hx)

end Invariant

section Integral

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem intervalIntegrable_exp (a : E →L[ℝ] E) (b : V →L[ℝ] E) {u : ℝ → V}
    (hu : LocallyIntegrable u) (α β t : ℝ) :
    IntervalIntegrable (fun r => NormedSpace.exp ((t - r) • a) (b (u r))) volume α β := by
  have hc : Continuous fun r : ℝ => (NormedSpace.exp ((t - r) • a)).comp b :=
    ((continuous_exp_smul a).comp (continuous_const.sub continuous_id)).clm_comp continuous_const
  rw [intervalIntegrable_iff]
  have hK : IsCompact (uIcc α β) := isCompact_uIcc
  obtain ⟨c, hcb⟩ := hK.exists_bound_of_continuousOn (f := fun r : ℝ =>
    (NormedSpace.exp ((t - r) • a)).comp b) hc.continuousOn
  have hui : IntegrableOn u (uIoc α β) := (hu.integrableOn_isCompact hK).mono_set uIoc_subset_uIcc
  refine Integrable.mono' (g := fun r => c * ‖u r‖) (hui.norm.const_mul c) ?_ ?_
  · exact (ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.id ℝ (V →L[ℝ] E))
      (hc.aestronglyMeasurable) hui.aestronglyMeasurable)
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
    exact ((NormedSpace.exp ((t - r) • a)).comp b).le_of_opNorm_le
      (hcb r (uIoc_subset_uIcc hr)) (u r)

/-- A continuous linear functional of the forced response. -/
theorem map_integral (a : E →L[ℝ] E) (b : V →L[ℝ] E) {u : ℝ → V} (hu : LocallyIntegrable u)
    (α β t : ℝ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (f : E →L[ℝ] G) :
    f (∫ r in α..β, NormedSpace.exp ((t - r) • a) (b (u r))) =
      ∫ r in α..β, f (NormedSpace.exp ((t - r) • a) (b (u r))) :=
  (f.intervalIntegral_comp_comm (intervalIntegrable_exp a b hu α β t)).symm

/-- A subspace of a finite-dimensional space is the kernel of a continuous linear map. -/
theorem exists_ker (L : Submodule ℝ E) : ∃ f : E →L[ℝ] E, ∀ x, f x = 0 ↔ x ∈ L := by
  obtain ⟨L', h⟩ := L.exists_isCompl
  refine ⟨LinearMap.toContinuousLinearMap (L'.projection L h.symm), fun x => ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap']
  exact Submodule.projection_apply_eq_zero_iff h.symm

/-- The forced response stays in an invariant subspace that contains the range of `b`. -/
theorem integral_mem {a : E →L[ℝ] E} {b : V →L[ℝ] E} {L : Submodule ℝ E}
    (ha : ∀ x ∈ L, a x ∈ L) (hb : ∀ w, b w ∈ L) {u : ℝ → V} (hu : LocallyIntegrable u)
    (α β t : ℝ) : ∫ r in α..β, NormedSpace.exp ((t - r) • a) (b (u r)) ∈ L := by
  obtain ⟨f, hf⟩ := exists_ker L
  rw [← hf, map_integral a b hu]
  have : ∀ r, f (NormedSpace.exp ((t - r) • a) (b (u r))) = 0 := fun r =>
    (hf _).2 (exp_mem ha _ (hb _))
  simp [this]

/-- Two flows preserve an invariant relation. -/
theorem exp_mem_rel {a : E →L[ℝ] E} {a' : F →L[ℝ] F} {Γ : Submodule ℝ (E × F)}
    (h : ∀ x y, (x, y) ∈ Γ → (a x, a' y) ∈ Γ) (t : ℝ) {x : E} {y : F} (hxy : (x, y) ∈ Γ) :
    (NormedSpace.exp (t • a) x, NormedSpace.exp (t • a') y) ∈ Γ := by
  have hx := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • a)).mapL
    (ContinuousLinearMap.apply ℝ E x)
  have hy := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • a')).mapL
    (ContinuousLinearMap.apply ℝ F y)
  refine (Submodule.closed_of_finiteDimensional Γ).mem_of_tendsto (hx.prodMk hy)
    (Filter.Eventually.of_forall fun s => ?_)
  refine Γ.sum_mem fun j _ => ?_
  have hj : ((a ^ j) x, (a' ^ j) y) ∈ Γ := by
    clear * - h hxy
    induction j with
    | zero => simpa using hxy
    | succ j ih =>
      rw [pow_succ', pow_succ']
      exact h _ _ ih
  simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_pow]
  exact Γ.smul_mem _ (Γ.smul_mem _ hj)

theorem integral_mem_rel {a : E →L[ℝ] E} {a' : F →L[ℝ] F} {b : V →L[ℝ] E} {b' : V →L[ℝ] F}
    {Γ : Submodule ℝ (E × F)} (h : ∀ x y, (x, y) ∈ Γ → (a x, a' y) ∈ Γ)
    (hb : ∀ w, (b w, b' w) ∈ Γ) {u : ℝ → V} (hu : LocallyIntegrable u) (α β t : ℝ) :
    (∫ r in α..β, NormedSpace.exp ((t - r) • a) (b (u r)),
      ∫ r in α..β, NormedSpace.exp ((t - r) • a') (b' (u r))) ∈ Γ := by
  obtain ⟨f, hf⟩ := exists_ker Γ
  have hsplit : ∀ (x : E) (y : F), f (x, y) = f.comp (ContinuousLinearMap.inl ℝ E F) x +
      f.comp (ContinuousLinearMap.inr ℝ E F) y := fun x y => by
    simp [← map_add]
  have hsum : ∀ r, f.comp (ContinuousLinearMap.inl ℝ E F) (NormedSpace.exp ((t - r) • a) (b (u r)))
      + f.comp (ContinuousLinearMap.inr ℝ E F) (NormedSpace.exp ((t - r) • a') (b' (u r))) = 0 :=
    fun r => by
      rw [← hsplit, hf]
      exact exp_mem_rel h _ (hb _)
  rw [← hf, hsplit, map_integral a b hu, map_integral a' b' hu, ← intervalIntegral.integral_add
    ((intervalIntegrable_iff.2 (ContinuousLinearMap.integrable_comp _
      (intervalIntegrable_iff.1 (intervalIntegrable_exp a b hu α β t)))))
    ((intervalIntegrable_iff.2 (ContinuousLinearMap.integrable_comp _
      (intervalIntegrable_iff.1 (intervalIntegrable_exp a' b' hu α β t)))))]
  simp only [hsum, intervalIntegral.integral_zero]

end Integral

end SwitchedMinimal
