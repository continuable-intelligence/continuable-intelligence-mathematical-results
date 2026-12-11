import SwitchedGeneric.Main

/-!
# Checks of the definitions, one switch, Example 19 of Hossain and Trenn, and witnesses
-/

set_option autoImplicit false

namespace SwitchedGeneric

open NormedSpace MeasureTheory

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `reach a V` is the smallest invariant subspace that contains `V`. -/
theorem isLeast_reach (a : E →L[ℝ] E) (V : Submodule ℝ E) :
    IsLeast {L : Submodule ℝ E | V ≤ L ∧ ∀ x ∈ L, a x ∈ L} (reach a V) :=
  ⟨⟨le_reach a V, fun _ hx => reach_invariant hx⟩, fun _ hL => reach_le_of_invariant hL.1 hL.2⟩

/-- `unobs a V` is the largest invariant subspace contained in `V`. -/
theorem isGreatest_unobs (a : E →L[ℝ] E) (V : Submodule ℝ E) :
    IsGreatest {L : Submodule ℝ E | L ≤ V ∧ ∀ x ∈ L, a x ∈ L} (unobs a V) :=
  ⟨⟨unobs_le a V, fun _ hx => unobs_invariant hx⟩, fun _ hL => le_unobs_of_invariant hL.1 hL.2⟩

theorem reach_zero (V : Submodule ℝ E) : reach (0 : E →L[ℝ] E) V = V :=
  le_antisymm (reach_le_of_invariant le_rfl fun _ _ => by simp) (le_reach _ _)

theorem unobs_zero (V : Submodule ℝ E) : unobs (0 : E →L[ℝ] E) V = V :=
  le_antisymm (unobs_le _ _) (le_unobs_of_invariant le_rfl fun _ _ => by simp)

end Definitions

namespace Switched

variable {X : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y)

omit [∀ k, FiniteDimensional ℝ (X k)] in
/-- The dimension for a mode with `R ∩ U = 0`. -/
theorem minDim_of_disjoint (τ : ℕ → ℝ) (m k : ℕ)
    (h : S.localReach k ⊓ S.localUnobs k = ⊥) : S.minDim τ m k =
      (Module.finrank ℝ ↥(S.extReach τ k ⊔ S.localUnobs k)
        - Module.finrank ℝ ↥(S.localReach k ⊔ S.localUnobs k))
      + Module.finrank ℝ ↥(S.localReach k)
      + (Module.finrank ℝ ↥(((S.entrySpace τ k ⊔ S.localReach k) ⊓ S.localUnobs k).map
            (exp (τ k • S.A k)).toLinearMap ⊔ S.exitSpace τ m k)
          - Module.finrank ℝ ↥(S.exitSpace τ m k)) := by
  rw [minDim, correction, h, bot_inf_eq, bot_sup_eq, finrank_bot, Nat.sub_zero]

/-- One switch: the two dimensions agree for all dwell times. -/
theorem minDim_one_switch (τ : ℕ → ℝ) {k : ℕ} (hk : k ≤ 1) :
    S.minDim τ 1 k = S.uniformDim 1 k := by
  interval_cases k
  · rw [minDim_first, inf_assoc]
    rfl
  · rw [minDim_last]
    rfl

end Switched

/-! ### Example 19 -/

section Example

/-- The generator of the middle mode: `e₁ ↦ 0`, a rotation of the plane of `e₂` and `e₃`. -/
noncomputable def rotationGen : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![0, 0, 0; 0, 0, -1; 0, 1, 0])

/-- A column as an input map. -/
noncomputable def column (v : Fin 3 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun i _ => v i))

/-- A row as an output map. -/
noncomputable def row (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun _ i => v i))

/-- Example 19: three modes with three states, jumps equal to the identity. -/
noncomputable def example19 : System (fun _ => 3) 1 1 where
  A k := if k = 1 then rotationGen else 0
  B k := if k = 0 then column ![1, 1, 0] else column ![1, 0, 0]
  C k := if k = 2 then row ![1, 1, 0] else row ![1, 0, 0]
  J _ := ContinuousLinearMap.id ℝ _

theorem rotationGen_apply (x : Fin 3 → ℝ) : rotationGen x = ![0, -x 2, x 1] := by
  ext i
  fin_cases i <;> simp [rotationGen, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem row_apply (v x : Fin 3 → ℝ) : row v x = fun _ => v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := by
  ext i
  simp [row, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]

theorem mem_ker_row (v x : Fin 3 → ℝ) :
    x ∈ LinearMap.ker (row v).toLinearMap ↔ v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := by
  change row v x = 0 ↔ _
  rw [row_apply]
  exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

theorem range_column (v : Fin 3 → ℝ) :
    LinearMap.range (column v).toLinearMap = Submodule.span ℝ {v} := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w 0, ?_⟩
    ext i
    simp [column, Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨fun _ => c, ?_⟩
    ext i
    simp [column, Matrix.mulVec, dotProduct, mul_comm]

theorem exp_rotationGen (t : ℝ) (x : Fin 3 → ℝ) : exp (t • rotationGen) x =
    ![x 0, Real.cos t * x 1 - Real.sin t * x 2, Real.sin t * x 1 + Real.cos t * x 2] := by
  let v : ℝ → Fin 3 → ℝ := fun t =>
    ![x 0, Real.cos t * x 1 - Real.sin t * x 2, Real.sin t * x 1 + Real.cos t * x 2]
  have hv : ∀ t, HasDerivAt v (rotationGen (v t)) t := by
    intro t
    rw [rotationGen_apply, hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [v] using hasDerivAt_const t (x 0)
    · have := ((Real.hasDerivAt_cos t).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin t).mul_const (x 2))
      refine HasDerivAt.congr_deriv (f := fun r => v r 1) this ?_
      change _ = -(Real.sin t * x 1 + Real.cos t * x 2)
      ring
    · have := ((Real.hasDerivAt_sin t).mul_const (x 1)).add
        ((Real.hasDerivAt_cos t).mul_const (x 2))
      refine HasDerivAt.congr_deriv (f := fun r => v r 2) this ?_
      change _ = Real.cos t * x 1 - Real.sin t * x 2
      ring
  have hd : ∀ t, HasDerivAt (fun r : ℝ => exp (r • -rotationGen) (v r)) 0 t := by
    intro t
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-rotationGen) t).clm_apply (hv t)
    refine this.congr_deriv ?_
    have h : (exp (t • -rotationGen) * -rotationGen) (v t) =
        -(exp (t • -rotationGen) (rotationGen (v t))) :=
      map_neg (exp (t • -rotationGen)) (rotationGen (v t))
    rw [h, neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  have hv0 : v 0 = x := by
    ext i
    fin_cases i <;> simp [v]
  simp only [zero_smul, exp_zero, hv0, one_apply_eq_self] at hc
  have h := exp_exp_neg rotationGen t (v t)
  rw [neg_smul, ← smul_neg, hc] at h
  exact h

theorem span_sup_ker {v w : Fin 3 → ℝ} (h : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 ≠ 0) :
    Submodule.span ℝ {w} ⊔ LinearMap.ker (row v).toLinearMap = ⊤ := by
  rw [eq_top_iff]
  intro x _
  set c := (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) / (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) with hc
  have hx : x = c • w + (x - c • w) := by abel
  rw [hx]
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)) ?_
  rw [mem_ker_row]
  have : c * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) = v 0 * x 0 + v 1 * x 1 + v 2 * x 2 :=
    div_mul_cancel₀ _ h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem span_inf_ker {v w : Fin 3 → ℝ} (h : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 ≠ 0) :
    Submodule.span ℝ {w} ⊓ LinearMap.ker (row v).toLinearMap = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h2 := (mem_ker_row v (c • w)).1 hx'
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have : c * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · simp [h3]
  · exact absurd h3 h

theorem finrank_ker_row {v w : Fin 3 → ℝ} (h : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 ≠ 0) :
    Module.finrank ℝ ↥(LinearMap.ker (row v).toLinearMap) = 2 := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {w})
    (LinearMap.ker (row v).toLinearMap)
  rw [span_sup_ker h, span_inf_ker h, finrank_span_singleton hw, finrank_top, finrank_bot,
    Module.finrank_fin_fun] at e
  omega

theorem example19_reach_zero :
    example19.localReach 0 = Submodule.span ℝ {(![1, 1, 0] : Fin 3 → ℝ)} :=
  (reach_zero _).trans (range_column _)

theorem example19_reach_one :
    example19.localReach 1 = Submodule.span ℝ {(![1, 0, 0] : Fin 3 → ℝ)} := by
  have h : example19.localReach 1 =
      reach rotationGen (LinearMap.range (column ![1, 0, 0]).toLinearMap) := rfl
  rw [h, range_column]
  refine le_antisymm (reach_le_of_invariant le_rfl fun x hx => ?_) (le_reach _ _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have : rotationGen (c • ![1, 0, 0]) = 0 := by
    rw [rotationGen_apply]
    ext i
    fin_cases i <;> simp
  rw [this]
  exact zero_mem _

theorem example19_reach_two :
    example19.localReach 2 = Submodule.span ℝ {(![1, 0, 0] : Fin 3 → ℝ)} :=
  (reach_zero _).trans (range_column _)

theorem example19_unobs_zero :
    example19.localUnobs 0 = LinearMap.ker (row ![1, 0, 0]).toLinearMap := unobs_zero _

theorem example19_unobs_one :
    example19.localUnobs 1 = LinearMap.ker (row ![1, 0, 0]).toLinearMap := by
  have h : example19.localUnobs 1 =
      unobs rotationGen (LinearMap.ker (row ![1, 0, 0]).toLinearMap) := rfl
  rw [h]
  refine le_antisymm (unobs_le _ _) (le_unobs_of_invariant le_rfl fun x _ => ?_)
  rw [mem_ker_row, rotationGen_apply]
  simp

theorem example19_unobs_two :
    example19.localUnobs 2 = LinearMap.ker (row ![1, 1, 0]).toLinearMap := unobs_zero _

/-- The formula for a mode with one reachable direction that is seen by the output. -/
theorem example19_minDim (τ : ℕ → ℝ) (k : ℕ) (v w : Fin 3 → ℝ)
    (h : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 ≠ 0)
    (hR : example19.localReach k = Submodule.span ℝ {w})
    (hU : example19.localUnobs k = LinearMap.ker (row v).toLinearMap) :
    example19.minDim τ 2 k = 1 +
      (Module.finrank ℝ ↥(((example19.entrySpace τ k ⊔ Submodule.span ℝ {w}) ⊓
          LinearMap.ker (row v).toLinearMap).map (exp (τ k • example19.A k)).toLinearMap ⊔
            example19.exitSpace τ 2 k)
        - Module.finrank ℝ ↥(example19.exitSpace τ 2 k)) := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
  have hP : example19.extReach τ k ⊔ example19.localUnobs k = ⊤ := by
    rw [eq_top_iff, ← span_sup_ker h, ← hR, ← hU]
    exact sup_le_sup_right le_sup_left _
  have hRU : example19.localReach k ⊔ example19.localUnobs k = ⊤ := by
    rw [hR, hU]
    exact span_sup_ker h
  rw [example19.minDim_of_disjoint τ 2 k (by rw [hR, hU]; exact span_inf_ker h), hP, hRU, hR, hU,
    finrank_span_singleton hw]
  omega

/-- The first mode of Example 19 has the minimal dimension `1`. -/
theorem example19_minDim_zero (τ : ℕ → ℝ) : example19.minDim τ 2 0 = 1 := by
  rw [example19_minDim τ 0 ![1, 0, 0] ![1, 1, 0] (by simp) example19_reach_zero
    example19_unobs_zero]
  have hZ : example19.entrySpace τ 0 = ⊥ := rfl
  have h0 := span_inf_ker (v := ![1, 0, 0]) (w := ![1, 1, 0]) (by simp)
  rw [hZ, bot_sup_eq, h0, Submodule.map_bot, bot_sup_eq]
  omega

/-- The last mode of Example 19 has the minimal dimension `1`. -/
theorem example19_minDim_two (τ : ℕ → ℝ) : example19.minDim τ 2 2 = 1 := by
  rw [example19_minDim τ 2 ![1, 1, 0] ![1, 0, 0] (by simp) example19_reach_two
    example19_unobs_two]
  have hN : example19.exitSpace τ 2 2 = ⊤ := if_neg (lt_irrefl 2)
  rw [hN, sup_top_eq]
  omega

theorem example19_seed : (Submodule.span ℝ {(![1, 1, 0] : Fin 3 → ℝ)} ⊔
    Submodule.span ℝ {(![1, 0, 0] : Fin 3 → ℝ)}) ⊓ LinearMap.ker (row ![1, 0, 0]).toLinearMap =
      Submodule.span ℝ {(![0, 1, 0] : Fin 3 → ℝ)} := by
  apply le_antisymm
  · rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h := (mem_ker_row _ _).1 hx'
    simp at h
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    ext i
    fin_cases i
    · simp [h]
    · simp
    · simp
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨?_, (mem_ker_row _ _).2 (by simp)⟩
    have : (![0, 1, 0] : Fin 3 → ℝ) = ![1, 1, 0] + (-1 : ℝ) • ![1, 0, 0] := by
      ext i
      fin_cases i <;> simp
    rw [this]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- The middle mode of Example 19 has the minimal dimension `2` if `cos τ ≠ 0` and `1` otherwise. -/
theorem example19_minDim_one (τ : ℕ → ℝ) :
    example19.minDim τ 2 1 = if Real.cos (τ 1) = 0 then 1 else 2 := by
  rw [example19_minDim τ 1 ![1, 0, 0] ![1, 0, 0] (by simp) example19_reach_one
    example19_unobs_one]
  have hZ : example19.entrySpace τ 1 = Submodule.span ℝ {(![1, 1, 0] : Fin 3 → ℝ)} :=
    (Submodule.map_id _).trans example19_reach_zero
  have hN : example19.exitSpace τ 2 1 = LinearMap.ker (row ![1, 1, 0]).toLinearMap :=
    example19_unobs_two
  have hA : example19.A 1 = rotationGen := rfl
  have hfin : Module.finrank ℝ ↥(LinearMap.ker (row ![1, 1, 0]).toLinearMap) = 2 :=
    finrank_ker_row (w := ![1, 0, 0]) (by simp)
  have he : (Submodule.span ℝ {(![0, 1, 0] : Fin 3 → ℝ)}).map
      (exp (τ 1 • rotationGen)).toLinearMap =
        Submodule.span ℝ {(![0, Real.cos (τ 1), Real.sin (τ 1)] : Fin 3 → ℝ)} := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    change exp (τ 1 • rotationGen) ![0, 1, 0] = _
    rw [exp_rotationGen]
    simp
  rw [hZ, hN, hA, example19_seed, he]
  split_ifs with hc
  · rw [sup_eq_right.2]
    · omega
    · rw [Submodule.span_singleton_le_iff_mem, mem_ker_row]
      simp [hc]
  · rw [span_sup_ker (by simpa using hc), finrank_top, hfin, Module.finrank_fin_fun]
    rfl


/-- The reduction of Hossain and Trenn keeps three states in the middle mode of Example 19, so it is
not minimal for any signal. -/
theorem example19_uniformDim_one : example19.uniformDim 2 1 = 3 := by
  have hR : example19.extendedReach 1 = ⊤ := by
    have h1 : example19.extendedReach 1 = example19.localReach 1 ⊔
        reach rotationGen (example19.localReach 0) :=
      congrArg (fun L => example19.localReach 1 ⊔ reach rotationGen L) (Submodule.map_id _)
    rw [h1, example19_reach_zero, example19_reach_one, eq_top_iff]
    intro x _
    have hx : x = (x 0 - x 1) • ![1, 0, 0] + (x 1 • ![1, 1, 0] +
        x 2 • rotationGen ![1, 1, 0]) := by
      rw [rotationGen_apply]
      ext i
      fin_cases i <;> simp
    have hm := le_reach rotationGen _ (Submodule.mem_span_singleton_self (R := ℝ)
      (![1, 1, 0] : Fin 3 → ℝ))
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (add_mem (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ (reach_invariant hm)))
  have hU : example19.restrictedUnobs 1 1 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    rw [example19_unobs_one] at hx1
    have h1 := (mem_ker_row _ _).1 hx1
    have hx2' : x ∈ unobs rotationGen (example19.localUnobs 2) := hx2
    rw [example19_unobs_two] at hx2'
    have h2 := (mem_ker_row _ _).1 (unobs_le _ _ hx2')
    have h3 := (mem_ker_row _ _).1 (unobs_le _ _ (unobs_invariant hx2'))
    rw [rotationGen_apply] at h3
    have h1' : x 0 = 0 := by simpa using h1
    have h2' : x 0 + x 1 = 0 := by simpa using h2
    have h3' : x 2 = 0 := by simpa using h3
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    · exact h1'
    · change x 1 = 0
      linarith
    · exact h3'
  have h : example19.uniformDim 2 1 = Module.finrank ℝ ↥(example19.extendedReach 1) -
      Module.finrank ℝ ↥(example19.extendedReach 1 ⊓ example19.restrictedUnobs 1 1) := rfl
  rw [h, hR, hU, inf_bot_eq, finrank_top, finrank_bot, Module.finrank_fin_fun]
  rfl

/-- For every signal of Example 19 the minimal dimension of the middle mode is smaller than the
dimension that the reduction of Hossain and Trenn keeps. -/
theorem example19_minDim_lt_uniformDim (τ : ℕ → ℝ) :
    example19.minDim τ 2 1 < example19.uniformDim 2 1 := by
  rw [example19_minDim_one, example19_uniformDim_one]
  split_ifs <;> omega

end Example

/-! ### The cases of the statement -/

section Cases

theorem exists_hasDwell {m : ℕ} (τ : Fin (m + 1) → ℝ) : ∃ s : ℕ → ℝ, HasDwell s τ := by
  refine ⟨fun k => ∑ i ∈ Finset.range k, if h : i < m + 1 then τ ⟨i, h⟩ else 0, fun k => ?_⟩
  rw [dwell, Finset.sum_range_succ, add_sub_cancel_left, dif_pos k.2]

theorem HasDwell.lt {m : ℕ} {s : ℕ → ℝ} {τ : Fin (m + 1) → ℝ} (h : HasDwell s τ)
    (hτ : ∀ k, 0 < τ k) : ∀ k ≤ m, s k < s (k + 1) := fun k hk => by
  have h1 := h ⟨k, Nat.lt_succ_iff.2 hk⟩
  have h2 := hτ ⟨k, Nat.lt_succ_iff.2 hk⟩
  rw [← h1, dwell] at h2
  exact sub_pos.1 h2

theorem isOpen_pos (m : ℕ) : IsOpen {τ : Fin (m + 1) → ℝ | ∀ k, 0 < τ k} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)

/-- The first half of `AlmostAllSignals` with Lebesgue measure on the positive orthant. -/
theorem AlmostAllSignals.ae_orthant {m : ℕ} {P : (ℕ → ℝ) → Prop} (h : AlmostAllSignals m P) :
    ∀ᵐ τ ∂(volume.restrict {τ : Fin (m + 1) → ℝ | ∀ k, 0 < τ k}),
      ∀ s : ℕ → ℝ, HasDwell s τ → P s := by
  filter_upwards [ae_restrict_of_ae h.1, ae_restrict_mem (isOpen_pos m).measurableSet] with
    τ h1 hτ s hs
  exact h1 s hs (hs.lt hτ)

/-- A property of almost all signals holds for some signal. -/
theorem AlmostAllSignals.exists_signal {m : ℕ} {P : (ℕ → ℝ) → Prop} (h : AlmostAllSignals m P) :
    ∃ s : ℕ → ℝ, (∀ k ≤ m, s k < s (k + 1)) ∧ P s := by
  have hne : (volume.restrict {τ : Fin (m + 1) → ℝ | ∀ k, 0 < τ k}) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact ((isOpen_pos m).measure_pos volume ⟨fun _ => 1, fun _ => one_pos⟩).ne'
  have : (ae (volume.restrict {τ : Fin (m + 1) → ℝ | ∀ k, 0 < τ k})).NeBot := ae_neBot.2 hne
  obtain ⟨τ, h1, hτ⟩ := (h.ae_orthant.and (ae_restrict_mem (isOpen_pos m).measurableSet)).exists
  obtain ⟨s, hs⟩ := exists_hasDwell τ
  exact ⟨s, hs.lt hτ, h1 s hs⟩

/-- With a fixed initial time and a later final time, the switching times of a property of almost
all signals exist too. -/
theorem AlmostAllSignals.exists_signal_fixed {m : ℕ} {P : (ℕ → ℝ) → Prop}
    (h : AlmostAllSignals m P) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ s : ℕ → ℝ, s 0 = t₀ ∧ s (m + 1) = t₁ ∧ (∀ k ≤ m, s k < s (k + 1)) ∧ P s := by
  let sg : (Fin m → ℝ) → ℕ → ℝ := fun σ k =>
    if k = 0 then t₀ else if h : 1 ≤ k ∧ k ≤ m then σ ⟨k - 1, by omega⟩ else t₁
  have hsg : ∀ σ, HasTimes t₀ t₁ (sg σ) σ := fun σ => by
    refine ⟨if_pos rfl, fun j => ?_, ?_⟩
    · have hj : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ m := by omega
      simp [sg]
    · simp [sg]
  have hc : ∀ k, Continuous fun σ => sg σ k := fun k => by
    by_cases h0 : k = 0
    · simpa only [sg, if_pos h0] using continuous_const
    · by_cases h1 : 1 ≤ k ∧ k ≤ m
      · simpa only [sg, if_neg h0, dif_pos h1] using continuous_apply _
      · simpa only [sg, if_neg h0, dif_neg h1] using continuous_const
  have ho : IsOpen {σ : Fin m → ℝ | ∀ k : Fin (m + 1), sg σ k < sg σ (k + 1)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (hc _) (hc _)
  have hd : 0 < (t₁ - t₀) / (m + 1) := div_pos (sub_pos.2 ht) (by positivity)
  let σ₀ : Fin m → ℝ := fun j => t₀ + (j + 1) * ((t₁ - t₀) / (m + 1))
  have hv : ∀ k ≤ m + 1, sg σ₀ k = t₀ + k * ((t₁ - t₀) / (m + 1)) := fun k hk => by
    by_cases h0 : k = 0
    · simp [sg, h0]
    · by_cases h1 : 1 ≤ k ∧ k ≤ m
      · simp only [sg, if_neg h0, dif_pos h1, σ₀]
        rw [Nat.cast_sub h1.1]
        push_cast
        ring
      · have hk' : k = m + 1 := by omega
        simp only [sg, if_neg h0, dif_neg h1]
        subst hk'
        have : ((m : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
  have hne : {σ : Fin m → ℝ | ∀ k : Fin (m + 1), sg σ k < sg σ (k + 1)}.Nonempty := by
    refine ⟨σ₀, fun k => ?_⟩
    rw [hv _ (by omega), hv _ (by omega)]
    push_cast
    nlinarith
  have hfr : ∃ σ, (∀ k : Fin (m + 1), sg σ k < sg σ (k + 1)) ∧
      ∀ s : ℕ → ℝ, HasTimes t₀ t₁ s σ → (∀ k ≤ m, s k < s (k + 1)) → P s := by
    by_contra hcon
    push Not at hcon
    have hz : volume {σ : Fin m → ℝ | ∀ k : Fin (m + 1), sg σ k < sg σ (k + 1)} = 0 :=
      measure_mono_null (fun σ hσ => by
        simpa using hcon σ hσ) (ae_iff.1 (h.2 t₀ t₁))
    exact (ho.measure_pos volume hne).ne' hz
  obtain ⟨σ, h1, h2⟩ := hfr
  have hlt : ∀ k ≤ m, sg σ k < sg σ (k + 1) := fun k hk => h1 ⟨k, Nat.lt_succ_iff.2 hk⟩
  exact ⟨sg σ, (hsg σ).1, (hsg σ).2.2, hlt, h2 _ (hsg σ) hlt⟩

/-- The two cases of the statement exclude each other. -/
theorem not_both {p q : ℕ} {n : ℕ → ℕ} (m : ℕ) (S : System n p q) :
    ¬ (AlmostAllSignals m (fun s => IsMinimalProfile m s S (S.uniformDim m)) ∧
      AlmostAllSignals m (fun s => ¬ IsMinimalProfile m s S (S.uniformDim m))) := by
  rintro ⟨h1, h2⟩
  have h : AlmostAllSignals m fun s => IsMinimalProfile m s S (S.uniformDim m) ∧
      ¬ IsMinimalProfile m s S (S.uniformDim m) := by
    constructor
    · filter_upwards [h1.1, h2.1] with τ a b s hs hlt using ⟨a s hs hlt, b s hs hlt⟩
    · intro t₀ t₁
      filter_upwards [h1.2 t₀ t₁, h2.2 t₀ t₁] with τ a b s hs hlt using ⟨a s hs hlt, b s hs hlt⟩
  obtain ⟨s, -, a, b⟩ := h.exists_signal
  exact b a

theorem AlmostAllSignals.of_forall {m : ℕ} {P : (ℕ → ℝ) → Prop}
    (h : ∀ s : ℕ → ℝ, (∀ k ≤ m, s k < s (k + 1)) → P s) : AlmostAllSignals m P :=
  ⟨Filter.Eventually.of_forall fun _ s _ hs => h s hs,
    fun _ _ => Filter.Eventually.of_forall fun _ s _ hs => h s hs⟩

/-- One switch: the reduction of Hossain and Trenn is minimal for every signal. -/
theorem one_switch_minimal {p q : ℕ} {n : ℕ → ℕ} (S : System n p q) (s : ℕ → ℝ)
    (hs : ∀ k ≤ 1, s k < s (k + 1)) : IsMinimalProfile 1 s S (S.uniformDim 1) :=
  (isMinimalProfile_iff hs S _).2 fun _ hk => S.minDim_one_switch _ hk

/-- One switch: the first case of the statement. -/
theorem one_switch_first_case {p q : ℕ} {n : ℕ → ℕ} (S : System n p q) :
    AlmostAllSignals 1 fun s => (∀ k ≤ 1, S.minDim (dwell s) 1 k = S.uniformDim 1 k) ∧
      IsMinimalProfile 1 s S (S.uniformDim 1) :=
  AlmostAllSignals.of_forall fun s hs =>
    ⟨fun _ hk => S.minDim_one_switch _ hk, one_switch_minimal S s hs⟩

/-- Example 19: the second case of the statement. -/
theorem example19_second_case :
    AlmostAllSignals 2 fun s =>
      (∃ k ≤ 2, example19.minDim (dwell s) 2 k < example19.uniformDim 2 k) ∧
      ¬ IsMinimalProfile 2 s example19 (example19.uniformDim 2) :=
  AlmostAllSignals.of_forall fun s hs => by
    have h := example19_minDim_lt_uniformDim (dwell s)
    exact ⟨⟨1, by omega, h⟩, fun hmin =>
      h.ne ((isMinimalProfile_iff hs _ _).1 hmin 1 (by omega))⟩

/-- Example 19: the minimal dimension of the middle mode is not constant on the signals, so "almost
all" cannot be replaced by "all" in the first part of the statement. -/
theorem example19_exceptional : ∃ s s' : ℕ → ℝ, (∀ k ≤ 2, s k < s (k + 1)) ∧
    (∀ k ≤ 2, s' k < s' (k + 1)) ∧
      example19.minDim (dwell s) 2 1 = 1 ∧ example19.minDim (dwell s') 2 1 = 2 := by
  have hd : ∀ c : ℝ, ∀ k : ℕ, dwell (fun k => k * c) k = c := fun c k => by
    simp only [dwell]
    push_cast
    ring
  have hlt : ∀ c : ℝ, 0 < c → ∀ k ≤ 2, (fun k : ℕ => (k : ℝ) * c) k <
      (fun k : ℕ => (k : ℝ) * c) (k + 1) := fun c hc k _ => by
    have := hd c k
    rw [dwell] at this
    linarith
  refine ⟨fun k => k * (Real.pi / 2), fun k => k * Real.pi, hlt _ Real.pi_div_two_pos,
    hlt _ Real.pi_pos, ?_⟩
  rw [example19_minDim_one, example19_minDim_one, hd, hd, Real.cos_pi_div_two, Real.cos_pi]
  norm_num

/-- Example 19: the minimal dimensions are `(1, 2, 1)` for almost all signals. -/
theorem example19_generic : AlmostAllSignals 2 fun s =>
    (∀ k ≤ 2, example19.minDim (dwell s) 2 k = if k = 1 then 2 else 1) ∧
      IsMinimalProfile 2 s example19 fun k => if k = 1 then 2 else 1 := by
  refine almostAllSignals_of_analytic (f := fun σ : Fin 2 → ℝ => Real.cos (σ 1 - σ 0))
    (fun σ => ?_) ⟨0, by simp⟩ fun s hs c hc => ?_
  · have h : AnalyticAt ℝ (fun σ : Fin 2 → ℝ => σ 1 - σ 0) σ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt σ
    exact AnalyticAt.comp (g := Real.cos) Real.analyticAt_cos h
  · have hc' : Real.cos (dwell s 1) ≠ 0 := by
      have e : (s (((1 : Fin 2) : ℕ) + 1) - c) - (s (((0 : Fin 2) : ℕ) + 1) - c) = dwell s 1 := by
        rw [dwell]
        simp
      change Real.cos _ ≠ 0 at hc
      rwa [e] at hc
    have h : ∀ k ≤ 2, example19.minDim (dwell s) 2 k = if k = 1 then 2 else 1 := by
      intro k hk
      interval_cases k
      · simpa using example19_minDim_zero (dwell s)
      · simpa [hc'] using example19_minDim_one (dwell s)
      · simpa using example19_minDim_two (dwell s)
    exact ⟨h, (isMinimalProfile_iff hs _ _).2 h⟩

/-- Example 19: for some signal the minimal dimensions are `(1, 1, 1)`. -/
theorem example19_smaller : ∃ s : ℕ → ℝ, (∀ k ≤ 2, s k < s (k + 1)) ∧
    IsMinimalProfile 2 s example19 fun _ => 1 := by
  obtain ⟨s, -, hs, -, h, -⟩ := example19_exceptional
  refine ⟨s, hs, (isMinimalProfile_iff hs _ _).2 fun k hk => ?_⟩
  interval_cases k
  · exact example19_minDim_zero _
  · exact h
  · exact example19_minDim_two _

/-- Proposition 2 as printed. -/
theorem exists_generic_isMinimalProfile {p q : ℕ} {n : ℕ → ℕ} (m : ℕ) (S : System n p q) :
    ∃ (g : ℕ → ℕ) (f : (Fin m → ℝ) → ℝ), (∀ σ, AnalyticAt ℝ f σ) ∧ (∃ σ, f σ ≠ 0) ∧
      (∀ s : ℕ → ℝ, (∀ k ≤ m, s k < s (k + 1)) → f (fun j => s (j + 1)) ≠ 0 →
        IsMinimalProfile m s S g) ∧ AlmostAllSignals m fun s => IsMinimalProfile m s S g := by
  obtain ⟨g, f, hf, h0, h⟩ := exists_generic_profile m S
  refine ⟨g, f, hf, h0, fun s hs hs' => (isMinimalProfile_iff hs S g).2 (h s hs'), ?_⟩
  refine almostAllSignals_of_analytic hf h0 fun s hs c hc => (isMinimalProfile_iff hs S g).2 ?_
  intro k hk
  have hd : dwell (fun j => s j - c) = dwell s := by
    funext j
    simp [dwell]
  rw [← h (fun j => s j - c) hc k hk, hd]

/-- The second alternative: no minimal realization has the dimensions of the reduction, and some
realization has a smaller total dimension. -/
theorem second_case_smaller {p q m : ℕ} {n : ℕ → ℕ} {S : System n p q} {s : ℕ → ℝ}
    (h : ¬ IsMinimalProfile m s S (S.uniformDim m)) :
    ∃ (n' : ℕ → ℕ) (S' : System n' p q), SameIO m s S S' ∧
      ∑ k ∈ Finset.range (m + 1), n' k < ∑ k ∈ Finset.range (m + 1), S.uniformDim m k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S₀, h₀⟩ := S.exists_uniform_realization m
  refine h ⟨⟨_, S₀, h₀ s, fun k _ => ?_⟩, hcon⟩
  simp

/-- A system, a signal and its vectors of dwell times and switching times as in the statement. -/
theorem signal_witness : ∃ (p q m : ℕ) (n : ℕ → ℕ) (_ : System n p q) (s : ℕ → ℝ)
    (_ : ∀ k ≤ m, s k < s (k + 1)) (τ : Fin (m + 1) → ℝ) (_ : HasDwell s τ) (t₀ t₁ : ℝ)
    (σ : Fin m → ℝ) (_ : HasTimes t₀ t₁ s σ) (k : ℕ) (_ : k ≤ m), True :=
  ⟨1, 1, 2, fun _ => 3, example19, fun k => k, fun k _ => by simp, fun k => dwell (fun k => k) k,
    fun _ => rfl, _, _, fun j => ((j + 1 : ℕ) : ℝ), ⟨rfl, fun _ => rfl, rfl⟩, 0, by omega, trivial⟩

/-- The data of the statement. -/
theorem statement_witness : ∃ (p q _ : ℕ) (n : ℕ → ℕ) (_ : System n p q), True :=
  ⟨1, 1, 2, fun _ => 3, example19, trivial⟩

end Cases

end SwitchedGeneric
