import SwitchedMinimal.Main

/-!
# Checks of the definitions, degenerate cases and Example 19 of Hossain and Trenn
-/

set_option autoImplicit false

namespace SwitchedMinimal

open NormedSpace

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
theorem sameIO_refl (m : ℕ) (s : ℕ → ℝ) : SameIO m s S S := fun _ _ _ _ _ _ => rfl

/-- The relation of the minimal dimension with the given one. -/
theorem minDim_le_finrank {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1)) {k : ℕ}
    (hk : k ≤ m) : S.minDim (dwell s) m k ≤ Module.finrank ℝ (X k) :=
  S.minDim_le S hs (S.sameIO_refl m s) hk

omit [∀ k, FiniteDimensional ℝ (X k)] in
/-- A single mode: the classical dimension `dim R - dim (R ∩ U)`. -/
theorem minDim_single (τ : ℕ → ℝ) : S.minDim τ 0 0 =
    Module.finrank ℝ ↥(S.localReach 0) -
      Module.finrank ℝ ↥(S.localReach 0 ⊓ S.localUnobs 0) := by
  have hr : reach (S.A 0) ⊥ = ⊥ := by
    rw [eq_bot_iff]
    refine reach_le.2 fun x hx j => ?_
    rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
    exact zero_mem _
  have hW : S.silent τ 0 0 = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => mem_unobs.2 fun j => by simp [exitSpace]
  have hZ : S.entrySpace τ 0 = ⊥ := rfl
  have hN : S.exitSpace τ 0 0 = ⊤ := if_neg (lt_irrefl 0)
  rw [minDim, correction, extReach, hW, hZ, hr, hN, sup_bot_eq, inf_top_eq, sup_top_eq, sup_top_eq]
  omega

/-- A system without inputs: all dimensions are zero. -/
theorem minDim_of_input_zero {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1))
    (hB : ∀ k, S.B k = 0) {k : ℕ} (hk : k ≤ m) : S.minDim (dwell s) m k = 0 := by
  have he : ∀ (u : ℝ → V) k, S.entry s u k = 0 := by
    intro u k
    induction k with
    | zero => rfl
    | succ k ih => simp [entry, flow, hB, ih]
  let S₀ : Switched (fun _ => Fin 0 → ℝ) V Y := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  have := S.minDim_le S₀ hs (fun u _ k _ t _ => by
    simp [output, flow, he, hB, S₀]) hk
  simpa using this

/-- A system without outputs: all dimensions are zero. -/
theorem minDim_of_output_zero {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1))
    (hC : ∀ k, S.C k = 0) {k : ℕ} (hk : k ≤ m) : S.minDim (dwell s) m k = 0 := by
  let S₀ : Switched (fun _ => Fin 0 → ℝ) V Y := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  have := S.minDim_le S₀ hs (fun u _ k _ t _ => by simp [output, hC, S₀]) hk
  simpa using this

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

/-! ### Satisfiability of the hypotheses -/

section Witness

/-- Example 19 with the signal `s k = k` and the realization of `main`. -/
theorem statement_witness : ∃ (p q m : ℕ) (n : ℕ → ℕ) (S : System n p q) (s : ℕ → ℝ)
    (_ : ∀ k ≤ m, s k < s (k + 1)),
    (∃ (n' : ℕ → ℕ) (S' : System n' p q) (_ : SameIO m s S S') (k : ℕ) (_ : k ≤ m), True) ∧
    (∃ (n' : ℕ → ℕ) (S' : System n' p q) (_ : SameIO m s S S')
      (_ : ∀ (n'' : ℕ → ℕ) (S'' : System n'' p q), SameIO m s S S'' →
        ∑ k ∈ Finset.range (m + 1), n' k ≤ ∑ k ∈ Finset.range (m + 1), n'' k)
      (k : ℕ) (_ : k ≤ m), True) := by
  have hs : ∀ k ≤ 2, (fun k : ℕ => (k : ℝ)) k < (fun k : ℕ => (k : ℝ)) (k + 1) := fun k _ => by
    simp
  obtain ⟨hlow, ⟨n', S', h, hn⟩, -⟩ := main 1 1 2 (fun _ => 3) example19 (fun k => (k : ℝ)) hs
  refine ⟨1, 1, 2, fun _ => 3, example19, fun k => (k : ℝ), hs, ⟨n', S', h, 0, by omega, trivial⟩,
    n', S', h, fun n'' S'' h'' => Finset.sum_le_sum fun k hk => ?_, 0, by omega, trivial⟩
  have hk' : k ≤ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [hn k hk']
  exact hlow n'' S'' h'' k hk'

/-- Example 19 with the box `(1, 2)³` and the realization of `uniform_main`. -/
theorem uniform_witness : ∃ (p q m : ℕ) (n : ℕ → ℕ) (S : System n p q),
    ∃ (t₀ : ℝ) (α β : ℕ → ℝ) (_ : ∀ k ≤ m, 0 ≤ α k ∧ α k < β k) (n' : ℕ → ℕ)
      (S' : System n' p q)
      (_ : ∀ s : ℕ → ℝ, s 0 = t₀ → (∀ k ≤ m, dwell s k ∈ Set.Ioo (α k) (β k)) → SameIO m s S S')
      (k : ℕ) (_ : k ≤ m), True := by
  obtain ⟨-, n', S', h, -⟩ := uniform_main 1 1 2 (fun _ => 3) example19
  refine ⟨1, 1, 2, fun _ => 3, example19, 0, fun _ => 1, fun _ => 2, fun _ _ => by norm_num, n', S',
    fun s _ hs => h s fun k hk => ?_, 0, by omega, trivial⟩
  have h1 := (hs k hk).1
  rw [dwell] at h1
  linarith

end Witness

end SwitchedMinimal
