import Mathlib

set_option autoImplicit false

/-!
# Autonomous differential equations with a dissipated proper function

Uniqueness forwards, global existence on `[0, ∞)`, and vanishing of solutions of linear
differential inequalities.
-/

namespace NuclearBiasDimension

open Filter Topology Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two solutions on `[0, T]` with the same initial value agree. -/
theorem ode_unique [FiniteDimensional ℝ E] {G : E → E} (hG : ContDiff ℝ 1 G) {T : ℝ}
    {x z : ℝ → E} (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (G (x t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (G (z t)) (Icc 0 T) t) (h0 : x 0 = z 0) :
    EqOn x z (Icc 0 T) := by
  have hcx : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hcz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hcx).isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hcz).isBounded.subset_closedBall 0
  set R := max R₁ R₂
  have hmx : ∀ t ∈ Icc 0 T, x t ∈ closedBall (0 : E) R := fun t ht =>
    closedBall_subset_closedBall (le_max_left _ _) (hR₁ (mem_image_of_mem _ ht))
  have hmz : ∀ t ∈ Icc 0 T, z t ∈ closedBall (0 : E) R := fun t ht =>
    closedBall_subset_closedBall (le_max_right _ _) (hR₂ (mem_image_of_mem _ ht))
  have hL : ∃ K, LipschitzOnWith K G (closedBall (0 : E) R) :=
    hG.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := hL
  have hr : ∀ w : ℝ → E, (∀ t ∈ Icc 0 T, HasDerivWithinAt w (G (w t)) (Icc 0 T) t) →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt w (G (w t)) (Ici t) t := fun w hw t ht =>
    (hw t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) hcx (hr x hx) (fun t ht => hmx t ⟨ht.1, ht.2.le⟩) hcz (hr z hz)
    (fun t ht => hmz t ⟨ht.1, ht.2.le⟩) h0

/-- Two solutions on `[0, ∞)` with the same initial value agree. -/
theorem ode_unique_Ici [FiniteDimensional ℝ E] {G : E → E} (hG : ContDiff ℝ 1 G)
    {x z : ℝ → E} (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (G (x t)) (Ici 0) t)
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (G (z t)) (Ici 0) t) (h0 : x 0 = z 0) (t : ℝ)
    (ht : 0 ≤ t) : x t = z t :=
  ode_unique hG (T := t) (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self)
    (fun s hs => (hz s hs.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

/-- A function with derivative at most `c` on `[0, T]` is at most its initial value plus `c t`. -/
theorem le_add_of_deriv_le {h h' : ℝ → ℝ} {T c : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (h' t) (Icc 0 T) t) (hc : ∀ t ∈ Icc 0 T, h' t ≤ c) :
    ∀ t ∈ Icc 0 T, h t ≤ h 0 + c * t := by
  refine image_le_of_deriv_right_le_deriv_boundary (B := fun t => h 0 + c * t) (B' := fun _ => c)
    (f' := h') (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) (by simp)
    (by fun_prop) (fun t ht => ?_) (fun t ht => hc t ⟨ht.1, ht.2.le⟩)
  · exact (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · simpa using (((hasDerivAt_id t).const_mul c).const_add (h 0)).hasDerivWithinAt

/-- Existence on `[0, T]` when a proper function grows at most linearly along the field. -/
theorem ode_exists_Icc [FiniteDimensional ℝ E] {G : E → E} (hG : ContDiff ℝ 1 G) {H : E → ℝ}
    {D : E → E → ℝ} (hD : ∀ x (r : ℝ) v, D x (r • v) = r * D x v)
    (hH : ∀ (x : ℝ → E) (x' : E) (s : Set ℝ) (t : ℝ), HasDerivWithinAt x x' s t →
      HasDerivWithinAt (fun r => H (x r)) (D (x t) x') s t)
    (hp : ∀ C, ∃ R, ∀ x, H x ≤ C → ‖x‖ ≤ R) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ x, D x (G x) ≤ c) (x₀ : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (G (x t)) (Icc 0 T) t := by
  obtain ⟨R, hR⟩ := hp (H x₀ + c * T)
  have hR1 : 0 < |R| + 1 := by positivity
  let φ : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, hR1, by linarith⟩
  have hφ : ContDiff ℝ 1 (fun x => φ x • G x) := (φ.contDiff (n := 1)).smul hG
  have hs : HasCompactSupport (fun x => φ x • G x) := φ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuous hφ.continuous
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hpl : IsPicardLindelof (fun _ : ℝ => fun x => φ x • G x) (tmin := 0) (tmax := T)
      ⟨0, le_rfl, hT⟩ x₀ (⟨L * T, by positivity⟩) 0 ⟨L, hL0⟩ K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hL x
      mul_max_le := by
        simp only [sub_zero, max_eq_left hT, NNReal.coe_zero]
        exact le_rfl }
  obtain ⟨x, hx0, hx⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hx0
  refine ⟨x, hx0, fun t ht => ?_⟩
  have hHx := le_add_of_deriv_le (h := fun s => H (x s)) (c := c) (fun s hs =>
    hH x _ _ s (hx s hs)) (fun s _ => by
      rw [hD]
      have h0 := φ.nonneg (x := x s)
      have h1 := φ.le_one (x := x s)
      nlinarith [hd (x s), mul_le_mul_of_nonneg_left (hd (x s)) h0]) t ht
  have h2 : ‖x t‖ ≤ R := hR _ <| by
    have h3 : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 hc
    simp only [hx0] at hHx
    linarith
  have h1 : φ (x t) = 1 := φ.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff]
    exact h2.trans ((le_abs_self R).trans (by simp [φ]))
  simpa [h1] using hx t ht

/-- Existence on `[0, ∞)` when a proper function grows at most linearly along the field. -/
theorem ode_exists [FiniteDimensional ℝ E] {G : E → E} (hG : ContDiff ℝ 1 G) {H : E → ℝ}
    {D : E → E → ℝ} (hD : ∀ x (r : ℝ) v, D x (r • v) = r * D x v)
    (hH : ∀ (x : ℝ → E) (x' : E) (s : Set ℝ) (t : ℝ), HasDerivWithinAt x x' s t →
      HasDerivWithinAt (fun r => H (x r)) (D (x t) x') s t)
    (hp : ∀ C, ∃ R, ∀ x, H x ≤ C → ‖x‖ ≤ R) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ x, D x (G x) ≤ c) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (G (x t)) (Ici 0) t := by
  choose x hx0 hx using fun N : ℕ => ode_exists_Icc hG hD hH hp hc hd x₀ (T := N) (by positivity)
  have key : ∀ N N' : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ N → t ≤ N' → x N t = x N' t := fun N N' t h0 h h' =>
    ode_unique hG (T := t)
      (fun s hs => (hx N s ⟨hs.1, hs.2.trans h⟩).mono (Icc_subset_Icc_right h))
      (fun s hs => (hx N' s ⟨hs.1, hs.2.trans h'⟩).mono (Icc_subset_Icc_right h'))
      (by rw [hx0, hx0]) ⟨h0, le_rfl⟩
  refine ⟨fun t => x ⌈t⌉₊ t, by simpa using hx0 0, fun t ht => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have h1 : x ⌈t⌉₊ t = x N t := key _ _ t ht (Nat.le_ceil t) hN.le
  have h2 : HasDerivWithinAt (x N) (G (x N t)) (Ici 0) t :=
    (hx N t ⟨ht, hN.le⟩).mono_of_mem_nhdsWithin <| by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds hN)
  simp only [h1]
  refine h2.congr_of_eventuallyEq ?_ h1
  filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hN)] with s hs
  exact key _ _ s hs.1 (Nat.le_ceil s) hs.2.le

/-- A solution of a linear differential inequality that vanishes at the left end vanishes. -/
theorem zero_right {z z' : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (hc : ContinuousOn z (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivAt z (z' t) t) (hK : ∀ t ∈ Ico a b, ‖z' t‖ ≤ K * ‖z t‖)
    (h0 : z a = 0) : z b = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc
    (fun t ht => (hd t ht).hasDerivWithinAt) h0 hK b ⟨hab, le_rfl⟩

/-- A solution of a linear differential inequality that vanishes at the right end vanishes. -/
theorem zero_left {z z' : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (hc : ContinuousOn z (Icc a b))
    (hd : ∀ t ∈ Ioc a b, HasDerivAt z (z' t) t) (hK : ∀ t ∈ Ioc a b, ‖z' t‖ ≤ K * ‖z t‖)
    (h0 : z b = 0) : z a = 0 := by
  have h := zero_right (z := fun s => z (-s)) (z' := fun s => -z' (-s)) (a := -b) (b := -a)
    (K := K) (by linarith) (hc.comp continuousOn_neg fun s hs => ⟨by linarith [hs.2],
      by linarith [hs.1]⟩) (fun s hs => ?_) (fun s hs => ?_) (by simpa using h0)
  · simpa using h
  · have h1 := hd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [Function.comp_def] using h1.scomp s (hasDerivAt_neg s)
  · simpa using hK (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- On the whole line a solution of a linear differential inequality vanishing once vanishes. -/
theorem zero_line {z z' : ℝ → E} {K : ℝ → ℝ} (hd : ∀ t, HasDerivAt z (z' t) t)
    (hKc : Continuous K) (hK : ∀ t, ‖z' t‖ ≤ K t * ‖z t‖) {t₀ : ℝ} (h0 : z t₀ = 0) (t : ℝ) :
    z t = 0 := by
  have hc : Continuous z := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hb : ∀ a b : ℝ, ∃ C, ∀ s ∈ Icc a b, K s ≤ C := fun a b => by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image (s := Icc a b) hKc).bddAbove
    exact ⟨C, fun s hs => hC (mem_image_of_mem _ hs)⟩
  rcases le_total t₀ t with h | h
  · obtain ⟨C, hC⟩ := hb t₀ t
    exact zero_right h hc.continuousOn (fun s _ => hd s) (fun s hs => (hK s).trans
      (mul_le_mul_of_nonneg_right (hC s ⟨hs.1, hs.2.le⟩) (norm_nonneg _))) h0
  · obtain ⟨C, hC⟩ := hb t t₀
    exact zero_left h hc.continuousOn (fun s _ => hd s) (fun s hs => (hK s).trans
      (mul_le_mul_of_nonneg_right (hC s ⟨hs.1.le, hs.2⟩) (norm_nonneg _))) h0

end NuclearBiasDimension
