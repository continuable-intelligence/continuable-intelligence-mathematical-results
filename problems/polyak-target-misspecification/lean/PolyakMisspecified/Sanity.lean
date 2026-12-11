import PolyakMisspecified.Statement

set_option autoImplicit false

/-!
# Sanity checks for the definitions

Models that show that the class and the orbits are not empty, that the definitions exclude what
they should exclude, and that the stopping rule at minimizers cannot be dropped.
-/

namespace PolyakMisspecified

open Filter
open scoped RealInnerProductSpace

universe u

section General

variable {E : Type u}

theorem mem_minimizers {f : E → ℝ} {x : E} : x ∈ minimizers f ↔ ∀ y, f x ≤ f y := by
  simp [minimizers, isMinOn_iff]

/-- The minimal value is the value at any minimizer. -/
theorem minValue_eq {f : E → ℝ} {x : E} (hx : x ∈ minimizers f) : minValue f = f x := by
  have h := mem_minimizers.1 hx
  have : Nonempty E := ⟨x⟩
  exact le_antisymm (ciInf_le ⟨f x, by rintro _ ⟨y, rfl⟩; exact h y⟩ x) (le_ciInf h)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zero is a subgradient exactly at the minimizers. -/
theorem isSubgradientAt_zero_iff {f : E → ℝ} {x : E} :
    IsSubgradientAt f x 0 ↔ x ∈ minimizers f := by
  simp [IsSubgradientAt, mem_minimizers]

/-- The division in a step outside the minimizers is never a division by zero. -/
theorem IsSubgradientAt.ne_zero {f : E → ℝ} {x g : E} (hg : IsSubgradientAt f x g)
    (hx : x ∉ minimizers f) : g ≠ 0 := by
  rintro rfl
  exact hx (isSubgradientAt_zero_iff.1 hg)

/-- An orbit that starts at a minimizer is constant. -/
theorem isPolyakOrbit_const {f : E → ℝ} {x : E} (hx : x ∈ minimizers f) (δ : ℝ) :
    IsPolyakOrbit f δ (fun _ => x) := fun _ => Or.inl ⟨hx, rfl⟩

end General

section NormModel

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem minimizers_norm {s : ℝ} (hs : 0 < s) : minimizers (fun x : E => s * ‖x‖) = {0} := by
  ext x
  rw [mem_minimizers, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
  · rintro rfl y
    simp only [norm_zero, mul_zero]
    positivity

omit [InnerProductSpace ℝ E] in
theorem minValue_norm {s : ℝ} (hs : 0 < s) : minValue (fun x : E => s * ‖x‖) = 0 := by
  rw [minValue_eq (x := (0 : E)) (by rw [minimizers_norm hs]; rfl)]
  simp

omit [InnerProductSpace ℝ E] in
theorem distMin_norm {s : ℝ} (hs : 0 < s) (x : E) : distMin (fun x : E => s * ‖x‖) x = ‖x‖ := by
  rw [distMin, minimizers_norm hs, Metric.infDist_singleton, dist_zero_right]

/-- The class is inhabited for all `0 < s ≤ G` in every space. -/
theorem sharpLipschitz_norm {s G : ℝ} (hs : 0 < s) (hG : s ≤ G) :
    SharpLipschitz s G (fun x : E => s * ‖x‖) where
  convex := (convexOn_norm convex_univ).smul hs.le
  lipschitz := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
    have h1 := abs_norm_sub_norm_le x y
    rw [dist_eq_norm]
    exact mul_le_mul hG h1 (abs_nonneg _) (hs.le.trans hG)
  nonempty := ⟨0, by rw [minimizers_norm hs]; rfl⟩
  sharp x := by rw [distMin_norm hs, minValue_norm hs, sub_zero]

/-- The radial subgradient of the norm. -/
theorem isSubgradientAt_norm {s : ℝ} (hs : 0 < s) {x e : E} (he : ‖e‖ = 1) (hx : x = ‖x‖ • e) :
    IsSubgradientAt (fun x : E => s * ‖x‖) x (s • e) := by
  intro y
  have hxe : ⟪e, x⟫ = ‖x‖ := by
    rw [hx, inner_smul_right, real_inner_self_eq_norm_sq, he, norm_smul, he]; simp
  have hy : ⟪e, y⟫ ≤ ‖y‖ := by simpa [he] using real_inner_le_norm e y
  rw [inner_smul_left, inner_sub_right, hxe]
  simp only [conj_trivial]
  nlinarith

/-- Two-cycle: with `f = s ‖x‖` the orbit from `(δ / s) e` alternates between `± (δ / s) e`, it
never meets the minimizer, and its distance is constantly `δ / s`. -/
theorem norm_two_cycle {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {e : E} (he : ‖e‖ = 1) :
    ∃ x : ℕ → E, IsPolyakOrbit (fun x : E => s * ‖x‖) δ x ∧
      (∀ k, x k ∉ minimizers (fun x : E => s * ‖x‖)) ∧
      ∀ k, distMin (fun x : E => s * ‖x‖) (x k) = δ / s := by
  have hρ : 0 < δ / s := div_pos hδ hs
  have hn : ∀ k : ℕ, ‖((-1 : ℝ) ^ k * (δ / s)) • e‖ = δ / s := fun k => by
    rw [norm_smul, he, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg hρ.le]
  have hnot : ∀ k : ℕ, ((-1 : ℝ) ^ k * (δ / s)) • e ∉ minimizers (fun x : E => s * ‖x‖) :=
    fun k h => by
      rw [minimizers_norm hs, Set.mem_singleton_iff] at h
      have := hn k
      rw [h, norm_zero] at this
      exact hρ.ne this
  refine ⟨fun k => ((-1 : ℝ) ^ k * (δ / s)) • e, fun k => Or.inr ⟨hnot k, ?_⟩, hnot,
    fun k => by rw [distMin_norm hs, hn]⟩
  refine ⟨s • ((-1 : ℝ) ^ k • e), isSubgradientAt_norm hs ?_ ?_, ?_⟩
  · rw [norm_smul, he, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  · rw [hn, smul_smul, mul_comm]
  · have h1 : ‖s • ((-1 : ℝ) ^ k • e)‖ = s := by
      rw [norm_smul, norm_smul, he, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one,
        Real.norm_of_nonneg hs.le]
    beta_reduce
    rw [h1, hn, minValue_norm hs, smul_smul, smul_smul, ← sub_smul]
    congr 1
    field_simp
    ring

end NormModel

/-- The hypotheses of the upper bound hold jointly, with `δ > 0` and an orbit that moves. -/
theorem upper_hypotheses_satisfiable :
    ∃ (s G δ : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ), 0 < s ∧ s ≤ G ∧ 0 < δ ∧ SharpLipschitz s G f ∧
      IsPolyakOrbit f δ x ∧ (∀ k, x k ∉ minimizers f) ∧ ∀ k, distMin f (x k) = δ / s := by
  obtain ⟨x, h1, h2, h3⟩ := norm_two_cycle (E := ℝ) (s := 1) (δ := 1) one_pos one_pos
    (e := 1) (by simp)
  exact ⟨1, 1, 1, _, x, one_pos, le_rfl, one_pos, sharpLipschitz_norm one_pos le_rfl, h1, h2, h3⟩

/-- The class excludes functions without a minimizer. -/
theorem not_sharpLipschitz_id (s G : ℝ) : ¬ SharpLipschitz s G (fun t : ℝ => t) := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty
  have := mem_minimizers.1 hx (x - 1)
  linarith

/-- The class excludes minima that are not sharp. -/
theorem not_isSharp_sq {s : ℝ} (hs : 0 < s) : ¬ IsSharp s (fun t : ℝ => t ^ 2) := by
  have hm : minimizers (fun t : ℝ => t ^ 2) = {0} := by
    ext x
    rw [mem_minimizers, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := h 0
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h0) (sq_nonneg x))
    · rintro rfl y
      simpa using sq_nonneg y
  intro h
  have h1 := h (s / 2)
  rw [distMin, hm, Metric.infDist_singleton,
    minValue_eq (x := (0 : ℝ)) (by rw [hm]; rfl), Real.dist_eq, sub_zero,
    abs_of_pos (by positivity)] at h1
  nlinarith [mul_pos hs hs]

/-! ### The rule at minimizers cannot be dropped -/

/-- `s` times the distance to the interval `[-r, 0]`. -/
noncomputable def intervalModel (s r t : ℝ) : ℝ := s * max (max t (-r - t)) 0

theorem intervalModel_nonneg {s r : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ intervalModel s r t :=
  mul_nonneg hs.le (le_max_right _ _)

theorem minimizers_intervalModel {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    minimizers (intervalModel s r) = Set.Icc (-r) 0 := by
  ext t
  rw [mem_minimizers, Set.mem_Icc]
  have h0 : intervalModel s r 0 = 0 := by
    simp [intervalModel, hr.le]
  constructor
  · intro h
    have h1 : intervalModel s r t ≤ 0 := h0 ▸ h 0
    have h2 : max (max t (-r - t)) 0 ≤ 0 := by
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos hs (not_le.1 hc)))
    have h3 := (le_max_left _ _).trans h2
    have h4 := (le_max_left t (-r - t)).trans h3
    have h5 := (le_max_right t (-r - t)).trans h3
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ y
    have : intervalModel s r t = 0 := by
      rw [intervalModel, max_eq_right (max_le h2 (by linarith)), mul_zero]
    rw [this]
    exact intervalModel_nonneg hs y

theorem minValue_intervalModel {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    minValue (intervalModel s r) = 0 := by
  rw [minValue_eq (x := (0 : ℝ))
    (by rw [minimizers_intervalModel hs hr]; exact ⟨by linarith, le_rfl⟩)]
  simp [intervalModel, hr.le]

theorem distMin_intervalModel_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (t : ℝ) :
    distMin (intervalModel s r) t ≤ max (max t (-r - t)) 0 := by
  rw [distMin, minimizers_intervalModel hs hr]
  rcases le_total t 0 with h0 | h0
  · rcases le_total (-r) t with h1 | h1
    · rw [Metric.infDist_zero_of_mem (Set.mem_Icc.2 ⟨h1, h0⟩)]
      exact le_max_right _ _
    · refine
        (Metric.infDist_le_dist_of_mem (y := -r) (Set.mem_Icc.2 ⟨le_rfl, by linarith⟩)).trans ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      exact le_max_of_le_left (le_max_of_le_right (by linarith))
  · refine (Metric.infDist_le_dist_of_mem (y := 0) (Set.mem_Icc.2 ⟨by linarith, le_rfl⟩)).trans ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact le_max_of_le_left (le_max_left _ _)

theorem distMin_intervalModel_of_nonneg {s r t : ℝ} (hs : 0 < s) (hr : 0 < r) (ht : 0 ≤ t) :
    distMin (intervalModel s r) t = t := by
  refine le_antisymm ?_ ?_
  · refine (distMin_intervalModel_le hs hr t).trans (max_le (max_le le_rfl (by linarith)) ht)
  · rw [distMin, minimizers_intervalModel hs hr,
      Metric.le_infDist (Set.nonempty_Icc.2 (by linarith))]
    rintro y ⟨-, hy⟩
    rw [Real.dist_eq]
    exact (by linarith : t ≤ t - y).trans (le_abs_self _)

theorem sharpLipschitz_intervalModel {s G r : ℝ} (hs : 0 < s) (hG : s ≤ G) (hr : 0 < r) :
    SharpLipschitz s G (intervalModel s r) where
  convex := by
    have h1 : ConvexOn ℝ Set.univ (fun t : ℝ => t) := convexOn_id convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun t : ℝ => -r - t) :=
      (convexOn_const (-r) convex_univ).sub (concaveOn_id convex_univ)
    exact ((h1.sup h2).sup (convexOn_const 0 convex_univ)).smul hs.le
  lipschitz := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, intervalModel, intervalModel, ← mul_sub, abs_mul,
      abs_of_pos hs]
    refine mul_le_mul hG ?_ (abs_nonneg _) (hs.le.trans hG)
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    refine max_le le_rfl (le_of_eq ?_)
    rw [show -r - x - (-r - y) = -(x - y) by ring, abs_neg]
  nonempty := ⟨0, by rw [minimizers_intervalModel hs hr]; exact ⟨by linarith, le_rfl⟩⟩
  sharp t := by
    rw [minValue_intervalModel hs hr, sub_zero]
    exact mul_le_mul_of_nonneg_left (distMin_intervalModel_le hs hr t) hs.le

/-- Without the stopping rule there is no radius at all. For all `0 < s ≤ G`, `δ > 0` and `R > 0`
some function of the class has a sequence in which **every** step is the Polyak step with a nonzero
subgradient, also at the minimizer it visits, and whose distance is `R` at every even index. -/
theorem no_radius_without_stopping {s G δ R : ℝ} (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ)
    (hR : 0 < R) :
    ∃ (f : ℝ → ℝ) (x g : ℕ → ℝ), SharpLipschitz s G f ∧
      (∀ k, g k ≠ 0 ∧ IsSubgradientAt f (x k) (g k) ∧
        x (k + 1) = x k - ((f (x k) - (minValue f - δ)) / ‖g k‖ ^ 2) • g k) ∧
      (∀ k, distMin f (x (2 * k)) = R) ∧ ∀ k, x (2 * k + 1) ∈ minimizers f := by
  have hr : 0 < δ / s := div_pos hδ hs
  set r := δ / s with hrdef
  have hδr : δ = s * r := by rw [hrdef]; field_simp
  have hRr : 0 < R + r := by linarith
  have hε : δ / (R + r) ≤ s := by
    rw [div_le_iff₀ hRr, hδr]; nlinarith
  have hε0 : 0 < δ / (R + r) := div_pos hδ hRr
  have hfR : intervalModel s r R = s * R := by
    rw [intervalModel, max_eq_left (b := -r - R) (by linarith), max_eq_left hR.le]
  have hfr : intervalModel s r (-r) = 0 := by simp [intervalModel, hr.le]
  have hm := minValue_intervalModel hs hr
  refine ⟨intervalModel s r, fun k => if Even k then R else -r,
    fun k => if Even k then s else -(δ / (R + r)), sharpLipschitz_intervalModel hs hG hr,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, hk1, if_true, if_false]
      refine ⟨hs.ne', fun y => ?_, ?_⟩
      · rw [hfR]
        have h1 : s * y ≤ intervalModel s r y :=
          mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hs.le
        have h2 : ⟪s, y - R⟫ = s * (y - R) := by simp [mul_comm]
        rw [h2]; linarith
      · rw [hfR, hm, Real.norm_of_nonneg hs.le, smul_eq_mul, hδr]
        field_simp
        ring
    · have hk0 : ¬ Even k := Nat.not_even_iff_odd.2 hk
      have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk0
      simp only [hk0, hk1, if_true, if_false]
      refine ⟨neg_ne_zero.2 hε0.ne', fun y => ?_, ?_⟩
      · rw [hfr]
        have h2 : ⟪-(δ / (R + r)), y - -r⟫ = δ / (R + r) * (-r - y) := by
          simp; ring
        rw [h2, zero_add]
        rcases le_total (-r - y) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos hε0.le h).trans (intervalModel_nonneg hs y)
        · exact mul_le_mul hε ((le_max_right _ _).trans (le_max_left _ _)) h hs.le
      · rw [hfr, hm, norm_neg, Real.norm_of_nonneg hε0.le, smul_eq_mul]
        field_simp
        ring
  · simp only [even_two_mul, if_true]
    exact distMin_intervalModel_of_nonneg hs hr hR.le
  · have : ¬ Even (2 * k + 1) := by simp
    simp only [this, if_false]
    rw [minimizers_intervalModel hs hr]
    exact ⟨le_rfl, by linarith⟩

end PolyakMisspecified
