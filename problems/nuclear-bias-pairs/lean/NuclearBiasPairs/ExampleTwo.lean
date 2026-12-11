import NuclearBiasPairs.CounterTools
import NuclearBiasPairs.GradLimit

set_option autoImplicit false

/-!
# Two measurements in dimension three

The flows from `α • 1` select the rank one matrix `E` of trace `5/6`; there is a solution of trace
`3/4`.
-/

namespace NuclearBiasPairs.ExampleTwo

open Filter Topology Set Matrix

/-- The measurement matrices. -/
noncomputable def A : Fin 2 → Mat 3 :=
  ![!![1, 0, 0; 0, 2, 0; 0, 0, 0], !![0, 1 / 4, 0; 1 / 4, 1, 0; 0, 0, -2]]

/-- The measured values. -/
def y : Fin 2 → ℝ := ![1, 0]

/-- `√(1/6)`. -/
noncomputable def k : ℝ := √(1 / 6)

theorem k_sq : k ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)

theorem k_pos : 0 < k := Real.sqrt_pos.2 (by norm_num)

/-- The limit of the gradient flows is `z zᵀ`. -/
noncomputable def z : Fin 3 → ℝ := ![-2 * k, k, 0]

/-- A solution of smaller trace. -/
noncomputable def Z : Mat 3 := diagonal ![0, 1 / 2, 1 / 4]

theorem A_isSymm (i : Fin 2) : (A i).IsSymm := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [A]

theorem observe_apply (X : Mat 3) : observe A X = ![X 0 0 + 2 * X 1 1,
    (X 0 1 + X 1 0) / 4 + X 1 1 - 2 * X 2 2] := by
  ext i
  fin_cases i
  · simp [observe, A, Matrix.trace, Fin.sum_univ_three, vecMul, dotProduct]
  · simp [observe, A, Matrix.trace, Fin.sum_univ_three, vecMul, dotProduct]
    ring

theorem observe_E : observe A (vecMulVec z z) = y := by
  have h := k_sq
  rw [observe_apply]
  ext i
  fin_cases i
  · simp [z, y, vecMulVec_apply]
    linear_combination 6 * h
  · simp [z, y, vecMulVec_apply]
    ring

theorem observe_Z : observe A Z = y := by
  rw [observe_apply]
  ext i
  have h00 : Z 0 0 = 0 := diagonal_apply_eq _ _
  have h11 : Z 1 1 = 1 / 2 := diagonal_apply_eq _ _
  have h22 : Z 2 2 = 1 / 4 := diagonal_apply_eq _ _
  have h01 : Z 0 1 = 0 := by simp [Z]
  have h10 : Z 1 0 = 0 := by simp [Z]
  rw [h00, h11, h22, h01, h10]
  fin_cases i <;> norm_num [y]

theorem posSemidef_E : (vecMulVec z z).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star z

theorem posSemidef_Z : Z.PosSemidef := by
  refine PosSemidef.diagonal fun i => ?_
  fin_cases i <;> simp

theorem trace_lt : Z.trace < (vecMulVec z z).trace := by
  have h := k_sq
  have h1 : Z.trace = 3 / 4 := by
    simp [Z, Matrix.trace, Fin.sum_univ_three]
    norm_num
  have h2 : (vecMulVec z z).trace = 5 / 6 := by
    rw [trace_vecMulVec]
    simp [z, dotProduct, Fin.sum_univ_three]
    linear_combination 5 * h
  rw [h1, h2]
  norm_num

/-! ## The force -/

theorem force_zero_eq : force A y 0 = !![1, 0, 0; 0, 2, 0; 0, 0, 0] := by
  rw [force, observe_apply, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, y]

theorem topEig : TopEig A y ![0, 1, 0] 2 1 where
  symm := A_isSymm
  unit := by simp [dotProduct, Fin.sum_univ_three]
  eig := by
    rw [force_zero_eq]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  gap := fun w hw => by
    have h1 : w 1 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hw
    have h2 : w ⬝ᵥ (force A y 0 *ᵥ w) = w 0 * w 0 + 2 * (w 1 * w 1) := by
      rw [force_zero_eq]
      simp [mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have h3 : w ⬝ᵥ w = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [h2, h3, h1]
    nlinarith [mul_self_nonneg (w 2)]
  lt := by norm_num
  pos := by norm_num

/-- The residuals of the planar rank one matrices. -/
def r1 (a b : ℝ) : ℝ := 1 - a ^ 2 - 2 * b ^ 2

/-- The second residual. -/
noncomputable def r2 (a b : ℝ) : ℝ := -(b * (b + a / 2))

theorem force_apply (a b : ℝ) : force A y (vecMulVec ![a, b, 0] ![a, b, 0]) =
    !![r1 a b, r2 a b / 4, 0; r2 a b / 4, 2 * r1 a b + r2 a b, 0; 0, 0, -2 * r2 a b] := by
  simp only [force, observe_apply, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, y, vecMulVec, r1, r2] <;> ring

/-! ## Block diagonal matrices -/

/-- The symmetry of the example. -/
def J : Mat 3 := diagonal ![1, 1, -1]

theorem J_mul_J : J * J = 1 := by
  rw [J, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

theorem J_conj (i : Fin 2) : J * A i * J = A (Equiv.refl (Fin 2) i) := by
  ext j k
  rw [J, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A]

/-- The matrices with the symmetry `J`. -/
def P : Set (Mat 3) := {X | J * X * J = X}

theorem isClosed_P : IsClosed P :=
  isClosed_eq ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    continuous_id

theorem flow_mem {α : ℝ} {X : ℝ → Mat 3} (hX : IsFlow A y (α • (1 : Mat 3)) X) {t : ℝ}
    (ht : 0 ≤ t) : X t ∈ P :=
  flow_conj_perm J_mul_J (Equiv.refl _) J_conj (fun _ => rfl)
    (by rw [Matrix.mul_smul, smul_mul, mul_one, J_mul_J]) hX ht

/-- The vectors whose square has the symmetry `J`. -/
theorem cases_P {x : Fin 3 → ℝ} (h : vecMulVec x x ∈ P) :
    x = ![x 0, x 1, 0] ∨ x = ![0, 0, x 2] := by
  have h' : J * vecMulVec x x * J = vecMulVec x x := h
  have e : ∀ i j, (![1, 1, -1] : Fin 3 → ℝ) i * (x i * x j) * (![1, 1, -1] : Fin 3 → ℝ) j =
      x i * x j := fun i j => by
    have h1 := congrFun (congrFun h' i) j
    rwa [J, mul_diagonal, diagonal_mul, vecMulVec_apply] at h1
  have e0 : x 0 * x 2 = 0 := by
    have h1 : -(x 0 * x 2) = x 0 * x 2 := by simpa using e 0 2
    linarith
  have e1 : x 1 * x 2 = 0 := by
    have h1 : -(x 1 * x 2) = x 1 * x 2 := by simpa using e 1 2
    linarith
  by_cases h2 : x 2 = 0
  · left
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  · right
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_right h2
    · exact (mul_eq_zero.1 e1).resolve_right h2
    · rfl

theorem vloss_plane (a b : ℝ) : vloss A y ![a, b, 0] = (r1 a b ^ 2 + r2 a b ^ 2) / 2 := by
  simp only [vloss, loss, observe_apply, Fin.sum_univ_two, vecMulVec_apply]
  simp [y, r1, r2]
  ring

theorem vloss_line (c : ℝ) : vloss A y ![0, 0, c] = (1 + 4 * c ^ 4) / 2 := by
  simp only [vloss, loss, observe_apply, Fin.sum_univ_two, vecMulVec_apply]
  simp [y]
  ring

theorem loss_zero : loss A y 0 = 1 / 2 := by
  simp only [loss, observe_apply, Fin.sum_univ_two]
  simp [y]

/-! ## The trajectories that leave the origin -/

/-- The planar system. -/
structure Plane (a b : ℝ → ℝ) : Prop where
  da : ∀ s, HasDerivAt a (r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s) s
  db : ∀ s, HasDerivAt b (r2 (a s) (b s) / 4 * a s +
    (2 * r1 (a s) (b s) + r2 (a s) (b s)) * b s) s
  b_pos : ∀ s ≤ 0, 0 < b s
  a_zero : Tendsto a atBot (𝓝 0)
  b_zero : Tendsto b atBot (𝓝 0)
  dir : Tendsto (fun s => a s / b s) atBot (𝓝 0)

/-- The trajectories start to the left. -/
theorem Plane.start {a b : ℝ → ℝ} (h : Plane a b) : ∃ S ≤ 0, ∀ s ≤ S, a s < 0 ∧
    0 < b s + a s / 2 ∧ 0 < r1 (a s) (b s) := by
  have hsm : ∀ᶠ s in atBot, (|a s / b s| < 1 / 8 ∧ |a s| < 1 / 10 ∧ |b s| < 1 / 10) ∧ s ≤ 0 := by
    have h1 : ∀ {f : ℝ → ℝ} {c : ℝ}, Tendsto f atBot (𝓝 0) → 0 < c → ∀ᶠ s in atBot, |f s| < c :=
      fun hf hc => by
        have h2 := hf.abs
        rw [abs_zero] at h2
        exact h2.eventually_lt_const hc
    exact ((h1 h.dir (by norm_num)).and ((h1 h.a_zero (by norm_num)).and
      (h1 h.b_zero (by norm_num)))).and (eventually_le_atBot 0)
  obtain ⟨S, hS⟩ := eventually_atBot.1 hsm
  have hS0 : S ≤ 0 := (hS S le_rfl).2
  have hb : ∀ s ≤ S, 0 < b s := fun s hs => h.b_pos s (hs.trans hS0)
  have hr : ∀ s ≤ S, 0 < r1 (a s) (b s) := fun s hs => by
    obtain ⟨⟨-, h1, h2⟩, -⟩ := hS s hs
    rw [abs_lt] at h1 h2
    rw [r1]
    nlinarith
  -- the ratio and its derivative
  have hd : ∀ s ≤ S, HasDerivAt (fun s => a s / b s)
      (((r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s) * b s - a s *
        (r2 (a s) (b s) / 4 * a s + (2 * r1 (a s) (b s) + r2 (a s) (b s)) * b s)) / b s ^ 2) s :=
    fun s hs => (h.da s).div (h.db s) (hb s hs).ne'
  have hneg : ∀ s ≤ S, 0 ≤ a s / b s →
      ((r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s) * b s - a s *
        (r2 (a s) (b s) / 4 * a s + (2 * r1 (a s) (b s) + r2 (a s) (b s)) * b s)) / b s ^ 2 < 0 :=
    fun s hs hq => by
      have hb' := hb s hs
      have hr' := hr s hs
      have ha : 0 ≤ a s := by
        have h1 := mul_nonneg hq hb'.le
        rwa [div_mul_cancel₀ _ hb'.ne'] at h1
      have hab : a s ≤ b s / 8 := by
        have h1 := (abs_lt.1 (hS s hs).1.1).2
        rw [div_lt_iff₀ hb'] at h1
        linarith
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      have h1 : 0 < b s * (b s + a s / 2) := by positivity
      have h2 : 0 < b s ^ 2 / 4 - a s * b s - a s ^ 2 / 4 := by nlinarith
      have h3 := mul_pos h1 h2
      have h4 : 0 ≤ r1 (a s) (b s) * (a s * b s) := by positivity
      have h5 : (r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s) * b s - a s *
          (r2 (a s) (b s) / 4 * a s + (2 * r1 (a s) (b s) + r2 (a s) (b s)) * b s) =
          -(r1 (a s) (b s) * (a s * b s)) -
            b s * (b s + a s / 2) * (b s ^ 2 / 4 - a s * b s - a s ^ 2 / 4) := by
        simp only [r2]
        ring
      rw [h5]
      linarith
  -- backwards the ratio does not fall below a nonnegative value
  have hback : ∀ s₁ ≤ S, 0 ≤ a s₁ / b s₁ → ∀ s ≤ s₁, a s₁ / b s₁ ≤ a s / b s :=
    fun s₁ hs₁ hq s hs => by
      have h1 := image_le_of_deriv_right_lt_deriv_boundary
        (f := fun t => -(a (s₁ - t) / b (s₁ - t))) (a := 0) (b := s₁ - s)
        (f' := fun t => ((r1 (a (s₁ - t)) (b (s₁ - t)) * a (s₁ - t) +
          r2 (a (s₁ - t)) (b (s₁ - t)) / 4 * b (s₁ - t)) * b (s₁ - t) - a (s₁ - t) *
          (r2 (a (s₁ - t)) (b (s₁ - t)) / 4 * a (s₁ - t) + (2 * r1 (a (s₁ - t)) (b (s₁ - t)) +
          r2 (a (s₁ - t)) (b (s₁ - t))) * b (s₁ - t))) / b (s₁ - t) ^ 2)
        (B := fun _ => -(a s₁ / b s₁)) (B' := fun _ => 0)
        (fun t ht => ?_) (fun t ht => ?_) (by simp) (fun t => hasDerivAt_const t _)
        (fun t ht heq => ?_) (x := s₁ - s) ⟨by linarith, le_rfl⟩
      · simp only [sub_sub_cancel] at h1
        linarith
      · have h2 := (hd (s₁ - t) (by linarith [ht.1])).scomp t ((hasDerivAt_id t).const_sub s₁)
        exact h2.neg.continuousAt.continuousWithinAt
      · have h2 := ((hd (s₁ - t) (by linarith [ht.1])).scomp t
          ((hasDerivAt_id t).const_sub s₁)).neg
        refine (h2.hasDerivWithinAt).congr_deriv ?_
        rw [neg_one_smul, neg_neg]
      · exact hneg (s₁ - t) (by linarith [ht.1]) (by linarith [neg_inj.1 heq])
  have hle : ∀ s₁ ≤ S, 0 ≤ a s₁ / b s₁ → a s₁ / b s₁ = 0 := fun s₁ hs₁ hq => by
    refine le_antisymm (ge_of_tendsto h.dir ?_) hq
    filter_upwards [eventually_le_atBot s₁] with s hs
    exact hback s₁ hs₁ hq s hs
  have hneg' : ∀ s ≤ S, a s / b s < 0 := fun s₀ hs₀ => by
    by_contra hcon
    have hq := not_lt.1 hcon
    have hz : ∀ s ≤ s₀, a s / b s = 0 := fun s hs =>
      hle s (hs.trans hs₀) (hq.trans (hback s₀ hs₀ hq s hs))
    have h1 : HasDerivAt (fun s => a s / b s) 0 (s₀ - 1) := by
      refine (hasDerivAt_const (s₀ - 1) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show s₀ - 1 < s₀ by linarith)] with s hs
      exact hz s (le_of_lt hs)
    have h2 := h1.unique (hd (s₀ - 1) (by linarith))
    have h3 := hneg (s₀ - 1) (by linarith) (hz _ (by linarith)).ge
    linarith
  refine ⟨S, hS0, fun s hs => ⟨?_, ?_, hr s hs⟩⟩
  · have h1 := hneg' s hs
    rw [div_lt_iff₀ (hb s hs), zero_mul] at h1
    exact h1
  · have h1 := (abs_lt.1 (hS s hs).1.1).1
    rw [lt_div_iff₀ (hb s hs)] at h1
    linarith [hb s hs]

/-- The trajectories stay in the region to the left. -/
theorem Plane.region {a b : ℝ → ℝ} (h : Plane a b) (s : ℝ) : a s < 0 ∧ 0 < b s + a s / 2 ∧
    0 < r1 (a s) (b s) := by
  obtain ⟨S, -, hS⟩ := h.start
  rcases le_total s S with hs | hs
  · exact hS s hs
  have key := pos_of_deriv_ge (ι := Fin 3) (S := S) (K := 8)
    (f := ![fun s => -a s, fun s => b s + a s / 2, fun s => r1 (a s) (b s)])
    (f' := ![fun s => -(r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s),
      fun s => r2 (a s) (b s) / 4 * a s + (2 * r1 (a s) (b s) + r2 (a s) (b s)) * b s +
        (r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s) / 2,
      fun s => -(2 * a s * (r1 (a s) (b s) * a s + r2 (a s) (b s) / 4 * b s)) -
        4 * b s * (r2 (a s) (b s) / 4 * a s + (2 * r1 (a s) (b s) + r2 (a s) (b s)) * b s)])
    (fun i t => ?_) (fun i => ?_) (fun t _ hnn i => ?_) hs
  · have h0 : 0 < -a s := key 0
    have h1 : 0 < b s + a s / 2 := key 1
    have h2 : 0 < r1 (a s) (b s) := key 2
    exact ⟨by linarith, h1, h2⟩
  · fin_cases i
    · exact (h.da t).neg
    · exact (h.db t).add ((h.da t).div_const 2)
    · have h1 := (((h.da t).mul (h.da t)).const_sub 1).sub (((h.db t).mul (h.db t)).const_mul 2)
      have h2 : (fun s => r1 (a s) (b s)) = fun s => 1 - (a * a) s - 2 * (b * b) s := by
        funext s
        rw [r1, Pi.mul_apply, Pi.mul_apply]
        ring
      change HasDerivAt (fun s => r1 (a s) (b s)) _ t
      rw [h2]
      refine h1.congr_deriv ?_
      change _ = -(2 * a t * (r1 (a t) (b t) * a t + r2 (a t) (b t) / 4 * b t)) -
        4 * b t * (r2 (a t) (b t) / 4 * a t + (2 * r1 (a t) (b t) + r2 (a t) (b t)) * b t)
      ring
  · obtain ⟨h1, h2, h3⟩ := hS S le_rfl
    fin_cases i
    · exact neg_pos.2 h1
    · exact h2
    · exact h3
  · have e0 : 0 ≤ -a t := hnn 0
    have e1 : 0 ≤ b t + a t / 2 := hnn 1
    have e2 : 0 ≤ r1 (a t) (b t) := hnn 2
    have hb : 0 ≤ b t := by linarith
    have e3 : a t ^ 2 + 2 * b t ^ 2 ≤ 1 := by
      rw [r1] at e2
      linarith
    set R := r1 (a t) (b t)
    set q := b t + a t / 2 with hq
    have hr2 : r2 (a t) (b t) = -(b t * q) := rfl
    fin_cases i
    · change -8 * -a t ≤ -(R * a t + r2 (a t) (b t) / 4 * b t)
      rw [hr2]
      have h1 : 0 ≤ R * -a t := mul_nonneg e2 e0
      have h2 : 0 ≤ b t * q * b t := by positivity
      linarith
    · change -8 * q ≤ r2 (a t) (b t) / 4 * a t + (2 * R + r2 (a t) (b t)) * b t +
        (R * a t + r2 (a t) (b t) / 4 * b t) / 2
      rw [hr2]
      have h1 : 0 ≤ R * (b t + q) := by positivity
      have h2 : b t * (9 / 8 * b t + a t / 4) ≤ 8 := by nlinarith [mul_nonneg hb e0]
      have h3 := mul_le_mul_of_nonneg_right h2 e1
      have h4 : -(b t * q) / 4 * a t + (2 * R + -(b t * q)) * b t +
          (R * a t + -(b t * q) / 4 * b t) / 2 =
          R * (b t + q) - b t * (9 / 8 * b t + a t / 4) * q := by
        rw [hq]
        ring
      rw [h4]
      linarith
    · change -8 * R ≤ -(2 * a t * (R * a t + r2 (a t) (b t) / 4 * b t)) -
        4 * b t * (r2 (a t) (b t) / 4 * a t + (2 * R + r2 (a t) (b t)) * b t)
      rw [hr2]
      have h1 : 0 ≤ b t * b t * q * (b t + 3 * q) := by positivity
      have h2 := mul_le_mul_of_nonneg_left e3 e2
      have h4 : -(2 * a t * (R * a t + -(b t * q) / 4 * b t)) -
          4 * b t * (-(b t * q) / 4 * a t + (2 * R + -(b t * q)) * b t) =
          b t * b t * q * (b t + 3 * q) - R * (2 * a t ^ 2 + 8 * b t ^ 2) := by
        rw [hq]
        ring
      have h5 : 0 ≤ R * a t ^ 2 := by positivity
      rw [h4]
      nlinarith

/-- The closed region. -/
def C : Set (Fin 3 → ℝ) :=
  {x | x 2 = 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 1 + x 0 / 2 ∧ 0 ≤ r1 (x 0) (x 1)}

theorem isClosed_C : IsClosed C := by
  have h0 : Continuous fun x : Fin 3 → ℝ => x 0 := continuous_apply 0
  have h1 : Continuous fun x : Fin 3 → ℝ => x 1 := continuous_apply 1
  have h2 : Continuous fun x : Fin 3 → ℝ => x 2 := continuous_apply 2
  have h3 : Continuous fun x : Fin 3 → ℝ => r1 (x 0) (x 1) := by
    unfold r1
    fun_prop
  exact (isClosed_eq h2 continuous_const).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le continuous_const (h1.add (h0.div_const 2))).inter
      (isClosed_le continuous_const h3)))

theorem traj_tendsto {x : ℝ → Fin 3 → ℝ} (hx : VecTraj A y ![0, 1, 0] x)
    (hP : ∀ s, vecMulVec (x s) (x s) ∈ P) :
    Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 (vecMulVec z z)) := by
  have hv : IsVec A y x := hx.ode
  have hp : ∀ s, x s = ![x s 0, x s 1, 0] := fun s => by
    rcases cases_P (hP s) with h1 | h1
    · exact h1
    · have hl : vloss A y (x s) < loss A y 0 := hx.loss_lt s
      rw [h1, vloss_line, loss_zero] at hl
      have h2 : 0 ≤ x s 2 ^ 4 := by positivity
      linarith
  have hdot : ∀ s, x s ⬝ᵥ ![0, 1, 0] = x s 1 := fun s => by
    simp [dotProduct, Fin.sum_univ_three]
  have hplane : Plane (fun s => x s 0) (fun s => x s 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_, ?_, ?_, ?_⟩
    · have h1 := hasDerivAt_pi.1 (hx.ode s) 0
      refine h1.congr_deriv ?_
      rw [hp s, force_apply]
      simp [mulVec, dotProduct, Fin.sum_univ_three]
    · have h1 := hasDerivAt_pi.1 (hx.ode s) 1
      refine h1.congr_deriv ?_
      rw [hp s, force_apply]
      simp [mulVec, dotProduct, Fin.sum_univ_three]
    · have h1 := hx.pos s hs
      rwa [hdot] at h1
    · exact (tendsto_pi_nhds.1 hx.zero) 0
    · exact (tendsto_pi_nhds.1 hx.zero) 1
    · have h1 := (tendsto_pi_nhds.1 hx.dir) 0
      refine h1.congr fun s => ?_
      rw [Pi.smul_apply, hdot, smul_eq_mul, div_eq_inv_mul]
  have hxC : ∀ s, x s ∈ C := fun s => by
    obtain ⟨h1, h2, h3⟩ := hplane.region s
    exact ⟨congrFun (hp s) 2, h1.le, h2.le, h3.le⟩
  have hb : ∀ s, 0 ≤ s → ‖x s‖ ≤ 1 := fun s _ => by
    obtain ⟨h0, -, -, h1⟩ := hxC s
    rw [r1] at h1
    have ha : |x s 0| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg (x s 1)]) zero_le_one
    have hb1 : |x s 1| ≤ 1 :=
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (x s 0), sq_nonneg (x s 1)]) zero_le_one
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact ha
    · exact hb1
    · change |x s 2| ≤ 1
      rw [h0, abs_zero]
      exact zero_le_one
  -- the point of zero loss in the region
  have hzero : ∀ w ∈ C, w 1 + w 0 / 2 = 0 → r1 (w 0) (w 1) = 0 → w 0 = -2 * w 1 ∧ w 1 ^ 2 = 1 / 6 :=
    fun w _ h1 h2 => by
      have h3 : w 0 = -2 * w 1 := by linarith
      rw [r1, h3] at h2
      exact ⟨h3, by linarith⟩
  have hw : ∀ w ∈ C, w = ![w 0, w 1, 0] := fun w hwC => by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hwC.1
  have hloss := hv.loss_tendsto A_isSymm isClosed_C hxC hb (hx.loss_lt 0)
    fun w hwC hf hl => by
      have hwp := hw w hwC
      obtain ⟨-, c1, c2, c3⟩ := hwC
      rw [hwp] at hf hl ⊢
      have e0 : r1 (w 0) (w 1) * w 0 + r2 (w 0) (w 1) / 4 * w 1 = 0 := by
        rw [vfield, force_apply] at hf
        simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hf 0
      have hr2 : r2 (w 0) (w 1) = -(w 1 * (w 1 + w 0 / 2)) := rfl
      have hb0 : 0 ≤ w 1 := by linarith
      have e1 : r1 (w 0) (w 1) * -w 0 = 0 := by
        have h1 : 0 ≤ r1 (w 0) (w 1) * -w 0 := mul_nonneg c3 (by linarith)
        have h2 : 0 ≤ w 1 * (w 1 + w 0 / 2) * w 1 := by positivity
        rw [hr2] at e0
        linarith
      have e2 : w 1 * (w 1 + w 0 / 2) * w 1 = 0 := by
        rw [hr2] at e0
        linarith
      rw [vloss_plane] at hl ⊢
      rw [loss_zero] at hl
      by_cases hb1 : w 1 = 0
      · have h1 : w 0 = 0 := by
          rw [hb1] at c2
          linarith
        rw [hr2, r1, h1, hb1] at hl
        norm_num at hl
      · have h1 : w 1 + w 0 / 2 = 0 := by
          rcases mul_eq_zero.1 e2 with h | h
          · exact (mul_eq_zero.1 h).resolve_left hb1
          · exact absurd h hb1
        have h2 : r1 (w 0) (w 1) = 0 := by
          refine (mul_eq_zero.1 e1).resolve_right fun h => hb1 ?_
          linarith
        rw [hr2, h1, h2]
        norm_num
  refine IsVec.gram_tendsto isClosed_C hxC hb hloss fun w hwC hl => ?_
  have hwp := hw w hwC
  rw [hwp, vloss_plane] at hl
  have h1 : r1 (w 0) (w 1) = 0 := by
    have h2 : r1 (w 0) (w 1) ^ 2 = 0 := by
      linarith [sq_nonneg (r1 (w 0) (w 1)), sq_nonneg (r2 (w 0) (w 1))]
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have h2 : w 1 * (w 1 + w 0 / 2) = 0 := by
    have h3 : r2 (w 0) (w 1) ^ 2 = 0 := by
      linarith [sq_nonneg (r1 (w 0) (w 1)), sq_nonneg (r2 (w 0) (w 1))]
    exact neg_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have h3 : w 1 + w 0 / 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · have h4 : w 0 = 0 := by
        have c1 := hwC.2.1
        have c2 := hwC.2.2.1
        rw [h] at c2
        linarith
      rw [h, h4]
      norm_num
    · exact h
  obtain ⟨e0, e1⟩ := hzero w hwC h3 h1
  have hk := k_sq
  rw [hwp, e0]
  ext i j
  rw [vecMulVec_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [z] <;> linarith

/-- The point `z zᵀ` attracts. -/
theorem attracts : AttractsAt A y (vecMulVec z z) := by
  refine attracts_rank_one A_isSymm observe_E fun r hr => ?_
  have hk := k_pos.ne'
  rw [Fin.sum_univ_two] at hr ⊢
  have e0 : r 0 * (-2 * k) + r 1 * (k / 4) = 0 := by
    have h1 := congrFun hr 0
    simp [A, z, mulVec, dotProduct, Fin.sum_univ_three] at h1
    linarith
  have e1 : r 0 * (2 * k) + r 1 * (k / 2) = 0 := by
    have h1 := congrFun hr 1
    simp [A, z, mulVec, dotProduct, Fin.sum_univ_three] at h1
    linarith
  have h1 : r 1 = 0 := by
    have h2 : r 1 * k = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right hk
  have h0 : r 0 = 0 := by
    rw [h1] at e1
    have h2 : r 0 * k = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right hk
  rw [h0, h1, zero_smul, zero_smul, add_zero]

/-- **The conjecture fails for two measurements in dimension three.** -/
theorem not_conjecture : ¬ ConjectureAt A y :=
  not_conjectureAt topEig isClosed_P (fun _ _ _ hX _ ht => flow_mem hX ht) posSemidef_E
    observe_E attracts (fun _ hx hP => traj_tendsto hx hP) posSemidef_Z observe_Z trace_lt

end NuclearBiasPairs.ExampleTwo
