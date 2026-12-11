import NuclearBiasPairs.CounterTools
import NuclearBiasPairs.GradLimit

set_option autoImplicit false

/-!
# Matrix completion in dimension three

The observed entries are `X₁₂ = X₁₃ = 3`, `X₂₃ = 1`. The flows from `α • 1` select the rank one
matrix `z zᵀ`, `z = (3, 1, 1)`, of trace `11`; there is a completion of trace `10`.
-/

namespace NuclearBiasPairs.Completion3

open Filter Topology Set Matrix

/-- The observed positions. -/
def pos : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The measurement matrices. -/
noncomputable def A : Fin 3 → Mat 3 := fun i => entryMatrix (pos i).1 (pos i).2

/-- The measured values. -/
def y : Fin 3 → ℝ := ![3, 3, 1]

/-- The limit of the gradient flows is `z zᵀ`. -/
def z : Fin 3 → ℝ := ![3, 1, 1]

/-- A completion of smaller trace. -/
def Z : Mat 3 := !![6, 3, 3; 3, 2, 1; 3, 1, 2]

theorem pos_injective : Function.Injective pos := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [pos] at h ⊢

theorem pos_le (i : Fin 3) : (pos i).1 ≤ (pos i).2 := by
  fin_cases i <;> simp [pos]

theorem A_eq : A = ![!![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0], !![0, 0, 1 / 2; 0, 0, 0; 1 / 2, 0, 0],
    !![0, 0, 0; 0, 0, 1 / 2; 0, 1 / 2, 0]] := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [A, entryMatrix, pos]

theorem A_isSymm (i : Fin 3) : (A i).IsSymm := entryMatrix_isSymm _ _

theorem observe_apply (X : Mat 3) : observe A X = ![(X 0 1 + X 1 0) / 2, (X 0 2 + X 2 0) / 2,
    (X 1 2 + X 2 1) / 2] := by
  ext i
  rw [observe, A, trace_entryMatrix_mul]
  fin_cases i <;> rfl

theorem observe_E : observe A (vecMulVec z z) = y := by
  rw [observe_apply]
  ext i
  fin_cases i <;> simp [z, y, vecMulVec_apply]

theorem observe_Z : observe A Z = y := by
  rw [observe_apply]
  ext i
  fin_cases i <;> simp [Z, y]

theorem posSemidef_E : (vecMulVec z z).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star z

theorem posSemidef_Z : Z.PosSemidef := by
  have h : Z = vecMulVec ![1, 1, 0] (star ![1, 1, 0]) + vecMulVec ![1, 0, 1] (star ![1, 0, 1]) +
      vecMulVec ![2, 1, 1] (star ![2, 1, 1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Z, vecMulVec]
  rw [h]
  exact ((posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)).add
    (posSemidef_vecMulVec_self_star _)

theorem trace_lt : Z.trace < (vecMulVec z z).trace := by
  rw [trace_vecMulVec]
  simp [Z, z, Matrix.trace, dotProduct, Fin.sum_univ_three]
  norm_num

/-! ## The force -/

theorem force_eq (X : Mat 3) : force A y X =
    !![0, (3 - (X 0 1 + X 1 0) / 2) / 2, (3 - (X 0 2 + X 2 0) / 2) / 2;
      (3 - (X 0 1 + X 1 0) / 2) / 2, 0, (1 - (X 1 2 + X 2 1) / 2) / 2;
      (3 - (X 0 2 + X 2 0) / 2) / 2, (1 - (X 1 2 + X 2 1) / 2) / 2, 0] := by
  rw [force, observe_apply, Fin.sum_univ_three, A_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y] <;> ring

theorem force_zero_eq : force A y 0 = !![0, 3 / 2, 3 / 2; 3 / 2, 0, 1 / 2; 3 / 2, 1 / 2, 0] := by
  rw [force_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The top eigenvalue `(1 + √73) / 4`. -/
noncomputable def mu : ℝ := (1 + √73) / 4

theorem mu_sq : 2 * mu ^ 2 = mu + 9 := by
  have h : √73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  rw [mu]
  linear_combination h / 8

theorem mu_ge : 1 / 4 ≤ mu := by
  have h : 0 ≤ √73 := Real.sqrt_nonneg _
  rw [mu]
  linarith

/-- The length of `(3, mu, mu)`. -/
noncomputable def len : ℝ := √(9 + 2 * mu ^ 2)

theorem len_pos : 0 < len := Real.sqrt_pos.2 (by positivity)

theorem len_sq : len ^ 2 = 9 + 2 * mu ^ 2 := Real.sq_sqrt (by positivity)

/-- The top eigenvector. -/
noncomputable def top : Fin 3 → ℝ := ![3 / len, mu / len, mu / len]

theorem topEig : TopEig A y top mu 0 where
  symm := A_isSymm
  unit := by
    have h1 := len_pos.ne'
    have h2 : top ⬝ᵥ top = 3 / len * (3 / len) + mu / len * (mu / len) +
        mu / len * (mu / len) := by
      simp [top, dotProduct, Fin.sum_univ_three]
    rw [h2]
    field_simp
    linear_combination -len_sq
  eig := by
    have h1 := len_pos.ne'
    have h2 := mu_sq
    rw [force_zero_eq]
    have e : ∀ c : ℝ, 3 / 2 * (3 / len) + 1 / 2 * (mu / len) = mu * (mu / len) := fun _ => by
      field_simp
      linear_combination -h2
    ext i
    fin_cases i
    · simp [top, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · have h3 := e 0
      simp [top, mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    · have h3 := e 0
      simp [top, mulVec, dotProduct, Fin.sum_univ_three]
      linarith
  gap := fun w hw => by
    have h1 := len_pos.ne'
    have h2 : w ⬝ᵥ top = w 0 * (3 / len) + w 1 * (mu / len) + w 2 * (mu / len) := by
      simp [top, dotProduct, Fin.sum_univ_three]
    rw [h2] at hw
    have h3 : w 0 * 3 + w 1 * mu + w 2 * mu = 0 := by
      have h4 : (w 0 * 3 + w 1 * mu + w 2 * mu) / len = 0 := by
        rw [← hw]
        ring
      exact (div_eq_zero_iff.1 h4).resolve_right h1
    have h5 : w ⬝ᵥ (force A y 0 *ᵥ w) = 3 * w 0 * (w 1 + w 2) + w 1 * w 2 := by
      rw [force_zero_eq]
      simp [mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [h5, zero_mul]
    have h6 : 3 * w 0 * (w 1 + w 2) + w 1 * w 2 = w 1 * w 2 - mu * (w 1 + w 2) ^ 2 := by
      linear_combination (w 1 + w 2) * h3
    rw [h6]
    nlinarith [mul_nonneg (sub_nonneg.2 mu_ge) (sq_nonneg (w 1 + w 2)), sq_nonneg (w 1 - w 2)]
  lt := by linarith [mu_ge]
  pos := by linarith [mu_ge]

/-! ## The symmetry that exchanges the last two coordinates -/

/-- The exchange of the last two coordinates. -/
def J : Mat 3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

theorem J_mul_J : J * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_three]

theorem J_conj_apply (X : Mat 3) : J * X * J = !![X 0 0, X 0 2, X 0 1; X 2 0, X 2 2, X 2 1;
    X 1 0, X 1 2, X 1 1] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [J]

theorem J_conj (i : Fin 3) : J * A i * J = A (Equiv.swap 0 1 i) := by
  rw [J_conj_apply, A_eq]
  fin_cases i
  · ext j k
    fin_cases j <;> fin_cases k <;> simp
  · ext j k
    fin_cases j <;> fin_cases k <;> simp
  · have h : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    change _ = (_ : Fin 3 → Mat 3) (Equiv.swap (0 : Fin 3) 1 2)
    rw [h]
    ext j k
    fin_cases j <;> fin_cases k <;> simp

theorem y_swap (i : Fin 3) : y (Equiv.swap 0 1 i) = y i := by
  fin_cases i
  · simp [y]
  · simp [y]
  · have h : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    change y (Equiv.swap (0 : Fin 3) 1 2) = y 2
    rw [h]

/-- The matrices with the symmetry `J`. -/
def P : Set (Mat 3) := {X | J * X * J = X}

theorem isClosed_P : IsClosed P :=
  isClosed_eq ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    continuous_id

theorem flow_mem {α : ℝ} {X : ℝ → Mat 3} (hX : IsFlow A y (α • (1 : Mat 3)) X) {t : ℝ}
    (ht : 0 ≤ t) : X t ∈ P :=
  flow_conj_perm J_mul_J (Equiv.swap 0 1) J_conj y_swap
    (by rw [Matrix.mul_smul, smul_mul, mul_one, J_mul_J]) hX ht

/-- The vectors whose square has the symmetry `J`. -/
theorem cases_P {x : Fin 3 → ℝ} (h : vecMulVec x x ∈ P) :
    x = ![x 0, x 1, x 1] ∨ x = ![0, x 1, -x 1] := by
  have h' : J * vecMulVec x x * J = vecMulVec x x := h
  rw [J_conj_apply] at h'
  have e0 : x 0 * x 2 = x 0 * x 1 := congrFun (congrFun h' 0) 1
  have e1 : x 2 * x 2 = x 1 * x 1 := congrFun (congrFun h' 1) 1
  rcases mul_self_eq_mul_self_iff.1 e1 with h2 | h2
  · left
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  · by_cases h1 : x 1 = 0
    · left
      ext i
      fin_cases i
      · rfl
      · rfl
      · change x 2 = x 1
        rw [h2, h1, neg_zero]
    · right
      have h3 : x 0 = 0 := by
        rw [h2] at e0
        have h4 : x 0 * x 1 = 0 := by linarith
        exact (mul_eq_zero.1 h4).resolve_right h1
      ext i
      fin_cases i
      · exact h3
      · rfl
      · exact h2

theorem vloss_symm (u v : ℝ) :
    vloss A y ![u, v, v] = (2 * (3 - u * v) ^ 2 + (1 - v ^ 2) ^ 2) / 2 := by
  simp only [vloss, loss, observe_apply, Fin.sum_univ_three, vecMulVec_apply]
  simp [y]
  ring

theorem vloss_anti (v : ℝ) : vloss A y ![0, v, -v] = (18 + (1 + v ^ 2) ^ 2) / 2 := by
  simp only [vloss, loss, observe_apply, Fin.sum_univ_three, vecMulVec_apply]
  simp [y]
  ring

theorem loss_zero : loss A y 0 = 19 / 2 := by
  simp only [loss, observe_apply, Fin.sum_univ_three]
  simp [y]
  norm_num

/-- The velocity of a symmetric vector. -/
theorem vfield_symm (u v : ℝ) : vfield A y ![u, v, v] = ![(3 - u * v) * v,
    ((3 - u * v) * u + (1 - v ^ 2) * v) / 2, ((3 - u * v) * u + (1 - v ^ 2) * v) / 2] := by
  rw [vfield, force_eq]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, vecMulVec_apply] <;> ring

/-! ## The trajectories that leave the origin -/

/-- Coercivity of the loss. -/
theorem bounds {u v : ℝ} (h : 2 * (3 - u * v) ^ 2 + (1 - v ^ 2) ^ 2 < 19) :
    v ^ 2 ≤ 6 ∧ (u * v) ^ 2 ≤ 49 := by
  have h1 : (1 - v ^ 2) ^ 2 ≤ 5 ^ 2 := by linarith [sq_nonneg (3 - u * v)]
  have h2 : (3 - u * v) ^ 2 ≤ 4 ^ 2 := by linarith [sq_nonneg (1 - v ^ 2)]
  have h3 := (abs_le.1 (abs_le_of_sq_le_sq h1 (by norm_num))).1
  have h4 := abs_le.1 (abs_le_of_sq_le_sq h2 (by norm_num))
  refine ⟨by linarith, ?_⟩
  have h5 : (u * v) ^ 2 ≤ 7 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-- The symmetric system stays bounded. -/
theorem system_bound {u v : ℝ → ℝ} (hu : ∀ s, HasDerivAt u ((3 - u s * v s) * v s) s)
    (hv : ∀ s, HasDerivAt v (((3 - u s * v s) * u s + (1 - v s ^ 2) * v s) / 2) s)
    (hb : ∀ s, v s ^ 2 ≤ 6 ∧ (u s * v s) ^ 2 ≤ 49)
    (h0 : Tendsto (fun s => u s ^ 2 - 2 * v s ^ 2) atBot (𝓝 0)) (s : ℝ) : u s ^ 2 ≤ 64 := by
  have hg : ∀ s, HasDerivAt (fun s => u s ^ 2 - 2 * v s ^ 2)
      (-2 * (1 - v s ^ 2) * v s ^ 2) s := fun s => by
    have h1 := ((hu s).mul (hu s)).sub (((hv s).mul (hv s)).const_mul 2)
    have h2 : (fun s => u s ^ 2 - 2 * v s ^ 2) = fun s => (u * u) s - 2 * (v * v) s := by
      funext t
      rw [Pi.mul_apply, Pi.mul_apply, pow_two, pow_two]
    rw [h2]
    refine h1.congr_deriv ?_
    ring
  have key : ∀ s, u s ^ 2 - 2 * v s ^ 2 ≤ 49 := fun s => by
    obtain ⟨S, hS⟩ := eventually_atBot.1
      ((h0.eventually_le_const (show (0 : ℝ) < 49 by norm_num)).and (eventually_le_atBot s))
    have hSs : S ≤ s := (hS S le_rfl).2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := ε / (s - S + 1) with hη
    have hη0 : 0 < η := div_pos hε (by linarith)
    have h1 := image_le_of_deriv_right_lt_deriv_boundary
      (f := fun s => u s ^ 2 - 2 * v s ^ 2) (f' := fun s => -2 * (1 - v s ^ 2) * v s ^ 2)
      (a := S) (b := s) (B := fun t => 49 + η * (t - S)) (B' := fun _ => η)
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
      (by simpa using (hS S le_rfl).1) (fun t => by
        simpa using (((hasDerivAt_id t).sub_const S).const_mul η).const_add 49)
      (fun t ht heq => by
        have h2 : 0 ≤ η * (t - S) := mul_nonneg hη0.le (by linarith [ht.1])
        have h3 : v t ^ 2 < 1 := by
          by_contra hcon
          have h4 : 1 ≤ v t ^ 2 := not_lt.1 hcon
          have h5 : u t ^ 2 * 1 ≤ u t ^ 2 * v t ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          have h6 := (hb t).2
          rw [mul_pow] at h6
          linarith
        have h4 : 0 ≤ (1 - v t ^ 2) * v t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith) (x := s) ⟨hSs, le_rfl⟩
    have h2 : η * (s - S + 1) = ε := div_mul_cancel₀ _ (by linarith)
    linarith
  linarith [key s, (hb s).1]

/-- The symmetric vectors. -/
def C : Set (Fin 3 → ℝ) := {x | x 2 = x 1}

theorem isClosed_C : IsClosed C := isClosed_eq (continuous_apply 2) (continuous_apply 1)

theorem eq_of_C {w : Fin 3 → ℝ} (hw : w ∈ C) : w = ![w 0, w 1, w 1] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact hw

theorem traj_tendsto {x : ℝ → Fin 3 → ℝ} (hx : VecTraj A y top x)
    (hP : ∀ s, vecMulVec (x s) (x s) ∈ P) :
    Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 (vecMulVec z z)) := by
  have hv : IsVec A y x := hx.ode
  have hp : ∀ s, x s = ![x s 0, x s 1, x s 1] := fun s => by
    rcases cases_P (hP s) with h1 | h1
    · exact h1
    · have hl : vloss A y (x s) < loss A y 0 := hx.loss_lt s
      rw [h1, vloss_anti, loss_zero] at hl
      have h2 : 0 ≤ x s 1 ^ 2 := sq_nonneg _
      nlinarith
  have hxC : ∀ s, x s ∈ C := fun s => congrFun (hp s) 2
  have hbd : ∀ s, x s 1 ^ 2 ≤ 6 ∧ (x s 0 * x s 1) ^ 2 ≤ 49 := fun s => by
    have hl : vloss A y (x s) < loss A y 0 := hx.loss_lt s
    rw [hp s, vloss_symm, loss_zero] at hl
    exact bounds (by linarith)
  have hd : ∀ s, HasDerivAt x ![(3 - x s 0 * x s 1) * x s 1,
      ((3 - x s 0 * x s 1) * x s 0 + (1 - x s 1 ^ 2) * x s 1) / 2,
      ((3 - x s 0 * x s 1) * x s 0 + (1 - x s 1 ^ 2) * x s 1) / 2] s := fun s => by
    rw [← vfield_symm, ← hp s]
    exact hv s
  have hg0 : Tendsto (fun s => x s 0 ^ 2 - 2 * x s 1 ^ 2) atBot (𝓝 0) := by
    have h0 := (tendsto_pi_nhds.1 hx.zero) 0
    have h1 := (tendsto_pi_nhds.1 hx.zero) 1
    simpa using (h0.pow 2).sub ((h1.pow 2).const_mul 2)
  have hu := system_bound (fun s => hasDerivAt_pi.1 (hd s) 0) (fun s => hasDerivAt_pi.1 (hd s) 1)
    hbd hg0
  have hb : ∀ s, 0 ≤ s → ‖x s‖ ≤ 8 := fun s _ => by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have h0 : |x s 0| ≤ 8 := abs_le_of_sq_le_sq (by linarith [hu s]) (by norm_num)
    have h1 : |x s 1| ≤ 8 := abs_le_of_sq_le_sq (by linarith [(hbd s).1]) (by norm_num)
    fin_cases i
    · exact h0
    · exact h1
    · change |x s 2| ≤ 8
      rw [hxC s]
      exact h1
  have hloss := hv.loss_tendsto A_isSymm isClosed_C hxC hb (hx.loss_lt 0)
    fun w hwC hf hl => by
      rw [eq_of_C hwC] at hf hl ⊢
      rw [vfield_symm] at hf
      have e0 : (3 - w 0 * w 1) * w 1 = 0 := congrFun hf 0
      have e1 : ((3 - w 0 * w 1) * w 0 + (1 - w 1 ^ 2) * w 1) / 2 = 0 := congrFun hf 1
      rw [vloss_symm] at hl ⊢
      rw [loss_zero] at hl
      by_cases h1 : w 1 = 0
      · rw [h1] at e1 hl
        norm_num at e1 hl
      · have h2 : 3 - w 0 * w 1 = 0 := (mul_eq_zero.1 e0).resolve_right h1
        have h3 : 1 - w 1 ^ 2 = 0 := by
          rw [h2] at e1
          have h4 : (1 - w 1 ^ 2) * w 1 = 0 := by linarith
          exact (mul_eq_zero.1 h4).resolve_right h1
        rw [h2, h3]
        norm_num
  refine IsVec.gram_tendsto isClosed_C hxC hb hloss fun w hwC hl => ?_
  rw [eq_of_C hwC, vloss_symm] at hl
  rw [eq_of_C hwC]
  set u := w 0
  set v := w 1
  have h1 : 3 - u * v = 0 := by
    have h2 : (3 - u * v) ^ 2 = 0 := by linarith [sq_nonneg (3 - u * v), sq_nonneg (1 - v ^ 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have h2 : 1 - v ^ 2 = 0 := by
    have h3 : (1 - v ^ 2) ^ 2 = 0 := by linarith [sq_nonneg (3 - u * v), sq_nonneg (1 - v ^ 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 h3
  have e0 : u * u = 9 := by
    linear_combination u * u * h2 - (u * v + 3) * h1
  have e1 : u * v = 3 := by linarith
  have e2 : v * u = 3 := by linarith
  have e3 : v * v = 1 := by linarith
  ext i j
  rw [vecMulVec_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> norm_num [z, e0, e1, e2, e3]

/-- **The conjecture fails for matrix completion in dimension three.** -/
theorem not_conjecture : ¬ ConjectureAt A y := by
  refine not_conjectureAt topEig isClosed_P (fun α _ X hX t ht => flow_mem hX ht) posSemidef_E
    observe_E (attracts_rank_one A_isSymm observe_E fun r hr => ?_)
    (fun x hx hP => traj_tendsto hx hP) posSemidef_Z observe_Z trace_lt
  rw [Fin.sum_univ_three, A_eq] at hr ⊢
  have e0 : r 0 + r 1 = 0 := by
    have h1 := congrFun hr 0
    simp [z, mulVec, dotProduct, Fin.sum_univ_three] at h1
    linarith
  have e1 : 3 * r 0 + r 2 = 0 := by
    have h1 := congrFun hr 1
    simp [z, mulVec, dotProduct, Fin.sum_univ_three] at h1
    linarith
  have e2 : 3 * r 1 + r 2 = 0 := by
    have h1 := congrFun hr 2
    simp [z, mulVec, dotProduct, Fin.sum_univ_three] at h1
    linarith
  have h0 : r 0 = 0 := by linarith
  have h1 : r 1 = 0 := by linarith
  have h2 : r 2 = 0 := by linarith
  rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

end NuclearBiasPairs.Completion3
