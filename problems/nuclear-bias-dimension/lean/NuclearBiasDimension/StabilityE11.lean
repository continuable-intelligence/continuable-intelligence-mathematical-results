import NuclearBiasDimension.StabilityBlockLim
import NuclearBiasDimension.TrivialCases
import NuclearBiasDimension.Example3

set_option autoImplicit false

/-!
# The limit point of the example in dimension three attracts

Block diagonal flows of the example near `E = E₁₁` converge to feasible points near `E`.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

section Conj

open scoped Matrix.Norms.Frobenius

variable {n m : ℕ} {A : Fin m → Mat n} {y : Fin m → ℝ}

/-- An involution that commutes with the measurements is a symmetry of the flow. -/
theorem flow_conj {J : Mat n} (hJ : J * J = 1) (hc : ∀ i, A i * J = J * A i) {X₀ : Mat n}
    (h0 : J * X₀ * J = X₀) {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) {t : ℝ} (ht : 0 ≤ t) :
    J * X t * J = X t := by
  refine (flow_unique (A := A) (y := y) (X₀ := X₀) (X := X) (Z := fun t => J * X t * J) hX
    ⟨by simp only [hX.1, h0], fun s hs => ?_⟩ ht).symm
  refine hasDeriv_mat.1 (((hasDeriv_mat.2 (hX.2 s hs)).const_mul J |>.mul_const J).congr_deriv ?_)
  have hobs : ∀ i, observe A (J * X s * J) i = observe A (X s) i := fun i => by
    rw [observe, observe, ← mul_assoc, ← mul_assoc, hc, trace_mul_comm, ← mul_assoc, ← mul_assoc,
      hJ, one_mul]
  have hF : force A y (J * X s * J) = force A y (X s) := by
    simp only [force, hobs]
  have hFJ : force A y (X s) * J = J * force A y (X s) := by
    simp only [force, Finset.sum_mul, Finset.mul_sum, smul_mul, Matrix.mul_smul, hc]
  have h1 : force A y (X s) * (J * X s * J) = J * (force A y (X s) * X s) * J := by
    rw [← mul_assoc, ← mul_assoc, hFJ]
    simp only [mul_assoc]
  have h2 : J * X s * J * force A y (X s) = J * (X s * force A y (X s)) * J := by
    rw [mul_assoc (J * X s) J, ← hFJ]
    simp only [mul_assoc]
  rw [hF, h1, h2, mul_add, add_mul]

end Conj

namespace Example3

/-- Block diagonal matrices. -/
def Block : Set (Mat 3) := {X | X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0}

theorem isClosed_block : IsClosed Block := by
  have h : ∀ i j : Fin 3, IsClosed {X : Mat 3 | X i j = 0} := fun i j =>
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  exact (h 0 2).inter ((h 1 2).inter ((h 2 0).inter (h 2 1)))

/-- The symmetry of the example. -/
def J : Mat 3 := diagonal ![1, 1, -1]

theorem J_mul_J : J * J = 1 := by
  rw [J, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

theorem A_mul_J (i : Fin 3) : A i * J = J * A i := by
  ext j k
  rw [J, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A]

theorem mem_block_iff (X : Mat 3) : X ∈ Block ↔ J * X * J = X := by
  have h : ∀ i j, (J * X * J) i j = (![1, 1, -1] : Fin 3 → ℝ) i * X i j *
      (![1, 1, -1] : Fin 3 → ℝ) j := fun i j => by
    rw [J, mul_diagonal, diagonal_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    ext i j
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  · intro hX
    have h' : ∀ i j, (![1, 1, -1] : Fin 3 → ℝ) i * X i j * (![1, 1, -1] : Fin 3 → ℝ) j = X i j :=
      fun i j => by rw [← h, hX]
    have h1 := h' 0 2
    have h2 := h' 1 2
    have h3 := h' 2 0
    have h4 := h' 2 1
    simp at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem flow_block {X₀ : Mat 3} (h0 : X₀ ∈ Block) {X : ℝ → Mat 3} (hX : IsFlow A y X₀ X) {t : ℝ}
    (ht : 0 ≤ t) : X t ∈ Block :=
  (mem_block_iff _).2 (flow_conj J_mul_J A_mul_J ((mem_block_iff _).1 h0) hX ht)

/-- The force of a symmetric matrix. -/
theorem force_eq {X : Mat 3} (hX : X 1 0 = X 0 1) : force A y X =
    !![1 - X 0 0 - 3 * X 0 1, (3 * (1 - X 0 0 - 3 * X 0 1) + (X 1 1 - X 0 1)) / 2, 0;
      (3 * (1 - X 0 0 - 3 * X 0 1) + (X 1 1 - X 0 1)) / 2,
        (X 2 2 - X 1 1) - (X 1 1 - X 0 1), 0; 0, 0, -(X 2 2 - X 1 1)] := by
  rw [force, observe_apply, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, y, hX] <;> ring

theorem mul_three (C D : Mat 3) (i j : Fin 3) :
    (C * D) i j = C i 0 * D 0 j + C i 1 * D 1 j + C i 2 * D 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

/-- The block system of a block diagonal flow. -/
theorem blockFlow {X₀ : Mat 3} (h0 : X₀ ∈ Block) (hp : X₀.PosSemidef) {X : ℝ → Mat 3}
    (hX : IsFlow A y X₀ X) : BlockFlow (fun t => X t 0 0) (fun t => X t 0 1) (fun t => X t 1 1)
      (fun t => X t 2 2) := by
  have hpsd : ∀ t, 0 ≤ t → (X t).PosSemidef := fun t ht => hX.posSemidef A_isSymm hp ht
  have hsym : ∀ t, 0 ≤ t → X t 1 0 = X t 0 1 := fun t ht => by
    simpa using (hpsd t ht).isHermitian.apply 0 1
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => (hpsd t ht).diag_nonneg, fun t ht => (hpsd t ht).diag_nonneg⟩
  · refine (hX.2 t ht 0 0).congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := flow_block h0 hX ht
    rw [force_eq (hsym t ht), Matrix.add_apply, mul_three, mul_three, hsym t ht]
    simp [h3]
    ring
  · refine (hX.2 t ht 0 1).congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := flow_block h0 hX ht
    rw [force_eq (hsym t ht), Matrix.add_apply, mul_three, mul_three]
    simp [h1, h4]
    ring
  · refine (hX.2 t ht 1 1).congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := flow_block h0 hX ht
    rw [force_eq (hsym t ht), Matrix.add_apply, mul_three, mul_three, hsym t ht]
    simp [h2, h4]
    ring
  · refine (hX.2 t ht 2 2).congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := flow_block h0 hX ht
    rw [force_eq (hsym t ht), Matrix.add_apply, mul_three, mul_three]
    simp [h2, h4]
    ring

/-- The Lyapunov function of a matrix. -/
noncomputable def lyapM (X : Mat 3) : ℝ :=
  X 1 1 + X 2 2 + |X 2 2 - X 1 1| +
    √((1 - X 0 0 - 3 * X 0 1) ^ 2 + (X 1 1 - X 0 1) ^ 2) / 6

/-- The block matrix with given entries. -/
def ofBlock (z : ℝ × ℝ × ℝ × ℝ) : Mat 3 :=
  !![z.1, z.2.1, 0; z.2.1, z.2.2.1, 0; 0, 0, z.2.2.2]

theorem continuous_ofBlock : Continuous ofBlock := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_const
  · exact continuous_snd.fst
  · exact continuous_snd.snd.fst
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_snd.snd.snd

/-- **Block diagonal flows near `E` converge to feasible matrices near `E`.** -/
theorem E_attracts : ∀ N ∈ 𝓝 E, ∃ N' ∈ 𝓝 E, ∀ X₀ ∈ N', X₀.PosSemidef → X₀ ∈ Block → ∀ X,
    IsFlow A y X₀ X → ∃ L ∈ N, Tendsto X atTop (𝓝 L) ∧ observe A L = y := by
  intro N hN
  have hE : ofBlock (1, 0, 0, 0) = E := rfl
  have h1 : ofBlock ⁻¹' N ∈ 𝓝 ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) :=
    continuous_ofBlock.continuousAt.preimage_mem_nhds (by rw [hE]; exact hN)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hel : ∀ i j : Fin 3, Continuous fun X : Mat 3 => X i j := fun i j =>
    continuous_id.matrix_elem i j
  have hc : Continuous lyapM := by
    unfold lyapM
    have h00 := hel 0 0
    have h01 := hel 0 1
    have h11 := hel 1 1
    have h22 := hel 2 2
    fun_prop
  have hE0 : lyapM E = 0 := by simp [lyapM, E]
  set η := min (1 / 10000) (ε / 8000) with hη
  have hη0 : 0 < η := by positivity
  have hnear : ∀ i j : Fin 3, {X : Mat 3 | |X i j - E i j| < ε / 4} ∈ 𝓝 E := fun i j =>
    (isOpen_lt ((hel i j).sub continuous_const).abs continuous_const).mem_nhds (by
      simpa using hε)
  refine ⟨{X | lyapM X < η} ∩ ({X | |X 0 0 - E 0 0| < ε / 4} ∩ ({X | |X 0 1 - E 0 1| < ε / 4} ∩
    ({X | |X 1 1 - E 1 1| < ε / 4} ∩ {X | |X 2 2 - E 2 2| < ε / 4}))),
    inter_mem ((isOpen_lt hc continuous_const).mem_nhds (by simpa [hE0] using hη0))
      (inter_mem (hnear 0 0) (inter_mem (hnear 0 1) (inter_mem (hnear 1 1) (hnear 2 2)))), ?_⟩
  rintro X₀ ⟨hl, e00, e01, e11, e22⟩ hp hb X hX
  have hbf := blockFlow hb hp hX
  have hl0 : lyap (fun t => X t 0 0) (fun t => X t 0 1) (fun t => X t 1 1) (fun t => X t 2 2) 0 =
      lyapM X₀ := by
    simp only [lyap, rhoF, lyapM, hX.1]
  simp only [mem_ofPred_eq] at hl e00 e01 e11 e22
  have hl1 : lyapM X₀ < 1 / 10000 := hl.trans_le (min_le_left _ _)
  have hl2 : lyapM X₀ < ε / 8000 := hl.trans_le (min_le_right _ _)
  obtain ⟨la, lb, ld, lw, ha, hb', hd, hw, r1, r2, r3, d1, d2, d3, d4⟩ :=
    hbf.converges (by rw [hl0]; exact hl1.le)
  rw [hl0] at d1 d2 d3 d4
  simp only [hX.1] at d1 d2 d3 d4
  have hEe : E 0 0 = 1 ∧ E 0 1 = 0 ∧ E 1 1 = 0 ∧ E 2 2 = 0 := by simp [E]
  rw [hEe.1] at e00
  rw [hEe.2.1] at e01
  rw [hEe.2.2.1] at e11
  rw [hEe.2.2.2] at e22
  have hclose : ∀ {l x c : ℝ}, |l - x| ≤ 2000 * lyapM X₀ → |x - c| < ε / 4 → |l - c| < ε :=
    fun h2 h3 => (abs_sub_le _ _ _).trans_lt (by linarith)
  refine ⟨ofBlock (la, lb, ld, lw), hball ?_, ?_, ?_⟩
  · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hclose d1 e00, hclose d2 e01, hclose d3 e11, hclose d4 e22⟩
  · have hev : ∀ᶠ t in atTop, ofBlock (X t 0 0, X t 0 1, X t 1 1, X t 2 2) = X t := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      obtain ⟨h1, h2, h3, h4⟩ := flow_block hb hX ht
      have h5 : X t 1 0 = X t 0 1 := by
        simpa using (hX.posSemidef A_isSymm hp ht).isHermitian.apply 0 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ofBlock, h1, h2, h3, h4, h5]
    refine Tendsto.congr' hev ?_
    exact (continuous_ofBlock.tendsto _).comp
      (ha.prodMk_nhds (hb'.prodMk_nhds (hd.prodMk_nhds hw)))
  · rw [observe_apply]
    ext i
    fin_cases i
    · simp [ofBlock, y, r3]
    · simp [ofBlock, y]
      linarith
    · simp [ofBlock, y, r2]

end Example3

end NuclearBiasDimension
