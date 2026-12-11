import NuclearBiasDimension.PlaneAlg
import NuclearBiasDimension.SemiBound

set_option autoImplicit false

/-!
# Size two, one-dimensional kernel: the semidefinite case
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ}

theorem observe_add (A : Fin m → Mat n) (X Z : Mat n) :
    observe A (X + Z) = observe A X + observe A Z := by
  ext i
  simp only [observe, mul_add, trace_add, Pi.add_apply]

theorem observe_smul (A : Fin m → Mat n) (c : ℝ) (X : Mat n) :
    observe A (c • X) = c • observe A X := by
  ext i
  simp only [observe, Matrix.mul_smul, trace_smul, Pi.smul_apply]

theorem observe_diff (A : Fin m → Mat n) (X Z : Mat n) :
    observe A (X - Z) = observe A X - observe A Z := by
  ext i
  simp only [observe, mul_sub, trace_sub, Pi.sub_apply]

theorem observe_zero (A : Fin m → Mat n) : observe A (0 : Mat n) = 0 := by
  ext i
  simp [observe]

/-- If the force vanishes and some matrix fits the measurements, the residuals vanish. -/
theorem observe_eq_of_force_zero {A : Fin m → Mat n} {y : Fin m → ℝ} {X Xh : Mat n}
    (hXh : observe A Xh = y) (h : force A y X = 0) : observe A X = y := by
  have h1 := trace_force_mul A y X (Xh - X)
  rw [h, zero_mul, trace_zero, observe_diff, hXh] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => (y i - observe A X i) * (y - observe A X) i)
    fun i _ => mul_self_nonneg _).1 h1.symm
  ext i
  have h3 := mul_self_eq_zero.1 (h2 i (Finset.mem_univ i))
  linarith

theorem isSymm_vecMulVec (z : Fin n → ℝ) : (vecMulVec z z).IsSymm := transpose_vecMulVec z z

/-- Symmetric measurements of size two whose kernel is the line of `N`, and a feasible `Xh`. -/
structure PlaneData (A : Fin m → Mat 2) (y : Fin m → ℝ) (N Xh : Mat 2) : Prop where
  symm : ∀ i, (A i).IsSymm
  Nsymm : N.IsSymm
  N_ne : N ≠ 0
  ker : observe A N = 0
  ker' : ∀ Z : Mat 2, Z.IsSymm → observe A Z = 0 → ∃ τ : ℝ, Z = τ • N
  Xpos : Xh.PosSemidef
  feas : observe A Xh = y
  y_ne : y ≠ 0

namespace PlaneData

variable {A : Fin m → Mat 2} {y : Fin m → ℝ} {N Xh : Mat 2}

theorem exists_smul (h : PlaneData A y N Xh) {X Z : Mat 2} (hX : X.IsSymm) (hZ : Z.IsSymm)
    (hXy : observe A X = y) (hZy : observe A Z = y) : ∃ τ : ℝ, Z = X + τ • N := by
  obtain ⟨τ, hτ⟩ := h.ker' (Z - X) (hZ.sub hX) (by rw [observe_diff, hXy, hZy, sub_self])
  exact ⟨τ, by rw [← hτ]; abel⟩

theorem trace_force_N (h : PlaneData A y N Xh) (X : Mat 2) : (force A y X * N).trace = 0 := by
  rw [trace_force_mul, h.ker]
  simp

theorem observe_ne_zero (h : PlaneData A y N Xh) {z : Fin 2 → ℝ}
    (hz : observe A (vecMulVec z z) = y) : z ≠ 0 := by
  rintro rfl
  rw [vecMulVec_zero, observe_zero] at hz
  exact h.y_ne hz.symm

theorem observe_of_N (h : PlaneData A y N Xh) {z : Fin 2 → ℝ} {ν : ℝ}
    (hN : N = ν • vecMulVec z z) : observe A (vecMulVec z z) = 0 := by
  have h1 := h.ker
  rw [hN, observe_smul, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [h1, zero_smul] at hN
    exact absurd hN h.N_ne
  · exact h1

/-- For `N ≥ 0`: if `N` vanishes on the orthogonal vector of `z`, then `z zᵀ` is invisible. -/
theorem invisible (h : PlaneData A y N Xh) (hN : N.PosSemidef) {z : Fin 2 → ℝ} (hz : z ≠ 0)
    (hq : qf N (perp z) = 0) : observe A (vecMulVec z z) = 0 := by
  obtain ⟨ν, hν⟩ := eq_smul_perp h.Nsymm hz (posSemidef_kernel hN hq)
  exact h.observe_of_N hν

theorem qf_perp_pos (h : PlaneData A y N Xh) (hN : N.PosSemidef) {z : Fin 2 → ℝ}
    (hz : observe A (vecMulVec z z) = y) : 0 < qf N (perp z) := by
  refine lt_of_le_of_ne (posSemidef_qf hN _) fun h0 => h.y_ne ?_
  rw [← hz]
  exact h.invisible hN (h.observe_ne_zero hz) h0.symm

/-- Critical points below the loss of the origin have zero loss. -/
theorem critical (h : PlaneData A y N Xh) (hN : N.PosSemidef) {z : Fin 2 → ℝ}
    (hz : vfield A y z = 0) (hlt : vloss A y z < loss A y 0) : vloss A y z = 0 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [vloss, vecMulVec_zero] at hlt
    exact lt_irrefl _ hlt
  have hMs : (force A y (vecMulVec z z)).IsSymm := force_transpose h.symm y _
  obtain ⟨ν, hν⟩ := eq_smul_of_mulVec hMs hz0 hz
  have h1 := h.trace_force_N (vecMulVec z z)
  rw [hν, smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, smul_eq_mul] at h1
  have e : perp z ⬝ᵥ (perp z ᵥ* N) = qf N (perp z) := by
    rw [qf, ← mulVec_transpose, h.Nsymm.eq]
  rw [e] at h1
  rcases mul_eq_zero.1 h1 with h1 | h1
  · rw [h1, zero_smul] at hν
    exact vloss_eq_zero_iff.2 (observe_eq_of_force_zero h.feas hν)
  · exfalso
    have h2 := h.invisible hN hz0 h1
    have h3 : vloss A y z = loss A y 0 := by
      rw [vloss, loss, loss, h2, observe_zero]
    linarith

/-- For `N ≥ 0` every feasible matrix lies above a feasible matrix of rank one. -/
theorem above (h : PlaneData A y N Xh) (hN : N.PosSemidef) {z : Fin 2 → ℝ}
    (hz : observe A (vecMulVec z z) = y) {Z : Mat 2} (hZ : Z.PosSemidef) (hZy : observe A Z = y) :
    ∃ τ : ℝ, 0 ≤ τ ∧ Z = vecMulVec z z + τ • N := by
  obtain ⟨τ, hτ⟩ := h.exists_smul (isSymm_vecMulVec z) (posSemidef_symm hZ) hz hZy
  refine ⟨τ, ?_, hτ⟩
  have h1 := posSemidef_qf hZ (perp z)
  rw [hτ, qf_add_smul, qf_vecMulVec, dot_perp] at h1
  have h2 := h.qf_perp_pos hN hz
  by_contra hcon
  push Not at hcon
  have := mul_neg_of_neg_of_pos hcon h2
  linarith

/-- The feasible matrix of rank one is unique. -/
theorem unique (h : PlaneData A y N Xh) (hN : N.PosSemidef) {z w : Fin 2 → ℝ}
    (hz : observe A (vecMulVec z z) = y) (hw : observe A (vecMulVec w w) = y) :
    vecMulVec z z = vecMulVec w w := by
  have hps : ∀ x : Fin 2 → ℝ, (vecMulVec x x).PosSemidef := fun x => by
    simpa using posSemidef_vecMulVec_self_star x
  obtain ⟨τ, hτ, e1⟩ := h.above hN hz (hps w) hw
  have h1 : qf (vecMulVec w w) (perp w) = 0 := by rw [qf_vecMulVec, dot_perp]; norm_num
  rw [e1, qf_add_smul, qf_vecMulVec] at h1
  have h2 := h.qf_perp_pos hN hw
  have h3 : τ = 0 := by
    have h4 := sq_nonneg (z ⬝ᵥ perp w)
    have h5 := mul_nonneg hτ h2.le
    have h6 : τ * qf N (perp w) = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_right h2.ne'
  rw [e1, h3, zero_smul, add_zero]

/-- The feasible matrix of rank one has the least trace. -/
theorem trace_le (h : PlaneData A y N Xh) (hN : N.PosSemidef) {z : Fin 2 → ℝ}
    (hz : observe A (vecMulVec z z) = y) {Z : Mat 2} (hZ : Z.PosSemidef) (hZy : observe A Z = y) :
    (vecMulVec z z).trace ≤ Z.trace := by
  obtain ⟨τ, hτ, e⟩ := h.above hN hz hZ hZy
  rw [e, trace_add, trace_smul, smul_eq_mul]
  have := mul_nonneg hτ hN.trace_nonneg
  linarith

end PlaneData

/-- If no nonzero `z zᵀ` is invisible, the loss bounds `z`. -/
theorem exists_bound_of_visible {A : Fin m → Mat n} (y : Fin m → ℝ)
    (hA : ∀ z : Fin n → ℝ, z ≠ 0 → observe A (vecMulVec z z) ≠ 0) (c : ℝ) :
    ∃ R, ∀ z, vloss A y z ≤ c → ‖z‖ ≤ R := by
  set g : (Fin n → ℝ) → ℝ := fun z => ∑ i, (z ⬝ᵥ (A i *ᵥ z)) ^ 2 with hg
  have hcg : Continuous g := by rw [hg]; fun_prop
  have hgs : ∀ (r : ℝ) (z : Fin n → ℝ), g (r • z) = r ^ 4 * g z := fun r z => by
    simp only [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hgpos : ∀ z, z ≠ 0 → 0 < g z := fun z hz => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => hA z hz ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
    ext i
    rw [observe_vecMulVec, Pi.zero_apply]
    exact pow_eq_zero_iff two_ne_zero |>.1 (h1 i (Finset.mem_univ i))
  set K := 4 * c + 2 * ∑ i, y i ^ 2 with hK
  have hgK : ∀ z, vloss A y z ≤ c → g z ≤ K := fun z hz => by
    rw [vloss_eq] at hz
    have h1 : g z ≤ ∑ i, (2 * (y i - z ⬝ᵥ (A i *ᵥ z)) ^ 2 + 2 * y i ^ 2) :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (2 * y i - z ⬝ᵥ (A i *ᵥ z))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  rcases (Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun z _ => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcon.ne']
    rw [he] at h1
    exact h1
  · obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne
      hcg.continuousOn
    have hz0 : z₀ ≠ 0 := by
      rintro rfl
      simp at hz₀
    have hμ := hgpos z₀ hz0
    refine ⟨max 1 (K / g z₀), fun z hz => ?_⟩
    by_contra hcon
    push Not at hcon
    rw [max_lt_iff] at hcon
    have hz1 : 0 < ‖z‖ := one_pos.trans hcon.1
    have h1 : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz1.ne']
    have h2 : g z₀ ≤ g (‖z‖⁻¹ • z) := hmin h1
    rw [hgs] at h2
    have h3 : g z₀ * ‖z‖ ^ 4 ≤ g z := by
      have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖z‖ ^ 4)
      have h5 : ‖z‖⁻¹ ^ 4 * g z * ‖z‖ ^ 4 = g z := by field_simp
      linarith
    have h6 := h3.trans (hgK z hz)
    have h7 := hcon.2
    rw [div_lt_iff₀ hμ] at h7
    have h8 : ‖z‖ ≤ ‖z‖ ^ 4 := le_self_pow₀ hcon.1.le (by norm_num)
    have h9 := mul_le_mul_of_nonneg_left h8 hμ.le
    linarith

end NuclearBiasDimension
