import NuclearBiasDimension.FlowMat

set_option autoImplicit false

/-!
# The first phase: estimates

`Q = e eᵀ` is the projection to the top eigenvector of `force A y 0`. While the trace is small the
part `Q U` of the factorised flow grows exponentially and the ratio `‖U - Q U‖² / ‖Q U‖²` decays.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix
open scoped Matrix.Norms.Frobenius

variable {n m : ℕ}

/-! ## The inner product -/

theorem ip_add_right (A B C : Mat n) : ip A (B + C) = ip A B + ip A C := by
  simp [ip, mul_add]

theorem ip_sub_right (A B C : Mat n) : ip A (B - C) = ip A B - ip A C := by
  simp [ip, mul_sub]

theorem ip_sub_left (A B C : Mat n) : ip (A - B) C = ip A C - ip B C := by
  simp [ip, sub_mul]

theorem ip_smul_left (c : ℝ) (A B : Mat n) : ip (c • A) B = c * ip A B := by
  simp [ip]

theorem ip_mul_right (A B C : Mat n) : ip A (B * C) = ip (Bᵀ * A) C := by
  simp [ip, mul_assoc]

theorem hasDeriv_normSq_mul (B : Mat n) {U : ℝ → Mat n} {U' : Mat n} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r => ‖B * U r‖ ^ 2) (2 * ip (B * U t) (B * U')) s t :=
  hasDeriv_normSq (h.const_mul B)

/-! ## The perturbation of the force -/

/-- The Lipschitz constant of the force. -/
noncomputable def forceC (A : Fin m → Mat n) : ℝ := ∑ i, ‖A i‖ ^ 2

theorem forceC_nonneg (A : Fin m → Mat n) : 0 ≤ forceC A :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem force_zero (A : Fin m → Mat n) (y : Fin m → ℝ) : force A y 0 = ∑ i, y i • A i := by
  simp [force, observe]

theorem force_sub_zero (A : Fin m → Mat n) (y : Fin m → ℝ) (X : Mat n) :
    ‖force A y X - force A y 0‖ ≤ forceC A * ‖X‖ := by
  rw [force_zero, force, ← Finset.sum_sub_distrib, forceC, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← sub_smul, sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs]
  calc |observe A X i| * ‖A i‖ ≤ ‖A i‖ * ‖X‖ * ‖A i‖ := by
        gcongr
        exact abs_trace_mul_le _ _
    _ = ‖A i‖ ^ 2 * ‖X‖ := by ring

theorem norm_gram_le (U : Mat n) : ‖U * Uᵀ‖ ≤ ‖U‖ ^ 2 := by
  refine (norm_mul_le _ _).trans (le_of_eq ?_)
  rw [frobenius_norm_transpose, pow_two]

theorem force_gram_sub_zero (A : Fin m → Mat n) (y : Fin m → ℝ) (U : Mat n) :
    ‖force A y (U * Uᵀ) - force A y 0‖ ≤ forceC A * ‖U‖ ^ 2 :=
  (force_sub_zero A y _).trans (mul_le_mul_of_nonneg_left (norm_gram_le U) (forceC_nonneg A))

/-- `force A y 0` has the simple top eigenvalue `μ₁ > 0` with unit eigenvector `e`; the other
eigenvalues are at most `μ₂`. -/
structure TopEig (A : Fin m → Mat n) (y : Fin m → ℝ) (e : Fin n → ℝ) (μ₁ μ₂ : ℝ) : Prop where
  symm : ∀ i, (A i).IsSymm
  unit : e ⬝ᵥ e = 1
  eig : force A y 0 *ᵥ e = μ₁ • e
  gap : ∀ w, w ⬝ᵥ e = 0 → w ⬝ᵥ (force A y 0 *ᵥ w) ≤ μ₂ * (w ⬝ᵥ w)
  lt : μ₂ < μ₁
  pos : 0 < μ₁

/-- The projection to the line of `e`. -/
def proj (e : Fin n → ℝ) : Mat n := vecMulVec e e

/-- The square of the part of `U` along `e`. -/
noncomputable def up (e : Fin n → ℝ) (U : Mat n) : ℝ := ‖proj e * U‖ ^ 2

/-- The square of the part of `U` orthogonal to `e`. -/
noncomputable def vp (e : Fin n → ℝ) (U : Mat n) : ℝ := ‖(1 - proj e) * U‖ ^ 2

theorem up_nonneg (e : Fin n → ℝ) (U : Mat n) : 0 ≤ up e U := sq_nonneg _

theorem vp_nonneg (e : Fin n → ℝ) (U : Mat n) : 0 ≤ vp e U := sq_nonneg _

theorem continuous_up (e : Fin n → ℝ) : Continuous (up e : Mat n → ℝ) := by
  unfold up
  fun_prop

theorem continuous_vp (e : Fin n → ℝ) : Continuous (vp e : Mat n → ℝ) := by
  unfold vp
  fun_prop

section Est

variable {A : Fin m → Mat n} {y : Fin m → ℝ} {e : Fin n → ℝ} {μ₁ μ₂ : ℝ}

theorem proj_transpose (e : Fin n → ℝ) : (proj e)ᵀ = proj e := transpose_vecMulVec e e

theorem proj_mul_proj (he : e ⬝ᵥ e = 1) : proj e * proj e = proj e := by
  rw [proj, vecMulVec_mul_vecMulVec, he, one_smul]

theorem TopEig.mul_proj (h : TopEig A y e μ₁ μ₂) : force A y 0 * proj e = μ₁ • proj e := by
  rw [proj, mul_vecMulVec, h.eig, smul_vecMulVec]

theorem up_eq_ip (he : e ⬝ᵥ e = 1) (U : Mat n) : up e U = ip (proj e * U) U := by
  rw [up, ← ip_self, ip_mul_right, proj_transpose, ← mul_assoc, proj_mul_proj he]

theorem up_add_vp (he : e ⬝ᵥ e = 1) (U : Mat n) : up e U + vp e U = ‖U‖ ^ 2 := by
  have h1 : (1 - proj e) * U = U - proj e * U := by rw [sub_mul, one_mul]
  have h2 : ip (proj e * U) (proj e * U) = ip (proj e * U) U := by
    rw [ip_mul_right, proj_transpose, ← mul_assoc, proj_mul_proj he]
  rw [up, vp, ← ip_self, ← ip_self, ← ip_self, h1, ip_sub_left, ip_sub_right, ip_sub_right,
    ip_comm U (proj e * U), h2]
  ring

theorem TopEig.up_deriv_ge (h : TopEig A y e μ₁ μ₂) (U : Mat n) :
    2 * μ₁ * up e U - 2 * forceC A * ‖U‖ ^ 3 * ‖proj e * U‖ ≤
      2 * ip (proj e * U) (proj e * rootField A y U) := by
  set D := force A y (U * Uᵀ) - force A y 0
  have hD : force A y (U * Uᵀ) = force A y 0 + D := by simp [D]
  have h1 : ip (proj e * U) (proj e * rootField A y U) =
      μ₁ * up e U + ip (proj e * U) (D * U) := by
    rw [ip_mul_right, proj_transpose, ← mul_assoc, proj_mul_proj h.unit, rootField, hD, add_mul,
      ip_add_right, ip_mul_right _ (force A y 0), force_transpose h.symm, ← mul_assoc, h.mul_proj,
      smul_mul, ip_smul_left, up_eq_ip h.unit]
  have h2 : |ip (proj e * U) (D * U)| ≤ ‖proj e * U‖ * (forceC A * ‖U‖ ^ 2 * ‖U‖) :=
    (abs_ip_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (force_gram_sub_zero A y U) (norm_nonneg _))) (norm_nonneg _))
  have h3 := (abs_le.1 h2).1
  rw [h1]
  linarith

theorem TopEig.ip_perp_le (h : TopEig A y e μ₁ μ₂) {W : Mat n} (hW : proj e * W = 0) :
    ip W (force A y 0 * W) ≤ μ₂ * ‖W‖ ^ 2 := by
  have hcol : ∀ j, (fun i => W i j) ⬝ᵥ e = 0 := fun j => by
    have h1 : ∀ i, e i * ((fun i => W i j) ⬝ᵥ e) = 0 := fun i => by
      have h2 : (proj e * W) i j = 0 := by rw [hW]; rfl
      rw [proj, vecMulVec_mul, vecMulVec_apply, vecMul, dotProduct_comm] at h2
      exact h2
    have h3 : (e ⬝ᵥ e) * ((fun i => W i j) ⬝ᵥ e) = 0 := by
      rw [dotProduct, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc, h1, mul_zero]
    rwa [h.unit, one_mul] at h3
  have h1 : ip W (force A y 0 * W) =
      ∑ j, (fun i => W i j) ⬝ᵥ (force A y 0 *ᵥ fun i => W i j) := by
    rw [ip_eq_sum, Finset.sum_comm]
    rfl
  have h2 : ‖W‖ ^ 2 = ∑ j, (fun i => W i j) ⬝ᵥ fun i => W i j := by
    rw [← ip_self, ip_eq_sum, Finset.sum_comm]
    rfl
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h.gap _ (hcol j)

theorem TopEig.vp_deriv_le (h : TopEig A y e μ₁ μ₂) (U : Mat n) :
    2 * ip ((1 - proj e) * U) ((1 - proj e) * rootField A y U) ≤
      2 * μ₂ * vp e U + 2 * forceC A * ‖U‖ ^ 3 * ‖(1 - proj e) * U‖ := by
  set D := force A y (U * Uᵀ) - force A y 0
  set W := (1 - proj e) * U with hWdef
  have hD : force A y (U * Uᵀ) = force A y 0 + D := by simp [D]
  have hPP : proj e * (1 - proj e) = 0 := by rw [mul_sub, mul_one, proj_mul_proj h.unit, sub_self]
  have hPP' : (1 - proj e) * proj e = 0 := by
    rw [sub_mul, one_mul, proj_mul_proj h.unit, sub_self]
  have hPW : proj e * W = 0 := by rw [hWdef, ← mul_assoc, hPP, zero_mul]
  have hWW : (1 - proj e) * W = W := by rw [sub_mul, one_mul, hPW, sub_zero]
  have hU : U = W + proj e * U := by rw [hWdef, sub_mul, one_mul, sub_add_cancel]
  have h0 : ip W (force A y 0 * U) = ip W (force A y 0 * W) := by
    conv_lhs => rw [hU]
    rw [mul_add, ip_add_right, ← mul_assoc _ (proj e) U, h.mul_proj, smul_mul, ip_comm W (μ₁ • _),
      ip_smul_left, ip_comm (proj e * U) W, ip_mul_right W (proj e) U, proj_transpose, hPW]
    simp [ip]
  have h1 : ip W ((1 - proj e) * rootField A y U) =
      ip W (force A y 0 * W) + ip W (D * U) := by
    rw [ip_mul_right, transpose_sub, transpose_one, proj_transpose, hWW, rootField, hD, add_mul,
      ip_add_right, h0]
  have h2 : |ip W (D * U)| ≤ ‖W‖ * (forceC A * ‖U‖ ^ 2 * ‖U‖) :=
    (abs_ip_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (force_gram_sub_zero A y U) (norm_nonneg _))) (norm_nonneg _))
  have h3 := (abs_le.1 h2).2
  have h4 := h.ip_perp_le hPW
  rw [h1, show vp e U = ‖W‖ ^ 2 from rfl]
  linarith

/-- The quotient rule for the ratio `q² / p²`. -/
theorem ratio_deriv_le {p q w c m₁ m₂ u' v' : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hpq : p ^ 2 + q ^ 2 = w ^ 2)
    (hu : 2 * m₁ * p ^ 2 - 2 * c * w ^ 3 * p ≤ u') (hv : v' ≤ 2 * m₂ * q ^ 2 + 2 * c * w ^ 3 * q) :
    (v' * p ^ 2 - q ^ 2 * u') / (p ^ 2) ^ 2 ≤
      -2 * (m₁ - m₂) * (q ^ 2 / p ^ 2) + 2 * c * w ^ 2 * (1 + q ^ 2 / p ^ 2) ^ 2 := by
  have hpw : p ≤ w := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg q]) hw |>.2
  have hqw : q ≤ w := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p]) hw |>.2
  have h1 : p * q * (p + q) ≤ w ^ 3 := by
    have h2 : p * q ≤ w ^ 2 / 2 := by nlinarith [sq_nonneg (p - q)]
    calc p * q * (p + q) ≤ w ^ 2 / 2 * (w + w) := by gcongr
      _ = w ^ 3 := by ring
  have h2 : v' * p ^ 2 - q ^ 2 * u' ≤ -2 * (m₁ - m₂) * (q ^ 2 * p ^ 2) + 2 * c * w ^ 2 * w ^ 4 := by
    have h3 := mul_le_mul_of_nonneg_right hv (sq_nonneg p)
    have h4 := mul_le_mul_of_nonneg_left hu (sq_nonneg q)
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * c * w ^ 3 by positivity)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  have h6 : w ^ 4 = (p ^ 2 + q ^ 2) ^ 2 := by rw [hpq]; ring
  rw [h6]
  field_simp

/-! ## Estimates on an interval -/

section Interval

variable {U : ℝ → Mat n} {a b δ K : ℝ}

/-- `U` solves the factorised equation on `[a, b]`, is not orthogonal to `e` and is small. -/
structure SmallOn (A : Fin m → Mat n) (y : Fin m → ℝ) (e : Fin n → ℝ) (U : ℝ → Mat n)
    (a b δ : ℝ) : Prop where
  ode : ∀ t ∈ Icc a b, HasDerivWithinAt U (rootField A y (U t)) (Icc a b) t
  pos : ∀ t ∈ Icc a b, 0 < up e (U t)
  small : ∀ t ∈ Icc a b, ‖U t‖ ^ 2 ≤ δ

theorem Icc_deriv_right {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivWithinAt f f' (Icc a b) t)
    (ht : t ∈ Ico a b) : HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

theorem up_hasDeriv (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (rootField A y (U t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s => up e (U s))
      (2 * ip (proj e * U t) (proj e * rootField A y (U t))) (Icc a b) t :=
  hasDeriv_normSq_mul _ (hU t ht)

theorem vp_hasDeriv (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (rootField A y (U t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s => vp e (U s))
      (2 * ip ((1 - proj e) * U t) ((1 - proj e) * rootField A y (U t))) (Icc a b) t :=
  hasDeriv_normSq_mul _ (hU t ht)

/-- The differential inequality of the ratio. -/
theorem TopEig.ratio_deriv (h : TopEig A y e μ₁ μ₂) (hU : SmallOn A y e U a b δ) {t : ℝ}
    (ht : t ∈ Icc a b) : ∃ R', HasDerivWithinAt (fun s => vp e (U s) / up e (U s)) R'
      (Icc a b) t ∧ R' ≤ -2 * (μ₁ - μ₂) * (vp e (U t) / up e (U t)) +
        2 * forceC A * ‖U t‖ ^ 2 * (1 + vp e (U t) / up e (U t)) ^ 2 := by
  refine ⟨_, (vp_hasDeriv hU.ode ht).div (up_hasDeriv hU.ode ht) (hU.pos t ht).ne', ?_⟩
  have hp : 0 < ‖proj e * U t‖ := by
    have h1 := hU.pos t ht
    rw [up] at h1
    exact lt_of_le_of_ne (norm_nonneg _) fun h2 => by simp [← h2] at h1
  exact ratio_deriv_le hp (norm_nonneg _) (norm_nonneg _) (forceC_nonneg A)
    (up_add_vp h.unit (U t)) (h.up_deriv_ge (U t)) (h.vp_deriv_le (U t))

/-- The ratio stays below a constant while the trace is small. -/
theorem TopEig.ratio_le (h : TopEig A y e μ₁ μ₂) (hU : SmallOn A y e U a b δ)
    (hδ : forceC A * δ * (1 + K) ^ 2 < (μ₁ - μ₂) * K) (ha : vp e (U a) ≤ K * up e (U a)) {t : ℝ}
    (ht : t ∈ Icc a b) : vp e (U t) ≤ K * up e (U t) := by
  have hab : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  choose! R' hR' hle using fun t => h.ratio_deriv hU (t := t)
  have h1 := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => vp e (U s) / up e (U s))
    (f' := R') (a := a) (b := b) (fun s hs => (hR' s hs).continuousWithinAt)
    (fun s hs => Icc_deriv_right (hR' s ⟨hs.1, hs.2.le⟩) hs) (B := fun _ => K) (B' := fun _ => 0)
    ((div_le_iff₀ (hU.pos a hab)).2 ha) (fun s => hasDerivAt_const s K) (fun s hs heq => ?_) ht
  · exact (div_le_iff₀ (hU.pos t ht)).1 h1
  · have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
    refine (hle s hs').trans_lt ?_
    rw [heq]
    have h2 : forceC A * ‖U s‖ ^ 2 * (1 + K) ^ 2 ≤ forceC A * δ * (1 + K) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU.small s hs') (forceC_nonneg A))
        (sq_nonneg _)
    linarith

/-- The growth rate of the part along `e`. -/
theorem TopEig.up_deriv_ge' (h : TopEig A y e μ₁ μ₂) {V : Mat n} (hK : 0 ≤ K)
    (hV : vp e V ≤ K * up e V) : (2 * μ₁ - 2 * forceC A * (1 + K) * ‖V‖ ^ 2) * up e V ≤
      2 * ip (proj e * V) (proj e * rootField A y V) := by
  refine le_trans ?_ (h.up_deriv_ge V)
  have h1 := up_add_vp h.unit V
  have h2 : ‖V‖ ^ 2 ≤ (1 + K) * up e V := by linarith
  have h3 : ‖V‖ * ‖proj e * V‖ ≤ (1 + K) * up e V := by
    rw [up] at h2 ⊢
    have h4 : ‖V‖ ≤ (1 + K) * ‖proj e * V‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      nlinarith
    nlinarith [norm_nonneg (proj e * V)]
  have h5 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 2 * forceC A * ‖V‖ ^ 2 by have := forceC_nonneg A; positivity)
  nlinarith

/-- A lower bound of the logarithmic derivative integrates. -/
theorem exp_growth {f f' g g' : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Icc a b, g' t * f t ≤ f' t) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    f s ≤ f t * Real.exp (g s - g t) := by
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => f r * Real.exp (-g r))
      (f' r * Real.exp (-g r) + f r * (Real.exp (-g r) * -g' r)) (Icc a b) r := fun r hr =>
    (hf r hr).mul ((hg r).neg.exp.hasDerivWithinAt)
  have hm : MonotoneOn (fun r => f r * Real.exp (-g r)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).mono interior_subset) (fun r hr => ?_)
    have h1 := hle r (interior_subset hr)
    nlinarith [Real.exp_pos (-g r)]
  have h1 := hm hs ht hst
  simp only at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (g s)).le
  rwa [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    mul_one, neg_add_eq_sub] at h2

/-- Exponential growth while the trace is small. -/
theorem TopEig.up_growth (h : TopEig A y e μ₁ μ₂) (hU : SmallOn A y e U a b δ) (hK : 0 ≤ K)
    (hδ : 2 * forceC A * δ * (1 + K) ≤ μ₁) (hr : ∀ t ∈ Icc a b, vp e (U t) ≤ K * up e (U t))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    up e (U s) ≤ up e (U t) * Real.exp (μ₁ * s - μ₁ * t) := by
  refine exp_growth (f := fun s => up e (U s)) (g := fun s => μ₁ * s) (g' := fun _ => μ₁)
    (fun r hr' => up_hasDeriv hU.ode hr')
    (fun r => by simpa using (hasDerivAt_id r).const_mul μ₁) (fun r hr' => ?_) hs ht hst
  refine le_trans ?_ (h.up_deriv_ge' hK (hr r hr'))
  refine mul_le_mul_of_nonneg_right ?_ (up_nonneg _ _)
  have h2 : forceC A * ‖U r‖ ^ 2 ≤ forceC A * δ :=
    mul_le_mul_of_nonneg_left (hU.small r hr') (forceC_nonneg A)
  nlinarith

/-- The ratio decays, up to the size of the trace. -/
theorem TopEig.ratio_decay (h : TopEig A y e μ₁ μ₂) (hU : SmallOn A y e U a b δ) (hK : 0 < K)
    (hδ : 2 * forceC A * δ * (1 + K) ≤ μ₁) (hr : ∀ t ∈ Icc a b, vp e (U t) ≤ K * up e (U t))
    {t : ℝ} (ht : t ∈ Icc a b) :
    vp e (U t) ≤ (K * Real.exp (-2 * (μ₁ - μ₂) * (t - a)) +
      (2 * forceC A * (1 + K) ^ 3 * δ + 1) / (2 * (μ₁ - μ₂)) * Real.exp (μ₁ * (t - b))) *
        up e (U t) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hγ : 0 < μ₁ - μ₂ := sub_pos.2 h.lt
  have hC := forceC_nonneg A
  have hδ0 : 0 ≤ δ := (sq_nonneg _).trans (hU.small t ht)
  set D := (2 * forceC A * (1 + K) ^ 3 * δ + 1) / (2 * (μ₁ - μ₂)) with hD
  have hD0 : 0 < D := by positivity
  choose! R' hR' hle using fun t => h.ratio_deriv hU (t := t)
  refine (div_le_iff₀ (hU.pos t ht)).1 <| image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s => vp e (U s) / up e (U s)) (f' := R') (a := a) (b := b)
    (fun s hs => (hR' s hs).continuousWithinAt)
    (fun s hs => Icc_deriv_right (hR' s ⟨hs.1, hs.2.le⟩) hs)
    (B := fun s => K * Real.exp (-2 * (μ₁ - μ₂) * (s - a)) + D * Real.exp (μ₁ * (s - b)))
    (B' := fun s => K * (Real.exp (-2 * (μ₁ - μ₂) * (s - a)) * (-2 * (μ₁ - μ₂))) +
      D * (Real.exp (μ₁ * (s - b)) * μ₁)) ?_ (fun s => ?_) (fun s hs heq => ?_) ht
  · have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    refine ((div_le_iff₀ (hU.pos a ha)).2 (hr a ha)).trans ?_
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have := Real.exp_pos (μ₁ * (a - b))
    nlinarith
  · have h1 : ∀ c d : ℝ, HasDerivAt (fun s => Real.exp (c * (s - d)))
        (Real.exp (c * (s - d)) * c) s := fun c d => by
      simpa using (((hasDerivAt_id s).sub_const d).const_mul c).exp
    exact ((h1 _ a).const_mul K).add ((h1 _ b).const_mul D)
  · have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
    refine (hle s hs').trans_lt ?_
    have h1 : vp e (U s) / up e (U s) ≤ K := (div_le_iff₀ (hU.pos s hs')).2 (hr s hs')
    have h2 : ‖U s‖ ^ 2 ≤ (1 + K) * (δ * Real.exp (μ₁ * (s - b))) := by
      have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
      have h3 := h.up_growth hU hK.le hδ hr hs' hb hs'.2
      have h4 : up e (U b) ≤ δ := by
        linarith [up_add_vp h.unit (U b), vp_nonneg e (U b), hU.small b hb]
      rw [← mul_sub] at h3
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (μ₁ * (s - b))).le
      have h6 := hr s hs'
      rw [← up_add_vp h.unit (U s)]
      have h7 : up e (U s) ≤ δ * Real.exp (μ₁ * (s - b)) := h3.trans h5
      nlinarith
    have h3 : 0 ≤ vp e (U s) / up e (U s) := div_nonneg (vp_nonneg _ _) (up_nonneg _ _)
    have h4 : 2 * forceC A * ‖U s‖ ^ 2 * (1 + vp e (U s) / up e (U s)) ^ 2 ≤
        2 * forceC A * ((1 + K) * (δ * Real.exp (μ₁ * (s - b)))) * (1 + K) ^ 2 := by
      gcongr
    rw [heq] at h4 ⊢
    set E := Real.exp (μ₁ * (s - b))
    have hE : 0 < E := Real.exp_pos _
    have h5 : 2 * (μ₁ - μ₂) * D = 2 * forceC A * (1 + K) ^ 3 * δ + 1 := by
      rw [hD]
      field_simp
    have h6 : 2 * (μ₁ - μ₂) * D * E = (2 * forceC A * (1 + K) ^ 3 * δ + 1) * E := by rw [h5]
    have h7 : 0 < D * (E * μ₁) := by have := h.pos; positivity
    nlinarith

end Interval

end Est

end NuclearBiasDimension
