import NuclearBiasDimension.Sanity
import NuclearBiasDimension.FlowOde

set_option autoImplicit false

/-!
# The factorised flow

`X = U Uᵀ` with `U' = M U`. Every flow from a positive semidefinite matrix has this form. This gives
existence, uniqueness, positivity and the linear bound of the trace.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ}

section Gram

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A positive semidefinite matrix is a Gram matrix. -/
theorem exists_root {X₀ : Mat n} (h : X₀.PosSemidef) : ∃ U₀ : Mat n, X₀ = U₀ * U₀ᵀ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
  refine ⟨Bᵀ, ?_⟩
  rw [transpose_transpose, hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

end Gram

open scoped Matrix.Norms.Frobenius

/-! ## Matrix functions of one variable -/

/-- The entry `(i, j)` as a continuous linear map. -/
noncomputable def entryL (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

@[simp] theorem entryL_apply (i j : Fin n) (X : Mat n) : entryL i j X = X i j := rfl

/-- The transposition as a continuous linear map. -/
noncomputable def transposeL : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

@[simp] theorem transposeL_apply (X : Mat n) : transposeL X = Xᵀ := rfl

/-- The trace as a continuous linear map. -/
noncomputable def traceL : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℝ)

@[simp] theorem traceL_apply (X : Mat n) : traceL X = X.trace := rfl

/-- `X ↦ X w` as a continuous linear map. -/
noncomputable def mulVecL (w : Fin n → ℝ) : Mat n →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ w
      map_add' := fun X Y => add_mulVec X Y w
      map_smul' := fun c X => smul_mulVec c X w }

@[simp] theorem mulVecL_apply (w : Fin n → ℝ) (X : Mat n) : mulVecL w X = X *ᵥ w := rfl

/-- A matrix function is differentiable if and only if its entries are. -/
theorem hasDeriv_mat {X : ℝ → Mat n} {X' : Mat n} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' s t ↔
      ∀ i j, HasDerivWithinAt (fun r => X r i j) (X' i j) s t := by
  constructor
  · intro h i j
    exact (entryL i j).hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have h1 : HasDerivWithinAt (fun r => ∑ i, ∑ j, X r i j • Matrix.single i j (1 : ℝ))
        (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) s t :=
      HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        (h i j).smul_const _
    have h2 : ∀ Y : Mat n, ∑ i, ∑ j, Y i j • Matrix.single i j (1 : ℝ) = Y := fun Y => by
      conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
      simp
    simpa only [h2] using h1

/-! ## The inner product of matrices -/

/-- The Frobenius inner product. -/
def ip (A B : Mat n) : ℝ := (Aᵀ * B).trace

theorem ip_eq_sum (A B : Mat n) : ip A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem ip_self (A : Mat n) : ip A A = ‖A‖ ^ 2 := by
  rw [ip_eq_sum, frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  simp [pow_two]

theorem abs_ip_le (A B : Mat n) : |ip A B| ≤ ‖A‖ * ‖B‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← ip_self, ← ip_self, ip_eq_sum, ip_eq_sum, ip_eq_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n => A p.1 p.2) (fun p => B p.1 p.2)

theorem ip_comm (A B : Mat n) : ip A B = ip B A := by
  simp only [ip_eq_sum, mul_comm]

theorem trace_mul_transpose_self (U : Mat n) : (U * Uᵀ).trace = ‖U‖ ^ 2 := by
  rw [trace_mul_comm, ← ip_self, ip]

theorem abs_trace_mul_le (A B : Mat n) : |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have h := abs_ip_le Aᵀ B
  rwa [ip, transpose_transpose, frobenius_norm_transpose] at h

/-! ## Force and loss -/

/-- Half the sum of the squared residuals. -/
noncomputable def loss (A : Fin m → Mat n) (y : Fin m → ℝ) (X : Mat n) : ℝ :=
  (∑ i, (y i - observe A X i) ^ 2) / 2

theorem force_transpose {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) (y : Fin m → ℝ) (X : Mat n) :
    (force A y X)ᵀ = force A y X := by
  simp only [force, transpose_sum, transpose_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [(hA i).eq]

/-- The field of the factorised flow. -/
def rootField (A : Fin m → Mat n) (y : Fin m → ℝ) (U : Mat n) : Mat n :=
  force A y (U * Uᵀ) * U

theorem contDiff_observe (A : Fin m → Mat n) (i : Fin m) :
    ContDiff ℝ 1 fun X : Mat n => observe A X i :=
  traceL.contDiff.comp (contDiff_const.mul contDiff_id)

theorem contDiff_force (A : Fin m → Mat n) (y : Fin m → ℝ) : ContDiff ℝ 1 (force A y) := by
  unfold force
  exact ContDiff.sum fun i _ => (contDiff_const.sub (contDiff_observe A i)).smul contDiff_const

theorem contDiff_rootField (A : Fin m → Mat n) (y : Fin m → ℝ) :
    ContDiff ℝ 1 (rootField A y) := by
  unfold rootField
  exact ((contDiff_force A y).comp (contDiff_id.mul transposeL.contDiff)).mul contDiff_id

theorem trace_force_mul (A : Fin m → Mat n) (y : Fin m → ℝ) (X Z : Mat n) :
    (force A y X * Z).trace = ∑ i, (y i - observe A X i) * observe A Z i := by
  simp [force, Finset.sum_mul, trace_sum, observe]

theorem ip_rootField (A : Fin m → Mat n) (y : Fin m → ℝ) (U : Mat n) :
    ip U (rootField A y U) = ∑ i, (y i - observe A (U * Uᵀ) i) * observe A (U * Uᵀ) i := by
  rw [← trace_force_mul, ip, rootField, trace_mul_comm, mul_assoc]

theorem ip_rootField_le (A : Fin m → Mat n) (y : Fin m → ℝ) (U : Mat n) :
    2 * ip U (rootField A y U) ≤ (∑ i, y i ^ 2) / 2 := by
  rw [ip_rootField, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (y i - 2 * observe A (U * Uᵀ) i)]

/-- The derivative of the square of the norm. -/
theorem hasDeriv_normSq {U : ℝ → Mat n} {U' : Mat n} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r => ‖U r‖ ^ 2) (2 * ip (U t) U') s t := by
  have h1 : HasDerivWithinAt (fun r => ∑ i, ∑ j, U r i j ^ 2)
      (∑ i, ∑ j, 2 * U t i j * U' i j) s t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => by
      have h2 := ((hasDeriv_mat.1 h) i j).mul ((hasDeriv_mat.1 h) i j)
      simp only [pow_two]
      exact h2.congr_deriv (by ring)
  have h2 : ∀ V : Mat n, ‖V‖ ^ 2 = ∑ i, ∑ j, V i j ^ 2 := fun V => by
    rw [← ip_self, ip_eq_sum]
    simp only [pow_two]
  simp only [h2]
  refine h1.congr_deriv ?_
  rw [ip_eq_sum, Finset.mul_sum]
  simp only [Finset.mul_sum, mul_assoc]

theorem hasDeriv_transpose {U : ℝ → Mat n} {U' : Mat n} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt U U' s t) : HasDerivWithinAt (fun r => (U r)ᵀ) U'ᵀ s t :=
  transposeL.hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDeriv_trace {U : ℝ → Mat n} {U' : Mat n} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt U U' s t) : HasDerivWithinAt (fun r => (U r).trace) U'.trace s t :=
  traceL.hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDeriv_mulVec {U : ℝ → Mat n} {U' : Mat n} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt U U' s t) (w : Fin n → ℝ) :
    HasDerivWithinAt (fun r => U r *ᵥ w) (U' *ᵥ w) s t :=
  (mulVecL w).hasFDerivAt.comp_hasDerivWithinAt t h

/-! ## The factorised flow -/

/-- `U` solves `U' = force (U Uᵀ) U` for `t ≥ 0` and starts at `U₀`. -/
def IsRoot (A : Fin m → Mat n) (y : Fin m → ℝ) (U₀ : Mat n) (U : ℝ → Mat n) : Prop :=
  U 0 = U₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt U (rootField A y (U t)) (Set.Ici 0) t

/-- The factorised flow exists for all times. -/
theorem root_exists (A : Fin m → Mat n) (y : Fin m → ℝ) (U₀ : Mat n) :
    ∃ U, IsRoot A y U₀ U := by
  refine ode_exists (contDiff_rootField A y) (H := fun V : Mat n => ‖V‖ ^ 2)
    (D := fun U V => 2 * ip U V) (fun U r V => ?_) (fun U U' s t h => hasDeriv_normSq h)
    (fun C => ⟨C + 1, fun V hV => ?_⟩)
    (c := (∑ i, y i ^ 2) / 2) (by positivity) (fun U => ip_rootField_le A y U) U₀
  · simp only [ip, Matrix.mul_smul, trace_smul, smul_eq_mul]
    ring
  · nlinarith [norm_nonneg V, sq_nonneg (‖V‖ - 1)]

theorem root_hasDeriv_gram {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) {y : Fin m → ℝ}
    {U : ℝ → Mat n} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt U (rootField A y (U t)) s t) :
    HasDerivWithinAt (fun r => U r * (U r)ᵀ) (force A y (U t * (U t)ᵀ) * (U t * (U t)ᵀ) +
      (U t * (U t)ᵀ) * force A y (U t * (U t)ᵀ)) s t := by
  refine (h.mul (hasDeriv_transpose h)).congr_deriv ?_
  simp only [rootField, transpose_mul, force_transpose hA, mul_assoc]

/-- The Gram matrix of the factorised flow is a flow. -/
theorem IsRoot.isFlow {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) {y : Fin m → ℝ} {U₀ : Mat n}
    {U : ℝ → Mat n} (h : IsRoot A y U₀ U) : IsFlow A y (U₀ * U₀ᵀ) fun t => U t * (U t)ᵀ :=
  ⟨by simp only [h.1], fun t ht => hasDeriv_mat.1 (root_hasDeriv_gram hA (h.2 t ht))⟩

/-- Two flows with the same initial value agree. -/
theorem flow_unique {A : Fin m → Mat n} {y : Fin m → ℝ} {X₀ : Mat n} {X Z : ℝ → Mat n}
    (hX : IsFlow A y X₀ X) (hZ : IsFlow A y X₀ Z) {t : ℝ} (ht : 0 ≤ t) : X t = Z t := by
  have hG : ContDiff ℝ 1 fun V : Mat n => force A y V * V + V * force A y V :=
    ((contDiff_force A y).mul contDiff_id).add (contDiff_id.mul (contDiff_force A y))
  exact ode_unique_Ici hG (fun s hs => hasDeriv_mat.2 (hX.2 s hs))
    (fun s hs => hasDeriv_mat.2 (hZ.2 s hs)) (hX.1.trans hZ.1.symm) t ht

/-- The global flow from `U₀ U₀ᵀ` is the Gram matrix of a factorised flow from `U₀`. -/
theorem flow_root {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) {y : Fin m → ℝ} {U₀ : Mat n}
    {X : ℝ → Mat n} (hX : IsFlow A y (U₀ * U₀ᵀ) X) :
    ∃ U, IsRoot A y U₀ U ∧ ∀ t, 0 ≤ t → X t = U t * (U t)ᵀ := by
  obtain ⟨U, hU⟩ := root_exists A y U₀
  exact ⟨U, hU, fun t ht => flow_unique hX (hU.isFlow hA) ht⟩

/-- Global existence of the flow. -/
theorem flow_exists {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) (y : Fin m → ℝ) {X₀ : Mat n}
    (h : X₀.PosSemidef) : ∃ X, IsFlow A y X₀ X := by
  obtain ⟨U₀, rfl⟩ := exists_root h
  obtain ⟨U, hU⟩ := root_exists A y U₀
  exact ⟨_, hU.isFlow hA⟩

theorem gram_posSemidef (U : Mat n) : (U * Uᵀ).PosSemidef := by
  simpa using posSemidef_self_mul_conjTranspose U

/-- The flow stays positive semidefinite (in particular symmetric). -/
theorem IsFlow.posSemidef {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) {y : Fin m → ℝ}
    {X₀ : Mat n} (h0 : X₀.PosSemidef) {X : ℝ → Mat n} (hX : IsFlow A y X₀ X) {t : ℝ}
    (ht : 0 ≤ t) : (X t).PosSemidef := by
  obtain ⟨U₀, rfl⟩ := exists_root h0
  obtain ⟨U, -, hU⟩ := flow_root hA hX
  rw [hU t ht]
  exact gram_posSemidef _

/-! ## Consequences for the factorised flow -/

section Root

variable {A : Fin m → Mat n} {y : Fin m → ℝ} {U₀ : Mat n} {U : ℝ → Mat n}

theorem IsRoot.hasDerivAt (h : IsRoot A y U₀ U) {t : ℝ} (ht : 0 < t) :
    HasDerivAt U (rootField A y (U t)) t :=
  (h.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsRoot.ode_Icc (h : IsRoot A y U₀ U) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt U (rootField A y (U t)) (Icc 0 T) t :=
  (h.2 t ht.1).mono fun _ hs => hs.1

theorem IsRoot.continuousOn (h : IsRoot A y U₀ U) : ContinuousOn U (Ici 0) :=
  fun t ht => (h.2 t ht).continuousWithinAt

theorem continuous_force_gram (A : Fin m → Mat n) (y : Fin m → ℝ) :
    Continuous fun V : Mat n => force A y (V * Vᵀ) :=
  (contDiff_force A y).continuous.comp (continuous_id.mul transposeL.continuous)

/-- The solution operator is injective. -/
theorem IsRoot.mulVec_ne_zero (h : IsRoot A y U₀ U) {w : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : U₀ *ᵥ w ≠ 0) : U t *ᵥ w ≠ 0 := by
  intro h0
  apply hw
  have hcU := h.continuousOn.mono (fun s hs => hs.1 : Icc 0 t ⊆ Ici 0)
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_force_gram A y).norm.comp_continuousOn hcU)).bddAbove
  have h1 := zero_left (z := fun s => U s * vecMulVec w w) (K := K) ht
    (hcU.mul continuousOn_const) (fun s hs => (h.hasDerivAt hs.1).mul_const _) (fun s hs => ?_)
    (by rw [mul_vecMulVec, h0, zero_vecMulVec])
  · rw [h.1, mul_vecMulVec] at h1
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hw0 : w ≠ 0 := fun hw0 => hne (by rw [hw0, mulVec_zero])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have h2 := congrFun (congrFun h1 i) j
    rw [vecMulVec_apply] at h2
    exact mul_ne_zero hi hj h2
  · rw [rootField, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hK (mem_image_of_mem _ ⟨hs.1.le, hs.2⟩)) (norm_nonneg _))

theorem IsRoot.hasDeriv_normSq (h : IsRoot A y U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ‖U s‖ ^ 2) (2 * ip (U t) (rootField A y (U t))) (Ici 0) t :=
  NuclearBiasDimension.hasDeriv_normSq (h.2 t ht)

/-- The trace grows at most linearly. -/
theorem IsRoot.normSq_le (h : IsRoot A y U₀ U) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ‖U t‖ ^ 2 ≤ ‖U a‖ ^ 2 + (∑ i, y i ^ 2) / 2 * (t - a) := by
  have h1 := le_add_of_deriv_le (h := fun s => ‖U (a + s)‖ ^ 2) (T := t - a)
    (h' := fun s => 2 * ip (U (a + s)) (rootField A y (U (a + s)))) (c := (∑ i, y i ^ 2) / 2)
    (fun s hs => ?_) (fun s _ => ip_rootField_le A y _) (t - a) ⟨by linarith, le_rfl⟩
  · simpa using h1
  · have h2 := h.hasDeriv_normSq (t := a + s) (by linarith [hs.1])
    have h3 := HasDerivWithinAt.scomp s h2 (((hasDerivAt_id s).const_add a).hasDerivWithinAt
      (s := Icc 0 (t - a))) (fun r hr => by
        have := hr.1
        simp only [mem_Ici]
        linarith)
    simpa [Function.comp_def] using h3

theorem hasDeriv_loss {s : Set ℝ} {t : ℝ} (hA : ∀ i, (A i).IsSymm)
    (h : HasDerivWithinAt U (rootField A y (U t)) s t) :
    HasDerivWithinAt (fun r => loss A y (U r * (U r)ᵀ)) (-2 * ‖rootField A y (U t)‖ ^ 2) s t := by
  have h1 := root_hasDeriv_gram hA h
  have h2 : ∀ i, HasDerivWithinAt (fun r => observe A (U r * (U r)ᵀ) i)
      (2 * (A i * (force A y (U t * (U t)ᵀ) * (U t * (U t)ᵀ))).trace) s t := fun i => by
    refine (hasDeriv_trace (h1.const_mul (A i))).congr_deriv ?_
    rw [mul_add, trace_add, two_mul]
    congr 1
    rw [← trace_transpose, transpose_mul, transpose_mul, force_transpose hA, (hA i).eq,
      transpose_mul, transpose_transpose, trace_mul_comm]
  have h4 := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (((h2 i).const_sub (y i)).pow 2)).div_const 2
  refine h4.congr_deriv ?_
  have h5 : ‖rootField A y (U t)‖ ^ 2 = ∑ i, (y i - observe A (U t * (U t)ᵀ) i) *
      (A i * (force A y (U t * (U t)ᵀ) * (U t * (U t)ᵀ))).trace := by
    have h6 := trace_force_mul A y (U t * (U t)ᵀ) (force A y (U t * (U t)ᵀ) * (U t * (U t)ᵀ))
    simp only [observe] at h6 ⊢
    rw [← h6, ← ip_self, ip, rootField, transpose_mul, force_transpose hA, mul_assoc,
      trace_mul_comm]
    simp only [mul_assoc]
  rw [h5, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The loss does not increase along the flow. -/
theorem IsRoot.loss_antitoneOn (hA : ∀ i, (A i).IsSymm) (h : IsRoot A y U₀ U) :
    AntitoneOn (fun t => loss A y (U t * (U t)ᵀ)) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hasDeriv_loss hA (h.2 t ht)).continuousWithinAt) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact ((hasDeriv_loss hA (h.2 t (le_of_lt ht))).hasDerivAt
      (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [((hasDeriv_loss hA (h.2 t (le_of_lt ht))).hasDerivAt (Ici_mem_nhds ht)).deriv]
    nlinarith [sq_nonneg ‖rootField A y (U t)‖]

end Root

end NuclearBiasDimension
