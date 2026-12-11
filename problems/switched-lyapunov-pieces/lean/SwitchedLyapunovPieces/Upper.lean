import SwitchedLyapunovPieces.Forms

set_option autoImplicit false

/-!
# The upper bounds

With `m` pieces the sum of the forms loses at most the factor `m`. For every system whose solutions
are bounded by a multiple of `exp (-a t)` a determinant-maximal element of the closed convex hull of
the matrices `exp (2 a t) Φᵀ Φ` is a form that loses at most the factor `n`.
-/

namespace SwitchedLyapunovPieces

open Matrix Filter Topology

variable {n N : ℕ}

/-- A symmetric matrix whose form is positive off zero is positive definite. -/
theorem posDef_of_quad {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (h : ∀ x, x ≠ 0 → 0 < quad P x) : P.PosDef :=
  .of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial P).trans hP) fun x hx => by
    rw [star_trivial]
    exact h x hx

/-- A symmetric matrix whose form is nonnegative is positive semidefinite. -/
theorem posSemidef_of_quad {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (h : ∀ x, 0 ≤ quad P x) : P.PosSemidef :=
  .of_dotProduct_mulVec_nonneg ((conjTranspose_eq_transpose_of_trivial P).trans hP) fun x => by
    rw [star_trivial]
    exact h x

theorem isSymm_of_posSemidef {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) : P.IsSymm :=
  (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.isHermitian

theorem quad_add_matrix (P R : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (P + R) x = quad P x + quad R x := by
  rw [quad, quad, quad, add_mulVec, dotProduct_add]

theorem quad_smul_matrix (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (c • P) x = c * quad P x := by
  rw [quad, quad, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quad_sum_matrix {ι : Type*} (s : Finset ι) (Q : ι → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : quad (∑ i ∈ s, Q i) x = ∑ i ∈ s, quad (Q i) x := by
  simp only [quad, sum_mulVec, dotProduct_sum]

theorem quad_congr_matrix (P S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (Sᵀ * P * S) x = quad P (S *ᵥ x) := by
  rw [quad, quad, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem Transition.nonneg {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    {Φ : Matrix (Fin n) (Fin n) ℝ} (h : Transition A t Φ) : 0 ≤ t := by
  induction h with
  | nil => exact le_rfl
  | arc _ hs _ ih => exact add_nonneg ih hs

/-- Transitions compose and their durations add up. -/
theorem Transition.comp {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {t s : ℝ}
    {Φ Ψ : Matrix (Fin n) (Fin n) ℝ} (hΦ : Transition A t Φ) (hΨ : Transition A s Ψ) :
    Transition A (s + t) (Φ * Ψ) := by
  induction hΦ with
  | nil => simpa using hΨ
  | arc i hs _ ih =>
    rw [← add_assoc, Matrix.mul_assoc]
    exact ih.arc i hs

/-- The sum of the pieces is a form that loses at most the number of pieces. -/
theorem HasMaxQuad.hasQuad {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {a : ℝ} (hm : 1 ≤ m)
    (h : HasMaxQuad A m a) : HasQuad A m a := by
  obtain ⟨Q, hQ, hV⟩ := h
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : ∀ x, maxQuad Q x ≤ quad (∑ i, Q i) x := fun x => by
    refine maxQuad_le hm fun i => ?_
    rw [quad_sum_matrix]
    exact Finset.single_le_sum (f := fun i => quad (Q i) x)
      (fun j _ => quad_nonneg (hQ j).posSemidef x) (Finset.mem_univ i)
  have hge : ∀ x, quad (∑ i, Q i) x ≤ m * maxQuad Q x := fun x => by
    rw [quad_sum_matrix]
    refine (Finset.sum_le_sum fun i _ => quad_le_maxQuad Q i x).trans (le_of_eq ?_)
    simp
  refine ⟨∑ i, Q i, posDef_of_quad ?_ fun x hx => ?_, fun t Φ hΦ x => ?_⟩
  · rw [Matrix.IsSymm, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => isSymm_of_posSemidef (hQ i).posSemidef
  · rw [quad_sum_matrix]
    exact Finset.sum_pos (fun i _ => quad_pos (hQ i) hx) Finset.univ_nonempty
  · refine (hge _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
    exact (hV t Φ hΦ x).trans (mul_le_mul_of_nonneg_left (hle x) (Real.exp_pos _).le)

/-- If `det (1 + s (M - 1)) ≤ 1` for small `s > 0`, then the trace of `M` is at most `n`. -/
theorem trace_le_of_det_le {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → (1 + s • (M - 1)).det ≤ 1) : M.trace ≤ n := by
  set c : ℝ → ℝ := fun s =>
    (det (1 + (Polynomial.X : Polynomial ℝ) • (M - 1).map Polynomial.C)).divX.divX.eval s
  have hc : Continuous c := Polynomial.continuous _
  have hlim : Tendsto (fun s => (M - 1).trace + c s * s) (𝓝[>] 0) (𝓝 ((M - 1).trace + c 0 * 0)) :=
    ((continuous_const.add (hc.mul continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (M - 1).trace + c s * s ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds one_pos)]
      with s hs0 hs1
    have hs : 0 < s := hs0
    have h1 := h s hs hs1
    rw [det_one_add_smul] at h1
    have h2 : ((M - 1).trace + c s * s) * s ≤ 0 := by
      simp only [c]
      nlinarith
    exact nonpos_of_mul_nonpos_left h2 hs
  have h0 := le_of_tendsto hlim hev
  rw [mul_zero, add_zero, trace_sub, trace_one, Fintype.card_fin] at h0
  linarith

/-- A positive semidefinite form is at most its trace times the sum of squares. -/
theorem quad_le_trace {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (y : Fin n → ℝ) :
    quad M y ≤ M.trace * ∑ i, y i ^ 2 := by
  obtain ⟨R, rfl⟩ := exists_gram hM
  have htr : (Rᵀ * R).trace = ∑ r, ∑ i, R r i ^ 2 := by
    rw [Finset.sum_comm, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_apply]
    exact Finset.sum_congr rfl fun r _ => (pow_two _).symm
  rw [quad_gram, htr, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R r) y

/-- A determinant-maximal positive definite element of a convex set of positive semidefinite
matrices dominates the others up to the factor `n`. -/
theorem quad_le_of_det_max {K : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : Convex ℝ K)
    (hpsd : ∀ P ∈ K, P.PosSemidef) {q : Matrix (Fin n) (Fin n) ℝ} (hq : q ∈ K) (hdet : 0 < q.det)
    (hmax : ∀ P ∈ K, P.det ≤ q.det) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ K) (x : Fin n → ℝ) :
    quad P x ≤ n * quad q x := by
  obtain ⟨D, hD⟩ := exists_gram (hpsd q hq)
  have hDdet : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [hD, det_mul, h0, mul_zero] at hdet
    exact lt_irrefl _ hdet
  have hDinv : D⁻¹ * D = 1 := nonsing_inv_mul D hDdet
  have hDinvT : Dᵀ * D⁻¹ᵀ = 1 := by rw [← transpose_mul, hDinv, transpose_one]
  set M := D⁻¹ᵀ * P * D⁻¹ with hM
  have hMP : Dᵀ * M * D = P := by
    rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hDinv, Matrix.mul_one,
      ← Matrix.mul_assoc, hDinvT, Matrix.one_mul]
  have hMpsd : M.PosSemidef := by
    refine posSemidef_of_quad ?_ fun y => ?_
    · rw [Matrix.IsSymm, hM, transpose_mul, transpose_mul, transpose_transpose,
        isSymm_of_posSemidef (hpsd P hP), Matrix.mul_assoc]
    · rw [hM, quad_congr_matrix]
      exact quad_nonneg (hpsd P hP) _
  have htr : M.trace ≤ n := by
    refine trace_le_of_det_le fun s hs hs1 => ?_
    have hmem : (1 - s) • q + s • P ∈ K := hK hq hP (by linarith) hs.le (by ring)
    have hfac : (1 - s) • q + s • P = Dᵀ * (1 + s • (M - 1)) * D := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hMP, ← hD, sub_smul, one_smul, smul_sub]
      abel
    have h1 := hmax _ hmem
    have h2 : (Dᵀ * (1 + s • (M - 1)) * D).det = q.det * (1 + s • (M - 1)).det := by
      rw [det_mul, det_mul, hD, det_mul]
      ring
    rw [hfac, h2] at h1
    by_contra hcon
    exact absurd h1 (not_le.2 ((lt_mul_iff_one_lt_right hdet).2 (not_le.1 hcon)))
  have hqy : quad q x = ∑ i, (D *ᵥ x) i ^ 2 := by rw [hD, quad_gram]
  rw [← hMP, quad_congr_matrix, hqy]
  exact (quad_le_trace hMpsd _).trans
    (mul_le_mul_of_nonneg_right htr (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- The normalized Gram matrices of the transitions. -/
def gramSet (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (a : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∃ t Φ, Transition A t Φ ∧ M = Real.exp (2 * a * t) • (Φᵀ * Φ)}

theorem isClosed_posSemidef : IsClosed {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} := by
  have h : {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} =
      {P | Pᵀ = P} ∩ ⋂ x : Fin n → ℝ, {P | 0 ≤ quad P x} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun hP => ⟨isSymm_of_posSemidef hP, quad_nonneg hP⟩,
      fun hP => posSemidef_of_quad hP.1 hP.2⟩
  rw [h]
  refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

theorem convex_posSemidef : Convex ℝ {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} := by
  intro P hP R hR c d hc hd _
  refine posSemidef_of_quad ?_ fun x => ?_
  · rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_smul, isSymm_of_posSemidef hP,
      isSymm_of_posSemidef hR]
  · rw [quad_add_matrix, quad_smul_matrix, quad_smul_matrix]
    exact add_nonneg (mul_nonneg hc (quad_nonneg hP x)) (mul_nonneg hd (quad_nonneg hR x))

theorem gramSet_subset_posSemidef (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    gramSet A a ⊆ {P | P.PosSemidef} := by
  rintro M ⟨t, Φ, -, rfl⟩
  refine posSemidef_of_quad ?_ fun x => ?_
  · rw [Matrix.IsSymm, transpose_smul, transpose_mul, transpose_transpose]
  · rw [quad_smul_matrix, quad_gram]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The entries of the normalized Gram matrices are bounded. -/
theorem ExpBounded.exists_entry_bound {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (h : ExpBounded A a) : ∃ B : ℝ, ∀ M ∈ gramSet A a, ∀ i j, M i j ∈ Set.Icc (-B) B := by
  obtain ⟨C, hC⟩ := h
  refine ⟨n * C ^ 2, ?_⟩
  rintro M ⟨t, Φ, hΦ, rfl⟩ i j
  have hentry : ∀ r c, |Φ r c| ≤ C * Real.exp (-a * t) := fun r c => by
    have h1 := hC t Φ hΦ (Pi.single c 1)
    rw [mulVec_single_one] at h1
    have h2 : ‖(Pi.single c 1 : Fin n → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro r
      by_cases hr : r = c
      · rw [hr, Pi.single_eq_same, norm_one]
      · rw [Pi.single_eq_of_ne hr, norm_zero]
        exact zero_le_one
    have h3 : |Φ r c| ≤ ‖Φ.col c‖ := norm_le_pi_norm (Φ.col c) r
    have h4 : (1 : ℝ) ≤ ‖(Pi.single c 1 : Fin n → ℝ)‖ := by
      have := norm_le_pi_norm (Pi.single c 1 : Fin n → ℝ) c
      rwa [Pi.single_eq_same, norm_one] at this
    rw [le_antisymm h2 h4, mul_one] at h1
    exact h3.trans h1
  rw [Set.mem_Icc, ← abs_le, Matrix.smul_apply, mul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hsum : |∑ r, Φᵀ i r * Φ r j| ≤ n * (C * Real.exp (-a * t)) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ r ∈ Finset.univ, |Φᵀ i r * Φ r j| ≤ (C * Real.exp (-a * t)) ^ 2 := fun r _ => by
      rw [transpose_apply, abs_mul, pow_two]
      exact mul_le_mul (hentry r i) (hentry r j) (abs_nonneg _)
        ((abs_nonneg _).trans (hentry r i))
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans (le_of_eq ?_)
  have he : Real.exp (2 * a * t) * Real.exp (-a * t) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  calc Real.exp (2 * a * t) * (n * (C * Real.exp (-a * t)) ^ 2)
      = n * C ^ 2 * (Real.exp (2 * a * t) * Real.exp (-a * t) ^ 2) := by ring
    _ = n * C ^ 2 := by rw [he, mul_one]

/-- A transition maps the closed convex hull of the normalized Gram matrices into itself. -/
theorem smul_congr_mem_hull {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {a s : ℝ}
    {Ψ : Matrix (Fin n) (Fin n) ℝ} (hΨ : Transition A s Ψ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ closure (convexHull ℝ (gramSet A a))) :
    Real.exp (2 * a * s) • (Ψᵀ * P * Ψ) ∈ closure (convexHull ℝ (gramSet A a)) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun P => Real.exp (2 * a * s) • (Ψᵀ * P * Ψ)
      map_add' := fun P R => by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := fun c P => by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply] }
  have hL : Continuous L := by
    change Continuous fun P : Matrix (Fin n) (Fin n) ℝ => Real.exp (2 * a * s) • (Ψᵀ * P * Ψ)
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
      (Real.exp (2 * a * s))
  have hmaps : Set.MapsTo L (convexHull ℝ (gramSet A a)) (convexHull ℝ (gramSet A a)) := by
    intro R hR
    have h1 : L R ∈ convexHull ℝ (L '' gramSet A a) := by
      rw [← L.image_convexHull]
      exact ⟨R, hR, rfl⟩
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨t, Φ, hΦ, rfl⟩, rfl⟩
    refine ⟨s + t, Φ * Ψ, hΦ.comp hΨ, ?_⟩
    change Real.exp (2 * a * s) • (Ψᵀ * (Real.exp (2 * a * t) • (Φᵀ * Φ)) * Ψ) = _
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Real.exp_add, transpose_mul, mul_add]
    simp only [Matrix.mul_assoc]
  exact hmaps.closure hL hP

/-- Every system whose solutions are bounded by a multiple of `exp (-a t)` has a form that loses at
most the factor `n`. -/
theorem ExpBounded.hasQuad {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (h : ExpBounded A a) :
    HasQuad A n a := by
  obtain ⟨B, hB⟩ := h.exists_entry_bound
  set K := closure (convexHull ℝ (gramSet A a)) with hKdef
  have hKconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hKpsd : ∀ P ∈ K, P.PosSemidef := fun P hP =>
    closure_minimal (convexHull_min (gramSet_subset_posSemidef A a) convex_posSemidef)
      isClosed_posSemidef hP
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-B) B
  have hboxcomp : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc
  have hboxconv : Convex ℝ box := convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hKbox : K ⊆ box := closure_minimal
    (convexHull_min (fun M hM i _ j _ => hB M hM i j) hboxconv) hboxcomp.isClosed
  have hKcomp : IsCompact K := hboxcomp.of_isClosed_subset isClosed_closure hKbox
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ K := by
    refine subset_closure (subset_convexHull ℝ _ ⟨0, 1, Transition.nil, ?_⟩)
    simp
  obtain ⟨q, hq, hmax⟩ := hKcomp.exists_isMaxOn ⟨1, hone⟩
    (continuous_id.matrix_det (A := fun P : Matrix (Fin n) (Fin n) ℝ => P)).continuousOn
  have hmax' : ∀ P ∈ K, P.det ≤ q.det := fun P hP => hmax hP
  have hdet : 0 < q.det := by
    have := hmax' 1 hone
    rw [det_one] at this
    linarith
  refine ⟨q, (hKpsd q hq).posDef_iff_det_ne_zero.2 hdet.ne', fun t Φ hΦ x => ?_⟩
  have h1 := quad_le_of_det_max hKconv hKpsd hq hdet hmax' (smul_congr_mem_hull hΦ hq) x
  rw [quad_smul_matrix, quad_congr_matrix] at h1
  have h2 : Real.exp (-2 * a * t) * Real.exp (2 * a * t) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff]
    ring
  calc quad q (Φ *ᵥ x)
      = Real.exp (-2 * a * t) * (Real.exp (2 * a * t) * quad q (Φ *ᵥ x)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp (-2 * a * t) * (n * quad q x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = n * (Real.exp (-2 * a * t) * quad q x) := by ring

end SwitchedLyapunovPieces
