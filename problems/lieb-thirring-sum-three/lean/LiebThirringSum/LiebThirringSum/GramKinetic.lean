import LiebThirringSum.OccupationKinetic
import LiebThirringSum.KatoChain

set_option autoImplicit false

/-!
# The kinetic energy inequality for finite-rank states `0 ≤ γ ≤ 1`

For a finite family `g_m ∈ H¹(ℝ³)` with the frame bound `Σ_m |⟨g_m, h⟩|² ≤ ‖h‖²` for every
`h ∈ L²(ℝ³)` (the operator `γ = Σ_m |g_m⟩⟨g_m|` satisfies `0 ≤ γ ≤ 1`), the kinetic energy
inequality for every number of orthonormal functions gives
`Σ_m ∫ |∇g_m|² ≥ K₃^cl ∫ (Σ_m |g_m|²)^{5/3}`.

The Gram matrix `A_{mn} = ⟨g_m, g_n⟩` is Hermitian. With its eigenvectors `v_k` and eigenvalues
`μ_k`, the combinations `w_k = Σ_m v_k(m) g_m` are orthogonal with `‖w_k‖² = μ_k`; the frame
bound at `h = w_k` gives `μ_k ≤ 1`; `Σ_k |w_k|² = Σ_m |g_m|²` pointwise, and the same holds for
each weak partial derivative. The occupation form at the occupations `μ_k` on the normalized
`w_k` closes the estimate.
-/

open MeasureTheory Finset
open scoped InnerProductSpace

namespace LiebThirringSum

theorem integrable_conj_mul {f h : E3 → ℂ} (hf : MemLp f 2) (hh : MemLp h 2) :
    Integrable fun x ↦ starRingEnd ℂ (f x) * h x :=
  hf.star.integrable_mul (q := 2) hh

/-- `⟨c f, d h⟩ = conj(c) d ⟨f, h⟩`. -/
theorem l2Inner_const_mul (c d : ℂ) (f h : E3 → ℂ) :
    l2Inner (fun x ↦ c * f x) (fun x ↦ d * h x) = starRingEnd ℂ c * d * l2Inner f h := by
  unfold l2Inner
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [map_mul]
  ring

section Gram

variable {ι : Type*} [Fintype ι]

theorem memLp_comb {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2) (a : ι → ℂ) :
    MemLp (fun x ↦ ∑ m, a m * g m x) 2 :=
  memLp_finsetSum _ fun m _ ↦ (hg m).const_mul (a m)

theorem l2Inner_comb_right {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2) {f : E3 → ℂ}
    (hf : MemLp f 2) (c : ι → ℂ) :
    l2Inner f (fun x ↦ ∑ n, c n * g n x) = ∑ n, c n * l2Inner f (g n) := by
  unfold l2Inner
  have hpt : ∀ x, starRingEnd ℂ (f x) * ∑ n, c n * g n x =
      ∑ n, c n * (starRingEnd ℂ (f x) * g n x) := by
    intro x
    rw [mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun n _ ↦ (integrable_conj_mul hf (hg n)).const_mul (c n)]
  exact sum_congr rfl fun n _ ↦ integral_const_mul _ _

theorem l2Inner_comb_left {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2) {f : E3 → ℂ}
    (hf : MemLp f 2) (a : ι → ℂ) :
    l2Inner (fun x ↦ ∑ m, a m * g m x) f = ∑ m, starRingEnd ℂ (a m) * l2Inner (g m) f := by
  unfold l2Inner
  have hpt : ∀ x, starRingEnd ℂ (∑ m, a m * g m x) * f x =
      ∑ m, starRingEnd ℂ (a m) * (starRingEnd ℂ (g m x) * f x) := by
    intro x
    rw [map_sum, sum_mul]
    exact sum_congr rfl fun m _ ↦ by rw [map_mul]; ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m _ ↦ (integrable_conj_mul (hg m) hf).const_mul _]
  exact sum_congr rfl fun m _ ↦ integral_const_mul _ _

/-- The Gram matrix `A_{mn} = ⟨g_m, g_n⟩` of a finite family of `L²(ℝ³)`. -/
noncomputable def gramC (g : ι → E3 → ℂ) : Matrix ι ι ℂ :=
  fun m n ↦ l2Inner (g m) (g n)

omit [Fintype ι] in
theorem gramC_isHermitian (g : ι → E3 → ℂ) : (gramC g).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, gramC, l2Inner]
  exact conj_integral_conj_mul (g n) (g m)

variable [DecidableEq ι]

/-- The `k`-th eigenvector `v_k` of the Gram matrix. -/
noncomputable def gramVec (g : ι → E3 → ℂ) (k m : ι) : ℂ :=
  (gramC_isHermitian g).eigenvectorBasis k m

/-- The `k`-th eigenvalue `μ_k` of the Gram matrix. -/
noncomputable def gramVal (g : ι → E3 → ℂ) (k : ι) : ℝ :=
  (gramC_isHermitian g).eigenvalues k

/-- `w_k = Σ_m v_k(m) g_m`. -/
noncomputable def gramComb (g : ι → E3 → ℂ) (k : ι) (x : E3) : ℂ :=
  ∑ m, gramVec g k m * g m x

theorem gramC_mulVec (g : ι → E3 → ℂ) (k m : ι) :
    ∑ n, gramVec g k n * l2Inner (g m) (g n) = (gramVal g k : ℂ) * gramVec g k m := by
  have h := congrFun ((gramC_isHermitian g).mulVec_eigenvectorBasis k) m
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at h
  rw [gramVal, gramVec, ← h]
  exact sum_congr rfl fun n _ ↦ mul_comm _ _

theorem gramVec_orthonormal (g : ι → E3 → ℂ) (k l : ι) :
    ∑ m, starRingEnd ℂ (gramVec g k m) * gramVec g l m = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (gramC_isHermitian g).eigenvectorBasis.orthonormal k l
  simpa [gramVec, PiLp.inner_apply, mul_comm] using h

theorem sum_norm_sq_gramVec (g : ι → E3 → ℂ) (k : ι) : ∑ m, ‖gramVec g k m‖ ^ 2 = 1 := by
  have h := gramVec_orthonormal g k k
  rw [if_pos rfl] at h
  simp only [conj_mul_self_eq] at h
  exact_mod_cast h

/-- Rotation by the eigenvectors keeps `Σ |·|²`: `Σ_k |Σ_m v_k(m) a_m|² = Σ_m |a_m|²`. -/
theorem sum_norm_sq_gram (g : ι → E3 → ℂ) (a : ι → ℂ) :
    ∑ k, ‖∑ m, gramVec g k m * a m‖ ^ 2 = ∑ m, ‖a m‖ ^ 2 := by
  have h := (gramC_isHermitian g).eigenvectorBasis.sum_sq_norm_inner_right
    (WithLp.toLp 2 fun m ↦ starRingEnd ℂ (a m))
  have hk : ∀ k, ⟪(gramC_isHermitian g).eigenvectorBasis k,
      (WithLp.toLp 2 fun m ↦ starRingEnd ℂ (a m) : EuclideanSpace ℂ ι)⟫_ℂ =
      starRingEnd ℂ (∑ m, gramVec g k m * a m) := by
    intro k
    simp [PiLp.inner_apply, gramVec, map_sum, mul_comm]
  simp only [hk, Complex.norm_conj] at h
  rw [h, EuclideanSpace.norm_sq_eq]
  simp

theorem l2Inner_gramComb {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2) (k l : ι) :
    l2Inner (gramComb g k) (gramComb g l) = if k = l then (gramVal g k : ℂ) else 0 := by
  have e : ∀ j, gramComb g j = fun x ↦ ∑ m, gramVec g j m * g m x := fun j ↦ rfl
  rw [e k, e l, l2Inner_comb_left hg (memLp_comb hg _)]
  simp_rw [l2Inner_comb_right hg (hg _), gramC_mulVec]
  have h2 : ∑ m, starRingEnd ℂ (gramVec g k m) * ((gramVal g l : ℂ) * gramVec g l m) =
      (gramVal g l : ℂ) * ∑ m, starRingEnd ℂ (gramVec g k m) * gramVec g l m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ ↦ by ring
  rw [h2, gramVec_orthonormal]
  split_ifs with hkl
  · rw [hkl, mul_one]
  · rw [mul_zero]

theorem integral_norm_sq_gramComb {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2) (k : ι) :
    ∫ x, ‖gramComb g k x‖ ^ 2 = gramVal g k := by
  rw [integral_norm_sq_eq, l2Inner_gramComb hg, if_pos rfl, Complex.ofReal_re]

theorem gramVal_nonneg {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2) (k : ι) :
    0 ≤ gramVal g k := by
  rw [← integral_norm_sq_gramComb hg k]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- The frame bound caps the eigenvalues of the Gram matrix at `1`. -/
theorem gramVal_le_one {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2)
    (hF : ∀ h : E3 → ℂ, MemLp h 2 → ∑ m, ‖l2Inner (g m) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2) (k : ι) :
    gramVal g k ≤ 1 := by
  have e : gramComb g k = fun x ↦ ∑ m, gramVec g k m * g m x := rfl
  have h := hF (gramComb g k) (e ▸ memLp_comb hg _)
  rw [integral_norm_sq_gramComb hg] at h
  have h1 : ∀ m, l2Inner (g m) (gramComb g k) = (gramVal g k : ℂ) * gramVec g k m := by
    intro m
    rw [e, l2Inner_comb_right hg (hg m), gramC_mulVec]
  simp only [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← mul_sum, sum_norm_sq_gramVec, mul_one] at h
  have h0 := gramVal_nonneg hg k
  nlinarith

end Gram

/-- A constant multiple of a weak partial derivative. -/
theorem isWeakPartialDeriv_const_mul (c : ℂ) {u g : E3 → ℂ} {i : Fin 3}
    (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ c * u x) (fun x ↦ c * g x) i := by
  intro φ hφ hφc
  have h1 := h φ hφ hφc
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h1, mul_neg]

/-- The occupation form over any finite index type. -/
theorem kineticOcc_fintype {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hK : ∀ N, KineticInequality N) (u : κ → E3 → ℂ) (G : κ → Fin 3 → E3 → ℂ) (ν : κ → ℝ)
    (hH : ∀ j, IsH1WithGradient (u j) (G j))
    (hON : ∀ j k, l2Inner (u j) (u k) = if j = k then 1 else 0)
    (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) :
    ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ j, ENNReal.ofReal (ν j) * kinetic (G j) := by
  let e := (Fintype.equivFin κ).symm
  have hON' : IsOrthonormalFamily fun k ↦ u (e k) := by
    intro k l
    rw [hON]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have h := kineticInequalityOcc_of_kinetic hK _ (fun k ↦ u (e k)) (fun k ↦ G (e k))
    (fun k ↦ ν (e k)) (fun k ↦ hH _) hON' fun k ↦ hν _
  have hd : ∀ x, ∑ k, ν (e k) * ‖u (e k) x‖ ^ 2 = ∑ j, ν j * ‖u j x‖ ^ 2 :=
    fun x ↦ e.sum_comp fun j ↦ ν j * ‖u j x‖ ^ 2
  have hk : ∑ k, ENNReal.ofReal (ν (e k)) * kinetic (G (e k)) =
      ∑ j, ENNReal.ofReal (ν j) * kinetic (G j) :=
    e.sum_comp fun j ↦ ENNReal.ofReal (ν j) * kinetic (G j)
  simp only [hd] at h
  rwa [hk] at h

section Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weak gradient `Σ_m v_k(m) ∇g_m` of `w_k`. -/
noncomputable def gramGrad (g : ι → E3 → ℂ) (G : ι → Fin 3 → E3 → ℂ) (k : ι) (i : Fin 3)
    (x : E3) : ℂ :=
  ∑ m, gramVec g k m * G m i x

theorem isH1_gramComb {g : ι → E3 → ℂ} {G : ι → Fin 3 → E3 → ℂ}
    (hH : ∀ m, IsH1WithGradient (g m) (G m)) (k : ι) :
    IsH1WithGradient (gramComb g k) (gramGrad g G k) :=
  ⟨memLp_comb (fun m ↦ (hH m).1) _, fun i ↦ ⟨memLp_comb (fun m ↦ ((hH m).2 i).1) _,
    isWeakPartialDeriv_fsum _ (fun m ↦ (hH m).1) (fun m ↦ ((hH m).2 i).1)
      fun m ↦ ((hH m).2 i).2⟩⟩

/-- `μ_k^{-1/2} w_k` for the eigenvalues `μ_k > 0`. -/
noncomputable def gramUnit (g : ι → E3 → ℂ) (k : {k // 0 < gramVal g k}) (x : E3) : ℂ :=
  (((Real.sqrt (gramVal g k))⁻¹ : ℝ) : ℂ) * gramComb g k x

/-- The weak gradient of `μ_k^{-1/2} w_k`. -/
noncomputable def gramUnitGrad (g : ι → E3 → ℂ) (G : ι → Fin 3 → E3 → ℂ)
    (k : {k // 0 < gramVal g k}) (i : Fin 3) (x : E3) : ℂ :=
  (((Real.sqrt (gramVal g k))⁻¹ : ℝ) : ℂ) * gramGrad g G k i x

theorem isH1_gramUnit {g : ι → E3 → ℂ} {G : ι → Fin 3 → E3 → ℂ}
    (hH : ∀ m, IsH1WithGradient (g m) (G m)) (k : {k // 0 < gramVal g k}) :
    IsH1WithGradient (gramUnit g k) (gramUnitGrad g G k) := by
  have h := isH1_gramComb hH k
  exact ⟨h.1.const_mul _, fun i ↦ ⟨(h.2 i).1.const_mul _,
    isWeakPartialDeriv_const_mul _ (h.2 i).2⟩⟩

theorem gramUnit_orthonormal {g : ι → E3 → ℂ} (hg : ∀ m, MemLp (g m) 2)
    (j k : {k // 0 < gramVal g k}) :
    l2Inner (gramUnit g j) (gramUnit g k) = if j = k then 1 else 0 := by
  have e : ∀ l : {k // 0 < gramVal g k}, gramUnit g l =
      fun x ↦ (((Real.sqrt (gramVal g l))⁻¹ : ℝ) : ℂ) * gramComb g l x := fun l ↦ rfl
  rw [e j, e k, l2Inner_const_mul, l2Inner_gramComb hg, Complex.conj_ofReal]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, if_pos rfl]
    have hpos := j.2
    have hs : Real.sqrt (gramVal g j) ^ 2 = gramVal g j := Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt (gramVal g j) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hr : (Real.sqrt (gramVal g j))⁻¹ * (Real.sqrt (gramVal g j))⁻¹ * gramVal g j = 1 := by
      rw [show (Real.sqrt (gramVal g j))⁻¹ * (Real.sqrt (gramVal g j))⁻¹ * gramVal g j =
        gramVal g j / Real.sqrt (gramVal g j) ^ 2 by ring, hs, div_self hpos.ne']
    exact_mod_cast hr
  · rw [if_neg hjk, if_neg fun h ↦ hjk (Subtype.ext h), mul_zero]

theorem gramVal_mul_norm_sq_gramUnit (g : ι → E3 → ℂ) (k : {k // 0 < gramVal g k}) (x : E3) :
    gramVal g k * ‖gramUnit g k x‖ ^ 2 = ‖gramComb g k x‖ ^ 2 := by
  have hpos := k.2
  have hs : Real.sqrt (gramVal g k) ^ 2 = gramVal g k := Real.sq_sqrt hpos.le
  have hs0 : 0 < Real.sqrt (gramVal g k) := Real.sqrt_pos.2 hpos
  simp only [gramUnit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs0,
    mul_pow, inv_pow, hs]
  field_simp

theorem kinetic_gramUnitGrad {g : ι → E3 → ℂ} {G : ι → Fin 3 → E3 → ℂ}
    (hH : ∀ m, IsH1WithGradient (g m) (G m)) (k : {k // 0 < gramVal g k}) :
    ENNReal.ofReal (gramVal g k) * kinetic (gramUnitGrad g G k) =
      kinetic (gramGrad g G k) := by
  have hpos := k.2
  have hs : Real.sqrt (gramVal g k) ^ 2 = gramVal g k := Real.sq_sqrt hpos.le
  have hs0 : 0 < Real.sqrt (gramVal g k) := Real.sqrt_pos.2 hpos
  rw [kinetic_eq_ofReal (isH1_gramUnit hH k), kinetic_eq_ofReal (isH1_gramComb hH k),
    ← ENNReal.ofReal_mul hpos.le]
  congr 1
  have hpt : ∀ i x, ‖gramUnitGrad g G k i x‖ ^ 2 =
      (gramVal g k)⁻¹ * ‖gramGrad g G k i x‖ ^ 2 := by
    intro i x
    simp only [gramUnitGrad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hs0, mul_pow, inv_pow, hs]
  simp_rw [hpt, integral_const_mul, ← mul_sum]
  field_simp

omit [DecidableEq ι] in
/-- **Operator form.** For a finite family `g_m ∈ H¹(ℝ³)` with the frame bound
`Σ_m |⟨g_m, h⟩|² ≤ ‖h‖²` for every `h ∈ L²(ℝ³)`, the kinetic energy inequality for every number
of orthonormal functions gives `K₃^cl ∫ (Σ_m |g_m|²)^{5/3} ≤ Σ_m ∫ |∇g_m|²`. -/
theorem kinetic_of_frame (hK : ∀ N, KineticInequality N) {g : ι → E3 → ℂ}
    {G : ι → Fin 3 → E3 → ℂ} (hH : ∀ m, IsH1WithGradient (g m) (G m))
    (hF : ∀ h : E3 → ℂ, MemLp h 2 → ∑ m, ‖l2Inner (g m) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2) :
    ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ m, ‖g m x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ m, kinetic (G m) := by
  classical
  have hg : ∀ m, MemLp (g m) 2 := fun m ↦ (hH m).1
  have hzero : ∀ᵐ x, ∀ k : {k // ¬ 0 < gramVal g k}, ‖gramComb g k x‖ ^ 2 = 0 := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hk0 : gramVal g k = 0 := le_antisymm (not_lt.1 k.2) (gramVal_nonneg hg k)
    have hint : Integrable fun x ↦ ‖gramComb g k x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (isH1_gramComb hH k).1.1).1 (isH1_gramComb hH k).1
    have h0 := integral_norm_sq_gramComb hg k
    rw [hk0] at h0
    exact (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).1 h0
  have hρ : ∀ᵐ x, ∑ m, ‖g m x‖ ^ 2 =
      ∑ k : {k // 0 < gramVal g k}, gramVal g k * ‖gramUnit g k x‖ ^ 2 := by
    filter_upwards [hzero] with x hx
    calc ∑ m, ‖g m x‖ ^ 2 = ∑ k, ‖gramComb g k x‖ ^ 2 :=
          (sum_norm_sq_gram g fun m ↦ g m x).symm
      _ = ∑ k : {k // 0 < gramVal g k}, ‖gramComb g k x‖ ^ 2 +
          ∑ k : {k // ¬ 0 < gramVal g k}, ‖gramComb g k x‖ ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype _ _).symm
      _ = _ := by
        rw [sum_eq_zero fun k _ ↦ hx k, add_zero]
        exact sum_congr rfl fun k _ ↦ (gramVal_mul_norm_sq_gramUnit g k x).symm
  have hocc := kineticOcc_fintype hK (gramUnit g) (gramUnitGrad g G) (fun k ↦ gramVal g k)
    (isH1_gramUnit hH) (gramUnit_orthonormal hg) fun k ↦ ⟨k.2.le, gramVal_le_one hg hF k⟩
  calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ m, ‖g m x‖ ^ 2) ^ ((5 : ℝ) / 3))
      = ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ k : {k // 0 < gramVal g k},
          gramVal g k * ‖gramUnit g k x‖ ^ 2) ^ ((5 : ℝ) / 3)) := by
        congr 1
        exact lintegral_congr_ae (hρ.mono fun x hx ↦ by simp only [hx])
    _ ≤ ∑ k : {k // 0 < gramVal g k},
          ENNReal.ofReal (gramVal g k) * kinetic (gramUnitGrad g G k) := hocc
    _ = ∑ k : {k // 0 < gramVal g k}, kinetic (gramGrad g G k) :=
        sum_congr rfl fun k _ ↦ kinetic_gramUnitGrad hH k
    _ ≤ ∑ k, kinetic (gramGrad g G k) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ 0 < gramVal g k)
          (fun k ↦ kinetic (gramGrad g G k))]
        exact le_self_add
    _ = ∑ m, kinetic (G m) := kinetic_sum_eq (fun k i ↦ ((isH1_gramComb hH k).2 i).1.1)
        (fun m i ↦ ((hH m).2 i).1.1) fun i x ↦ sum_norm_sq_gram g fun m ↦ G m i x

omit [DecidableEq ι] in
/-- A family with the frame bound that violates the inequality violates the kinetic energy
inequality for some number of orthonormal functions. -/
theorem exists_not_kinetic_of_frame {g : ι → E3 → ℂ} {G : ι → Fin 3 → E3 → ℂ}
    (hH : ∀ m, IsH1WithGradient (g m) (G m))
    (hF : ∀ h : E3 → ℂ, MemLp h 2 → ∑ m, ‖l2Inner (g m) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2)
    (hlt : ∑ m, kinetic (G m) <
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ m, ‖g m x‖ ^ 2) ^ ((5 : ℝ) / 3))) :
    ∃ N, ¬ KineticInequality N := by
  by_contra hc
  push Not at hc
  exact absurd (kinetic_of_frame hc hH hF) (not_le.2 hlt)

end Frame

end LiebThirringSum
