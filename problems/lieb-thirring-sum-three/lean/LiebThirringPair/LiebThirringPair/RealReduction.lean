import LiebThirringPair.Reality
import LiebThirringPair.Hypersimplex

set_option autoImplicit false

/-!
# Reduction of the kinetic energy inequality to real orthonormal families

For every `N`, the kinetic energy inequality `KineticInequality N` follows from the same
inequality for real-valued orthonormal families with real-valued weak gradients
(`KineticInequalityReal N`). The proof uses no spectral theory of the Laplacian:

* the real and imaginary parts `v_r` (`r ∈ Fin N ⊕ Fin N`) of a complex orthonormal family form a
  real family in `H¹(ℝ³)` with the same density `∑_r v_r² = ∑_j |u_j|²` and the same total kinetic
  energy;
* the Gram matrix `M_{rs} = ∫ v_r v_s` is diagonalised by an orthonormal basis `o_k` of `ℝ^R`;
  the rotated functions `f_k = ∑_r o_{kr} v_r` keep the pointwise density and the pointwise
  `∑ |∂_i ·|²`, are pairwise orthogonal with `∫ f_k² = d_k` (the eigenvalues), `∑_k d_k = N`,
  and `d_k ≤ 1` by Bessel's inequality for the complex family;
* with `e_k = f_k / √d_k` for `d_k > 0`, the left side `K ∫ (∑ ν_k e_k²)^{5/3}` is convex and the
  right side `∑ ν_k ∫ |∇e_k|²` is affine in the weights `ν`; at a vertex of the hypersimplex
  `{0 ≤ ν ≤ 1, ∑ ν = N}` the family `(e_k)_{ν_k = 1}` is a real orthonormal family of `N`
  functions, so the hypersimplex lemma carries the real inequality to `ν = d`, which is the
  complex family.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace LiebThirringPair

/-- The Gram matrix `M_{rs} = ∫ v_r v_s` of a finite family of real functions. -/
noncomputable def gramL2 {R : Type*} (v : R → E3 → ℝ) : Matrix R R ℝ :=
  fun r s ↦ ∫ x, v r x * v s x

theorem gramL2_isHermitian {R : Type*} (v : R → E3 → ℝ) : (gramL2 v).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, gramL2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Rotation by an orthonormal basis of `ℝ^R` keeps `∑_r w_r²`. -/
theorem sum_sq_comb {R : Type*} [Fintype R] (o : OrthonormalBasis R ℝ (EuclideanSpace ℝ R))
    (w : R → ℝ) : ∑ k, (∑ r, o k r * w r) ^ 2 = ∑ r, w r ^ 2 := by
  have h := o.sum_sq_norm_inner_right (WithLp.toLp 2 w)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [PiLp.inner_apply, mul_comm] using h

/-- Bessel's inequality for an orthonormal family of `L²(ℝ³)`. -/
theorem bessel_l2 {N : ℕ} {u : Fin N → E3 → ℂ} (hu : ∀ j, MemLp (u j) 2)
    (hO : IsOrthonormalFamily u) {e : E3 → ℂ} (he : MemLp e 2) :
    ∑ j, ‖l2Inner (u j) e‖ ^ 2 ≤ (l2Inner e e).re := by
  have hin : ∀ (f g : E3 → ℂ) (hf : MemLp f 2) (hg : MemLp g 2),
      ⟪hf.toLp f, hg.toLp g⟫_ℂ = l2Inner f g := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply, mul_comm]
  have hON : Orthonormal ℂ fun j ↦ (hu j).toLp (u j) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [hin _ _ (hu j) (hu k)]
    exact hO j k
  have hB := hON.sum_inner_products_le (s := Finset.univ) (he.toLp e)
  simp only [hin _ _ (hu _) he] at hB
  calc ∑ j, ‖l2Inner (u j) e‖ ^ 2 ≤ ‖he.toLp e‖ ^ 2 := hB
    _ = (l2Inner e e).re := by
      rw [@norm_sq_eq_re_inner ℂ, hin _ _ he he]
      rfl

theorem integral_mul_comb {R : Type*} [Fintype R] {v : R → E3 → ℝ} (hv : ∀ r, MemLp (v r) 2)
    (r : R) (b : R → ℝ) :
    ∫ x, v r x * ∑ s, b s * v s x = ∑ s, b s * gramL2 v r s := by
  have hpt : ∀ x, v r x * ∑ s, b s * v s x = ∑ s, b s * (v r x * v s x) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun s _ ↦ ?_]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul]; rfl
  · exact ((hv r).integrable_mul (q := 2) (hv s)).const_mul _

theorem integral_comb_mul_comb {R : Type*} [Fintype R] {v : R → E3 → ℝ}
    (hv : ∀ r, MemLp (v r) 2) (a b : R → ℝ) :
    ∫ x, (∑ r, a r * v r x) * (∑ s, b s * v s x) = ∑ r, a r * ∑ s, b s * gramL2 v r s := by
  have hpt : ∀ x, (∑ r, a r * v r x) * (∑ s, b s * v s x)
      = ∑ r, a r * (v r x * ∑ s, b s * v s x) := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hint : ∀ r, Integrable fun x ↦ v r x * ∑ s, b s * v s x := fun r ↦
    (hv r).integrable_mul (q := 2) (memLp_finsetSum _ fun s _ ↦ (hv s).const_mul (b s))
  simp_rw [hpt]
  rw [integral_finsetSum _ fun r _ ↦ ?_]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_mul_comb hv]
  · exact (hint r).const_mul _

section Spectral

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The `k`-th eigenvector of the Gram matrix applied to the family: `f_k = ∑_r o_{kr} v_r`. -/
noncomputable def eigComb (v : R → E3 → ℝ) (k : R) (x : E3) : ℝ :=
  ∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * v r x

theorem gram_mulVec_eig (v : R → E3 → ℝ) (k r : R) :
    ∑ s, (gramL2_isHermitian v).eigenvectorBasis k s * gramL2 v r s
      = (gramL2_isHermitian v).eigenvalues k * (gramL2_isHermitian v).eigenvectorBasis k r := by
  have h := congrFun ((gramL2_isHermitian v).mulVec_eigenvectorBasis k) r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

theorem eig_orthonormal (v : R → E3 → ℝ) (k l : R) :
    ∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * (gramL2_isHermitian v).eigenvectorBasis l r
      = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (gramL2_isHermitian v).eigenvectorBasis.orthonormal k l
  simpa [PiLp.inner_apply, mul_comm] using h

/-- `∫ v_r f_k = d_k o_{kr}`. -/
theorem integral_mul_eigComb {v : R → E3 → ℝ} (hv : ∀ r, MemLp (v r) 2) (r k : R) :
    ∫ x, v r x * eigComb v k x
      = (gramL2_isHermitian v).eigenvalues k * (gramL2_isHermitian v).eigenvectorBasis k r := by
  unfold eigComb
  rw [integral_mul_comb hv, gram_mulVec_eig]

/-- `∫ f_k f_l = d_k δ_{kl}`. -/
theorem integral_eigComb_mul {v : R → E3 → ℝ} (hv : ∀ r, MemLp (v r) 2) (k l : R) :
    ∫ x, eigComb v k x * eigComb v l x
      = if k = l then (gramL2_isHermitian v).eigenvalues k else 0 := by
  unfold eigComb
  rw [integral_comb_mul_comb hv]
  simp_rw [gram_mulVec_eig]
  have : ∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * ((gramL2_isHermitian v).eigenvalues l
      * (gramL2_isHermitian v).eigenvectorBasis l r)
      = (gramL2_isHermitian v).eigenvalues l * if k = l then 1 else 0 := by
    rw [← eig_orthonormal v k l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [this]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- The pointwise identity `∑_k f_k² = ∑_r v_r²`, also for any other family rotated the same way. -/
theorem sum_sq_eig (v : R → E3 → ℝ) (w : R → ℝ) :
    ∑ k, (∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * w r) ^ 2 = ∑ r, w r ^ 2 :=
  sum_sq_comb _ w

end Spectral

/-- Weak derivatives of finite linear combinations over any finite index type. -/
theorem isWeakPartialDeriv_fsum {R : Type*} [Fintype R] (c : R → ℂ) {u g : R → E3 → ℂ}
    {i : Fin 3} (hu : ∀ k, MemLp (u k) 2) (hg : ∀ k, MemLp (g k) 2)
    (h : ∀ k, IsWeakPartialDeriv (u k) (g k) i) :
    IsWeakPartialDeriv (fun x ↦ ∑ k, c k * u k x) (fun x ↦ ∑ k, c k * g k x) i := by
  intro φ hφ hφc
  have e1 : ∫ x, (∑ k, c k * u k x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = ∑ k, c k * ∫ x, u k x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · exact ((integrable_weak_left (hu k) hφ hφc i).const_mul (c k)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  have e2 : ∫ x, (∑ k, c k * g k x) * φ x = ∑ k, c k * ∫ x, g k x * φ x := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · exact ((integrable_weak_right (hg k) hφ hφc).const_mul (c k)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k φ hφ hφc]
  ring

/-- A real linear combination of real `H¹` functions, written with real values. -/
theorem isH1_realComb {R : Type*} [Fintype R] (a : R → ℝ) {v : R → E3 → ℝ}
    {gv : R → Fin 3 → E3 → ℝ}
    (h : ∀ r, IsH1WithGradient (fun x ↦ (v r x : ℂ)) (fun i x ↦ (gv r i x : ℂ))) :
    IsH1WithGradient (fun x ↦ ((∑ r, a r * v r x : ℝ) : ℂ))
      (fun i x ↦ ((∑ r, a r * gv r i x : ℝ) : ℂ)) := by
  have e1 : (fun x ↦ ((∑ r, a r * v r x : ℝ) : ℂ)) = fun x ↦ ∑ r, (a r : ℂ) * (v r x : ℂ) := by
    funext x; push_cast; rfl
  have e2 : ∀ i, (fun x ↦ ((∑ r, a r * gv r i x : ℝ) : ℂ))
      = fun x ↦ ∑ r, (a r : ℂ) * (gv r i x : ℂ) := by
    intro i; funext x; push_cast; rfl
  rw [e1]
  refine ⟨memLp_finsetSum _ fun r _ ↦ (h r).1.const_mul _, fun i ↦ ?_⟩
  simp only
  rw [e2 i]
  exact ⟨memLp_finsetSum _ fun r _ ↦ ((h r).2 i).1.const_mul _,
    isWeakPartialDeriv_fsum _ (fun r ↦ (h r).1) (fun r ↦ ((h r).2 i).1) fun r ↦ ((h r).2 i).2⟩

/-- Two families of gradients with the same pointwise `∑ |·|²` in each direction have the same
total kinetic energy. -/
theorem kinetic_sum_eq {J K : Type*} [Fintype J] [Fintype K] {A : J → Fin 3 → E3 → ℂ}
    {B : K → Fin 3 → E3 → ℂ} (hA : ∀ j i, AEStronglyMeasurable (A j i))
    (hB : ∀ k i, AEStronglyMeasurable (B k i))
    (h : ∀ i x, ∑ j, ‖A j i x‖ ^ 2 = ∑ k, ‖B k i x‖ ^ 2) :
    ∑ j, kinetic (A j) = ∑ k, kinetic (B k) := by
  unfold kinetic
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k i ↦ ∫⁻ x, ENNReal.ofReal (‖B k i x‖ ^ 2))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_finsetSum' _ fun j _ ↦
      ((hA j i).norm.aemeasurable.pow_const 2).ennreal_ofReal,
    ← lintegral_finsetSum' _ fun k _ ↦ ((hB k i).norm.aemeasurable.pow_const 2).ennreal_ofReal]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, h i x]

theorem norm_ofReal_sq (t : ℝ) : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `∫ |u|² = Re ⟨u, u⟩`. -/
theorem integral_norm_sq_eq {u : E3 → ℂ} : ∫ x, ‖u x‖ ^ 2 = (l2Inner u u).re := by
  unfold l2Inner
  have : ∀ x, starRingEnd ℂ (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp_rw [this]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- The kinetic energy inequality with the semiclassical constant for real-valued orthonormal
families with real-valued weak gradients. -/
def KineticInequalityReal (N : ℕ) : Prop :=
  ∀ (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ),
    (∀ j x, (u j x).im = 0) → (∀ j i x, (G j i x).im = 0) →
    (∀ j : Fin N, IsH1WithGradient (u j) (G j)) → IsOrthonormalFamily u →
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
        ≤ ∑ j : Fin N, kinetic (G j)

/-- **Reality reduction.** For every `N`, the kinetic energy inequality for real orthonormal
families implies it for complex orthonormal families. -/
theorem kineticInequality_of_real (N : ℕ) (hR : KineticInequalityReal N) :
    KineticInequality N := by
  classical
  intro u G hH hO
  -- the real family of real and imaginary parts, indexed by `Fin N ⊕ Fin N`
  set v : Fin N ⊕ Fin N → E3 → ℝ :=
    Sum.elim (fun j x ↦ (u j x).re) (fun j x ↦ (u j x).im) with hvdef
  set gv : Fin N ⊕ Fin N → Fin 3 → E3 → ℝ :=
    Sum.elim (fun j i x ↦ (G j i x).re) (fun j i x ↦ (G j i x).im) with hgvdef
  have hv : ∀ r, MemLp (v r) 2 := by
    rintro (j | j)
    · exact (hH j).1.re
    · exact (hH j).1.im
  have hvH : ∀ r, IsH1WithGradient (fun x ↦ (v r x : ℂ)) (fun i x ↦ (gv r i x : ℂ)) := by
    rintro (j | j)
    · exact isH1_re (hH j)
    · exact isH1_im (hH j)
  -- spectral data of the Gram matrix
  set o := (gramL2_isHermitian v).eigenvectorBasis with ho
  set d := (gramL2_isHermitian v).eigenvalues with hd
  set f := eigComb v with hfdef
  have hf : ∀ k x, f k x = ∑ r, o k r * v r x := fun k x ↦ rfl
  have hfL : ∀ k, MemLp (f k) 2 := fun k ↦ memLp_finsetSum _ fun r _ ↦ (hv r).const_mul _
  have hdens : ∀ x, density u x = ∑ k, f k x ^ 2 := by
    intro x
    rw [show (∑ k, f k x ^ 2) = ∑ k, (∑ r, o k r * v r x) ^ 2 from rfl,
      sum_sq_eig v fun r ↦ v r x]
    simp [density, Fintype.sum_sum_type, hvdef, norm_sq_eq_re_im, Finset.sum_add_distrib]
  set fg : Fin N ⊕ Fin N → Fin 3 → E3 → ℂ := fun k i x ↦ ((∑ r, o k r * gv r i x : ℝ) : ℂ)
    with hfgdef
  have hfgH : ∀ k, IsH1WithGradient (fun x ↦ ((∑ r, o k r * v r x : ℝ) : ℂ)) (fg k) :=
    fun k ↦ isH1_realComb (fun r ↦ o k r) hvH
  have hkin : ∑ j, kinetic (G j) = ∑ k, kinetic (fg k) := by
    refine kinetic_sum_eq (fun j i ↦ ((hH j).2 i).1.aestronglyMeasurable)
      (fun k i ↦ ((hfgH k).2 i).1.aestronglyMeasurable) fun i x ↦ ?_
    simp only [hfgdef, norm_ofReal_sq]
    rw [sum_sq_eig v fun r ↦ gv r i x]
    simp [Fintype.sum_sum_type, hgvdef, norm_sq_eq_re_im, Finset.sum_add_distrib]
  -- `d_k = ∫ f_k²`, `d_k ≥ 0`, `∑ d_k = N`
  have hdint : ∀ k, ∫ x, f k x * f k x = d k := by
    intro k
    simpa using integral_eigComb_mul hv k k
  have hd0 : ∀ k, 0 ≤ d k := fun k ↦ (hdint k) ▸ integral_nonneg fun x ↦ mul_self_nonneg _
  have hdsum : ∑ k, d k = N := by
    calc ∑ k, d k = ∑ k, ∫ x, f k x * f k x := by simp [hdint]
      _ = ∫ x, ∑ k, f k x * f k x :=
        (integral_finsetSum _ fun k _ ↦ (hfL k).integrable_mul (q := 2) (hfL k)).symm
      _ = ∫ x, ∑ j, ‖u j x‖ ^ 2 := by
        congr 1
        funext x
        rw [show (∑ j, ‖u j x‖ ^ 2) = density u x from rfl, hdens]
        simp [sq]
      _ = ∑ j, ∫ x, ‖u j x‖ ^ 2 := integral_finsetSum _ fun j _ ↦
        (memLp_two_iff_integrable_sq_norm (hH j).1.1).1 (hH j).1
      _ = ∑ _j : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_norm_sq_eq, hO j j]
        simp
      _ = N := by simp
  -- Bessel: `d_k ≤ 1`
  have hd1 : ∀ k, d k ≤ 1 := by
    intro k
    rcases (hd0 k).lt_or_eq with hpos | hz
    swap
    · rw [← hz]; exact zero_le_one
    set s := √(d k) with hsdef
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    have hss : s * s = d k := Real.mul_self_sqrt (hd0 k)
    set e : E3 → ℂ := fun x ↦ ((f k x / s : ℝ) : ℂ) with hedef
    have he : MemLp e 2 := by
      have h2 : MemLp (fun x ↦ ((f k x * s⁻¹ : ℝ) : ℂ)) 2 := ((hfL k).mul_const s⁻¹).ofReal
      have he' : e = fun x ↦ ((f k x * s⁻¹ : ℝ) : ℂ) := by
        funext x
        simp [hedef, div_eq_mul_inv]
      rw [he']
      exact h2
    have hee : (l2Inner e e).re = 1 := by
      rw [← integral_norm_sq_eq]
      simp only [hedef, norm_ofReal_sq]
      calc ∫ x, (f k x / s) ^ 2 = (∫ x, f k x * f k x) / (s * s) := by
            rw [← integral_div]
            congr 1
            funext x
            ring
        _ = 1 := by rw [hdint, hss, div_self hpos.ne']
    have hinner : ∀ j, ‖l2Inner (u j) e‖ ^ 2 = ((∫ x, v (Sum.inl j) x * f k x) ^ 2
        + (∫ x, v (Sum.inr j) x * f k x) ^ 2) / (s * s) := by
      intro j
      have hint : Integrable fun x ↦ starRingEnd ℂ (u j x) * e x := integrable_l2Inner (hH j).1 he
      have h1 := Complex.reCLM.integral_comp_comm hint
      have h2 := Complex.imCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, hedef, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, zero_add, neg_mul] at h1 h2
      rw [norm_sq_eq_re_im]
      unfold l2Inner
      rw [← h1, ← h2, integral_neg]
      simp only [hvdef, Sum.elim_inl, Sum.elim_inr]
      rw [show (∫ x, (u j x).re * (f k x / s)) = (∫ x, (u j x).re * f k x) / s by
          rw [← integral_div]; congr 1; funext x; ring,
        show (∫ x, (u j x).im * (f k x / s)) = (∫ x, (u j x).im * f k x) / s by
          rw [← integral_div]; congr 1; funext x; ring]
      field_simp
    have hB := bessel_l2 (fun j ↦ (hH j).1) hO he
    rw [hee] at hB
    calc d k = d k * ∑ r, o k r * o k r := by
          rw [show (∑ r, o k r * o k r) = 1 by simpa using eig_orthonormal v k k, mul_one]
      _ = ∑ j, ‖l2Inner (u j) e‖ ^ 2 := by
        have hI : ∀ r, ∫ x, v r x * f k x = d k * o k r := fun r ↦ integral_mul_eigComb hv r k
        simp only [hinner, hI, hss]
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp
      _ ≤ 1 := hB
  -- `f_k = 0` almost everywhere when `d_k = 0`
  have hff : ∀ k l, ∫ x, f k x * f l x = if k = l then d k else 0 :=
    fun k l ↦ integral_eigComb_mul hv k l
  have hfz : ∀ k, ¬ 0 < d k → ∀ᵐ x, f k x = 0 := by
    intro k hk
    have h0 : d k = 0 := le_antisymm (not_lt.1 hk) (hd0 k)
    have hI : ∫ x, f k x * f k x = 0 := by rw [hdint, h0]
    have h := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f k x))
      ((hfL k).integrable_mul (q := 2) (hfL k))).1 hI
    filter_upwards [h] with x hx
    simpa using hx
  -- the normalised eigenfunctions of positive weight
  let ι := {k : Fin N ⊕ Fin N // 0 < d k}
  set a : ι → Fin N ⊕ Fin N → ℝ := fun k r ↦ o k.1 r / √(d k.1) with hadef
  set E : ι → E3 → ℝ := fun k x ↦ ∑ r, a k r * v r x with hEdef
  set eg : ι → Fin 3 → E3 → ℂ := fun k i x ↦ ((∑ r, a k r * gv r i x : ℝ) : ℂ) with hegdef
  have hEH : ∀ k, IsH1WithGradient (fun x ↦ (E k x : ℂ)) (eg k) :=
    fun k ↦ isH1_realComb (a k) hvH
  have hEf : ∀ k x, E k x = f k.1 x / √(d k.1) := by
    intro k x
    simp only [hEdef, hadef, hf, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hdE : ∀ k x, d k.1 * E k x ^ 2 = f k.1 x ^ 2 := by
    intro k x
    have := k.2.ne'
    rw [hEf, div_pow, Real.sq_sqrt (hd0 _)]
    field_simp
  have hEO : ∀ k l : ι, l2Inner (fun x ↦ (E k x : ℂ)) (fun x ↦ (E l x : ℂ))
      = if k = l then 1 else 0 := by
    intro k l
    unfold l2Inner
    have hpt : ∀ x, starRingEnd ℂ (E k x : ℂ) * (E l x : ℂ)
        = ((f k.1 x * f l.1 x / (√(d k.1) * √(d l.1)) : ℝ) : ℂ) := by
      intro x
      rw [Complex.conj_ofReal, hEf, hEf]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_complex_ofReal, integral_div, hff]
    by_cases hkl : k = l
    · subst hkl
      have := k.2.ne'
      simp [Real.mul_self_sqrt (hd0 _), this]
    · have : k.1 ≠ l.1 := fun h ↦ hkl (Subtype.ext h)
      simp [this, hkl]
  have hkE : ∀ k : ι, ENNReal.ofReal (d k.1) * kinetic (eg k) = kinetic (fg k.1) := by
    intro k
    unfold kinetic
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (hd0 _)]
    congr 1
    simp only [hegdef, hfgdef, norm_ofReal_sq]
    have h : ∑ r, a k r * gv r i x = (∑ r, o k.1 r * gv r i x) / √(d k.1) := by
      simp only [hadef, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have := k.2.ne'
    rw [h, div_pow, Real.sq_sqrt (hd0 _)]
    field_simp
  -- the two functions on the hypersimplex of weights
  set Φ : (ι → ℝ) → ENNReal := fun ν ↦ ENNReal.ofReal Kcl3 *
    ∫⁻ x, ENNReal.ofReal ((∑ k, ν k * E k x ^ 2) ^ ((5 : ℝ) / 3)) with hΦdef
  set Ψ : (ι → ℝ) → ENNReal := fun ν ↦ ∑ k, ENNReal.ofReal (ν k) * kinetic (eg k) with hΨdef
  have hEm : ∀ k, AEMeasurable (E k) := fun k ↦
    (memLp_finsetSum _ fun r _ ↦ (hv r).const_mul (a k r)).aestronglyMeasurable.aemeasurable
  have hconv : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        Φ (θ • x + (1 - θ) • y) ≤ ENNReal.ofReal θ * Φ x + ENNReal.ofReal (1 - θ) * Φ y := by
    intro x y hx hy θ h0 h1
    have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
    have hA : ∀ z, 0 ≤ ∑ k, x k * E k z ^ 2 :=
      fun z ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx k).1 (sq_nonneg _)
    have hB : ∀ z, 0 ≤ ∑ k, y k * E k z ^ 2 :=
      fun z ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hy k).1 (sq_nonneg _)
    have hAm : AEMeasurable fun z ↦
        ENNReal.ofReal θ * ENNReal.ofReal ((∑ k, x k * E k z ^ 2) ^ ((5 : ℝ) / 3)) :=
      (((Finset.aemeasurable_fun_sum _ fun k _ ↦
        ((hEm k).pow_const 2).const_mul (x k)).pow_const _).ennreal_ofReal).const_mul _
    have hpt : ∀ z, ENNReal.ofReal ((∑ k, (θ • x + (1 - θ) • y) k * E k z ^ 2) ^ ((5 : ℝ) / 3))
        ≤ ENNReal.ofReal θ * ENNReal.ofReal ((∑ k, x k * E k z ^ 2) ^ ((5 : ℝ) / 3))
          + ENNReal.ofReal (1 - θ) * ENNReal.ofReal ((∑ k, y k * E k z ^ 2) ^ ((5 : ℝ) / 3)) := by
      intro z
      have hs : ∑ k, (θ • x + (1 - θ) • y) k * E k z ^ 2
          = θ * ∑ k, x k * E k z ^ 2 + (1 - θ) * ∑ k, y k * E k z ^ 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hc := (convexOn_rpow (p := (5 : ℝ) / 3) (by norm_num)).2 (Set.mem_Ici.2 (hA z))
        (Set.mem_Ici.2 (hB z)) h0 h1' (by ring)
      simp only [smul_eq_mul] at hc
      rw [hs, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1',
        ← ENNReal.ofReal_add (mul_nonneg h0 (Real.rpow_nonneg (hA z) _))
          (mul_nonneg h1' (Real.rpow_nonneg (hB z) _))]
      exact ENNReal.ofReal_le_ofReal hc
    calc Φ (θ • x + (1 - θ) • y)
        ≤ ENNReal.ofReal Kcl3 * ∫⁻ z,
          (ENNReal.ofReal θ * ENNReal.ofReal ((∑ k, x k * E k z ^ 2) ^ ((5 : ℝ) / 3))
          + ENNReal.ofReal (1 - θ) * ENNReal.ofReal ((∑ k, y k * E k z ^ 2) ^ ((5 : ℝ) / 3))) := by
          simp only [hΦdef]
          gcongr with z
          exact hpt z
      _ = ENNReal.ofReal θ * Φ x + ENNReal.ofReal (1 - θ) * Φ y := by
          rw [lintegral_add_left' hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [hΦdef]
          ring
  have hconc : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ENNReal.ofReal θ * Ψ x + ENNReal.ofReal (1 - θ) * Ψ y ≤ Ψ (θ • x + (1 - θ) • y) := by
    intro x y hx hy θ h0 h1
    have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
    refine le_of_eq ?_
    simp only [hΨdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg h0 (hx k).1) (mul_nonneg h1' (hy k).1),
      ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h1']
    ring
  -- the vertices: real orthonormal subfamilies of size `N`
  have hvert : ∀ S : Finset ι, S.card = N → Φ (vertexOf S) ≤ Ψ (vertexOf S) := by
    intro S hS
    have hc : Fintype.card S = N := by rw [Fintype.card_coe, hS]
    set σ : Fin N ≃ S := (Fintype.equivFinOfCardEq hc).symm with hσ
    have hO' : IsOrthonormalFamily fun m x ↦ (E (σ m).1 x : ℂ) := by
      intro m m'
      rw [hEO]
      by_cases h : m = m'
      · subst h
        simp
      · rw [if_neg h, if_neg fun h' ↦ h (σ.injective (Subtype.ext h'))]
    have key := hR (fun m x ↦ (E (σ m).1 x : ℂ)) (fun m ↦ eg (σ m).1)
      (fun m x ↦ Complex.ofReal_im _) (fun m i x ↦ Complex.ofReal_im _) (fun m ↦ hEH _) hO'
    have hsum : ∀ g : ι → ℝ, ∑ k, vertexOf S k * g k = ∑ m, g (σ m).1 := by
      intro g
      rw [Equiv.sum_comp σ (fun s ↦ g s.1), Finset.sum_coe_sort S g]
      simp [vertexOf]
    have hsumE : ∀ g : ι → ENNReal,
        ∑ k, ENNReal.ofReal (vertexOf S k) * g k = ∑ m, g (σ m).1 := by
      intro g
      rw [Equiv.sum_comp σ (fun s ↦ g s.1), Finset.sum_coe_sort S g]
      have h : ∀ k, ENNReal.ofReal (vertexOf S k) = if k ∈ S then 1 else 0 := by
        intro k
        unfold vertexOf
        split_ifs <;> simp
      simp [h]
    simp only [hΦdef, hΨdef]
    rw [hsumE]
    refine le_trans (le_of_eq ?_) key
    congr 2
    funext x
    rw [hsum]
    simp [density]
  -- the weights `d_k` of positive part lie on the hypersimplex
  have hνb : ∀ k : ι, 0 ≤ d k.1 ∧ d k.1 ≤ 1 := fun k ↦ ⟨hd0 _, hd1 _⟩
  have hsubF : ∀ g : Fin N ⊕ Fin N → ℝ,
      ∑ k : ι, g k.1 = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < d k), g k :=
    fun g ↦ (Finset.sum_subtype _ (by simp) g).symm
  have hνs : ∑ k : ι, d k.1 = N := by
    rw [hsubF d, ← hdsum]
    exact Finset.sum_filter_of_ne fun k _ hk ↦ lt_of_le_of_ne (hd0 k) (Ne.symm hk)
  have hmain := le_on_hypersimplex N Φ Ψ hconv hconc hvert (fun k ↦ d k.1) hνb hνs
  calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
      = Φ (fun k ↦ d k.1) := by
        simp only [hΦdef]
        congr 1
        refine lintegral_congr_ae ?_
        have hall : ∀ᵐ x, ∀ k, ¬ 0 < d k → f k x = 0 :=
          ae_all_iff.2 fun k ↦ by
            by_cases hk : 0 < d k
            · exact Filter.Eventually.of_forall fun x h ↦ absurd hk h
            · exact (hfz k hk).mono fun x hx _ ↦ hx
        filter_upwards [hall] with x hx
        rw [hdens]
        have h1 : ∑ k, f k x ^ 2 = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < d k), f k x ^ 2 := by
          refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
          by_contra h
          exact hk (by rw [hx k h]; ring)
        rw [h1, ← hsubF (fun k ↦ f k x ^ 2)]
        simp only [hdE]
    _ ≤ Ψ (fun k ↦ d k.1) := hmain
    _ = ∑ k : ι, kinetic (fg k.1) := by
        simp only [hΨdef]
        exact Finset.sum_congr rfl fun k _ ↦ hkE k
    _ = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < d k), kinetic (fg k) :=
        (Finset.sum_subtype (Finset.univ.filter fun k ↦ 0 < d k) (fun k ↦ by simp)
          (fun k ↦ kinetic (fg k))).symm
    _ ≤ ∑ k, kinetic (fg k) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ j, kinetic (G j) := hkin.symm

/-- For every `N`, the kinetic energy inequality is equivalent to its real form. -/
theorem kineticInequality_iff_real (N : ℕ) : KineticInequality N ↔ KineticInequalityReal N :=
  ⟨fun h u G _ _ hH hO ↦ h u G hH hO, kineticInequality_of_real N⟩

/-- The case `N = 2` is equivalent to the inequality for real orthonormal pairs. -/
theorem statement_iff_real : Statement ↔ KineticInequalityReal 2 :=
  kineticInequality_iff_real 2

end LiebThirringPair
