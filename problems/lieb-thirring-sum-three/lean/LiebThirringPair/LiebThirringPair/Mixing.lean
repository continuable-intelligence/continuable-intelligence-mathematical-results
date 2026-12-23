import LiebThirringPair.Sanity

set_option autoImplicit false

/-!
# Unitary mixing of an orthonormal family

For a unitary `N × N` matrix `W`, the family `(W u)_j = ∑_k W_{jk} u_k` of an orthonormal family
`u` in `H¹(ℝ³)` is again an orthonormal family in `H¹(ℝ³)`, with weak gradients
`(W G)_j = ∑_k W_{jk} G_k`, the same density `∑_j |u_j|²` at every point and the same total kinetic
energy. This is the invariance used by every argument that rotates the orbitals of a pair.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringPair

/-- The mixed family `(W u)_j = ∑_k W_{jk} u_k`. -/
def mix {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → E3 → ℂ) : Fin N → E3 → ℂ :=
  fun j x ↦ ∑ k, W j k * u k x

/-- The mixed gradients `(W G)_j = ∑_k W_{jk} G_k`. -/
def mixGrad {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (G : Fin N → Fin 3 → E3 → ℂ) :
    Fin N → Fin 3 → E3 → ℂ :=
  fun j i x ↦ ∑ k, W j k * G k i x

/-- The algebraic core: `∑_j conj((W a)_j) (W b)_j = ∑_k conj(a_k) b_k` when `W* W = 1`. -/
theorem sum_conj_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : star W * W = 1)
    (a b : Fin N → ℂ) :
    ∑ j, starRingEnd ℂ (∑ k, W j k * a k) * (∑ l, W j l * b l)
      = ∑ k, starRingEnd ℂ (a k) * b k := by
  have h : ∀ k l, ∑ j, starRingEnd ℂ (W j k) * W j l = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hW k) l
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  calc ∑ j, starRingEnd ℂ (∑ k, W j k * a k) * (∑ l, W j l * b l)
      = ∑ k, ∑ l, starRingEnd ℂ (a k) * b l * ∑ j, starRingEnd ℂ (W j k) * W j l := by
        simp only [map_sum, map_mul]
        simp only [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_))
        ring
    _ = ∑ k, starRingEnd ℂ (a k) * b k := by
        simp [h, mul_ite, Finset.sum_ite_eq]

/-- Pointwise invariance of `∑_j |·|²` under a unitary matrix. -/
theorem sum_norm_sq_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : star W * W = 1)
    (a : Fin N → ℂ) :
    ∑ j, ‖∑ k, W j k * a k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul']
  exact sum_conj_mix hW a a

/-- Weak derivatives of finite linear combinations. -/
theorem isWeakPartialDeriv_sum {N : ℕ} (c : Fin N → ℂ) {u g : Fin N → E3 → ℂ} {i : Fin 3}
    (hu : ∀ k, MemLp (u k) 2) (hg : ∀ k, MemLp (g k) 2)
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

theorem memLp_mix {N : ℕ} (c : Fin N → ℂ) {u : Fin N → E3 → ℂ} (hu : ∀ k, MemLp (u k) 2) :
    MemLp (fun x ↦ ∑ k, c k * u k x) 2 :=
  memLp_finsetSum _ fun k _ ↦ (hu k).const_mul (c k)

/-- Unitary mixing keeps a family in `H¹(ℝ³)` with the mixed gradients. -/
theorem isH1_mix {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) {u : Fin N → E3 → ℂ}
    {G : Fin N → Fin 3 → E3 → ℂ} (hH : ∀ j, IsH1WithGradient (u j) (G j)) (j : Fin N) :
    IsH1WithGradient (mix W u j) (mixGrad W G j) := by
  refine ⟨memLp_mix (W j) fun k ↦ (hH k).1, fun i ↦ ⟨memLp_mix (W j) fun k ↦ ((hH k).2 i).1, ?_⟩⟩
  exact isWeakPartialDeriv_sum (W j) (fun k ↦ (hH k).1) (fun k ↦ ((hH k).2 i).1)
    fun k ↦ ((hH k).2 i).2

/-- Unitary mixing keeps a family orthonormal. -/
theorem isOrthonormalFamily_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) {u : Fin N → E3 → ℂ} (hu : ∀ k, MemLp (u k) 2)
    (hO : IsOrthonormalFamily u) : IsOrthonormalFamily (mix W u) := by
  intro j j'
  have hint : ∀ k l, Integrable (fun x ↦ starRingEnd ℂ (W j k) * W j' l *
      (starRingEnd ℂ (u k x) * u l x)) :=
    fun k l ↦ (integrable_l2Inner (hu k) (hu l)).const_mul _
  have e : l2Inner (mix W u j) (mix W u j')
      = ∑ k, ∑ l, starRingEnd ℂ (W j k) * W j' l * l2Inner (u k) (u l) := by
    unfold l2Inner mix
    have hpt : ∀ x, starRingEnd ℂ (∑ k, W j k * u k x) * (∑ l, W j' l * u l x)
        = ∑ k, ∑ l, starRingEnd ℂ (W j k) * W j' l * (starRingEnd ℂ (u k x) * u l x) := by
      intro x
      simp only [map_sum, map_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul]
  have hW' : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  have h2 : ∑ k, W j' k * starRingEnd ℂ (W j k) = if j' = j then 1 else 0 := by
    have := congrFun (congrFun hW' j') j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  have hO' : ∀ k l, l2Inner (u k) (u l) = if k = l then 1 else 0 := hO
  rw [e]
  simp only [hO', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show (if j = j' then (1 : ℂ) else 0) = if j' = j then 1 else 0 from by
    by_cases hjj : j = j' <;> simp [hjj, eq_comm], ← h2]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Unitary mixing keeps the density. -/
theorem density_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) (u : Fin N → E3 → ℂ) (x : E3) :
    density (mix W u) x = density u x :=
  sum_norm_sq_mix (Matrix.mem_unitaryGroup_iff'.1 hW) fun k ↦ u k x

/-- Unitary mixing keeps the total kinetic energy. -/
theorem kinetic_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) {G : Fin N → Fin 3 → E3 → ℂ}
    (hG : ∀ k i, MemLp (G k i) 2) :
    ∑ j, kinetic (mixGrad W G j) = ∑ k, kinetic (G k) := by
  have hW' := Matrix.mem_unitaryGroup_iff'.1 hW
  have meas : ∀ (f : E3 → ℂ), MemLp f 2 →
      AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) :=
    fun f hf ↦ (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  unfold kinetic mixGrad
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k i ↦ ∫⁻ x, ENNReal.ofReal (‖G k i x‖ ^ 2))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_finsetSum' _ fun j _ ↦ meas _ (memLp_mix (W j) fun k ↦ hG k i),
    ← lintegral_finsetSum' _ fun k _ ↦ meas _ (hG k i)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  rw [sum_norm_sq_mix hW' fun k ↦ G k i x]

/-- Unitary mixing: orthonormality, `H¹` with the mixed gradients, density and total kinetic
energy are all preserved. -/
theorem mix_invariance {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) {u : Fin N → E3 → ℂ}
    {G : Fin N → Fin 3 → E3 → ℂ} (hH : ∀ j, IsH1WithGradient (u j) (G j))
    (hO : IsOrthonormalFamily u) :
    (∀ j, IsH1WithGradient (mix W u j) (mixGrad W G j)) ∧ IsOrthonormalFamily (mix W u) ∧
      (∀ x, density (mix W u) x = density u x) ∧
      ∑ j, kinetic (mixGrad W G j) = ∑ j, kinetic (G j) :=
  ⟨isH1_mix W hH, isOrthonormalFamily_mix hW (fun k ↦ (hH k).1) hO, density_mix hW u,
    kinetic_mix hW fun k i ↦ ((hH k).2 i).1⟩

end LiebThirringPair
