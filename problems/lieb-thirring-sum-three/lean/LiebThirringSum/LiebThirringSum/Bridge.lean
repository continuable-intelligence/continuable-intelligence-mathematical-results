import LiebThirringSum.Eigen
import LiebThirringSum.Young

set_option autoImplicit false

/-!
# The bridge: the dual form implies the spectral form

`statement_of_kinetic : (∀ N, KineticInequality N) → Statement`, the path
`Statement ⇐ finite parts ∘ Legendre step ∘ kinetic energy inequality`:

* finite parts, `finite_sum_bound`: every finite part `Σ_{E ∈ s} n_E |E|` of the sum, with `n_E`
  at most the dimension of the eigenspace of `E`, is `Σ_a |e_a|` over an orthonormal family of weak
  eigenfunctions (orthonormal bases inside the eigenspaces, orthogonal across them);
* Legendre step, `family_bound`: for such a family, `∫ V |u_a|² = ∫ |∇u_a|² + |e_a|` (energy
  identity), and `∫ V ρ ≤ L^cl_{1,3} ∫ V^{5/2} + K₃^cl ∫ ρ^{5/3}` pointwise (`young_pointwise`); the
  kinetic energy inequality for `N` functions (the hypothesis) closes the estimate;
* an infinite dimensional eigenspace of a negative `E` is excluded (`rank_lt_aleph0`), so the
  multiplicities are the finite dimensions and the unordered sum is the supremum of the finite
  parts.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringSum

theorem Kcl3_pos : 0 < Kcl3 := by
  unfold Kcl3
  positivity

theorem density_nonneg {N : ℕ} (u : Fin N → E3 → ℂ) (x : E3) : 0 ≤ density u x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The inner product of `L²(ℝ³)` is `l2Inner` of the representatives. -/
theorem inner_eq_l2Inner (f g : Lp ℂ 2 (volume : Measure E3)) :
    inner ℂ f g = l2Inner f g := by
  rw [L2.inner_def, l2Inner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, mul_comm]

/-- The kinetic energy of an `H¹` function is the real number `Σ_i ∫ |G_i|²`. -/
theorem kinetic_eq_ofReal {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    kinetic G = ENNReal.ofReal (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) := by
  rw [kinetic, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (h.2 i).1.1).1 (h.2 i).1)
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]

/-- The Legendre step integrated, with the kinetic energy inequality and the energy identity: for
an orthonormal family of weak eigenfunctions with negative eigenvalues `e_a` (each `w a` in the
eigenspace of `e a`), the inequality for every `N` gives `Σ_a |e_a| ≤ L^cl_{1,3} ∫ V^{5/2}`. -/
theorem family_bound (hK : ∀ N, KineticInequality N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) {ι : Type*} [Fintype ι] (w : ι → Lp ℂ 2 (volume : Measure E3))
    (hw : Orthonormal ℂ w) (e : ι → ℝ) (he : ∀ a, e a < 0)
    (hwe : ∀ a, w a ∈ eigenspace V (e a)) :
    ∑ a, ENNReal.ofReal |e a| ≤
      ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
  classical
  set N := Fintype.card ι
  let eqv := Fintype.equivFin ι
  let u : Fin N → E3 → ℂ := fun j ↦ (w (eqv.symm j) : E3 → ℂ)
  have hef : ∀ j, IsWeakEigenfunction V (e (eqv.symm j)) (u j) := fun j ↦
    isWeakEigenfunction_of_mem_eigenspace hV0 hV.1 (hwe _)
  choose G hG hid using fun j ↦ eigen_identity (hef j)
  have hON : IsOrthonormalFamily u := by
    intro j k
    rw [← inner_eq_l2Inner, orthonormal_iff_ite.1 hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hnorm : ∀ j, ∫ x, ‖u j x‖ ^ 2 = 1 := by
    intro j
    have h1 := hON j j
    rw [if_pos rfl, l2Inner] at h1
    have h2 : ∫ x, starRingEnd ℂ (u j x) * u j x = ((∫ x, ‖u j x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ conj_mul_self_eq _)
    rw [h2] at h1
    exact_mod_cast h1
  have hpot : ∀ j, ∫⁻ x, ENNReal.ofReal (V x * ‖u j x‖ ^ 2) =
      kinetic (G j) + ENNReal.ofReal |e (eqv.symm j)| := by
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (hG j).2
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hV0 x) (sq_nonneg _)),
      kinetic_eq_ofReal (hG j).1, abs_of_neg (he _),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _)
        (neg_nonneg.2 (he _).le)]
    congr 1
    have := hid j
    rw [hnorm j] at this
    linarith
  have hKN := hK N u G (fun j ↦ (hG j).1) hON
  have hpt : ∀ x, ENNReal.ofReal (V x * density u x) ≤
      ENNReal.ofReal Lcl13 * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) +
        ENNReal.ofReal Kcl3 * ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3)) := by
    intro x
    have h0 := density_nonneg u x
    rw [← ENNReal.ofReal_mul Lcl13_pos.le, ← ENNReal.ofReal_mul Kcl3_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg Lcl13_pos.le (Real.rpow_nonneg (hV0 x) _))
        (mul_nonneg Kcl3_pos.le (Real.rpow_nonneg h0 _))]
    exact ENNReal.ofReal_le_ofReal (young_pointwise (hV0 x) h0)
  have hA : AEMeasurable (fun x ↦ ENNReal.ofReal Lcl13 * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))) :=
    ((hV.1.aemeasurable.pow_const _).ennreal_ofReal).const_mul _
  have hint : ∫⁻ x, ENNReal.ofReal (V x * density u x) ≤
      ENNReal.ofReal Lcl13 * (∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))) +
        ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3)) := by
    calc ∫⁻ x, ENNReal.ofReal (V x * density u x)
        ≤ ∫⁻ x, (ENNReal.ofReal Lcl13 * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) +
          ENNReal.ofReal Kcl3 * ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))) :=
          lintegral_mono hpt
      _ = _ := by
          rw [lintegral_add_left' hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsplit : ∫⁻ x, ENNReal.ofReal (V x * density u x) =
      ∑ j, ∫⁻ x, ENNReal.ofReal (V x * ‖u j x‖ ^ 2) := by
    rw [← lintegral_finsetSum' _ fun j _ ↦ (hG j).2.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [density, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hV0 x) (sq_nonneg _)]
  have hmain : (∑ j, kinetic (G j)) + ∑ j, ENNReal.ofReal |e (eqv.symm j)| ≤
      (∑ j, kinetic (G j)) +
        ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun j _ ↦ hpot j, ← hsplit,
      add_comm (∑ j, kinetic (G j))]
    exact hint.trans (add_le_add le_rfl hKN)
  have hfin : (∑ j, kinetic (G j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ ↦ by rw [kinetic_eq_ofReal (hG j).1]; exact ENNReal.ofReal_ne_top
  have h := (ENNReal.add_le_add_iff_left hfin).1 hmain
  rwa [Equiv.sum_comp eqv.symm (fun a ↦ ENNReal.ofReal |e a|)] at h

/-- A subspace of `L²(ℝ³)` of dimension at least `n` carries an orthonormal family of `n`
vectors. -/
theorem exists_orthonormal_of_le_rank (W : Submodule ℂ (Lp ℂ 2 (volume : Measure E3))) {n : ℕ}
    (hn : (n : Cardinal) ≤ Module.rank ℂ W) : ∃ b : Fin n → W, Orthonormal ℂ b := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hn
  let U : Submodule ℂ W := Submodule.span ℂ (Set.range f)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  have hU : Module.finrank ℂ U = n := by
    rw [finrank_span_eq_card hf, Fintype.card_fin]
  let b := (stdOrthonormalBasis ℂ U).reindex (finCongr hU)
  exact ⟨U.subtypeₗᵢ ∘ b, b.orthonormal.comp_linearIsometry U.subtypeₗᵢ⟩

/-- Finite parts, with the Legendre step and the kinetic energy inequality: for a finite set `s`
of negative reals and, for each `E ∈ s`, a number `n_E` at most the dimension of the eigenspace of
`E`, `Σ_{E ∈ s} n_E |E| ≤ L^cl_{1,3} ∫ V^{5/2}`. The eigenfunctions themselves form the
orthonormal family (orthonormal bases inside each eigenspace, orthogonal across eigenspaces). -/
theorem finite_sum_bound (hK : ∀ N, KineticInequality N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) (s : Finset (Set.Iio (0 : ℝ))) (n : Set.Iio (0 : ℝ) → ℕ)
    (hn : ∀ E ∈ s, (n E : Cardinal) ≤ Module.rank ℂ (eigenspace V E)) :
    ∑ E ∈ s, (n E : ENNReal) * ENNReal.ofReal |(E : ℝ)| ≤
      ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
  classical
  have hb : ∀ E : s, ∃ b : Fin (n E) → eigenspace V E, Orthonormal ℂ b := fun E ↦
    exists_orthonormal_of_le_rank _ (hn E E.2)
  choose b hb using hb
  have hOF : OrthogonalFamily ℂ (fun E : s ↦ eigenspace V E)
      (fun E ↦ (eigenspace V E).subtypeₗᵢ) := by
    intro E E' hne v v'
    simp only [Submodule.coe_subtypeₗᵢ]
    rw [inner_eq_l2Inner]
    refine l2_orthogonal_of_ne (fun h ↦ hne ?_)
      (isWeakEigenfunction_of_mem_eigenspace hV0 hV.1 v.2)
      (isWeakEigenfunction_of_mem_eigenspace hV0 hV.1 v'.2)
    exact Subtype.ext (Subtype.ext h)
  have hON := hOF.orthonormal_sigma_orthonormal hb
  have h := family_bound hK hV0 hV _ hON (fun a ↦ ((a.1 : Set.Iio (0 : ℝ)) : ℝ))
    (fun a ↦ a.1.1.2) (fun a ↦ (b a.1 a.2).2)
  rw [Fintype.sum_sigma] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rwa [Finset.sum_coe_sort s (fun E ↦ (n E : ENNReal) * ENNReal.ofReal |(E : ℝ)|)] at h

/-- Under the kinetic energy inequality for every `N`, every negative eigenvalue has finite
multiplicity: an infinite dimensional eigenspace would give `n |E| ≤ L^cl_{1,3} ∫ V^{5/2} < ∞` for
every `n`. -/
theorem rank_lt_aleph0 (hK : ∀ N, KineticInequality N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) (E : Set.Iio (0 : ℝ)) :
    Module.rank ℂ (eigenspace V E) < Cardinal.aleph0 := by
  by_contra hcon
  rw [not_lt] at hcon
  set R := ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_rpow_lt_top hV0 hV).ne
  set c := ENNReal.ofReal |(E : ℝ)|
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 (ne_of_lt E.2))).ne'
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hR hc0)
  have h := finite_sum_bound hK hV0 hV {E} (fun _ ↦ m)
    (fun E' hE' ↦ by
      rw [Finset.mem_singleton.1 hE']
      exact (Cardinal.natCast_lt_aleph0 (n := m)).le.trans hcon)
  rw [Finset.sum_singleton] at h
  rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)] at hm
  exact absurd h (not_le.2 hm)

/-- The bridge: the kinetic energy inequality for every `N` (the dual form of the conjecture)
implies the spectral form `Statement`. -/
theorem statement_of_kinetic (hK : ∀ N, KineticInequality N) : Statement := by
  intro V hV0 hV
  have hfin : ∀ E : Set.Iio (0 : ℝ), FiniteDimensional ℂ (eigenspace V E) := fun E ↦
    Module.rank_lt_aleph0_iff.1 (rank_lt_aleph0 hK hV0 hV E)
  rw [negEigenvalueSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have h := finite_sum_bound hK hV0 hV s (fun E ↦ Module.finrank ℂ (eigenspace V E))
    (fun E _ ↦ (Module.finrank_eq_rank ℂ (eigenspace V E)).le)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun E _ ↦ ?_) h
  rw [eigenMultiplicity_eq_finrank, mul_comm]

end LiebThirringSum
