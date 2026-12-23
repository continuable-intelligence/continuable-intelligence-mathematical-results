import LiebThirringSum.Bridge

set_option autoImplicit false

/-!
# The bracket transfer: a kinetic constant uniform in `N` gives a spectral constant

For `κ > 0` the pair `(κ K₃^cl, κ^{-3/2} L^cl_{1,3})` satisfies the pointwise Legendre (Young)
inequality `a ρ ≤ κ^{-3/2} L^cl_{1,3} a^{5/2} + κ K₃^cl ρ^{5/3}` (`young_scaled`, `young_pointwise`
at `a / κ`). The path of `statement_of_kinetic`, run with a general pair of constants satisfying the
pointwise inequality (`family_bound_with`, `finite_sum_bound_with`, `rank_lt_aleph0_with`,
`spectral_of_kinetic_with`), gives `spectralBound_of_kinetic`: for every `c > 0`, the kinetic
energy inequality with constant `c^{-2/3} K₃^cl` for every `N` implies the spectral inequality with
constant `c L^cl_{1,3}`. At `c = 1` this is `statement_of_kinetic` (`spectralBound_one_iff`).
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringSum

/-- The kinetic energy inequality with constant `K` for `N` orthonormal functions:
`∑_j ∫ |∇u_j|² ≥ K ∫ (∑_j |u_j|²)^{5/3}`. -/
def KineticInequalityWith (K : ℝ) (N : ℕ) : Prop :=
  ∀ (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ),
    (∀ j : Fin N, IsH1WithGradient (u j) (G j)) → IsOrthonormalFamily u →
      ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
        ≤ ∑ j : Fin N, kinetic (G j)

theorem kineticInequalityWith_Kcl3_iff (N : ℕ) :
    KineticInequalityWith Kcl3 N ↔ KineticInequality N :=
  Iff.rfl

/-- The spectral inequality with `c` times the semiclassical constant: for every `V ≥ 0` in
`L^{5/2}(ℝ³)`, `Σ|λ_j| ≤ c L^cl_{1,3} ∫ V^{5/2}`. -/
def SpectralBound (c : ℝ) : Prop :=
  ∀ V : E3 → ℝ, (∀ x, 0 ≤ V x) → MemLp V (5 / 2) →
    negEigenvalueSum V ≤
      ENNReal.ofReal (c * Lcl13) * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))

theorem spectralBound_one_iff : SpectralBound 1 ↔ Statement := by
  simp only [SpectralBound, Statement, one_mul]

/-- The spectral bounds form an up-set in `c`. -/
theorem SpectralBound.mono {c c' : ℝ} (h : SpectralBound c) (hc : c ≤ c') :
    SpectralBound c' := by
  intro V hV0 hV
  have h1 : ENNReal.ofReal (c * Lcl13) ≤ ENNReal.ofReal (c' * Lcl13) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc Lcl13_pos.le)
  exact (h V hV0 hV).trans (mul_le_mul' h1 le_rfl)

/-- The pointwise Legendre step for the dual pair `(κ K₃^cl, κ^{-3/2} L^cl_{1,3})`. -/
theorem young_scaled {κ a ρ : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) :
    a * ρ ≤ κ ^ (-(3 / 2 : ℝ)) * Lcl13 * a ^ ((5 : ℝ) / 2) + κ * Kcl3 * ρ ^ ((5 : ℝ) / 3) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have h := young_pointwise (div_nonneg ha hκ.le) hρ
  have e1 : (a / κ) ^ ((5 : ℝ) / 2) = a ^ ((5 : ℝ) / 2) * κ ^ (-(5 / 2 : ℝ)) := by
    rw [Real.div_rpow ha hκ.le, Real.rpow_neg hκ.le, div_eq_mul_inv]
  have e2 : κ * κ ^ (-(5 / 2 : ℝ)) = κ ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = 1 + -(5 / 2) by norm_num, Real.rpow_add hκ, Real.rpow_one]
  have e0 : κ * (a / κ * ρ) = a * ρ := by
    field_simp
  calc a * ρ = κ * (a / κ * ρ) := e0.symm
    _ ≤ κ * (Lcl13 * (a / κ) ^ ((5 : ℝ) / 2) + Kcl3 * ρ ^ ((5 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left h hκ.le
    _ = κ ^ (-(3 / 2 : ℝ)) * Lcl13 * a ^ ((5 : ℝ) / 2) + κ * Kcl3 * ρ ^ ((5 : ℝ) / 3) := by
        rw [e1, ← e2]
        ring

section General

variable {Kc Lc : ℝ}

/-- The Legendre step integrated, with the kinetic energy inequality and the energy identity, for
a general pair of constants with the pointwise Legendre inequality: `Σ_a |e_a| ≤ Lc ∫ V^{5/2}`. -/
theorem family_bound_with (hK0 : 0 ≤ Kc) (hL0 : 0 ≤ Lc)
    (hY : ∀ a ρ : ℝ, 0 ≤ a → 0 ≤ ρ → a * ρ ≤ Lc * a ^ ((5 : ℝ) / 2) + Kc * ρ ^ ((5 : ℝ) / 3))
    (hK : ∀ N, KineticInequalityWith Kc N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) {ι : Type*} [Fintype ι] (w : ι → Lp ℂ 2 (volume : Measure E3))
    (hw : Orthonormal ℂ w) (e : ι → ℝ) (he : ∀ a, e a < 0)
    (hwe : ∀ a, w a ∈ eigenspace V (e a)) :
    ∑ a, ENNReal.ofReal |e a| ≤
      ENNReal.ofReal Lc * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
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
      ENNReal.ofReal Lc * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) +
        ENNReal.ofReal Kc * ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3)) := by
    intro x
    have h0 := density_nonneg u x
    rw [← ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_mul hK0,
      ← ENNReal.ofReal_add (mul_nonneg hL0 (Real.rpow_nonneg (hV0 x) _))
        (mul_nonneg hK0 (Real.rpow_nonneg h0 _))]
    exact ENNReal.ofReal_le_ofReal (hY _ _ (hV0 x) h0)
  have hA : AEMeasurable (fun x ↦ ENNReal.ofReal Lc * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))) :=
    ((hV.1.aemeasurable.pow_const _).ennreal_ofReal).const_mul _
  have hint : ∫⁻ x, ENNReal.ofReal (V x * density u x) ≤
      ENNReal.ofReal Lc * (∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))) +
        ENNReal.ofReal Kc * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3)) := by
    calc ∫⁻ x, ENNReal.ofReal (V x * density u x)
        ≤ ∫⁻ x, (ENNReal.ofReal Lc * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) +
          ENNReal.ofReal Kc * ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))) :=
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
        ENNReal.ofReal Lc * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun j _ ↦ hpot j, ← hsplit,
      add_comm (∑ j, kinetic (G j))]
    exact hint.trans (add_le_add le_rfl hKN)
  have hfin : (∑ j, kinetic (G j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ ↦ by rw [kinetic_eq_ofReal (hG j).1]; exact ENNReal.ofReal_ne_top
  have h := (ENNReal.add_le_add_iff_left hfin).1 hmain
  rwa [Equiv.sum_comp eqv.symm (fun a ↦ ENNReal.ofReal |e a|)] at h

/-- Finite parts for a general pair of constants. -/
theorem finite_sum_bound_with (hK0 : 0 ≤ Kc) (hL0 : 0 ≤ Lc)
    (hY : ∀ a ρ : ℝ, 0 ≤ a → 0 ≤ ρ → a * ρ ≤ Lc * a ^ ((5 : ℝ) / 2) + Kc * ρ ^ ((5 : ℝ) / 3))
    (hK : ∀ N, KineticInequalityWith Kc N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) (s : Finset (Set.Iio (0 : ℝ))) (n : Set.Iio (0 : ℝ) → ℕ)
    (hn : ∀ E ∈ s, (n E : Cardinal) ≤ Module.rank ℂ (eigenspace V E)) :
    ∑ E ∈ s, (n E : ENNReal) * ENNReal.ofReal |(E : ℝ)| ≤
      ENNReal.ofReal Lc * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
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
  have h := family_bound_with hK0 hL0 hY hK hV0 hV _ hON
    (fun a ↦ ((a.1 : Set.Iio (0 : ℝ)) : ℝ)) (fun a ↦ a.1.1.2) (fun a ↦ (b a.1 a.2).2)
  rw [Fintype.sum_sigma] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rwa [Finset.sum_coe_sort s (fun E ↦ (n E : ENNReal) * ENNReal.ofReal |(E : ℝ)|)] at h

/-- Finite multiplicity of every negative eigenvalue, for a general pair of constants. -/
theorem rank_lt_aleph0_with (hK0 : 0 ≤ Kc) (hL0 : 0 ≤ Lc)
    (hY : ∀ a ρ : ℝ, 0 ≤ a → 0 ≤ ρ → a * ρ ≤ Lc * a ^ ((5 : ℝ) / 2) + Kc * ρ ^ ((5 : ℝ) / 3))
    (hK : ∀ N, KineticInequalityWith Kc N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) (E : Set.Iio (0 : ℝ)) :
    Module.rank ℂ (eigenspace V E) < Cardinal.aleph0 := by
  by_contra hcon
  rw [not_lt] at hcon
  set R := ENNReal.ofReal Lc * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_rpow_lt_top hV0 hV).ne
  set c := ENNReal.ofReal |(E : ℝ)|
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 (ne_of_lt E.2))).ne'
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hR hc0)
  have h := finite_sum_bound_with hK0 hL0 hY hK hV0 hV {E} (fun _ ↦ m)
    (fun E' hE' ↦ by
      rw [Finset.mem_singleton.1 hE']
      exact (Cardinal.natCast_lt_aleph0 (n := m)).le.trans hcon)
  rw [Finset.sum_singleton] at h
  rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)] at hm
  exact absurd h (not_le.2 hm)

/-- The duality transfer for a general pair of constants: the kinetic energy inequality with
constant `Kc` for every `N` gives `Σ|λ_j| ≤ Lc ∫ V^{5/2}` whenever `(Kc, Lc)` satisfies the
pointwise Legendre inequality. -/
theorem spectral_of_kinetic_with (hK0 : 0 ≤ Kc) (hL0 : 0 ≤ Lc)
    (hY : ∀ a ρ : ℝ, 0 ≤ a → 0 ≤ ρ → a * ρ ≤ Lc * a ^ ((5 : ℝ) / 2) + Kc * ρ ^ ((5 : ℝ) / 3))
    (hK : ∀ N, KineticInequalityWith Kc N) {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (5 / 2)) :
    negEigenvalueSum V ≤ ENNReal.ofReal Lc * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
  have hfin : ∀ E : Set.Iio (0 : ℝ), FiniteDimensional ℂ (eigenspace V E) := fun E ↦
    Module.rank_lt_aleph0_iff.1 (rank_lt_aleph0_with hK0 hL0 hY hK hV0 hV E)
  rw [negEigenvalueSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have h := finite_sum_bound_with hK0 hL0 hY hK hV0 hV s
    (fun E ↦ Module.finrank ℂ (eigenspace V E))
    (fun E _ ↦ (Module.finrank_eq_rank ℂ (eigenspace V E)).le)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun E _ ↦ ?_) h
  rw [eigenMultiplicity_eq_finrank, mul_comm]

end General

/-- The bracket transfer: for every `c > 0`, the kinetic energy inequality with constant
`c^{-2/3} K₃^cl` for every `N` gives the spectral inequality with constant `c L^cl_{1,3}`. -/
theorem spectralBound_of_kinetic {c : ℝ} (hc : 0 < c)
    (hK : ∀ N, KineticInequalityWith (c ^ (-(2 / 3 : ℝ)) * Kcl3) N) : SpectralBound c := by
  have hκ : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hκc : (c ^ (-(2 / 3 : ℝ))) ^ (-(3 / 2 : ℝ)) = c := by
    rw [← Real.rpow_mul hc.le]
    norm_num
  intro V hV0 hV
  have h := spectral_of_kinetic_with (mul_nonneg hκ.le Kcl3_pos.le)
    (mul_nonneg (Real.rpow_nonneg hκ.le _) Lcl13_pos.le)
    (fun a ρ ha hρ ↦ young_scaled hκ ha hρ) hK hV0 hV
  rwa [hκc] at h

end LiebThirringSum
