import LatticeTransference.Minima

set_option autoImplicit false

/-!
# The Hermite constant and Minkowski's first theorem
-/

namespace LatticeTransference

open Module Submodule MeasureTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The explicit bound `4 vol(B)^(-2/N)` for the Hermite constant. -/
noncomputable def minkowskiBound (N : ℕ) : ℝ :=
  4 / Real.pi * Real.Gamma (N / 2 + 1) ^ (2 / N : ℝ)

theorem minkowskiBound_pos (N : ℕ) : 0 < minkowskiBound N :=
  mul_pos (div_pos (by norm_num) Real.pi_pos)
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _)

/-- Minkowski's first theorem for balls. -/
theorem exists_norm_le_of_pow [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {r : ℝ} (hr : 0 ≤ r)
    (h : ZLattice.covolume L * 2 ^ finrank ℝ E ≤
      r ^ finrank ℝ E * (√Real.pi ^ finrank ℝ E / Real.Gamma (finrank ℝ E / 2 + 1))) :
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ r := by
  set b := Free.chooseBasis ℤ L
  have hfd := ZLattice.isAddFundamentalDomain b (volume : Measure E)
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd
  have hfin : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  have hle : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) * 2 ^ finrank ℝ E ≤
      volume (Metric.closedBall (0 : E) r) := by
    rw [InnerProductSpace.volume_closedBall, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
    rw [hcov, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal hfin,
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  obtain ⟨x, hx, hxr⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) (μ := volume) hfd (fun x hx => by simpa using hx)
    (convex_closedBall 0 r) (isCompact_closedBall 0 r) hle
  exact ⟨x, x.2, fun h0 => hx (Subtype.ext h0), by simpa using hxr⟩

theorem sq_successiveMinimum_le [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : successiveMinimum L 1 ^ 2 ≤
      minkowskiBound (finrank ℝ E) * ZLattice.covolume L ^ (2 / finrank ℝ E : ℝ) := by
  set N := finrank ℝ E with hN
  have hN0 : 0 < N := finrank_pos
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L
  have hG : 0 < Real.Gamma (N / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  set r : ℝ := 2 / √Real.pi * (ZLattice.covolume L * Real.Gamma (N / 2 + 1)) ^ (1 / N : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hpow : ((ZLattice.covolume L * Real.Gamma (N / 2 + 1)) ^ (1 / N : ℝ)) ^ N =
      ZLattice.covolume L * Real.Gamma (N / 2 + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hNR,
      Real.rpow_one]
  obtain ⟨x, hx, h0, hxr⟩ := exists_norm_le_of_pow L hr0 (by
    rw [← hN, hr, mul_pow, hpow, div_pow]
    have : 0 < √Real.pi ^ N := by positivity
    apply le_of_eq
    field_simp)
  have h1 : successiveMinimum L 1 ≤ r := (successiveMinimum_one_le L hx h0).trans hxr
  refine (pow_le_pow_left₀ (successiveMinimum_nonneg L le_rfl) h1 2).trans (le_of_eq ?_)
  have h2 : ((ZLattice.covolume L * Real.Gamma (N / 2 + 1)) ^ (1 / N : ℝ)) ^ 2 =
      ZLattice.covolume L ^ (2 / N : ℝ) * Real.Gamma (N / 2 + 1) ^ (2 / N : ℝ) := by
    rw [← Real.mul_rpow hcov.le hG.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hr, minkowskiBound, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, h2]
  ring

end

theorem hermiteInvariants_le {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : c ∈ hermiteInvariants N) :
    c ≤ minkowskiBound N := by
  obtain ⟨L, h1, h2, rfl⟩ := hc
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    infer_instance
  have h := sq_successiveMinimum_le L
  rw [finrank_euclideanSpace_fin] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _)).2 h

theorem bddAbove_hermiteInvariants {N : ℕ} (hN : 1 ≤ N) : BddAbove (hermiteInvariants N) :=
  ⟨minkowskiBound N, fun _ hc => hermiteInvariants_le hN hc⟩

theorem hermiteInvariants_nonempty (N : ℕ) : (hermiteInvariants N).Nonempty := by
  set b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  exact ⟨_, span ℤ (Set.range b), inferInstance, inferInstance, rfl⟩

/-- The Hermite constant is the least upper bound of its defining values. -/
theorem hermite_main : HermiteStatement := fun _ hN =>
  ⟨isLUB_csSup (hermiteInvariants_nonempty _) (bddAbove_hermiteInvariants hN),
    csSup_le (hermiteInvariants_nonempty _) fun _ hc => hermiteInvariants_le hN hc⟩

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The value of a lattice transported to the standard Euclidean space. -/
theorem mem_hermiteInvariants {N : ℕ} (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] E) :
    successiveMinimum L 1 ^ 2 / ZLattice.covolume L ^ (2 / N : ℝ) ∈ hermiteInvariants N := by
  have hcov : ZLattice.covolume (ZLattice.comap ℝ L e.toContinuousLinearEquiv.toLinearMap) =
      ZLattice.covolume L :=
    ZLattice.covolume_comap L volume volume e.measurePreserving
  have hmin : successiveMinimum L 1 = 1 * successiveMinimum
      (ZLattice.comap ℝ L e.toContinuousLinearEquiv.toLinearMap) 1 :=
    successiveMinimum_of_similarity _ L e.toLinearEquiv one_pos
      (fun x => (e.norm_map x).trans (one_mul _).symm) (fun x => Iff.rfl) 1
  rw [one_mul] at hmin
  refine ⟨ZLattice.comap ℝ L e.toContinuousLinearEquiv.toLinearMap, inferInstance, inferInstance,
    ?_⟩
  rw [hcov, hmin]

/-- The defining inequality of the Hermite constant on an arbitrary Euclidean space. -/
theorem sq_successiveMinimum_le_hermite [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : successiveMinimum L 1 ^ 2 ≤
      hermiteConstant (finrank ℝ E) * ZLattice.covolume L ^ (2 / finrank ℝ E : ℝ) := by
  have hN : 1 ≤ finrank ℝ E := finrank_pos
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L
  have h := le_csSup (bddAbove_hermiteInvariants hN)
    (mem_hermiteInvariants L (stdOrthonormalBasis ℝ E).repr.symm)
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos hcov _)] at h

end

end LatticeTransference
