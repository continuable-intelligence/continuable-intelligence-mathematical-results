import TriangularLimit.Haar

set_option autoImplicit false

/-!
# The measure of the unitary matrices with a well conditioned submatrix
-/

namespace TriangularLimit

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {m : ℕ}

/-- The unitary group. -/
abbrev UG (m : ℕ) : Type := Matrix.unitaryGroup (Fin m) ℂ

noncomputable instance : MeasurableSpace (UG m) := borel (UG m)

instance : BorelSpace (UG m) := ⟨rfl⟩

theorem entry_norm_le (u : UG m) (i j : Fin m) : ‖(u : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary u.2 i j

instance : CompactSpace (UG m) := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin m =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have h2 : IsClosed ((Matrix.unitaryGroup (Fin m) ℂ : Submonoid _) :
      Set (Matrix (Fin m) (Fin m) ℂ)) := isClosed_unitary
  have h3 : IsCompact ((Matrix.unitaryGroup (Fin m) ℂ : Submonoid _) :
      Set (Matrix (Fin m) (Fin m) ℂ)) := by
    refine h1.of_isClosed_subset h2 fun u hu => ?_
    simp only [Set.mem_pi, Set.mem_univ, mem_closedBall_zero_iff, forall_true_left]
    exact fun i j => entry_norm_le ⟨u, hu⟩ i j
  exact isCompact_iff_compactSpace.1 h3

/-- Haar measure of the unitary group. -/
noncomputable def haarU (m : ℕ) : Measure (UG m) := Measure.haar

instance : (haarU m).IsHaarMeasure := by rw [haarU]; infer_instance

/-- The matrix of a frame as a unitary matrix. -/
noncomputable def colU (b : Frame (Fin m)) : UG m :=
  ⟨colMat b, Matrix.mem_unitaryGroup_iff'.2 (colMat_star_mul b)⟩

theorem isClosed_good (δ : ℝ) (P R : Finset (Fin m)) :
    IsClosed {u : UG m | Good δ P R (u : Matrix (Fin m) (Fin m) ℂ)} := by
  have h : {u : UG m | Good δ P R (u : Matrix (Fin m) (Fin m) ℂ)} =
      ⋂ x : Sp m, ⋂ _ : ∀ i, i ∉ P → x i = 0,
        {u : UG m | δ * ‖x‖ ≤ ‖restr R (op (u : Matrix (Fin m) (Fin m) ℂ) x)‖} := by
    ext u
    simp [Good]
  rw [h]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  have h1 : Continuous fun u : UG m => restr R (op (u : Matrix (Fin m) (Fin m) ℂ) x) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℂ)).comp (continuous_pi fun i => ?_)
    by_cases hi : i ∈ R
    · simp only [if_pos hi, op_apply]
      exact continuous_finsetSum _ fun j _ =>
        (continuous_subtype_val.matrix_elem i j).mul continuous_const
    · simp only [if_neg hi]
      exact continuous_const
  exact h1.norm

theorem isClosed_good_inv (δ : ℝ) (P R : Finset (Fin m)) (g : UG m) :
    IsClosed {h : UG m | Good δ P R ((h⁻¹ * g : UG m) : Matrix (Fin m) (Fin m) ℂ)} :=
  (isClosed_good δ P R).preimage (continuous_inv.mul continuous_const)

theorem measure_good_inv (δ : ℝ) (P R : Finset (Fin m)) (g : UG m) :
    haarU m {h : UG m | Good δ P R ((h⁻¹ * g : UG m) : Matrix (Fin m) (Fin m) ℂ)} =
      haarU m {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)} := by
  have h1 := measure_preimage_mul (haarU m) g⁻¹
    {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)}
  rw [← h1]
  congr 1
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [_root_.mul_inv_rev, inv_inv]

open Classical in
/-- The indicator of the good frames. -/
noncomputable def ind (δ : ℝ) (P R : Finset (Fin m)) (h : UG m) (b : Frame (Fin m)) : ℝ≥0∞ :=
  if Good δ P R ((h⁻¹ * colU b : UG m) : Matrix (Fin m) (Fin m) ℂ) then 1 else 0

theorem measurable_ind (δ : ℝ) (P R : Finset (Fin m)) (b : Frame (Fin m)) :
    Measurable fun h => ind δ P R h b :=
  Measurable.ite (isClosed_good_inv δ P R (colU b)).measurableSet measurable_const measurable_const

theorem lintegral_ind (δ : ℝ) (P R : Finset (Fin m)) (b : Frame (Fin m)) :
    ∫⁻ h, ind δ P R h b ∂haarU m =
      haarU m {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)} := by
  classical
  have h1 : (fun h => ind δ P R h b) =
      Set.indicator {h : UG m | Good δ P R ((h⁻¹ * colU b : UG m) : Matrix (Fin m) (Fin m) ℂ)}
        1 := by
    ext h
    simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [h1, lintegral_indicator_one (isClosed_good_inv δ P R (colU b)).measurableSet,
    measure_good_inv]

theorem lintegral_total (δ : ℝ) (P R : Finset (Fin m)) (ps : List (Fin m)) :
    ∀ (b : Frame (Fin m)) (Q : Finset (Fin m)),
      Measurable (fun h => total (ind δ P R h) ps b Q) ∧
      ∫⁻ h, total (ind δ P R h) ps b Q ∂haarU m =
        (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) ^ ps.length *
          haarU m {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)} := by
  induction ps with
  | nil =>
    intro b Q
    refine ⟨measurable_ind δ P R b, ?_⟩
    simp only [total, List.length_nil, pow_zero, one_mul]
    exact lintegral_ind δ P R b
  | cons p ps ih =>
    intro b Q
    refine ⟨Finset.measurable_sum _ fun ε _ => (ih _ _).1, ?_⟩
    simp only [total]
    rw [lintegral_finsetSum _ fun ε _ => (ih _ _).1, sum_congr rfl fun ε _ => (ih _ _).2,
      sum_const, card_univ, nsmul_eq_mul, List.length_cons, pow_succ]
    ring

/-- The bound for given rows and columns. -/
theorem measure_good_le {n J : ℕ} (hn : ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] (N : Submodule ℂ E) [FiniteDimensional ℂ N],
      Module.finrank ℂ N = J → ∃ F : Finset E, F.card ≤ n ∧ (∀ ν ∈ F, ν ∈ N ∧ ‖ν‖ ≤ 1) ∧
        ∀ w ∈ N, ∃ ν ∈ F, ‖w‖ / 2 ≤ ‖(inner ℂ ν w : ℂ)‖)
    {δ : ℝ} (hδ : 0 < δ) {P R : Finset (Fin m)} (hcard : P.card = R.card) (hJ : J ≤ P.card)
    {D : ℕ} (hD : 0 < D) (hDm : D + P.card ≤ m + 1) :
    haarU m {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)} ≤
      ENNReal.ofReal ((n * (4 * Real.exp (-(δ ^ 2 * D / 16)))) ^ J) * haarU m Set.univ := by
  classical
  obtain ⟨Y, hYP, hYc⟩ := exists_subset_card_eq hJ
  set X := P \ Y with hX
  have hXY : Disjoint X Y := sdiff_disjoint
  have hP : X ∪ Y = P := sdiff_union_of_subset hYP
  set β : ℝ := n * (4 * (cardSigns (Fin m) * Real.exp (-((δ / 2) ^ 2 * D / 4)))) with hβ
  set b₀ : Frame (Fin m) := EuclideanSpace.basisFun (Fin m) ℂ with hb₀
  set Q : Finset (Fin m) := Y ∪ Pᶜ with hQ
  have hQc : Q.card = J + (m - P.card) := by
    rw [hQ, card_union_of_disjoint, hYc, card_compl, Fintype.card_fin]
    exact disjoint_left.2 fun i hi hi' => mem_compl.1 hi' (hYP hi)
  have hPm : P.card ≤ m := by simpa using card_le_univ P
  -- pointwise bound
  have hpoint : ∀ h : UG m, total (ind δ P R h) Y.toList b₀ Q ≤ ENNReal.ofReal β ^ J := fun h => by
    set u : Matrix (Fin m) (Fin m) ℂ := ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ) with hu
    have huu : uᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.1 (h⁻¹).2
    obtain ⟨F, hFc, hF1, hFb⟩ := exists_test hn hδ u hcard hXY hP hYc
    have hlen : Y.toList.length = J := by rw [length_toList, hYc]
    rw [← hlen]
    refine total_le (ind δ P R h) (fun b => ?_) (fun p => EuclideanSpace.single p 1) X Y
      (fun v => ∃ ν ∈ F, δ / 2 ≤ ‖(inner ℂ ν (op u v) : ℂ)‖) D (ENNReal.ofReal β)
      (fun b hb p hp hbad => ?_) (fun b Q' hQ' => ?_) Y.toList b₀ Q (nodup_toList Y)
      (fun p hp => ⟨mem_union_left _ (mem_toList.1 hp), mem_toList.1 hp⟩) (fun p hp hpQ => ?_)
      (fun p _ => ?_) ?_
    · rw [ind]; split_ifs <;> simp
    · rw [ind, if_neg]
      exact fun hgood => hbad (hFb b hb hgood p hp)
    · have h1 := card_bad_le huu F hF1 (by positivity : 0 ≤ δ / 2) b hD hQ'
      have h2 : ((F.card : ℝ)) * (4 * (cardSigns (Fin m) *
          Real.exp (-((δ / 2) ^ 2 * D / 4)))) ≤ β := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hFc) ?_
        have := cardSigns_pos (ι := Fin m)
        positivity
      have h3 := h1.trans h2
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h3)
      congr!
    · rcases mem_union.1 hpQ with h' | h'
      · exact disjoint_left.1 hXY hp h'
      · exact mem_compl.1 h' (hP ▸ mem_union_left _ hp)
    · rw [hb₀, EuclideanSpace.basisFun_apply]
    · rw [hlen, hQc]
      omega
  have hint := (lintegral_total δ P R Y.toList b₀ Q).2
  rw [length_toList, hYc] at hint
  set c := haarU m {h : UG m | Good δ P R ((h⁻¹ : UG m) : Matrix (Fin m) (Fin m) ℂ)} with hc
  have hle : (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) ^ J * c ≤
      ENNReal.ofReal β ^ J * haarU m Set.univ := by
    rw [← hint]
    refine (lintegral_mono hpoint).trans_eq ?_
    rw [lintegral_const]
  have hN : (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) = ENNReal.ofReal (cardSigns (Fin m)) := by
    rw [cardSigns, ENNReal.ofReal_natCast]
  have hβ' : ENNReal.ofReal β ^ J = (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) ^ J *
      ENNReal.ofReal ((n * (4 * Real.exp (-(δ ^ 2 * D / 16)))) ^ J) := by
    rw [hN, ← ENNReal.ofReal_pow (by have := cardSigns_pos (ι := Fin m); positivity),
      ← ENNReal.ofReal_pow (cardSigns_pos (ι := Fin m)).le,
      ← ENNReal.ofReal_mul (pow_nonneg (cardSigns_pos (ι := Fin m)).le J), ← mul_pow]
    congr 2
    rw [hβ]
    have : (δ / 2) ^ 2 * D / 4 = δ ^ 2 * D / 16 := by ring
    rw [this]
    ring
  rw [hβ', mul_assoc] at hle
  have h0 : (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) ^ J ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have htop : (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) ^ J ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  exact (ENNReal.mul_le_mul_iff_right h0 htop).1 hle

end TriangularLimit
