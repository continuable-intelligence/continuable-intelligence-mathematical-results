import TridiscTetrablockParrott.SizeTwoNorm
import TridiscTetrablockParrott.SizeTwoMobius
import TridiscTetrablockParrott.SizeTwoRank

/-!
# Size at most two: a spectral set of a commuting tuple on a space of dimension at most two is a
complete spectral set

Assembly from the operator Möbius identity (`SizeTwoMobius`), the rank-one line (`SizeTwoRank`),
the joint eigenvector (`SizeTwoEig`), the matrix Möbius calculus (`SizeTwoCalc`) and the positivity of `P ⊗ 1` (`SizeTwoNorm`).
Write `F(z) = (p i j (z) / q i j (z))`, `x₀` the joint eigenvalue of the adjoint tuple and
`A = F(x₀)`. After scaling, `‖F‖ ≤ r < 1` on `X`; then `‖A‖ ≤ r`, the matrix Möbius map
`G = (F − A)(1 − Aᴴ F)⁻¹` vanishes at `x₀`, its values at `T` lie on one rank-one line
`ℂ (x ↦ ⟪s, x⟫ r)` (`SizeTwoRank`), the scalar spectral clause bounds the coefficient matrix of this line
through the forward Möbius identity at the points of `X`, and the backward Möbius identity on `Hᵏ` gives `‖F(T)‖ ≤ 1`.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace Matrix

namespace TridiscTetrablockParrott.SizeTwo

section Scalar

variable {d k : ℕ}

theorem aeval_eq_eval' (z : Fin d → ℂ) (f : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.aeval z f = MvPolynomial.eval z f := by
  simp

theorem ratMat_aeval (z : Fin d → ℂ) (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) :
    ratMat (MvPolynomial.aeval z) p q =
      Matrix.of fun i j => MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j) := by
  ext i j
  simp [ratMat, Ring.inverse_eq_inv', div_eq_mul_inv]

theorem map_algebraMap_self (A : Matrix (Fin k) (Fin k) ℂ) : A.map (algebraMap ℂ ℂ) = A := by
  ext i j; simp

/-- In the field `ℂ`, `1 - M` is invertible when `‖τ M‖ < 1`. -/
theorem isUnit_det_one_sub {M : Matrix (Fin k) (Fin k) ℂ} (hM : ‖tau M‖ < 1) :
    IsUnit (1 - M).det := by
  have h1 : IsUnit (tau (1 - M)) := by
    simp only [tau, map_sub, map_one]
    exact isUnit_one_sub_of_norm_lt_one hM
  have h2 : IsUnit (1 - M) := (isUnit_map_iff (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)) _).mp h1
  exact (Matrix.isUnit_iff_isUnit_det _).mp h2

theorem norm_tau_conjTranspose (A : Matrix (Fin k) (Fin k) ℂ) : ‖tau Aᴴ‖ = ‖tau A‖ := by
  rw [← Matrix.star_eq_conjTranspose, tau, map_star, norm_star]

theorem norm_tau_mul_le (M N : Matrix (Fin k) (Fin k) ℂ) : ‖tau (M * N)‖ ≤ ‖tau M‖ * ‖tau N‖ := by
  rw [tau, map_mul]
  exact norm_mul_le _ _

theorem eval_Qp_ne_zero {z : Fin d → ℂ} {q : Fin k → Fin k → MvPolynomial (Fin d) ℂ}
    (hz : ∀ i j, MvPolynomial.eval z (q i j) ≠ 0) : MvPolynomial.eval z (Qp q) ≠ 0 := by
  rw [Qp, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun x _ => hz x.1 x.2

/-- A linear combination of the entries of `F` as one rational function over `Qp`. -/
theorem eval_combo_Ft {z : Fin d → ℂ} {p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ}
    (hz : ∀ i j, MvPolynomial.eval z (q i j) ≠ 0) (c : Fin k → Fin k → ℂ) :
    MvPolynomial.eval z (∑ i, ∑ j, MvPolynomial.C (c i j) * Ft p q i j) /
        MvPolynomial.eval z (Qp q) =
      ∑ i, ∑ j, c i j * (MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j)) := by
  have hq : ∀ i j, IsUnit ((MvPolynomial.aeval z) (q i j)) := fun i j => by
    rw [aeval_eq_eval']; exact (hz i j).isUnit
  have hF := map_Ft (MvPolynomial.aeval z) p q hq
  rw [ratMat_aeval] at hF
  have hQ := eval_Qp_ne_zero hz
  rw [div_eq_iff hQ, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij := congrFun (congrFun hF i) j
  simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.of_apply, aeval_eq_eval'] at hij
  rw [map_mul, MvPolynomial.eval_C, hij]
  ring

/-- **The matrix Möbius calculus at a point.** -/
theorem eval_Gn_div {z : Fin d → ℂ} {p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ}
    (A B : Matrix (Fin k) (Fin k) ℂ) (hz : ∀ i j, MvPolynomial.eval z (q i j) ≠ 0)
    (hdet : IsUnit (1 - B * Matrix.of fun i j =>
      MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j)).det) :
    MvPolynomial.eval z (Qd B p q) ≠ 0 ∧ ∀ i j,
      MvPolynomial.eval z (Gn A B p q i j) / MvPolynomial.eval z (Qd B p q) =
        (((Matrix.of fun i j => MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j)) - A) *
          (1 - B * Matrix.of fun i j =>
            MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j))⁻¹) i j := by
  have hq : ∀ i j, IsUnit ((MvPolynomial.aeval z) (q i j)) := fun i j => by
    rw [aeval_eq_eval']; exact (hz i j).isUnit
  have hden : mobDen (MvPolynomial.aeval z) B p q =
      1 - B * Matrix.of fun i j => MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j) := by
    rw [mobDen, ratMat_aeval, map_algebraMap_self]
  have hQd : MvPolynomial.eval z (Qd B p q) ≠ 0 := by
    have h := map_Qd (MvPolynomial.aeval z) B p q hq
    rw [aeval_eq_eval'] at h
    rw [h, hden]
    exact mul_ne_zero (pow_ne_zero _ (eval_Qp_ne_zero hz)) hdet.ne_zero
  refine ⟨hQd, fun i j => ?_⟩
  have hQd' : IsUnit ((MvPolynomial.aeval z) (Qd B p q)) := by
    rw [aeval_eq_eval']; exact hQd.isUnit
  have h := congrFun (congrFun (calc_identity (MvPolynomial.aeval z) A B p q hq hQd').2 i) j
  rw [hden, ratMat_aeval, map_algebraMap_self] at h
  simp only [Matrix.of_apply, aeval_eq_eval', Ring.inverse_eq_inv'] at h
  rw [div_eq_mul_inv, h]

end Scalar

section Point

variable {k : ℕ}

/-- `ratVal p q z = F(z)`. -/
noncomputable def ratVal {d : ℕ} (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) (z : Fin d → ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j)

theorem tau_inv_mul {M : Matrix (Fin k) (Fin k) ℂ} (hM : IsUnit M.det) : tau M⁻¹ * tau M = 1 := by
  simp only [tau, ← map_mul, Matrix.nonsing_inv_mul _ hM, map_one]

theorem tau_mul_inv {M : Matrix (Fin k) (Fin k) ℂ} (hM : IsUnit M.det) : tau M * tau M⁻¹ = 1 := by
  simp only [tau, ← map_mul, Matrix.mul_nonsing_inv _ hM, map_one]

theorem star_tau (M : Matrix (Fin k) (Fin k) ℂ) : star (tau M) = tau Mᴴ := by
  simp only [tau, ← map_star, Matrix.star_eq_conjTranspose]

/-- **The forward Möbius identity at a point.** -/
theorem mob_point {A F : Matrix (Fin k) (Fin k) ℂ} (hA : ‖tau A‖ ≤ 1) (hF : ‖tau F‖ ≤ 1)
    (hK : IsUnit (1 - Aᴴ * A).det) (hQ : IsUnit (1 - A * Aᴴ).det)
    (hdet : IsUnit (1 - Aᴴ * F).det) (u w : EuclideanSpace ℂ (Fin k)) :
    ‖⟪w, tau ((F - A) * (1 - Aᴴ * F)⁻¹) u⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪u, tau (1 - Aᴴ * A)⁻¹ u⟫_ℂ * RCLike.re ⟪w, tau (1 - A * Aᴴ) w⟫_ℂ := by
  have e1 : 1 - star (tau A) * tau A = tau (1 - Aᴴ * A) := by
    rw [star_tau]; simp only [tau, map_sub, map_mul, map_one]
  have e2 : 1 - tau A * star (tau A) = tau (1 - A * Aᴴ) := by
    rw [star_tau]; simp only [tau, map_sub, map_mul, map_one]
  have e3 : 1 - star (tau A) * tau F = tau (1 - Aᴴ * F) := by
    rw [star_tau]; simp only [tau, map_sub, map_mul, map_one]
  have e4 : (tau F - tau A) * tau (1 - Aᴴ * F)⁻¹ = tau ((F - A) * (1 - Aᴴ * F)⁻¹) := by
    simp only [tau, map_sub, map_mul]
  have h := mob_coeff (a := tau A) (z := tau F) (di := tau (1 - Aᴴ * A)⁻¹)
    (ds := tau (1 - A * Aᴴ)⁻¹) (w := tau (1 - Aᴴ * F)) (wi := tau (1 - Aᴴ * F)⁻¹)
    (by rw [e1]; exact tau_mul_inv hK) (by rw [e1]; exact tau_inv_mul hK)
    (by rw [e2]; exact tau_mul_inv hQ) (by rw [e2]; exact tau_inv_mul hQ) e3.symm
    (tau_mul_inv hdet) (tau_inv_mul hdet) hA hF u w
  rw [e4, e2, norm_inner_symm] at h
  exact h

/-- A matrix whose operator is positive is `Lᴴ L`. -/
theorem exists_mat_factor (P : Matrix (Fin k) (Fin k) ℂ) (hP : star (tau P) = tau P)
    (hpos : ∀ x, 0 ≤ RCLike.re ⟪x, tau P x⟫_ℂ) : ∃ L : Matrix (Fin k) (Fin k) ℂ, P = Lᴴ * L := by
  obtain ⟨Lo, hLo⟩ := exists_eq_star_mul_self hP hpos
  set L := (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).symm Lo
  have hL : tau L = Lo := StarAlgEquiv.apply_symm_apply _ _
  refine ⟨L, (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).injective ?_⟩
  change tau P = tau (Lᴴ * L)
  rw [show tau (Lᴴ * L) = tau Lᴴ * tau L from map_mul _ _ _, ← star_tau, hL]
  exact hLo

/-- The three factorizations of the defect matrices of a contraction. -/
theorem defect_factors {A : Matrix (Fin k) (Fin k) ℂ} (hA : ‖tau A‖ ≤ 1)
    (hK : IsUnit (1 - Aᴴ * A).det) :
    (∃ L : Matrix (Fin k) (Fin k) ℂ, 1 - Aᴴ * A = Lᴴ * L) ∧
      (∃ L : Matrix (Fin k) (Fin k) ℂ, 1 - A * Aᴴ = Lᴴ * L) ∧
      (∃ L : Matrix (Fin k) (Fin k) ℂ, (1 - Aᴴ * A)⁻¹ = Lᴴ * L) := by
  have e1 : tau (1 - Aᴴ * A) = 1 - star (tau A) * tau A := by
    rw [star_tau]; simp only [tau, map_sub, map_mul, map_one]
  have e2 : tau (1 - A * Aᴴ) = 1 - star (star (tau A)) * star (tau A) := by
    rw [star_star, star_tau]; simp only [tau, map_sub, map_mul, map_one]
  have hsa : ∀ b : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k),
      star (1 - star b * b) = 1 - star b * b := fun b => by
    rw [star_sub, star_one, star_mul, star_star]
  have hK1 : star (tau (1 - Aᴴ * A)) = tau (1 - Aᴴ * A) := by rw [e1, hsa]
  have hpos1 : ∀ x, 0 ≤ RCLike.re ⟪x, tau (1 - Aᴴ * A) x⟫_ℂ := fun x => by
    rw [e1]; exact re_inner_one_sub_nonneg hA x
  refine ⟨exists_mat_factor _ hK1 hpos1, exists_mat_factor _ (by rw [e2, hsa]) fun x => ?_, ?_⟩
  · rw [e2]; exact re_inner_one_sub_nonneg (by rwa [norm_star]) x
  · refine exists_mat_factor _ ?_ fun x => ?_
    · rw [star_tau, Matrix.conjTranspose_nonsing_inv]
      congr 2
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · have hx : tau (1 - Aᴴ * A) (tau (1 - Aᴴ * A)⁻¹ x) = x := by
        rw [← clm_mul_apply, tau_mul_inv hK]; rfl
      have h := hpos1 (tau (1 - Aᴴ * A)⁻¹ x)
      rw [hx, ← inner_conj_symm, RCLike.conj_re] at h
      exact h

end Point

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {d : ℕ}

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem polyEval_combo (T : Fin d → (E →L[ℂ] E)) (hT : ∀ i j, Commute (T i) (T j)) {k : ℕ}
    (c : Fin k → Fin k → ℂ) (g : Fin k → Fin k → MvPolynomial (Fin d) ℂ)
    (Q : MvPolynomial (Fin d) ℂ) :
    polyEval T (∑ i, ∑ j, MvPolynomial.C (c i j) * g i j) * Ring.inverse (polyEval T Q) =
      ∑ i, ∑ j, c i j • (polyEval T (g i j) * Ring.inverse (polyEval T Q)) := by
  obtain ⟨φ, hφ⟩ := Tetra.exists_algHom_eq_polyEval T hT
  have hC : ∀ c : ℂ, φ (MvPolynomial.C c) = c • 1 := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  simp only [← hφ, map_sum, map_mul, hC, Finset.sum_mul, smul_mul_assoc, one_mul]

/-- **Dimension at most two, normalized.** -/
theorem norm_le_one_of_spectral (hE : Module.finrank ℂ E ≤ 2) (T : Fin d → (E →L[ℂ] E))
    (hT : ∀ i j, Commute (T i) (T j)) {X : Set (Fin d → ℂ)} (hX : IsRationalSpectralSet X T)
    {k : ℕ} (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ)
    (hqX : ∀ i j, ∀ z ∈ X, MvPolynomial.eval z (q i j) ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hF : ∀ z ∈ X, ‖tau (ratVal p q z)‖ ≤ r) :
    ‖blockOp (fun i j => polyEval T (p i j) * Ring.inverse (polyEval T (q i j)))‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial E with hE0 | hE0
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hx : x = 0 := PiLp.ext fun i => Subsingleton.elim _ _
    simp [hx]
  obtain ⟨e, he0, x₀, he⟩ := exists_joint_covector T hT
  have hqU : ∀ i j, IsUnit (polyEval T (q i j)) := fun i j => (hX 0 (q i j) (hqX i j)).1
  have hq0 : ∀ i j, MvPolynomial.eval x₀ (q i j) ≠ 0 := fun i j =>
    eval_ne_zero_of_isUnit T hT he he0 (hqU i j)
  set A := ratVal p q x₀ with hAdef
  -- Step 1: `‖A‖ ≤ r`.
  have hA : ‖tau A‖ ≤ r := by
    refine norm_le_of_inner hr0 fun u w => ?_
    have hQX : ∀ z ∈ X, MvPolynomial.eval z (Qp q) ≠ 0 := fun z hz =>
      eval_Qp_ne_zero fun i j => hqX i j z hz
    have hval : ∀ z, (∀ i j, MvPolynomial.eval z (q i j) ≠ 0) →
        MvPolynomial.eval z (∑ i, ∑ j, MvPolynomial.C (conj (w i) * u j) * Ft p q i j) /
          MvPolynomial.eval z (Qp q) = ⟪w, tau (ratVal p q z) u⟫_ℂ := by
      intro z hz
      rw [eval_combo_Ft hz, inner_tau]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [ratVal, Matrix.of_apply]; ring
    have hspec := (hX _ _ hQX).2 (r * ‖u‖ * ‖w‖) fun z hz => by
      rw [hval z fun i j => hqX i j z hz]
      calc ‖⟪w, tau (ratVal p q z) u⟫_ℂ‖ ≤ ‖w‖ * ‖tau (ratVal p q z) u‖ := norm_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖tau (ratVal p q z)‖ * ‖u‖) := by gcongr; exact (tau _).le_opNorm u
        _ ≤ ‖w‖ * (r * ‖u‖) := by gcongr; exact hF z hz
        _ = r * ‖u‖ * ‖w‖ := by ring
    have hle := norm_eval_le T hT he he0
      (p := ∑ i, ∑ j, MvPolynomial.C (conj (w i) * u j) * Ft p q i j) (hX 0 _ hQX).1
    rw [hval x₀ hq0] at hle
    exact hle.trans hspec
  -- Step 2: the denominators of the Möbius map.
  have hA1 : ‖tau A‖ < 1 := hA.trans_lt hr1
  have hAs : ‖tau Aᴴ‖ = ‖tau A‖ := norm_tau_conjTranspose A
  have hAA : ‖tau A‖ * ‖tau A‖ < 1 := by nlinarith [norm_nonneg (tau A)]
  have hK : IsUnit (1 - Aᴴ * A).det := isUnit_det_one_sub
    ((norm_tau_mul_le Aᴴ A).trans_lt (by rwa [hAs]))
  have hQ : IsUnit (1 - A * Aᴴ).det := isUnit_det_one_sub
    ((norm_tau_mul_le A Aᴴ).trans_lt (by rwa [hAs]))
  have hdetX : ∀ z ∈ X, IsUnit (1 - Aᴴ * ratVal p q z).det := fun z hz =>
    isUnit_det_one_sub ((norm_tau_mul_le Aᴴ (ratVal p q z)).trans_lt (by
      rw [hAs]
      calc ‖tau A‖ * ‖tau (ratVal p q z)‖ ≤ r * r :=
            mul_le_mul hA (hF z hz) (norm_nonneg _) hr0
        _ < 1 := by nlinarith))
  have hQdX : ∀ z ∈ X, MvPolynomial.eval z (Qd Aᴴ p q) ≠ 0 := fun z hz =>
    (eval_Gn_div A Aᴴ (fun i j => hqX i j z hz) (hdetX z hz)).1
  have hQdU : IsUnit (polyEval T (Qd Aᴴ p q)) := (hX 0 _ hQdX).1
  have hG0 : ∀ i j, MvPolynomial.eval x₀ (Gn A Aᴴ p q i j) /
      MvPolynomial.eval x₀ (Qd Aᴴ p q) = 0 := by
    intro i j
    rw [(eval_Gn_div A Aᴴ hq0 hK).2 i j]
    have hAA' : (Matrix.of fun i j => MvPolynomial.eval x₀ (p i j) /
        MvPolynomial.eval x₀ (q i j)) = A := rfl
    rw [hAA', sub_self, Matrix.zero_mul, Matrix.zero_apply]
  -- Step 3: the values of the Möbius map at `T` lie on one rank-one line.
  set Y : Matrix (Fin k) (Fin k) (E →L[ℂ] E) := Matrix.of fun i j =>
    polyEval T (Gn A Aᴴ p q i j) * Ring.inverse (polyEval T (Qd Aᴴ p q)) with hYdef
  have hYmem : ∀ i j, Y i j ∈ cc T := fun i j =>
    Subalgebra.mul_mem _ (polyEval_mem_cc _) (ringInverse_mem_cc (polyEval_mem_cc _))
  have hYe : ∀ i j, star (Y i j) e = 0 := by
    intro i j
    have h : ⟪star (Y i j) e, star (Y i j) e⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      simp only [hYdef, Matrix.of_apply]
      rw [inner_ratEval T hT he hQdU, hG0 i j, zero_mul]
    exact inner_self_eq_zero.mp h
  obtain ⟨rr, ss, hrs⟩ := rank_line hE he0 (Set.range fun x : Fin k × Fin k => Y x.1 x.2)
    (by rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩; exact cc_comm hT (hYmem _ _) (hYmem _ _))
    (by rintro _ ⟨x, rfl⟩; exact hYe _ _)
  choose cY hcY using fun i j => hrs (Y i j) ⟨(i, j), rfl⟩
  -- Step 4: the scalar bound on the coefficient matrix `cY`.
  obtain ⟨⟨LK, hLK⟩, ⟨LQ, hLQ⟩, ⟨LP, hLP⟩⟩ := defect_factors hA1.le hK
  have hbound : ∀ u w : EuclideanSpace ℂ (Fin k),
      ‖∑ i, ∑ j, conj (w i) * cY i j * u j‖ * (‖rr‖ * ‖ss‖) ≤
        Real.sqrt (RCLike.re ⟪u, tau (1 - Aᴴ * A)⁻¹ u⟫_ℂ *
          RCLike.re ⟪w, tau (1 - A * Aᴴ) w⟫_ℂ) := by
    intro u w
    set γ := ∑ i, ∑ j, conj (w i) * cY i j * u j
    set num := ∑ i, ∑ j, MvPolynomial.C (conj (w i) * u j) * Gn A Aᴴ p q i j
    set ρ := polyEval T num * Ring.inverse (polyEval T (Qd Aᴴ p q))
    have hρ : ρ = ∑ i, ∑ j, (conj (w i) * u j) • Y i j := polyEval_combo T hT _ _ _
    have hρs : ρ ss = (γ * ⟪ss, ss⟫_ℂ) • rr := by
      rw [hρ, sum_apply, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_apply, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_apply, hcY i j, smul_smul]
      congr 1; ring
    have h1 : ‖γ‖ * (‖rr‖ * ‖ss‖) ≤ ‖ρ‖ := by
      have h := ρ.le_opNorm ss
      rw [hρs, norm_smul, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm] at h
      by_cases hs : ‖ss‖ = 0
      · rw [hs, mul_zero, mul_zero]; exact norm_nonneg _
      have hs' : 0 < ‖ss‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
      nlinarith [norm_nonneg γ, norm_nonneg rr]
    refine h1.trans ((hX _ _ hQdX).2 _ fun z hz => ?_)
    obtain ⟨hQz, hGz⟩ := eval_Gn_div A Aᴴ (fun i j => hqX i j z hz) (hdetX z hz)
    have hval : MvPolynomial.eval z num / MvPolynomial.eval z (Qd Aᴴ p q) =
        ⟪w, tau ((ratVal p q z - A) * (1 - Aᴴ * ratVal p q z)⁻¹) u⟫_ℂ := by
      rw [inner_tau, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.eval_C, mul_div_assoc, hGz i j]
      simp only [ratVal]
      ring
    rw [hval]
    apply Real.le_sqrt_of_sq_le
    exact mob_point hA1.le ((hF z hz).trans hr1.le) hK hQ (hdetX z hz) u w
  -- Step 5: the operators on `Hᵏ`.
  let _ := ccRing hT
  set χ := ccEval hT
  have hqc : ∀ i j, IsUnit (χ (q i j)) := fun i j =>
    isUnit_cc (by rw [val_ccEval]; exact hqU i j)
  have hQdc : IsUnit (χ (Qd Aᴴ p q)) := isUnit_cc (by rw [val_ccEval]; exact hQdU)
  obtain ⟨hdetc, hid⟩ := calc_identity χ A Aᴴ p q hqc hQdc
  set Ψ : Matrix (Fin k) (Fin k) (cc T) → (PiLp 2 (fun _ : Fin k => E) →L[ℂ]
      PiLp 2 (fun _ : Fin k => E)) := fun M => blockOp ((cc T).val.toRingHom.mapMatrix M)
    with hΨ
  have Ψ_mul : ∀ M N, Ψ (M * N) = Ψ M * Ψ N := fun M N => by
    simp only [hΨ, map_mul, blockOp_mul]
  have Ψ_sub : ∀ M N, Ψ (M - N) = Ψ M - Ψ N := fun M N => by
    simp only [hΨ, map_sub, blockOp_sub]
  have Ψ_one : Ψ 1 = 1 := by simp only [hΨ, map_one, blockOp_one]
  have Ψ_sc : ∀ B : Matrix (Fin k) (Fin k) ℂ, Ψ (B.map (algebraMap ℂ (cc T))) = blockOp (sc B) := by
    intro B
    simp only [hΨ]
    congr 1
  set Z := blockOp (fun i j => polyEval T (p i j) * Ring.inverse (polyEval T (q i j))) with hZ
  have hZΨ : Ψ (ratMat χ p q) = Z := by
    simp only [hΨ, hZ]
    congr 1
    funext i j
    change ((χ (p i j) * Ring.inverse (χ (q i j)) : cc T) : E →L[ℂ] E) = _
    rw [Subalgebra.coe_mul, val_ringInverse_cc (by rw [val_ccEval]; exact hqU i j), val_ccEval,
      val_ccEval]
  have hYΨ : Ψ (Matrix.of fun i j => χ (Gn A Aᴴ p q i j) * Ring.inverse (χ (Qd Aᴴ p q))) =
      blockOp Y := by
    simp only [hΨ, hYdef]
    congr 1
    funext i j
    change ((χ (Gn A Aᴴ p q i j) * Ring.inverse (χ (Qd Aᴴ p q)) : cc T) : E →L[ℂ] E) = _
    rw [Subalgebra.coe_mul, val_ringInverse_cc (by rw [val_ccEval]; exact hQdU), val_ccEval,
      val_ccEval]
    rfl
  set aop := blockOp (sc A : Matrix _ _ (E →L[ℂ] E))
  have hstar : star aop = blockOp (sc Aᴴ) := star_blockOp_sc A
  set wop := Ψ (mobDen χ Aᴴ p q)
  set wiop := Ψ (mobDen χ Aᴴ p q)⁻¹
  have hw : wop = 1 - star aop * Z := by
    simp only [wop, mobDen, Ψ_sub, Ψ_one, Ψ_mul, Ψ_sc, hZΨ, hstar]
  have hwi' : wiop * wop = 1 := by
    rw [← Ψ_mul, Matrix.nonsing_inv_mul _ hdetc, Ψ_one]
  have hG : (Z - aop) * wiop = blockOp Y := by
    rw [← hYΨ, hid, Ψ_mul, Ψ_sub, hZΨ, Ψ_sc]
  -- Step 6: the backward Möbius identity on `Hᵏ`.
  have hbsc : ∀ M N : Matrix (Fin k) (Fin k) ℂ, blockOp (sc (M * N) : Matrix _ _ (E →L[ℂ] E)) =
      blockOp (sc M) * blockOp (sc N) := fun M N => by rw [sc_mul, blockOp_mul]
  have hbsub : ∀ M N : Matrix (Fin k) (Fin k) ℂ, blockOp (sc (M - N) : Matrix _ _ (E →L[ℂ] E)) =
      blockOp (sc M) - blockOp (sc N) := fun M N => by rw [sc_sub, blockOp_sub]
  have hbone : blockOp (sc (1 : Matrix (Fin k) (Fin k) ℂ) : Matrix _ _ (E →L[ℂ] E)) = 1 := by
    rw [sc_one, blockOp_one]
  have e1 : 1 - star aop * aop = blockOp (sc (1 - Aᴴ * A)) := by
    rw [hstar, hbsub, hbone, hbsc]
  have e2 : 1 - aop * star aop = blockOp (sc (1 - A * Aᴴ)) := by
    rw [hstar, hbsub, hbone, hbsc]
  have hinv : ∀ M : Matrix (Fin k) (Fin k) ℂ, IsUnit M.det →
      blockOp (sc M : Matrix _ _ (E →L[ℂ] E)) * blockOp (sc M⁻¹) = 1 ∧
        blockOp (sc M⁻¹ : Matrix _ _ (E →L[ℂ] E)) * blockOp (sc M) = 1 := fun M hM => by
    rw [← hbsc, ← hbsc, Matrix.mul_nonsing_inv _ hM, Matrix.nonsing_inv_mul _ hM, hbone]
    exact ⟨rfl, rfl⟩
  have ha : ‖aop‖ ≤ 1 := norm_blockOp_sc_le_one hLK
  refine mob_backward (a := aop) (z := Z) (di := blockOp (sc (1 - Aᴴ * A)⁻¹))
    (ds := blockOp (sc (1 - A * Aᴴ)⁻¹)) (w := wop) (wi := wiop)
    (by rw [e1]; exact (hinv _ hK).1) (by rw [e1]; exact (hinv _ hK).2)
    (by rw [e2]; exact (hinv _ hQ).1) (by rw [e2]; exact (hinv _ hQ).2) hw hwi' ha
    fun η v => ?_
  rw [hG, e2, norm_inner_symm]
  set u : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun j => ⟪ss, η j⟫_ℂ)
  set w : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i => ⟪rr, v i⟫_ℂ)
  have hγ : ⟪v, blockOp Y η⟫_ℂ = ∑ i, ∑ j, conj (w i) * cY i j * u j := by
    rw [inner_blockOp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcY i j, inner_smul_right]
    change _ = conj ⟪rr, v i⟫_ℂ * cY i j * ⟪ss, η j⟫_ℂ
    rw [inner_conj_symm]
    ring
  rw [hγ]
  have hU := re_inner_le_tensor (H := E) LP ss η
  have hW := re_inner_le_tensor (H := E) LQ rr v
  rw [← hLP] at hU
  rw [← hLQ] at hW
  change RCLike.re ⟪u, tau (1 - Aᴴ * A)⁻¹ u⟫_ℂ ≤ _ at hU
  change RCLike.re ⟪w, tau (1 - A * Aᴴ) w⟫_ℂ ≤ _ at hW
  have hU0 : 0 ≤ RCLike.re ⟪u, tau (1 - Aᴴ * A)⁻¹ u⟫_ℂ := by
    rw [hLP, re_inner_tau_mul]; positivity
  have hW0 : 0 ≤ RCLike.re ⟪w, tau (1 - A * Aᴴ) w⟫_ℂ := by
    rw [hLQ, re_inner_tau_mul]; positivity
  have hη0 : 0 ≤ RCLike.re ⟪η, blockOp (sc (1 - Aᴴ * A)⁻¹ : Matrix _ _ (E →L[ℂ] E)) η⟫_ℂ := by
    rw [hLP, re_inner_blockOp_sc_mul]; positivity
  have hv0 : 0 ≤ RCLike.re ⟪v, blockOp (sc (1 - A * Aᴴ) : Matrix _ _ (E →L[ℂ] E)) v⟫_ℂ := by
    rw [hLQ, re_inner_blockOp_sc_mul]; positivity
  have hb := hbound u w
  set g := ‖∑ i, ∑ j, conj (w i) * cY i j * u j‖
  set P1 := RCLike.re ⟪u, tau (1 - Aᴴ * A)⁻¹ u⟫_ℂ
  set Q1 := RCLike.re ⟪w, tau (1 - A * Aᴴ) w⟫_ℂ
  set P2 := RCLike.re ⟪η, blockOp (sc (1 - Aᴴ * A)⁻¹ : Matrix _ _ (E →L[ℂ] E)) η⟫_ℂ
  set Q2 := RCLike.re ⟪v, blockOp (sc (1 - A * Aᴴ) : Matrix _ _ (E →L[ℂ] E)) v⟫_ℂ
  have hsq : (g * (‖rr‖ * ‖ss‖)) ^ 2 ≤ P1 * Q1 := by
    have := Real.sq_sqrt (mul_nonneg hU0 hW0)
    rw [← this]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have hPQ : P1 * Q1 ≤ (‖ss‖ ^ 2 * P2) * (‖rr‖ ^ 2 * Q2) := mul_le_mul hU hW hW0 (by positivity)
  by_cases h0 : ‖rr‖ * ‖ss‖ = 0
  · have hg : g = 0 := by
      rcases mul_eq_zero.mp h0 with hr | hs
      · have hr' : rr = 0 := norm_eq_zero.mp hr
        simp [g, w, hr']
      · have hs' : ss = 0 := norm_eq_zero.mp hs
        simp [g, u, hs']
    have := mul_nonneg hη0 hv0
    rw [hg]; nlinarith
  have ht : 0 < (‖rr‖ * ‖ss‖) ^ 2 := by positivity
  have key : g ^ 2 * (‖rr‖ * ‖ss‖) ^ 2 ≤ P2 * Q2 * (‖rr‖ * ‖ss‖) ^ 2 := by
    calc g ^ 2 * (‖rr‖ * ‖ss‖) ^ 2 = (g * (‖rr‖ * ‖ss‖)) ^ 2 := by ring
      _ ≤ (‖ss‖ ^ 2 * P2) * (‖rr‖ ^ 2 * Q2) := hsq.trans hPQ
      _ = P2 * Q2 * (‖rr‖ * ‖ss‖) ^ 2 := by ring
  exact le_of_mul_le_mul_right key ht

end Core

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {d : ℕ}

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem polyEval_C_mul (T : Fin d → (E →L[ℂ] E)) (hT : ∀ i j, Commute (T i) (T j)) (c : ℂ)
    (f : MvPolynomial (Fin d) ℂ) : polyEval T (MvPolynomial.C c * f) = c • polyEval T f := by
  obtain ⟨φ, hφ⟩ := Tetra.exists_algHom_eq_polyEval T hT
  rw [← hφ, ← hφ, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem blockOp_smul {k : ℕ} (c : ℂ) (M : Matrix (Fin k) (Fin k) (E →L[ℂ] E)) :
    blockOp (c • M) = c • blockOp M := by
  ext x i
  change blockOp (c • M) x i = c • blockOp M x i
  rw [blockOp_apply, blockOp_apply, Finset.smul_sum]
  rfl

/-- **Dimension at most two.** On a complex Hilbert space of dimension at most two, a nonempty spectral set of a
commuting tuple is a complete spectral set. -/
theorem isCompleteRationalSpectralSet_of_finrank_le_two (hE : Module.finrank ℂ E ≤ 2)
    (T : Fin d → (E →L[ℂ] E)) (hT : ∀ i j, Commute (T i) (T j)) {X : Set (Fin d → ℂ)}
    (hXne : X.Nonempty) (hX : IsRationalSpectralSet X T) : IsCompleteRationalSpectralSet X T := by
  intro k p q hq
  refine ⟨fun i j => (hX 0 (q i j) (hq i j)).1, fun C hC => ?_⟩
  obtain ⟨z₀, hz₀⟩ := hXne
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z₀ hz₀)
  refine le_of_forall_gt_imp_ge_of_dense fun C' hC' => ?_
  have hC'0 : 0 < C' := hC0.trans_lt hC'
  set c : ℂ := ((C' : ℝ) : ℂ)⁻¹
  have hc : ‖c‖ = C'⁻¹ := by
    simp [c, abs_of_pos hC'0]
  set p' : Fin k → Fin k → MvPolynomial (Fin d) ℂ := fun i j => MvPolynomial.C c * p i j
  have hratVal : ∀ z, ratVal p' q z = c • ratVal p q z := by
    intro z; ext i j; simp [ratVal, p', mul_div_assoc]
  have h1 := norm_le_one_of_spectral hE T hT hX p' q hq (r := C / C') (div_nonneg hC0 hC'0.le)
    ((div_lt_one hC'0).mpr hC') fun z hz => by
      rw [hratVal, tau, map_smul, norm_smul, hc, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hC z hz) (inv_nonneg.mpr hC'0.le)
  have hblock : blockOp (fun i j => polyEval T (p' i j) * Ring.inverse (polyEval T (q i j))) =
      c • blockOp (fun i j => polyEval T (p i j) * Ring.inverse (polyEval T (q i j))) := by
    have h : (fun i j => polyEval T (p' i j) * Ring.inverse (polyEval T (q i j))) =
        c • (Matrix.of fun i j => polyEval T (p i j) * Ring.inverse (polyEval T (q i j))) := by
      funext i j
      simp only [p', polyEval_C_mul T hT, smul_mul_assoc]
      rfl
    rw [h, blockOp_smul]
    rfl
  rw [hblock, norm_smul, hc] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hC'0.le
  rwa [← mul_assoc, mul_inv_cancel₀ hC'0.ne', one_mul, mul_one] at h2

end Scaling

/-- **Dimension at most two on the closed tetrablock.** A commuting triple of `m × m` matrices with `m ≤ 2`
that has `Ē` as a spectral set has `Ē` as a complete spectral set. -/
theorem isComplete_matrixTriple {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 2)
    (M : Fin 3 → Matrix ι ι ℂ) (hc : ∀ i j, Commute (matrixTriple M i) (matrixTriple M j))
    (hX : IsRationalSpectralSet (closure tetrablock) (matrixTriple M)) :
    IsCompleteRationalSpectralSet (closure tetrablock) (matrixTriple M) := by
  refine isCompleteRationalSpectralSet_of_finrank_le_two (by rwa [finrank_euclideanSpace])
    (matrixTriple M) hc ⟨0, subset_closure ?_⟩ hX
  intro z w _ _
  simp

end TridiscTetrablockParrott.SizeTwo
