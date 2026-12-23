import DepolarizingThreshold.DecoderLaw

/-! The joint-measurement certificate of the dual Bloch law.

A positive semidefinite qubit matrix `g = (1/2)(t + r·σ)` has `|r| ≤ t` (`bloch_sq_le`, the
`2 × 2` determinant). If the pair `A, B` has a joint POVM, i.e. four such matrices with
`g₁ + g₂ + g₃ + g₄ = 4·1`, `g₁ + g₂ - g₃ - g₄ = 4A`, `g₁ - g₂ + g₃ - g₄ = 4B`, then the plane
vectors `(±r_kᵃ, ±r_kᵇ)` have lengths at most `t_k` and sum to `4 (Re tr(σ_a A), Re tr(σ_b B))`,
so the pairings lie in the disk of the pair law (`pair_disk_of_joint`; triangle inequality as a
sum of Cauchy-Schwarz bounds, `quad_bound`). The two-extension of `D_{1/4}^{⊗m}` by the universal
symmetric cloner gives such a POVM for every code and every pair of contractions, so
`DualBlochLaw (1/4)` holds (`dualBlochLaw_quarter`): the dual Bloch law is true at the upper end of
the interval, and below `1/4` it asks for joint POVMs.

Decide sites: none. `fin_cases` sites: in `bloch_pair_le` only, `fin_cases a <;> fin_cases b` on
the fixed indices `a b : Fin 4` (sixteen cases). No `decide` or `fin_cases` runs over a family
that grows with `m`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The Bloch vector of a positive semidefinite qubit matrix lies in its cone:
`r₁² + r₂² + r₃² ≤ t²` with `r_c = Re tr(σ_c G)`, `t = Re tr G`. -/
theorem bloch_sq_le {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosSemidef) :
    ((pauli 1 * G).trace.re) ^ 2 + ((pauli 2 * G).trace.re) ^ 2 +
      ((pauli 3 * G).trace.re) ^ 2 ≤ (G.trace.re) ^ 2 := by
  have h10 : G 1 0 = star (G 0 1) := (hG.isHermitian.apply 1 0).symm
  have h00 : (G 0 0).im = 0 := by
    have h := congrArg Complex.im (hG.isHermitian.apply 0 0)
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have h11 : (G 1 1).im = 0 := by
    have h := congrArg Complex.im (hG.isHermitian.apply 1 1)
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have hd := (Complex.nonneg_iff.mp hG.det_nonneg).1
  rw [Matrix.det_fin_two, h10] at hd
  have d0 := (Complex.nonneg_iff.mp (hG.diag_nonneg (i := 0))).1
  have d1 := (Complex.nonneg_iff.mp (hG.diag_nonneg (i := 1))).1
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, h00, h11] at hd
  simp only [pauli, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h10,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one] at d0 d1 ⊢
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im, h00, h11] at d0 d1 ⊢
  nlinarith [d0, d1, hd]

/-- Two distinct Bloch coordinates of a positive semidefinite qubit matrix lie in the disk of
radius `Re tr G`. -/
theorem bloch_pair_le {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosSemidef) {a b : Fin 4}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ((pauli a * G).trace.re) ^ 2 + ((pauli b * G).trace.re) ^ 2 ≤ (G.trace.re) ^ 2 := by
  have h := bloch_sq_le hG
  have s1 := sq_nonneg ((pauli 1 * G).trace.re)
  have s2 := sq_nonneg ((pauli 2 * G).trace.re)
  have s3 := sq_nonneg ((pauli 3 * G).trace.re)
  fin_cases a <;> fin_cases b <;> simp_all <;> linarith

/-- Cauchy-Schwarz in the plane with radii: `|u| ≤ t`, `|v| ≤ s` give `u·v ≤ t s`. -/
theorem dot_le_of_sq {a₁ a₂ b₁ b₂ t s : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 ≤ t ^ 2)
    (hb : b₁ ^ 2 + b₂ ^ 2 ≤ s ^ 2) (ht : 0 ≤ t) (hs : 0 ≤ s) : a₁ * b₁ + a₂ * b₂ ≤ t * s := by
  have hm : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) ≤ t ^ 2 * s ^ 2 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have key : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (t * s) ^ 2 := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  exact (abs_le_of_sq_le_sq' key (by positivity)).2

/-- The triangle inequality for four plane vectors with radii, without square roots. -/
theorem quad_bound {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 ≤ t₁ ^ 2) (h₂ : x₂ ^ 2 + y₂ ^ 2 ≤ t₂ ^ 2)
    (h₃ : x₃ ^ 2 + y₃ ^ 2 ≤ t₃ ^ 2) (h₄ : x₄ ^ 2 + y₄ ^ 2 ≤ t₄ ^ 2)
    (u₁ : 0 ≤ t₁) (u₂ : 0 ≤ t₂) (u₃ : 0 ≤ t₃) (u₄ : 0 ≤ t₄) :
    (x₁ + x₂ + x₃ + x₄) ^ 2 + (y₁ + y₂ + y₃ + y₄) ^ 2 ≤ (t₁ + t₂ + t₃ + t₄) ^ 2 := by
  have e12 := dot_le_of_sq h₁ h₂ u₁ u₂
  have e13 := dot_le_of_sq h₁ h₃ u₁ u₃
  have e14 := dot_le_of_sq h₁ h₄ u₁ u₄
  have e23 := dot_le_of_sq h₂ h₃ u₂ u₃
  have e24 := dot_le_of_sq h₂ h₄ u₂ u₄
  have e34 := dot_le_of_sq h₃ h₄ u₃ u₄
  nlinarith

/-- The joint-measurement certificate: a joint POVM of the pair `A, B` puts the pairings
`(1/2) Re tr(σ_a A)`, `(1/2) Re tr(σ_b B)` in the disk of the pair law. -/
theorem pair_disk_of_joint {g₁ g₂ g₃ g₄ A B : Matrix (Fin 2) (Fin 2) ℂ}
    (p₁ : g₁.PosSemidef) (p₂ : g₂.PosSemidef) (p₃ : g₃.PosSemidef) (p₄ : g₄.PosSemidef)
    (hs : g₁ + g₂ + g₃ + g₄ = 1 + 1 + 1 + 1) (hA : g₁ + g₂ - g₃ - g₄ = A + A + A + A)
    (hB : g₁ - g₂ + g₃ - g₄ = B + B + B + B) {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    ((1 / 2 : ℝ) * (pauli a * A).trace.re) ^ 2 + ((1 / 2 : ℝ) * (pauli b * B).trace.re) ^ 2 ≤
      1 := by
  have eA := congrArg (fun Z => (pauli a * Z).trace.re) hA
  have eB := congrArg (fun Z => (pauli b * Z).trace.re) hB
  have eS := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℂ => Z.trace.re) hs
  simp only [Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Complex.add_re,
    Complex.sub_re] at eA eB eS
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 := by
    simp
  rw [hone] at eS
  have q := quad_bound (x₁ := (pauli a * g₁).trace.re) (x₂ := (pauli a * g₂).trace.re)
    (x₃ := -(pauli a * g₃).trace.re) (x₄ := -(pauli a * g₄).trace.re)
    (y₁ := (pauli b * g₁).trace.re) (y₂ := -(pauli b * g₂).trace.re)
    (y₃ := (pauli b * g₃).trace.re) (y₄ := -(pauli b * g₄).trace.re)
    (bloch_pair_le p₁ ha hb hab) (by simpa using bloch_pair_le p₂ ha hb hab)
    (by simpa using bloch_pair_le p₃ ha hb hab) (by simpa using bloch_pair_le p₄ ha hb hab)
    (by simpa using (Complex.nonneg_iff.mp p₁.trace_nonneg).1)
    (by simpa using (Complex.nonneg_iff.mp p₂.trace_nonneg).1)
    (by simpa using (Complex.nonneg_iff.mp p₃.trace_nonneg).1)
    (by simpa using (Complex.nonneg_iff.mp p₄.trace_nonneg).1)
  set X := (pauli a * A).trace.re
  set Y := (pauli b * B).trace.re
  have e1 : (pauli a * g₁).trace.re + (pauli a * g₂).trace.re + -(pauli a * g₃).trace.re +
      -(pauli a * g₄).trace.re = 4 * X := by linarith
  have e2 : (pauli b * g₁).trace.re + -(pauli b * g₂).trace.re + (pauli b * g₃).trace.re +
      -(pauli b * g₄).trace.re = 4 * Y := by linarith
  have e3 : g₁.trace.re + g₂.trace.re + g₃.trace.re + g₄.trace.re = 8 := by linarith
  rw [e1, e2, e3] at q
  nlinarith [q]

/-- The dual Bloch law at the upper end: `DualBlochLaw (1/4)`, from the two-extension of
`D_{1/4}^{⊗m}` by the universal symmetric cloner (a joint POVM for every code and every pair of
contractions). -/
theorem dualBlochLaw_quarter : DualBlochLaw (1 / 4) := by
  intro m r E hE Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab
  classical
  set W := extPow cloner m with hWdef
  have hN := isTracePreserving_krausPow
    (depolarizing_isTracePreserving (p := 1 / 4) (by norm_num) (by norm_num)) m
  have hL : ∀ X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      adjointMap W (X ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) =
        adjointMap (krausPow (depolarizing (1 / 4)) m) X := adjointMap_extPow_left cloner_left m
  have hR : ∀ X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      adjointMap W ((1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) ⊗ₖ X) =
        adjointMap (krausPow (depolarizing (1 / 4)) m) X := adjointMap_extPow_right cloner_right m
  set g := fun X => adjointMap E (adjointMap W X) with hg
  have gadd : ∀ X Y, g (X + Y) = g X + g Y := by
    intro X Y
    simp only [hg, adjointMap_add]
  have gsub : ∀ X Y, g (X - Y) = g X - g Y := by
    intro X Y
    simp only [hg, adjointMap_sub]
  have gpsd : ∀ X, X.PosSemidef → (g X).PosSemidef := fun X hX =>
    posSemidef_adjointMap E (posSemidef_adjointMap W hX)
  set I := (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) with hI
  have sub_kronecker : ∀ X Y Z : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
    intro X Y Z
    ext i j
    simp [kroneckerMap_apply, sub_mul]
  have kronecker_sub : ∀ X Y Z : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
    intro X Y Z
    ext i j
    simp [kroneckerMap_apply, mul_sub]
  have kS : (I + Ma) ⊗ₖ (I + Mb) + (I + Ma) ⊗ₖ (I - Mb) + (I - Ma) ⊗ₖ (I + Mb) +
      (I - Ma) ⊗ₖ (I - Mb) = I ⊗ₖ I + I ⊗ₖ I + I ⊗ₖ I + I ⊗ₖ I := by
    simp only [add_kronecker, kronecker_add, sub_kronecker, kronecker_sub]
    abel
  have kA : (I + Ma) ⊗ₖ (I + Mb) + (I + Ma) ⊗ₖ (I - Mb) - (I - Ma) ⊗ₖ (I + Mb) -
      (I - Ma) ⊗ₖ (I - Mb) = Ma ⊗ₖ I + Ma ⊗ₖ I + Ma ⊗ₖ I + Ma ⊗ₖ I := by
    simp only [add_kronecker, kronecker_add, sub_kronecker, kronecker_sub]
    abel
  have kB : (I + Ma) ⊗ₖ (I + Mb) - (I + Ma) ⊗ₖ (I - Mb) + (I - Ma) ⊗ₖ (I + Mb) -
      (I - Ma) ⊗ₖ (I - Mb) = I ⊗ₖ Mb + I ⊗ₖ Mb + I ⊗ₖ Mb + I ⊗ₖ Mb := by
    simp only [add_kronecker, kronecker_add, sub_kronecker, kronecker_sub]
    abel
  have gI : g (I ⊗ₖ I) = 1 := by
    change adjointMap E (adjointMap W (I ⊗ₖ I)) = 1
    rw [hL, hI, adjointMap_one hN, adjointMap_one hE]
  have gA : g (Ma ⊗ₖ I) = adjointMap (comp (krausPow (depolarizing (1 / 4)) m) E) Ma := by
    simp only [hg, hL, adjointMap_comp]
  have gB : g (I ⊗ₖ Mb) = adjointMap (comp (krausPow (depolarizing (1 / 4)) m) E) Mb := by
    simp only [hg, hR, adjointMap_comp]
  have hs := congrArg g kS
  have hA := congrArg g kA
  have hB := congrArg g kB
  simp only [gadd, gsub] at hs hA hB
  rw [gI] at hs
  rw [gA] at hA
  rw [gB] at hB
  exact pair_disk_of_joint (gpsd _ (ha2.kronecker hb2)) (gpsd _ (ha2.kronecker hb1))
    (gpsd _ (ha1.kronecker hb2)) (gpsd _ (ha1.kronecker hb1)) hs hA hB ha hb hab

end DepolarizingThreshold
