import TridiscTetrablockParrott.Statement
import TridiscTetrablockParrott.Tetra.YesCalculus

/-!
# Size at most two: the rational calculus of a matrix Möbius map

For a `k × k` matrix `F = (p i j / q i j)` of rational functions and scalar matrices `A`, `B`
the polynomials `Qp = ∏ q`, `Ft i j = p i j ∏_{(i',j') ≠ (i,j)} q`, `Np = Qp·1 − B Ft`,
`Gn = (Ft − Qp A) adj Np` and `Qd = det Np` satisfy, under every algebra homomorphism `χ` from
`ℂ[z]` to a commutative ring that makes the denominators units,
`χ(Gn i j) χ(Qd)⁻¹ = ((Φ − A)(1 − B Φ)⁻¹) i j` with `Φ i j = χ(p i j) χ(q i j)⁻¹`.
It is used at the points of `ℂᵈ` and in the commutative algebra
`centralizer (centralizer (range T))` of a commuting tuple `T`. The block operator `blockOp` is
multiplicative and unital, and `star (blockOp M) = blockOp Mᴴ`.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace Matrix

namespace TridiscTetrablockParrott.SizeTwo

section Poly

variable {d k : ℕ}

/-- The product of all denominators. -/
noncomputable def Qp (q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  ∏ x : Fin k × Fin k, q x.1 x.2

/-- The product of all denominators but one. -/
noncomputable def cof (q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) (i j : Fin k) :
    MvPolynomial (Fin d) ℂ :=
  ∏ x ∈ Finset.univ.erase (i, j), q x.1 x.2

/-- The numerators over the common denominator `Qp`. -/
noncomputable def Ft (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℂ) :=
  Matrix.of fun i j => p i j * cof q i j

/-- A scalar matrix as a matrix of constant polynomials. -/
noncomputable def cmat (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℂ) :=
  A.map MvPolynomial.C

/-- `Np = Qp·1 − B Ft`. -/
noncomputable def Np (B : Matrix (Fin k) (Fin k) ℂ) (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℂ) :=
  Matrix.diagonal (fun _ => Qp q) - cmat B * Ft p q

/-- `Gn = (Ft − Qp A) adj Np`. -/
noncomputable def Gn (A B : Matrix (Fin k) (Fin k) ℂ)
    (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℂ) :=
  (Ft p q - Matrix.diagonal (fun _ => Qp q) * cmat A) * (Np B p q).adjugate

/-- `Qd = det Np`. -/
noncomputable def Qd (B : Matrix (Fin k) (Fin k) ℂ) (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ :=
  (Np B p q).det

end Poly

section Abstract

variable {d k : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
  (χ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] R) (A B : Matrix (Fin k) (Fin k) ℂ)
  (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ)

/-- The values `Φ i j = χ(p i j) χ(q i j)⁻¹`. -/
noncomputable def ratMat : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => χ (p i j) * Ring.inverse (χ (q i j))

theorem isUnit_Qp (hq : ∀ i j, IsUnit (χ (q i j))) : IsUnit (χ (Qp q)) := by
  rw [Qp, map_prod]
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun x _ => hq x.1 x.2)

theorem map_cmat : (cmat A).map χ = A.map (algebraMap ℂ R) := by
  ext i j
  change χ (algebraMap ℂ (MvPolynomial (Fin d) ℂ) (A i j)) = _
  exact χ.commutes (A i j)

theorem map_Ft (hq : ∀ i j, IsUnit (χ (q i j))) :
    (Ft p q).map χ = Matrix.diagonal (fun _ => χ (Qp q)) * ratMat χ p q := by
  ext i j
  have hsplit : Qp q = q i j * cof q i j := by
    rw [Qp, cof]
    exact (Finset.mul_prod_erase Finset.univ (fun x : Fin k × Fin k => q x.1 x.2)
      (Finset.mem_univ (i, j))).symm
  simp only [Matrix.map_apply, Ft, Matrix.of_apply, Matrix.diagonal_mul, ratMat, map_mul]
  rw [hsplit, map_mul]
  have hu := Ring.mul_inverse_cancel _ (hq i j)
  calc χ (p i j) * χ (cof q i j)
      = χ (p i j) * χ (cof q i j) * (χ (q i j) * Ring.inverse (χ (q i j))) := by
        rw [hu, mul_one]
    _ = χ (q i j) * χ (cof q i j) * (χ (p i j) * Ring.inverse (χ (q i j))) := by ring

/-- The matrix `M = 1 − B Φ`. -/
noncomputable def mobDen : Matrix (Fin k) (Fin k) R :=
  1 - B.map (algebraMap ℂ R) * ratMat χ p q

theorem map_Np (hq : ∀ i j, IsUnit (χ (q i j))) :
    (Np B p q).map χ = Matrix.diagonal (fun _ => χ (Qp q)) * mobDen χ B p q := by
  have h1 : (Np B p q).map χ = (χ : MvPolynomial (Fin d) ℂ →+* R).mapMatrix (Np B p q) := rfl
  rw [h1, Np, map_sub, map_mul]
  change Matrix.map _ χ - (cmat B).map χ * (Ft p q).map χ = _
  rw [map_cmat, map_Ft χ p q hq, Matrix.diagonal_map (map_zero χ), mobDen, Matrix.mul_sub,
    Matrix.mul_one]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem map_Qd (hq : ∀ i j, IsUnit (χ (q i j))) :
    χ (Qd B p q) = χ (Qp q) ^ k * (mobDen χ B p q).det := by
  rw [Qd, AlgHom.map_det]
  change ((Np B p q).map χ).det = _
  rw [map_Np χ B p q hq, Matrix.det_mul, Matrix.det_diagonal]
  simp

theorem map_Gn (hq : ∀ i j, IsUnit (χ (q i j))) :
    (Gn A B p q).map χ = χ (Qp q) ^ k •
      ((ratMat χ p q - A.map (algebraMap ℂ R)) * (mobDen χ B p q).adjugate) := by
  have h1 : (Gn A B p q).map χ = (χ : MvPolynomial (Fin d) ℂ →+* R).mapMatrix (Gn A B p q) := rfl
  rw [h1, Gn, map_mul, map_sub, map_mul, RingHom.map_adjugate]
  change ((Ft p q).map χ - Matrix.map _ χ * (cmat A).map χ) * ((Np B p q).map χ).adjugate = _
  rw [map_Ft χ p q hq, map_cmat, Matrix.diagonal_map (map_zero χ), map_Np χ B p q hq,
    ← Matrix.mul_sub]
  have hs : ∀ M : Matrix (Fin k) (Fin k) R,
      Matrix.diagonal (fun _ => χ (Qp q)) * M = χ (Qp q) • M := by
    intro M; ext i j; simp [Matrix.diagonal_mul]
  rw [hs, hs, Matrix.adjugate_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Fintype.card_fin]
  rcases k with _ | n
  · ext i; exact i.elim0
  · congr 1
    rw [Nat.add_sub_cancel, pow_succ']

/-- **The rational calculus of the matrix Möbius map.** -/
theorem calc_identity (hq : ∀ i j, IsUnit (χ (q i j))) (hQd : IsUnit (χ (Qd B p q))) :
    IsUnit (mobDen χ B p q).det ∧
      Matrix.of (fun i j => χ (Gn A B p q i j) * Ring.inverse (χ (Qd B p q))) =
        (ratMat χ p q - A.map (algebraMap ℂ R)) * (mobDen χ B p q)⁻¹ := by
  have hc := isUnit_Qp χ q hq
  rw [map_Qd χ B p q hq] at hQd
  have hD : IsUnit (mobDen χ B p q).det := isUnit_of_mul_isUnit_right hQd
  refine ⟨hD, ?_⟩
  rw [map_Qd χ B p q hq, Matrix.inv_def, Matrix.mul_smul]
  ext i j
  have hg : χ (Gn A B p q i j) = ((Gn A B p q).map χ) i j := rfl
  rw [Matrix.of_apply, hg, map_Gn χ A B p q hq, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, Ring.mul_inverse_rev]
  have hck := Ring.inverse_mul_cancel _ (hc.pow k)
  calc χ (Qp q) ^ k * ((ratMat χ p q - A.map (algebraMap ℂ R)) * (mobDen χ B p q).adjugate) i j *
        (Ring.inverse (mobDen χ B p q).det * Ring.inverse (χ (Qp q) ^ k))
      = (Ring.inverse (χ (Qp q) ^ k) * χ (Qp q) ^ k) * (Ring.inverse (mobDen χ B p q).det *
          ((ratMat χ p q - A.map (algebraMap ℂ R)) * (mobDen χ B p q).adjugate) i j) := by ring
    _ = _ := by rw [hck, one_mul]

end Abstract

section Centralizer

variable {d : ℕ} {Ω : Type*} [Ring Ω] [Algebra ℂ Ω]

/-- The commutative algebra `centralizer (centralizer (range T))`. -/
def cc (T : Fin d → Ω) : Subalgebra ℂ Ω :=
  Subalgebra.centralizer ℂ (Set.centralizer (Set.range T))

variable {T : Fin d → Ω}

theorem mem_cc_iff {x : Ω} :
    x ∈ cc T ↔ ∀ m : Ω, (∀ i, T i * m = m * T i) → m * x = x * m := by
  simp only [cc, Subalgebra.mem_centralizer_iff, Set.mem_centralizer_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

theorem T_mem_cc (i : Fin d) : T i ∈ cc T := by
  rw [mem_cc_iff]
  intro m hm
  exact (hm i).symm

theorem cc_comm (hT : ∀ i j, Commute (T i) (T j)) {a b : Ω} (ha : a ∈ cc T) (hb : b ∈ cc T) :
    a * b = b * a := by
  rw [mem_cc_iff] at ha hb
  have hb' : ∀ i, T i * b = b * T i := fun i =>
    hb (T i) (fun j => (hT j i).eq)
  exact (ha b hb').symm

/-- The commutative ring structure of `cc T`. -/
abbrev ccRing (hT : ∀ i j, Commute (T i) (T j)) : CommRing (cc T) :=
  { (inferInstance : Ring (cc T)) with
    mul_comm := fun a b => Subtype.ext (cc_comm hT a.2 b.2) }

theorem polyEval_mem_cc (p : MvPolynomial (Fin d) ℂ) :
    polyEval T p ∈ cc T := by
  refine Subalgebra.sum_mem _ fun α _ => Subalgebra.smul_mem _ ?_ _
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Subalgebra.pow_mem _ (T_mem_cc i) _

theorem ringInverse_mem_cc {u : Ω} (hu : u ∈ cc T) : Ring.inverse u ∈ cc T := by
  rw [mem_cc_iff] at hu ⊢
  intro m hm
  by_cases h : IsUnit u
  · obtain ⟨v, rfl⟩ := h
    rw [Ring.inverse_unit]
    exact (Commute.units_inv_right (hu m hm)).eq
  · rw [Ring.inverse_non_unit _ h, mul_zero, zero_mul]

theorem isUnit_cc {u : cc T} (hu : IsUnit (u : Ω)) : IsUnit u :=
  ⟨⟨u, ⟨Ring.inverse (u : Ω), ringInverse_mem_cc u.2⟩,
    Subtype.ext (Ring.mul_inverse_cancel _ hu), Subtype.ext (Ring.inverse_mul_cancel _ hu)⟩, rfl⟩

theorem val_ringInverse_cc {u : cc T} (hu : IsUnit (u : Ω)) :
    ((Ring.inverse u : cc T) : Ω) = Ring.inverse (u : Ω) := by
  have hu' := isUnit_cc hu
  calc ((Ring.inverse u : cc T) : Ω)
      = (Ring.inverse (u : Ω) * (u : Ω)) * ((Ring.inverse u : cc T) : Ω) := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (u : Ω) * ((u * Ring.inverse u : cc T) : Ω) := by
        rw [mul_assoc]; rfl
    _ = Ring.inverse (u : Ω) := by
        rw [Ring.mul_inverse_cancel _ hu']; simp

/-- The polynomial calculus into `cc T`. -/
noncomputable def ccEval (hT : ∀ i j, Commute (T i) (T j)) :
    letI := ccRing hT
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] cc T :=
  letI := ccRing hT
  MvPolynomial.aeval fun i => (⟨T i, T_mem_cc i⟩ : cc T)

theorem val_ccEval (hT : ∀ i j, Commute (T i) (T j)) (p : MvPolynomial (Fin d) ℂ) :
    ((ccEval hT p : cc T) : Ω) = polyEval T p := by
  let _ := ccRing hT
  rw [ccEval, ← Tetra.polyEval_eq_aeval]
  change (cc T).val (polyEval _ p) = _
  rw [Tetra.map_polyEval]
  rfl

end Centralizer

section Block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {k : ℕ}

theorem blockOp_apply (M : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) (x : PiLp 2 (fun _ : Fin k => H))
    (i : Fin k) : blockOp M x i = ∑ j, M i j (x j) := by
  simp [blockOp]

theorem blockOp_mul (M N : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    blockOp (M * N) = blockOp M * blockOp N := by
  ext x i
  change blockOp (M * N) x i = blockOp M (blockOp N x) i
  simp only [blockOp_apply, Matrix.mul_apply, sum_apply, map_sum]
  exact Finset.sum_comm

theorem blockOp_one : blockOp (1 : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) = 1 := by
  ext x i
  rw [blockOp_apply, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq]; rfl
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj)]; rfl
  · simp

theorem blockOp_sub (M N : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    blockOp (M - N) = blockOp M - blockOp N := by
  ext x i
  change blockOp (M - N) x i = blockOp M x i - blockOp N x i
  simp only [blockOp_apply, Matrix.sub_apply, sub_apply,
    Finset.sum_sub_distrib]

theorem inner_blockOp (M : Matrix (Fin k) (Fin k) (H →L[ℂ] H))
    (x y : PiLp 2 (fun _ : Fin k => H)) :
    ⟪x, blockOp M y⟫_ℂ = ∑ i, ∑ j, ⟪x i, M i j (y j)⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [blockOp_apply, inner_sum]

theorem star_blockOp [CompleteSpace H] (M : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    star (blockOp M) = blockOp Mᴴ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_blockOp, PiLp.inner_apply]
  simp only [blockOp_apply, sum_inner, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

end Block

end TridiscTetrablockParrott.SizeTwo
