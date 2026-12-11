import Mathlib
import RidgeDepthSeparation.FischerPairing

set_option autoImplicit false

/-!
# The Christoffel function of homogeneous polynomials on the ball
-/

namespace RidgeDepthSeparation

open MvPolynomial MeasureTheory

variable {d m : ℕ}

/-- Homogeneous polynomials of degree `m` in `d` variables, with the inner product of `L²` of the
unit ball. -/
def HomPoly (d m : ℕ) : Type := homogeneousSubmodule (Fin d) ℝ m

namespace HomPoly

noncomputable instance : AddCommGroup (HomPoly d m) :=
  inferInstanceAs (AddCommGroup (homogeneousSubmodule (Fin d) ℝ m))

noncomputable instance : Module ℝ (HomPoly d m) :=
  inferInstanceAs (Module ℝ (homogeneousSubmodule (Fin d) ℝ m))

/-- The underlying polynomial. -/
noncomputable def poly : HomPoly d m →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  (homogeneousSubmodule (Fin d) ℝ m).subtype

theorem poly_isHomogeneous (p : HomPoly d m) : (poly p).IsHomogeneous m :=
  (p : homogeneousSubmodule (Fin d) ℝ m).2

theorem poly_injective : Function.Injective (poly : HomPoly d m → _) := Subtype.val_injective

/-- A homogeneous polynomial as an element of `HomPoly`. -/
def mk (p : MvPolynomial (Fin d) ℝ) (hp : p.IsHomogeneous m) : HomPoly d m := ⟨p, hp⟩

@[simp] theorem poly_mk (p : MvPolynomial (Fin d) ℝ) (hp : p.IsHomogeneous m) :
    poly (mk p hp) = p := rfl

theorem finrank_eq (d m : ℕ) : Module.finrank ℝ (HomPoly d m) = (d + m - 1).choose m := by
  classical
  set s : Set (Fin d →₀ ℕ) := {e | e.degree = m}
  let _ : Fintype s := (Finsupp.finite_of_degree_eq m).fintype
  have e : (HomPoly d m) ≃ₗ[ℝ] (s →₀ ℝ) :=
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin d) ℝ m)).trans
      (AddMonoidAlgebra.supportedEquivFinsupp s)
  have h : Fintype.card s = (Fintype.card (Fin d) + m - 1).choose m := by
    rw [← Sym.card_sym_eq_choose]
    refine Fintype.card_congr
      ((Equiv.subtypeEquivRight fun e => ?_).trans (Sym.equivNatSum (Fin d) m).symm)
    exact Iff.rfl
  rw [e.finrank_eq, Module.finrank_finsupp_self, h, Fintype.card_fin]

noncomputable instance : FiniteDimensional ℝ (HomPoly d m) := by
  classical
  set s : Set (Fin d →₀ ℕ) := {e | e.degree = m}
  let _ : Fintype s := (Finsupp.finite_of_degree_eq m).fintype
  have e : (HomPoly d m) ≃ₗ[ℝ] (s →₀ ℝ) :=
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin d) ℝ m)).trans
      (AddMonoidAlgebra.supportedEquivFinsupp s)
  exact e.symm.finiteDimensional

/-- The inner product of `L²` of the unit ball. -/
@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℝ (HomPoly d m) where
  inner p q := ballInt (poly p * poly q)
  conj_inner_symm p q := by simp [mul_comm]
  re_inner_nonneg p := by simpa using ballInt_mul_self_nonneg (poly p)
  add_left p q r := by simp [add_mul]
  smul_left p q c := by simp
  definite p hp := by
    by_contra h
    have h0 : poly p ≠ 0 := fun h0 => h (poly_injective (by rw [h0, map_zero]))
    exact (ballInt_mul_self_pos h0).ne' hp

noncomputable instance : NormedAddCommGroup (HomPoly d m) := core.toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (HomPoly d m) := .ofCore core.toCore

theorem inner_eq (p q : HomPoly d m) : inner ℝ p q = ballInt (poly p * poly q) := rfl

/-- Evaluation at a point. -/
noncomputable def evalAt (x : EuclideanSpace ℝ (Fin d)) : HomPoly d m →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval x.ofLp).toLinearMap.comp poly

theorem evalAt_apply (x : EuclideanSpace ℝ (Fin d)) (p : HomPoly d m) :
    evalAt x p = eval x.ofLp (poly p) := by
  simp [evalAt]

/-- The reproducing kernel. -/
noncomputable def ker (x : EuclideanSpace ℝ (Fin d)) : HomPoly d m :=
  (InnerProductSpace.toDual ℝ (HomPoly d m)).symm (evalAt x).toContinuousLinearMap

theorem inner_ker (x : EuclideanSpace ℝ (Fin d)) (p : HomPoly d m) :
    inner ℝ p (ker x) = eval x.ofLp (poly p) := by
  rw [real_inner_comm, ker, InnerProductSpace.toDual_symm_apply, ← evalAt_apply]; rfl

theorem eval_ker_self (x : EuclideanSpace ℝ (Fin d)) :
    eval x.ofLp (poly (ker x : HomPoly d m)) = ‖(ker x : HomPoly d m)‖ ^ 2 := by
  rw [← inner_ker, real_inner_self_eq_norm_sq]

/-- Composition with a linear isometry. -/
noncomputable def rot (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  aeval (fun i => lin (R.symm (EuclideanSpace.single i 1)).ofLp) p

theorem eval_rot (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eval x.ofLp (rot R p) = eval (R x).ofLp p := by
  have h : ∀ i, eval x.ofLp (lin (R.symm (EuclideanSpace.single i 1)).ofLp) = (R x).ofLp i := by
    intro i
    have h1 : inner ℝ (R.symm (EuclideanSpace.single i 1)) x = (R x).ofLp i := by
      rw [← R.inner_map_map, R.apply_symm_apply]
      simp [EuclideanSpace.inner_single_left]
    rw [← h1, eval_lin, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  induction p using MvPolynomial.induction_on with
  | C a => simp [rot]
  | add p q hp hq => simp only [rot, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [rot, map_mul, aeval_X, eval_X] at hp ⊢; rw [hp, h]

theorem rot_isHomogeneous (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous m) : (rot R p).IsHomogeneous m := by
  have := hp.aeval (fun i => lin (R.symm (EuclideanSpace.single i 1)).ofLp)
    fun i => lin_isHomogeneous _
  rwa [one_mul] at this

theorem ballInt_rot (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) : ballInt (rot R p) = ballInt p := by
  have h := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    (fun x => eval x.ofLp p) (Metric.closedBall 0 1)
  have h2 : R ⁻¹' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    ext x; simp
  rw [h2] at h
  rw [ballInt_apply, ballInt_apply, ← h]
  exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x _ => eval_rot R p x

theorem norm_ker_le {x y : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ = ‖y‖) :
    ‖(ker y : HomPoly d m)‖ ≤ ‖(ker x : HomPoly d m)‖ := by
  set R := ((ℝ ∙ (x - y))ᗮ).reflection
  have hR : R x = y := Submodule.reflection_sub h
  set q : HomPoly d m := mk (rot R (poly (ker y))) (rot_isHomogeneous R (poly_isHomogeneous _))
  have h1 : inner ℝ q (ker x) = ‖(ker y : HomPoly d m)‖ ^ 2 := by
    rw [inner_ker, poly_mk, eval_rot, hR, eval_ker_self]
  have h2 : ‖q‖ ^ 2 = ‖(ker y : HomPoly d m)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq, poly_mk,
      ← ballInt_rot R (poly (ker y) * poly (ker y))]
    simp [rot]
  have h3 : ‖q‖ = ‖(ker y : HomPoly d m)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have h4 := real_inner_le_norm q (ker x)
  rw [h1, h3, sq] at h4
  rcases (norm_nonneg (ker y : HomPoly d m)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h4 h0

end HomPoly

theorem eval_smul_of_isHomogeneous {A : MvPolynomial (Fin d) ℝ} (hA : A.IsHomogeneous m) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eval (c • x).ofLp A = c ^ m * eval x.ofLp A := by
  refine homogeneous_induction
    (P := fun m A => eval (c • x).ofLp A = c ^ m * eval x.ofLp A) ?_ ?_ ?_ ?_ ?_ hA
  · intro n; simp
  · intro n A B hA hB; rw [map_add, map_add, hA, hB, mul_add]
  · intro n a A hA; rw [smul_eval, smul_eval, hA]; ring
  · simp
  · intro n i A _ hA
    rw [map_mul, map_mul, hA, eval_X, eval_X, PiLp.smul_apply, smul_eq_mul]; ring

open HomPoly in
/-- A nonnegative homogeneous polynomial of degree `2 m` vanishing at `r` given points, whose mean
is at least `(N - r) / N` of its upper bound, where `N` is the dimension of the homogeneous
polynomials of degree `m`. -/
theorem exists_christoffel (hd : 1 ≤ d) (m : ℕ) {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d)) :
    ∃ (Q : MvPolynomial (Fin d) ℝ) (κ : ℝ) (s : ℕ), Q.IsHomogeneous (2 * m) ∧
      (∀ j, eval (w j).ofLp Q = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ eval x.ofLp Q) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), eval x.ofLp Q ≤ κ * eval x.ofLp (rsq d ^ m)) ∧
      ballInt Q = s ∧ (d + m - 1).choose m ≤ s + r ∧
      κ * ballInt (rsq d ^ m) = (d + m - 1).choose m := by
  -- the Christoffel function of the whole space
  set b := stdOrthonormalBasis ℝ (HomPoly d m)
  set F : MvPolynomial (Fin d) ℝ := ∑ i, poly (b i) * poly (b i) with hF
  have hsq : ∀ p : HomPoly d m, ballInt (poly p * poly p) = ‖p‖ ^ 2 := fun p => by
    rw [← inner_eq, real_inner_self_eq_norm_sq]
  have hFx : ∀ x : EuclideanSpace ℝ (Fin d), eval x.ofLp F = ‖(ker x : HomPoly d m)‖ ^ 2 := by
    intro x
    rw [hF, map_sum, ← b.sum_sq_inner_right (ker x)]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, inner_ker, sq]
  have hFI : ballInt F = (d + m - 1).choose m := by
    rw [hF, map_sum, Finset.sum_congr rfl fun i _ => by rw [hsq, b.norm_eq_one, one_pow]]
    simp [finrank_eq]
  have hFh : F.IsHomogeneous (2 * m) := by
    rw [two_mul]
    exact IsHomogeneous.sum _ _ _ fun i _ => (poly_isHomogeneous _).mul (poly_isHomogeneous _)
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set κ := eval e.ofLp F with hκ
  have hFκ : F = κ • rsq d ^ m := by
    refine MvPolynomial.funext fun y => ?_
    set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y with hx
    change eval x.ofLp F = eval x.ofLp _
    obtain ⟨u, hu, hxu⟩ : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ x = ‖x‖ • u := by
      rcases eq_or_ne x 0 with h | h
      · exact ⟨e, hen, by simp [h]⟩
      · refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
    have h1 : eval u.ofLp F = κ := by
      rw [hκ, hFx, hFx]
      have := le_antisymm (norm_ker_le (m := m) (hu.trans hen.symm))
        (norm_ker_le (m := m) (hen.trans hu.symm))
      rw [this]
    have h2 : eval x.ofLp F = ‖x‖ ^ (2 * m) * κ := by
      conv_lhs => rw [hxu]
      rw [eval_smul_of_isHomogeneous hFh, h1]
    rw [h2, smul_eval, map_pow, eval_rsq, ← pow_mul, mul_comm]
  -- the subspace of polynomials vanishing at the given points
  set L : HomPoly d m →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun j => evalAt (w j)
  set U := LinearMap.ker L
  have hU : (d + m - 1).choose m ≤ Module.finrank ℝ U + r := by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at h2
    rw [finrank_eq] at h1
    change Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ U = _ at h1
    omega
  set c := stdOrthonormalBasis ℝ U
  have hc : Orthonormal ℝ fun i => ((c i : U) : HomPoly d m) :=
    c.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  refine ⟨∑ i, poly (c i : HomPoly d m) * poly (c i : HomPoly d m), κ, Module.finrank ℝ U,
    ?_, ?_, ?_, ?_, ?_, hU, ?_⟩
  · rw [two_mul]
    exact IsHomogeneous.sum _ _ _ fun i _ => (poly_isHomogeneous _).mul (poly_isHomogeneous _)
  · intro j
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : L (c i : HomPoly d m) = 0 := (c i).2
    have h2 := congrFun h1 j
    have h3 : eval (w j).ofLp (poly (c i : HomPoly d m)) = 0 := by
      rw [← evalAt_apply]; exact h2
    rw [map_mul, h3, mul_zero]
  · intro x
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => by rw [map_mul]; exact mul_self_nonneg _
  · intro x
    have h1 := hc.sum_inner_products_le (ker x) (s := Finset.univ)
    rw [← smul_eval, ← hFκ, hFx, map_sum]
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, inner_ker, Real.norm_eq_abs, sq_abs, sq]
  · rw [map_sum, Finset.sum_congr rfl fun i _ => by rw [hsq, hc.1 i, one_pow]]
    simp
  · rw [← hFI, hFκ, map_smul, smul_eq_mul]

end RidgeDepthSeparation
