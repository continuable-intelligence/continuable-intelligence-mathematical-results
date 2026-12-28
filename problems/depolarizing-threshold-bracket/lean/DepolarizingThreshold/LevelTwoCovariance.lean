import DepolarizingThreshold.LiftedSOSLadder

/-! Covariance of the second-level certificates and their average over a finite group.

For unitaries `U` on the input and `V` on the output of a Kraus family `K` with Heisenberg map
`Φ` such that `Φ(V X Vᴴ) = U Φ(X) Uᴴ`, the Schwarz value is invariant:
`schwarzValue K (U x) (V L Vᴴ) = schwarzValue K x L` (`schwarzValue_conj`). The vectors of the
second level move linearly: `z(U x, V L Vᴴ) = R z(x, L)` with `R = U ⊗ U ⊗ conj V ⊗ V`
(`secondAct`, `secondVec_conj`) and `z_B(U x, V L Vᴴ) = R_B z_B(x, L)` with
`R_B = U ⊗ U ⊗ V ⊗ conj V` (`secondActB`, `secondVecB_conj`). Hence a certificate `(P, Q)` of the
second level gives the certificate `(Rᴴ P R, R_Bᴴ Q R_B)` (`levelTwoCert_conj`); certificates are
closed under convex combinations (`levelTwoCert_sum`); and for a finite group acting by such
pairs, multiplicatively, the group average of a certificate is a certificate
(`levelTwoCert_twirl`) invariant under the group (`twirlP_invariant`, `twirlB_invariant`).

Tactic marks: none of `decide`, `fin_cases`.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section Covariance

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- Reversal of a fourfold sum. -/
theorem sum_rev_four {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (G : A → B → C → D → ℂ) :
    ∑ d, ∑ c, ∑ b, ∑ a, G a b c d = ∑ a, ∑ b, ∑ c, ∑ d, G a b c d := by
  calc ∑ d, ∑ c, ∑ b, ∑ a, G a b c d = ∑ d, ∑ c, ∑ a, ∑ b, G a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, G a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, G a b c d := Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, G a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, ∑ c, G a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, G a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- The action `U ⊗ U ⊗ conj V ⊗ V` on the vectors of frame P. -/
def secondAct (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    Matrix (α × α × β × β) (α × α × β × β) ℂ :=
  of fun s t => U s.1 t.1 * U s.2.1 t.2.1 * star (V s.2.2.1 t.2.2.1) * V s.2.2.2 t.2.2.2

/-- The action `U ⊗ U ⊗ V ⊗ conj V` on the vectors of frame B. -/
def secondActB (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    Matrix (α × α × β × β) (α × α × β × β) ℂ :=
  of fun s t => U s.1 t.1 * U s.2.1 t.2.1 * V s.2.2.1 t.2.2.1 * star (V s.2.2.2 t.2.2.2)

theorem secondVec_conj (U : Matrix α α ℂ) (V : Matrix β β ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    secondVec (U *ᵥ x) (V * L * Vᴴ) = secondAct U V *ᵥ secondVec x L := by
  ext ⟨a, a', y, y'⟩
  simp only [secondVec, liftVec, secondAct, mulVec, dotProduct, of_apply, Matrix.mul_apply,
    conjTranspose_apply, star_sum, star_mul', star_star, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [← sum_rev_four]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem secondVecB_conj (U : Matrix α α ℂ) (V : Matrix β β ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    secondVecB (U *ᵥ x) (V * L * Vᴴ) = secondActB U V *ᵥ secondVecB x L := by
  ext ⟨a, a', y, y'⟩
  simp only [secondVecB, liftVecB, secondActB, mulVec, dotProduct, of_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [← sum_rev_four]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem conj_mul_conj {γ : Type*} [Fintype γ] [DecidableEq γ] {W : Matrix γ γ ℂ} (hW : Wᴴ * W = 1)
    (A B : Matrix γ γ ℂ) : W * A * Wᴴ * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
  calc W * A * Wᴴ * (W * B * Wᴴ) = W * A * (Wᴴ * W) * B * Wᴴ := by
        simp only [Matrix.mul_assoc]
    _ = W * (A * B) * Wᴴ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conj_conjTranspose {γ : Type*} [Fintype γ] (W A : Matrix γ γ ℂ) :
    (W * A * Wᴴ)ᴴ = W * Aᴴ * Wᴴ := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem dotProduct_unitary [DecidableEq α] {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) (x : α → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
  have e := congruence_quadratic_form U 1 x
  simp only [Matrix.mul_one, hU, one_mulVec] at e
  exact e.symm

/-- Covariance of the Heisenberg map gives invariance of the Schwarz value. -/
theorem schwarzValue_conj [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hcov : ∀ X, adjointMap K (V * X * Vᴴ) = U * adjointMap K X * Uᴴ) (x : α → ℂ)
    (L : Matrix β β ℂ) :
    schwarzValue K (U *ᵥ x) (V * L * Vᴴ) = schwarzValue K x L := by
  have hS : adjointMap K (V * L * Vᴴ * (V * L * Vᴴ)ᴴ + (V * L * Vᴴ)ᴴ * (V * L * Vᴴ)) -
      (2 : ℂ) • (adjointMap K (V * L * Vᴴ) * (adjointMap K (V * L * Vᴴ))ᴴ) =
      U * (adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) * Uᴴ := by
    rw [conj_conjTranspose, conj_mul_conj hV, conj_mul_conj hV, ← Matrix.add_mul,
      ← Matrix.mul_add, hcov, hcov, conj_conjTranspose, conj_mul_conj hU]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  unfold schwarzValue
  rw [hS, ← congruence_quadratic_form]
  congr 2
  calc Uᴴ * (U * (adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) * Uᴴ) * U =
      (Uᴴ * U) * (adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- A certificate of the second level. -/
def LevelTwoCert (K : κ → Matrix β α ℂ) (P Q : Matrix (α × α × β × β) (α × α × β × β) ℂ) :
    Prop :=
  P.PosSemidef ∧ Q.PosSemidef ∧ ∀ (x : α → ℂ) (L : Matrix β β ℂ),
    (star x ⬝ᵥ x) * schwarzValue K x L =
      star (secondVec x L) ⬝ᵥ (P *ᵥ secondVec x L) +
        star (secondVecB x L) ⬝ᵥ (Q *ᵥ secondVecB x L)

theorem levelTwoSOS_iff_cert (K : κ → Matrix β α ℂ) :
    LevelTwoSOS K ↔ ∃ P Q, LevelTwoCert K P Q :=
  Iff.rfl

/-- A covariant pair carries a certificate to a certificate. -/
theorem levelTwoCert_conj [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hcov : ∀ X, adjointMap K (V * X * Vᴴ) = U * adjointMap K X * Uᴴ)
    {P Q : Matrix (α × α × β × β) (α × α × β × β) ℂ} (h : LevelTwoCert K P Q) :
    LevelTwoCert K ((secondAct U V)ᴴ * P * secondAct U V)
      ((secondActB U V)ᴴ * Q * secondActB U V) := by
  refine ⟨h.1.conjTranspose_mul_mul_same _, h.2.1.conjTranspose_mul_mul_same _, fun x L => ?_⟩
  have e := h.2.2 (U *ᵥ x) (V * L * Vᴴ)
  rw [schwarzValue_conj hU hV hcov, dotProduct_unitary hU, secondVec_conj,
    secondVecB_conj] at e
  rw [congruence_quadratic_form, congruence_quadratic_form]
  exact e

/-- Certificates are closed under convex combinations. -/
theorem levelTwoCert_sum {ι : Type*} [Fintype ι] {K : κ → Matrix β α ℂ} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {P Q : ι → Matrix (α × α × β × β) (α × α × β × β) ℂ}
    (h : ∀ i, LevelTwoCert K (P i) (Q i)) :
    LevelTwoCert K (∑ i, (w i : ℂ) • P i) (∑ i, (w i : ℂ) • Q i) := by
  refine ⟨posSemidef_sum _ fun i _ => (h i).1.smul (Complex.zero_le_real.mpr (hw i)),
    posSemidef_sum _ fun i _ => (h i).2.1.smul (Complex.zero_le_real.mpr (hw i)), fun x L => ?_⟩
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add, ← (h _).2.2 x L]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]

theorem secondAct_mul (U U' : Matrix α α ℂ) (V V' : Matrix β β ℂ) :
    secondAct (U * U') (V * V') = secondAct U V * secondAct U' V' := by
  ext ⟨a, a', y, y'⟩ ⟨b, b', u, u'⟩
  simp only [secondAct, of_apply, Matrix.mul_apply, star_sum, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [← sum_rev_four]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem secondActB_mul (U U' : Matrix α α ℂ) (V V' : Matrix β β ℂ) :
    secondActB (U * U') (V * V') = secondActB U V * secondActB U' V' := by
  ext ⟨a, a', y, y'⟩ ⟨b, b', u, u'⟩
  simp only [secondActB, of_apply, Matrix.mul_apply, star_sum, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [← sum_rev_four]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

variable {G : Type*} [Group G] [Fintype G]

/-- The group average of a matrix of frame P. -/
noncomputable def twirlP (U : G → Matrix α α ℂ) (V : G → Matrix β β ℂ)
    (P : Matrix (α × α × β × β) (α × α × β × β) ℂ) :
    Matrix (α × α × β × β) (α × α × β × β) ℂ :=
  ∑ g, (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) • ((secondAct (U g) (V g))ᴴ * P * secondAct (U g) (V g))

/-- The group average of a matrix of frame B. -/
noncomputable def twirlB (U : G → Matrix α α ℂ) (V : G → Matrix β β ℂ)
    (Q : Matrix (α × α × β × β) (α × α × β × β) ℂ) :
    Matrix (α × α × β × β) (α × α × β × β) ℂ :=
  ∑ g, (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) •
    ((secondActB (U g) (V g))ᴴ * Q * secondActB (U g) (V g))

theorem sum_card_inv : ∑ _g : G, ((Fintype.card G : ℝ)⁻¹ : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The group average of a certificate over covariant pairs is a certificate. -/
theorem levelTwoCert_twirl [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    (U : G → Matrix α α ℂ) (V : G → Matrix β β ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (hV : ∀ g, (V g)ᴴ * V g = 1)
    (hcov : ∀ g X, adjointMap K (V g * X * (V g)ᴴ) = U g * adjointMap K X * (U g)ᴴ)
    {P Q : Matrix (α × α × β × β) (α × α × β × β) ℂ} (h : LevelTwoCert K P Q) :
    LevelTwoCert K (twirlP U V P) (twirlB U V Q) :=
  levelTwoCert_sum (fun _ => ((Fintype.card G : ℝ)⁻¹ : ℝ))
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) sum_card_inv
    fun g => levelTwoCert_conj (hU g) (hV g) (hcov g) h

/-- The group average of frame P is invariant under the group. -/
theorem twirlP_invariant (U : G → Matrix α α ℂ) (V : G → Matrix β β ℂ)
    (hmU : ∀ g h, U (g * h) = U g * U h) (hmV : ∀ g h, V (g * h) = V g * V h)
    (P : Matrix (α × α × β × β) (α × α × β × β) ℂ) (h : G) :
    (secondAct (U h) (V h))ᴴ * twirlP U V P * secondAct (U h) (V h) = twirlP U V P := by
  unfold twirlP
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have e : ∀ g : G, (secondAct (U h) (V h))ᴴ * ((((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) •
      ((secondAct (U g) (V g))ᴴ * P * secondAct (U g) (V g))) * secondAct (U h) (V h) =
      (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) •
        ((secondAct (U (g * h)) (V (g * h)))ᴴ * P * secondAct (U (g * h)) (V (g * h))) := by
    intro g
    rw [hmU, hmV, secondAct_mul, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  simp only [e]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

/-- The group average of frame B is invariant under the group. -/
theorem twirlB_invariant (U : G → Matrix α α ℂ) (V : G → Matrix β β ℂ)
    (hmU : ∀ g h, U (g * h) = U g * U h) (hmV : ∀ g h, V (g * h) = V g * V h)
    (Q : Matrix (α × α × β × β) (α × α × β × β) ℂ) (h : G) :
    (secondActB (U h) (V h))ᴴ * twirlB U V Q * secondActB (U h) (V h) = twirlB U V Q := by
  unfold twirlB
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have e : ∀ g : G, (secondActB (U h) (V h))ᴴ * ((((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) •
      ((secondActB (U g) (V g))ᴴ * Q * secondActB (U g) (V g))) * secondActB (U h) (V h) =
      (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) •
        ((secondActB (U (g * h)) (V (g * h)))ᴴ * Q * secondActB (U (g * h)) (V (g * h))) := by
    intro g
    rw [hmU, hmV, secondActB_mul, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  simp only [e]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

end Covariance

end DepolarizingThreshold
