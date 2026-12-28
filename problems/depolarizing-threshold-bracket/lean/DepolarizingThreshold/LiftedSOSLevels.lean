import DepolarizingThreshold.LiftedKadisonSchwarz
import DepolarizingThreshold.Bracket
import DepolarizingThreshold.ZeroSide

/-!
Two lifting levels of sums of squares for the symmetrized Schwarz test, and the transfer of a
symmetric two-extension into both.

For a Kraus family `K` with Heisenberg map `Φ` the Schwarz value is
`xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` (`schwarzValue`). The first level `LevelOneSOS K` writes
it as `vᴴ P v + v'ᴴ Q v'` with `P, Q ⪰ 0`, `v = x ⊗ conj vec L`, `v' = x ⊗ vec L` (`liftVec`,
`liftVecB`). The second level `LevelTwoSOS K` writes `‖x‖²` times it as `zᴴ P z + z_Bᴴ Q z_B` with
`z = x ⊗ x ⊗ conj vec L`, `z_B = x ⊗ x ⊗ vec L` (`secondVec`, `secondVecB`). Both levels give the
test (`schwarzTest_of_levelTwoSOS`, `schwarzTest_of_levelOneSOS`), and the first gives the second
with `1 ⊗ P`, `1 ⊗ Q` (`levelTwoSOS_of_levelOneSOS`).

A symmetric two-extension `W` of `N` gives the first level for `N`
(`levelOneSOS_of_twoExtension`): with `X = L ⊗ 1 + 1 ⊗ L` and `Y = L ⊗ 1 - 1 ⊗ L`,
`S_N(L) = (Φ_W(X Xᴴ) - Φ_W(X) Φ_W(X)ᴴ + Φ_W(Yᴴ Y)) / 2` (`schwarzOp_twoExtension`); the first
term is the Kadison-Schwarz Gram of `W` on `x ⊗ conj vec X = (1 ⊗ sumCopyMat)(x ⊗ conj vec L)`, the
second the Gram `liftedTwo W` on `x ⊗ vec Y = (1 ⊗ diffCopyMat)(x ⊗ vec L)`. Two-extensions pass
to tensor powers (`extPow`), so every tensor power of `D_{1/4}` lies in both levels through the
universal symmetric cloner (`levelOneSOS_quarter`, `levelTwoSOS_quarter`). A second-level
certificate for every number of uses at one noise level gives zero capacity there
(`zeroCapacity_of_levelTwoSOS`).
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Forms

/-- The quadratic form of a congruence: `zᴴ (Bᴴ P B) z = (B z)ᴴ P (B z)`. -/
theorem congruence_quadratic_form {ρ σ : Type*} [Fintype ρ] [Fintype σ] (B : Matrix ρ σ ℂ)
    (P : Matrix ρ ρ ℂ) (z : σ → ℂ) :
    star z ⬝ᵥ ((Bᴴ * P * B) *ᵥ z) = star (B *ᵥ z) ⬝ᵥ (P *ᵥ (B *ᵥ z)) := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]

/-- A Kronecker product acts factorwise on a product vector. -/
theorem kronecker_mulVec_prod {ι ι' σ σ' : Type*} [Fintype ι'] [Fintype σ']
    (A : Matrix ι ι' ℂ) (C : Matrix σ σ' ℂ) (u : ι' → ℂ) (w : σ' → ℂ) :
    (A ⊗ₖ C) *ᵥ (fun t : ι' × σ' => u t.1 * w t.2) = fun s => (A *ᵥ u) s.1 * (C *ᵥ w) s.2 := by
  ext s
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

/-- `(u ⊗ w)ᴴ (1 ⊗ P) (u ⊗ w) = ‖u‖² wᴴ P w`. -/
theorem one_kronecker_quadratic_form {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (P : Matrix σ σ ℂ) (u : ι → ℂ) (w : σ → ℂ) :
    star (fun t : ι × σ => u t.1 * w t.2) ⬝ᵥ
        (((1 : Matrix ι ι ℂ) ⊗ₖ P) *ᵥ fun t : ι × σ => u t.1 * w t.2) =
      (star u ⬝ᵥ u) * (star w ⬝ᵥ (P *ᵥ w)) := by
  rw [kronecker_mulVec_prod, one_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

/-- The quadratic form of `1 ⊗ P` is the sum of the forms of `P` on the blocks. -/
theorem one_kronecker_form_blocks {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (P : Matrix σ σ ℂ) (z : ι × σ → ℂ) :
    star z ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ P) *ᵥ z) =
      ∑ a, star (fun b => z (a, b)) ⬝ᵥ (P *ᵥ fun b => z (a, b)) := by
  simp only [dotProduct, mulVec, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    Pi.star_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem posSemidef_one_kronecker {ι σ : Type*} [Finite ι] [DecidableEq ι] [Finite σ]
    {P : Matrix σ σ ℂ} (hP : P.PosSemidef) : ((1 : Matrix ι ι ℂ) ⊗ₖ P).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hP.1.eq]
  · rw [one_kronecker_form_blocks]
    exact Finset.sum_nonneg fun a _ => hP.dotProduct_mulVec_nonneg _

/-- In the order of `ℂ`: `0 < a` and `0 ≤ a b` give `0 ≤ b`. -/
theorem nonneg_of_pos_mul_nonneg {a b : ℂ} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  obtain ⟨har, hai⟩ := Complex.lt_def.mp ha
  obtain ⟨hr, hi⟩ := Complex.le_def.mp h
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im] at har hai hr hi
  rw [← hai, zero_mul, sub_zero] at hr
  rw [← hai, zero_mul, add_zero] at hi
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · rw [Complex.zero_re]
    exact nonneg_of_mul_nonneg_right hr har
  · rw [Complex.zero_im]
    rcases mul_eq_zero.mp hi.symm with h0 | h0
    · exact absurd h0 har.ne'
    · exact h0.symm

theorem half_nonneg_complex : (0 : ℂ) ≤ 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.zero_le_real.mpr (by norm_num)

end Forms

section Levels

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- The Schwarz value `xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x`. -/
noncomputable def schwarzValue (K : κ → Matrix β α ℂ) (x : α → ℂ) (L : Matrix β β ℂ) : ℂ :=
  star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
    (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x)

/-- The first lifting level: the Schwarz value is `vᴴ P v + v'ᴴ Q v'` with `P, Q ⪰ 0`,
`v = x ⊗ conj vec L`, `v' = x ⊗ vec L`. -/
def LevelOneSOS (K : κ → Matrix β α ℂ) : Prop :=
  ∃ P Q : Matrix (α × β × β) (α × β × β) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
    ∀ (x : α → ℂ) (L : Matrix β β ℂ), schwarzValue K x L =
      star (liftVec x L) ⬝ᵥ (P *ᵥ liftVec x L) + star (liftVecB x L) ⬝ᵥ (Q *ᵥ liftVecB x L)

/-- The second lifting level: `‖x‖²` times the Schwarz value is `zᴴ P z + z_Bᴴ Q z_B` with
`P, Q ⪰ 0`, `z = x ⊗ x ⊗ conj vec L`, `z_B = x ⊗ x ⊗ vec L`. -/
def LevelTwoSOS (K : κ → Matrix β α ℂ) : Prop :=
  ∃ P Q : Matrix (α × α × β × β) (α × α × β × β) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
    ∀ (x : α → ℂ) (L : Matrix β β ℂ), (star x ⬝ᵥ x) * schwarzValue K x L =
      star (secondVec x L) ⬝ᵥ (P *ᵥ secondVec x L) +
        star (secondVecB x L) ⬝ᵥ (Q *ᵥ secondVecB x L)

/-- The second level gives the symmetrized Schwarz test. -/
theorem schwarzTest_of_levelTwoSOS {K : κ → Matrix β α ℂ} (h : LevelTwoSOS K) :
    SchwarzTest K := by
  obtain ⟨P, Q, hP, hQ, hid⟩ := h
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · have hR : 0 ≤ (star x ⬝ᵥ x) * schwarzValue K x L := by
      rw [hid x L]
      exact add_nonneg (hP.dotProduct_mulVec_nonneg _) (hQ.dotProduct_mulVec_nonneg _)
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact nonneg_of_pos_mul_nonneg (dotProduct_star_self_pos_iff.mpr hx) hR

/-- The first level gives the second, with `1 ⊗ P` and `1 ⊗ Q`. -/
theorem levelTwoSOS_of_levelOneSOS {K : κ → Matrix β α ℂ} (h : LevelOneSOS K) :
    LevelTwoSOS K := by
  classical
  obtain ⟨P, Q, hP, hQ, hid⟩ := h
  refine ⟨(1 : Matrix α α ℂ) ⊗ₖ P, (1 : Matrix α α ℂ) ⊗ₖ Q, posSemidef_one_kronecker hP,
    posSemidef_one_kronecker hQ, fun x L => ?_⟩
  rw [hid x L, mul_add]
  exact congrArg₂ (· + ·) (one_kronecker_quadratic_form P x (liftVec x L)).symm
    (one_kronecker_quadratic_form Q x (liftVecB x L)).symm

/-- The first level gives the symmetrized Schwarz test. -/
theorem schwarzTest_of_levelOneSOS {K : κ → Matrix β α ℂ}
    (h : LevelOneSOS K) : SchwarzTest K :=
  schwarzTest_of_levelTwoSOS (levelTwoSOS_of_levelOneSOS h)

end Levels

section Copies

variable {β : Type*} [DecidableEq β]

/-- The coefficients of `conj vec (L ⊗ 1 + 1 ⊗ L)` on `conj vec L`. -/
def sumCopyMat : Matrix ((β × β) × β × β) (β × β) ℂ :=
  of fun s t => (if t = (s.1.1, s.2.1) then (1 : Matrix β β ℂ) s.1.2 s.2.2 else 0) +
    (if t = (s.1.2, s.2.2) then (1 : Matrix β β ℂ) s.1.1 s.2.1 else 0)

/-- The coefficients of `vec (L ⊗ 1 - 1 ⊗ L)` on `vec L`. -/
def diffCopyMat : Matrix ((β × β) × β × β) (β × β) ℂ :=
  of fun s t => (if t = (s.1.1, s.2.1) then (1 : Matrix β β ℂ) s.1.2 s.2.2 else 0) -
    (if t = (s.1.2, s.2.2) then (1 : Matrix β β ℂ) s.1.1 s.2.1 else 0)

theorem star_one_apply (i j : β) : star ((1 : Matrix β β ℂ) i j) = (1 : Matrix β β ℂ) i j := by
  rw [one_apply]
  split_ifs <;> simp

variable [Fintype β]

theorem conjVec_sumCopy (L : Matrix β β ℂ) :
    (fun r : (β × β) × β × β =>
        star ((L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L) r.1 r.2)) =
      sumCopyMat *ᵥ fun t => star (L t.1 t.2) := by
  ext r
  simp only [mulVec, dotProduct, sumCopyMat, of_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.add_apply,
    kroneckerMap_apply, star_add, star_mul', star_one_apply]
  ring

theorem vec_diffCopy (L : Matrix β β ℂ) :
    (fun r : (β × β) × β × β => (L ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ L) r.1 r.2) =
      diffCopyMat *ᵥ fun t => L t.1 t.2 := by
  ext r
  simp only [mulVec, dotProduct, diffCopyMat, of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.sub_apply,
    kroneckerMap_apply]
  ring

theorem liftVec_sumCopy {α : Type*} [DecidableEq α] [Fintype α] (x : α → ℂ)
    (L : Matrix β β ℂ) :
    liftVec x (L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L) =
      ((1 : Matrix α α ℂ) ⊗ₖ sumCopyMat) *ᵥ liftVec x L := by
  have h := kronecker_mulVec_prod (1 : Matrix α α ℂ) (sumCopyMat (β := β)) x
    (fun t => star (L t.1 t.2))
  rw [one_mulVec, ← conjVec_sumCopy L] at h
  exact h.symm

theorem liftVecB_diffCopy {α : Type*} [DecidableEq α] [Fintype α] (x : α → ℂ)
    (L : Matrix β β ℂ) :
    liftVecB x (L ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ L) =
      ((1 : Matrix α α ℂ) ⊗ₖ diffCopyMat) *ᵥ liftVecB x L := by
  have h := kronecker_mulVec_prod (1 : Matrix α α ℂ) (diffCopyMat (β := β)) x
    (fun t => L t.1 t.2)
  rw [one_mulVec, ← vec_diffCopy L] at h
  exact h.symm

end Copies

section Extension

variable {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

omit [DecidableEq α] in
/-- The Schwarz operator of `N` through a symmetric two-extension `W`:
`S_N(L) = (Φ_W(X Xᴴ) - Φ_W(X) Φ_W(X)ᴴ + Φ_W(Yᴴ Y)) / 2`, `X = L ⊗ 1 + 1 ⊗ L`,
`Y = L ⊗ 1 - 1 ⊗ L`. -/
theorem schwarzOp_twoExtension {N : κ → Matrix β α ℂ} {W : μ → Matrix (β × β) α ℂ}
    (h1 : ∀ X : Matrix β β ℂ, adjointMap W (X ⊗ₖ (1 : Matrix β β ℂ)) = adjointMap N X)
    (h2 : ∀ X : Matrix β β ℂ, adjointMap W ((1 : Matrix β β ℂ) ⊗ₖ X) = adjointMap N X)
    (L : Matrix β β ℂ) :
    adjointMap N (L * Lᴴ + Lᴴ * L) - (2 : ℂ) • (adjointMap N L * (adjointMap N L)ᴴ) =
      (1 / 2 : ℂ) • (adjointMap W ((L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L) *
          (L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L)ᴴ) -
        adjointMap W (L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L) *
          (adjointMap W (L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L))ᴴ +
        adjointMap W ((L ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ L)ᴴ *
          (L ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ L))) := by
  set X : Matrix (β × β) (β × β) ℂ := L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L
    with hX
  set Y : Matrix (β × β) (β × β) ℂ := L ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ L
    with hY
  have eX : adjointMap W X = (2 : ℂ) • adjointMap N L := by
    rw [hX, adjointMap_add, h1, h2, two_smul]
  have eS : X * Xᴴ + Yᴴ * Y = (L * Lᴴ + Lᴴ * L) ⊗ₖ (1 : Matrix β β ℂ) +
      (1 : Matrix β β ℂ) ⊗ₖ (L * Lᴴ + Lᴴ * L) := by
    simp only [hX, hY, conjTranspose_add, conjTranspose_sub, conjTranspose_kronecker,
      conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, add_kronecker, kronecker_add]
    abel
  have eW : adjointMap W (X * Xᴴ) + adjointMap W (Yᴴ * Y) =
      (2 : ℂ) • adjointMap N (L * Lᴴ + Lᴴ * L) := by
    rw [← adjointMap_add, eS, adjointMap_add, h1, h2, two_smul]
  rw [sub_add_eq_add_sub, eW, eX, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_sub, smul_smul, smul_smul]
  norm_num

/-- A symmetric two-extension gives the first level. -/
theorem levelOneSOS_of_twoExtension {N : κ → Matrix β α ℂ} {W : μ → Matrix (β × β) α ℂ}
    (hW : IsTracePreserving W)
    (h1 : ∀ X : Matrix β β ℂ, adjointMap W (X ⊗ₖ (1 : Matrix β β ℂ)) = adjointMap N X)
    (h2 : ∀ X : Matrix β β ℂ, adjointMap W ((1 : Matrix β β ℂ) ⊗ₖ X) = adjointMap N X) :
    LevelOneSOS N := by
  set JP : Matrix (α × (β × β) × β × β) (α × β × β) ℂ :=
    (1 : Matrix α α ℂ) ⊗ₖ sumCopyMat with hJP
  set JB : Matrix (α × (β × β) × β × β) (α × β × β) ℂ :=
    (1 : Matrix α α ℂ) ⊗ₖ diffCopyMat with hJB
  have hG2 : (liftedTwo W).PosSemidef :=
    posSemidef_sum _ fun k _ => posSemidef_conjTranspose_mul_self _
  refine ⟨(1 / 2 : ℂ) • (JPᴴ * (liftedOne W - liftedThree W) * JP),
    (1 / 2 : ℂ) • (JBᴴ * liftedTwo W * JB),
    ((posSemidef_liftedOne_sub_liftedThree hW).conjTranspose_mul_mul_same JP).smul
      half_nonneg_complex,
    (hG2.conjTranspose_mul_mul_same JB).smul half_nonneg_complex, fun x L => ?_⟩
  have e1 := liftedOne_form W x (L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L)
  have e3 := liftedThree_form W x (L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L)
  have e2 := liftedTwo_form W x (L ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ L)
  rw [schwarzValue, schwarzOp_twoExtension h1 h2 L, smul_mulVec, dotProduct_smul, add_mulVec,
    sub_mulVec, dotProduct_add, dotProduct_sub, ← e1, ← e3, ← e2, smul_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul, congruence_quadratic_form, congruence_quadratic_form,
    ← liftVec_sumCopy, ← liftVecB_diffCopy, sub_mulVec, dotProduct_sub]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq β] in
/-- Every tensor power of a channel with a two-extension (both marginals in kernel form) lies in
the first level. -/
theorem levelOneSOS_krausPow_of_extension {N : κ → Matrix β α ℂ}
    {W : μ → Matrix (β × β) α ℂ} (hN : IsTracePreserving N)
    (hk1 : ∀ y y' a b, ∑ z, heisKernel W (y, z) (y', z) a b = heisKernel N y y' a b)
    (hk2 : ∀ y y' a b, ∑ z, heisKernel W (z, y) (z, y') a b = heisKernel N y y' a b) (m : ℕ) :
    LevelOneSOS (krausPow N m) := by
  classical
  have hW : IsTracePreserving (extPow W m) := by
    rw [isTracePreserving_iff_adjointMap_one, ← one_kronecker_one, adjointMap_extPow_left hk1,
      adjointMap_one (isTracePreserving_krausPow hN m)]
  exact levelOneSOS_of_twoExtension hW (adjointMap_extPow_left hk1 m)
    (adjointMap_extPow_right hk2 m)

end Extension

/-- Every tensor power of `D_{1/4}` lies in the first level (the universal symmetric cloner). -/
theorem levelOneSOS_quarter (m : ℕ) : LevelOneSOS (krausPow (depolarizing (1 / 4)) m) :=
  levelOneSOS_krausPow_of_extension (depolarizing_isTracePreserving (by norm_num) (by norm_num))
    cloner_left cloner_right m

/-- Every tensor power of `D_{1/4}` lies in the second level. -/
theorem levelTwoSOS_quarter (m : ℕ) : LevelTwoSOS (krausPow (depolarizing (1 / 4)) m) :=
  levelTwoSOS_of_levelOneSOS (levelOneSOS_quarter m)

/-- A second-level certificate for every number of uses at `p` gives zero capacity at `p`. -/
theorem zeroCapacity_of_levelTwoSOS {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : ∀ m : ℕ, LevelTwoSOS (krausPow (depolarizing p) m)) : ZeroCapacity p :=
  zeroCapacity_of_schwarzTest h0 h1 fun m => schwarzTest_of_levelTwoSOS (h m)

end DepolarizingThreshold
