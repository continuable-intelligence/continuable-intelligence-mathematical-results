import DepolarizingThreshold.Schwarz

/-!
The Kadison-Schwarz domination of moments, for every trace-preserving Kraus family, hence for every
number of uses of the depolarizing channel.

On the lifted vectors `v = x ⊗ conj vec L` (frame P, indices `(a, i, y)`) and `v' = x ⊗ vec L`
(frame B) the three terms of the Schwarz form are quadratic forms of three operators:
`vᴴ (liftedOne K) v = xᴴ Φ(L Lᴴ) x`, `v'ᴴ (liftedTwo K) v' = xᴴ Φ(Lᴴ L) x` and
`vᴴ (liftedThree K) v = xᴴ Φ(L) Φ(L)ᴴ x` (`schwarz_lifted_form`); the partial transpose on the
indices of `L` carries the rank-one moment of the second level `z zᴴ`, `z = x ⊗ v`, to the
rank-one moment of frame B (`partialTransposeL_vecMulVec`). For a trace-preserving family
`liftedOne K - liftedThree K` is the Gram matrix of the stacked defects `Lᴴ Kₖ x - Kₖ Φ(L)ᴴ x`,
the squares of `kadisonSchwarz` lifted to matrices (`liftedOne_sub_liftedThree`). Hence every
positive semidefinite moment `Z` on an extra input copy `γ` times the lifted indices satisfies
`A₃(Z) ≤ A₁(Z)`, with `Aᵢ` the pairings with `1 ⊗ liftedᵢ` (`momentPairing_three_le_one`); the
condition `∃ θ ∈ [0, 1], A₃ ≤ A₁ ^ θ * A₂ ^ (1 - θ)` on all moments holds with `θ = 1`
(`exists_theta_moment`), for `krausPow (depolarizing p) m` at every `m` and every `0 ≤ p ≤ 1`
(`exists_theta_moment_depolarizing`). Kronecker products of moments multiply the pairings
(`re_trace_kronecker_mul`), and under the domination `A₃ ≤ A₁` the inequality `2 A₃ ≤ A₁ + A₂`
passes to products (`two_mul_le_add_of_dominated`).
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- `(A z)ᴴ (A z) = zᴴ (Aᴴ A) z`. -/
theorem gram_quadratic_form {ρ σ : Type*} [Fintype ρ] [Fintype σ] (A : Matrix ρ σ ℂ)
    (z : σ → ℂ) : star (A *ᵥ z) ⬝ᵥ (A *ᵥ z) = star z ⬝ᵥ ((Aᴴ * A) *ᵥ z) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

section Lifted

variable {κ α β : Type*}

/-- The lifted vector of frame P, `x ⊗ conj vec L`: the value `x a * conj (L i y)` at
`(a, i, y)`. -/
def liftVec (x : α → ℂ) (L : Matrix β β ℂ) : α × β × β → ℂ :=
  fun s => x s.1 * star (L s.2.1 s.2.2)

/-- The lifted vector of frame B, `x ⊗ vec L`: the value `x a * L i y` at `(a, i, y)`. -/
def liftVecB (x : α → ℂ) (L : Matrix β β ℂ) : α × β × β → ℂ :=
  fun s => x s.1 * L s.2.1 s.2.2

/-- One Kraus operator on frame P: `liftOp K k (x ⊗ conj vec L) = Lᴴ Kₖ x`. -/
noncomputable def liftOp [DecidableEq β] (K : κ → Matrix β α ℂ) (k : κ) : Matrix β (α × β × β) ℂ :=
  of fun i s => if s.2.2 = i then K k s.2.1 s.1 else 0

/-- One Kraus operator on frame B: `liftOpB K k (x ⊗ vec L) = L Kₖ x`. -/
noncomputable def liftOpB [DecidableEq β] (K : κ → Matrix β α ℂ) (k : κ) : Matrix β (α × β × β) ℂ :=
  of fun i s => if s.2.1 = i then K k s.2.2 s.1 else 0

theorem liftOp_mulVec [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (k : κ) (x : α → ℂ) (L : Matrix β β ℂ) :
    liftOp K k *ᵥ liftVec x L = (Lᴴ * K k) *ᵥ x := by
  ext i
  simp only [mulVec, dotProduct, liftOp, liftVec, of_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem liftOpB_mulVec [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (k : κ) (x : α → ℂ) (L : Matrix β β ℂ) :
    liftOpB K k *ᵥ liftVecB x L = (L * K k) *ᵥ x := by
  ext i
  simp only [mulVec, dotProduct, liftOpB, liftVecB, of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

/-- The lifted output map: `outMap K (x ⊗ conj vec L) = Φ(L)ᴴ x`. -/
noncomputable def outMap [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : Matrix α (α × β × β) ℂ :=
  ∑ k, (K k)ᴴ * liftOp K k

theorem outMap_mulVec [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    outMap K *ᵥ liftVec x L = (adjointMap K L)ᴴ *ᵥ x := by
  rw [← adjointMap_conjTranspose, outMap, adjointMap, sum_mulVec, sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mulVec_mulVec, liftOp_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- The operator of `xᴴ Φ(L Lᴴ) x` on frame P. -/
noncomputable def liftedOne [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : Matrix (α × β × β) (α × β × β) ℂ :=
  ∑ k, (liftOp K k)ᴴ * liftOp K k

/-- The operator of `xᴴ Φ(Lᴴ L) x` on frame B. -/
noncomputable def liftedTwo [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : Matrix (α × β × β) (α × β × β) ℂ :=
  ∑ k, (liftOpB K k)ᴴ * liftOpB K k

/-- The operator of `xᴴ Φ(L) Φ(L)ᴴ x` on frame P. -/
noncomputable def liftedThree [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : Matrix (α × β × β) (α × β × β) ℂ :=
  (outMap K)ᴴ * outMap K

theorem liftedOne_form [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    star (liftVec x L) ⬝ᵥ (liftedOne K *ᵥ liftVec x L) =
      star x ⬝ᵥ (adjointMap K (L * Lᴴ) *ᵥ x) := by
  rw [liftedOne, adjointMap, sum_mulVec, sum_mulVec, dotProduct_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← gram_quadratic_form, liftOp_mulVec, gram_quadratic_form]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem liftedTwo_form [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    star (liftVecB x L) ⬝ᵥ (liftedTwo K *ᵥ liftVecB x L) =
      star x ⬝ᵥ (adjointMap K (Lᴴ * L) *ᵥ x) := by
  rw [liftedTwo, adjointMap, sum_mulVec, sum_mulVec, dotProduct_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← gram_quadratic_form, liftOpB_mulVec, gram_quadratic_form]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem liftedThree_form [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    star (liftVec x L) ⬝ᵥ (liftedThree K *ᵥ liftVec x L) =
      star x ⬝ᵥ ((adjointMap K L * (adjointMap K L)ᴴ) *ᵥ x) := by
  rw [liftedThree, ← gram_quadratic_form, outMap_mulVec, gram_quadratic_form,
    conjTranspose_conjTranspose]

/-- The three lifted operators carry the Schwarz form of `K`. -/
theorem schwarz_lifted_form [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (x : α → ℂ) (L : Matrix β β ℂ) :
    star (liftVec x L) ⬝ᵥ (liftedOne K *ᵥ liftVec x L) +
        star (liftVecB x L) ⬝ᵥ (liftedTwo K *ᵥ liftVecB x L) -
        2 * (star (liftVec x L) ⬝ᵥ (liftedThree K *ᵥ liftVec x L)) =
      star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x) := by
  rw [liftedOne_form, liftedTwo_form, liftedThree_form, adjointMap_add, sub_mulVec, add_mulVec,
    smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- The partial transpose on the indices of `L`, an extra copy `γ` in front:
`(Γ Z) (c, a, i, y) (c', b, i', y') = Z (c, a, i', y') (c', b, i, y)`. -/
def partialTransposeL {γ : Type*} (Z : Matrix (γ × α × β × β) (γ × α × β × β) ℂ) :
    Matrix (γ × α × β × β) (γ × α × β × β) ℂ :=
  of fun s t => Z (s.1, s.2.1, t.2.2.1, t.2.2.2) (t.1, t.2.1, s.2.2.1, s.2.2.2)

/-- The vector of the second level, `z = x ⊗ x ⊗ conj vec L`. -/
def secondVec (x : α → ℂ) (L : Matrix β β ℂ) : α × α × β × β → ℂ :=
  fun s => x s.1 * liftVec x L s.2

/-- The vector of the second level in frame B, `x ⊗ x ⊗ vec L`. -/
def secondVecB (x : α → ℂ) (L : Matrix β β ℂ) : α × α × β × β → ℂ :=
  fun s => x s.1 * liftVecB x L s.2

theorem partialTransposeL_vecMulVec (x : α → ℂ) (L : Matrix β β ℂ) :
    partialTransposeL (vecMulVec (secondVec x L) (star (secondVec x L))) =
      vecMulVec (secondVecB x L) (star (secondVecB x L)) := by
  ext s t
  simp only [partialTransposeL, of_apply, vecMulVec_apply, secondVec, secondVecB, liftVec,
    liftVecB, Pi.star_apply, star_mul', star_star]
  ring

/-- The defect of one Kraus operator on frame P:
`defectMap K k (x ⊗ conj vec L) = Lᴴ Kₖ x - Kₖ Φ(L)ᴴ x`, the `k`-th square of `kadisonSchwarz`. -/
noncomputable def defectMap [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (k : κ) : Matrix β (α × β × β) ℂ :=
  liftOp K k - K k * outMap K

theorem defectMap_mulVec [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (k : κ) (x : α → ℂ) (L : Matrix β β ℂ) :
    defectMap K k *ᵥ liftVec x L = (Lᴴ * K k - K k * (adjointMap K L)ᴴ) *ᵥ x := by
  simp only [defectMap, sub_mulVec, liftOp_mulVec, ← mulVec_mulVec, outMap_mulVec]

/-- The defects of all Kraus operators stacked. -/
noncomputable def defectStack [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : Matrix (κ × β) (α × β × β) ℂ :=
  of fun r s => defectMap K r.1 r.2 s

theorem defectStack_gram [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) :
    (defectStack K)ᴴ * defectStack K = ∑ k, (defectMap K k)ᴴ * defectMap K k := by
  ext s t
  simp only [Matrix.mul_apply, conjTranspose_apply, defectStack, of_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

/-- Kadison-Schwarz on frame P: for a trace-preserving family the difference of the operators
of `Φ(L Lᴴ)` and `Φ(L) Φ(L)ᴴ` is the sum of the squares of the defects. -/
theorem liftedOne_sub_liftedThree [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) :
    liftedOne K - liftedThree K = ∑ k, (defectMap K k)ᴴ * defectMap K k := by
  have hE : ∑ k, (liftOp K k)ᴴ * K k = (outMap K)ᴴ := by
    rw [outMap, conjTranspose_sum]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  have hsum : ∑ k, (defectMap K k)ᴴ * defectMap K k =
      liftedOne K - (∑ k, (liftOp K k)ᴴ * K k) * outMap K -
        (outMap K)ᴴ * (∑ k, (K k)ᴴ * liftOp K k) +
        (outMap K)ᴴ * (∑ k, (K k)ᴴ * K k) * outMap K := by
    simp only [defectMap, liftedOne, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Finset.sum_sub_distrib, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    abel
  rw [hsum, hE, hK, Matrix.mul_one, show (∑ k, (K k)ᴴ * liftOp K k) = outMap K from rfl,
    liftedThree]
  abel

theorem posSemidef_liftedOne_sub_liftedThree [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) : (liftedOne K - liftedThree K).PosSemidef := by
  rw [liftedOne_sub_liftedThree hK]
  exact posSemidef_sum _ fun k _ => posSemidef_conjTranspose_mul_self _

end Lifted

section Moments

/-- The pairing `re tr ((1_γ ⊗ X) Z)` of an operator with a moment on an extra copy `γ`. -/
noncomputable def momentPairing {γ σ : Type*} [Fintype γ] [DecidableEq γ] [Fintype σ]
    (X : Matrix σ σ ℂ) (Z : Matrix (γ × σ) (γ × σ) ℂ) : ℝ :=
  (trace (((1 : Matrix γ γ ℂ) ⊗ₖ X) * Z)).re

theorem momentPairing_add {γ σ : Type*} [Fintype γ] [DecidableEq γ] [Fintype σ]
    (X Y : Matrix σ σ ℂ) (Z : Matrix (γ × σ) (γ × σ) ℂ) :
    momentPairing (X + Y) Z = momentPairing X Z + momentPairing Y Z := by
  simp only [momentPairing, kronecker_add, Matrix.add_mul, trace_add, Complex.add_re]

theorem momentPairing_sub {γ σ : Type*} [Fintype γ] [DecidableEq γ] [Fintype σ]
    (X Y : Matrix σ σ ℂ) (Z : Matrix (γ × σ) (γ × σ) ℂ) :
    momentPairing (X - Y) Z = momentPairing X Z - momentPairing Y Z := by
  have h := momentPairing_add (X - Y) Y Z
  rw [sub_add_cancel] at h
  linarith

/-- A Gram operator pairs nonnegatively with every positive semidefinite moment. -/
theorem momentPairing_gram_nonneg {γ σ ρ : Type*} [Fintype γ] [DecidableEq γ] [Fintype σ]
    [Fintype ρ] (G : Matrix ρ σ ℂ) {Z : Matrix (γ × σ) (γ × σ) ℂ} (hZ : Z.PosSemidef) :
    0 ≤ momentPairing (Gᴴ * G) Z := by
  have h : (1 : Matrix γ γ ℂ) ⊗ₖ (Gᴴ * G) =
      ((1 : Matrix γ γ ℂ) ⊗ₖ G)ᴴ * ((1 : Matrix γ γ ℂ) ⊗ₖ G) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have hpsd := (hZ.mul_mul_conjTranspose_same ((1 : Matrix γ γ ℂ) ⊗ₖ G)).trace_nonneg
  rw [momentPairing, h, Matrix.mul_assoc, trace_mul_comm]
  exact (Complex.nonneg_iff.mp hpsd).1

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The domination `A₃ ≤ A₁` on every positive semidefinite moment. -/
theorem momentPairing_three_le_one {γ : Type*} [Fintype γ] [DecidableEq γ]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    {Z : Matrix (γ × (α × β × β)) (γ × (α × β × β)) ℂ} (hZ : Z.PosSemidef) :
    momentPairing (liftedThree K) Z ≤ momentPairing (liftedOne K) Z := by
  have h := momentPairing_gram_nonneg (defectStack K) hZ
  rw [defectStack_gram, ← liftedOne_sub_liftedThree hK, momentPairing_sub] at h
  linarith

/-- No positive semidefinite moment has `A₁ < A₃`. -/
theorem not_momentPairing_one_lt_three {γ : Type*} [Fintype γ] [DecidableEq γ]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    {Z : Matrix (γ × (α × β × β)) (γ × (α × β × β)) ℂ} (hZ : Z.PosSemidef) :
    ¬ momentPairing (liftedOne K) Z < momentPairing (liftedThree K) Z :=
  not_lt.2 (momentPairing_three_le_one hK hZ)

/-- The pairing `A₂` of a moment of frame P: the operator of frame B against the partial
transpose. -/
noncomputable def secondPairing {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : κ → Matrix β α ℂ) (Z : Matrix (γ × α × β × β) (γ × α × β × β) ℂ) : ℝ :=
  momentPairing (liftedTwo K) (partialTransposeL Z)

/-- The condition `∃ θ ∈ [0, 1], A₃ ≤ A₁ ^ θ * A₂ ^ (1 - θ)` on all positive semidefinite
moments holds with `θ = 1`. -/
theorem exists_theta_moment {γ : Type*} [Fintype γ] [DecidableEq γ] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ Z : Matrix (γ × α × β × β) (γ × α × β × β) ℂ, Z.PosSemidef →
      momentPairing (liftedThree K) Z ≤
        momentPairing (liftedOne K) Z ^ θ * secondPairing K Z ^ (1 - θ) := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun Z hZ => ?_⟩
  rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  exact momentPairing_three_le_one hK hZ

end Moments

/-- The condition holds with `θ = 1` for every number of uses of `D_p`, `0 ≤ p ≤ 1`, on the
moments of the second level (an extra copy of the input). -/
theorem exists_theta_moment_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ Z : Matrix
        ((Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2))
        ((Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)) ℂ,
      Z.PosSemidef →
      momentPairing (liftedThree (krausPow (depolarizing p) m)) Z ≤
        momentPairing (liftedOne (krausPow (depolarizing p) m)) Z ^ θ *
          secondPairing (krausPow (depolarizing p) m) Z ^ (1 - θ) :=
  exists_theta_moment (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m)

/-- Kronecker products of moments multiply the pairings. -/
theorem re_trace_kronecker_mul {ι ι' : Type*} [Fintype ι] [Fintype ι'] (X Z : Matrix ι ι ℂ)
    (Y Z' : Matrix ι' ι' ℂ) (h : (trace (X * Z)).im = 0) :
    (trace ((X ⊗ₖ Y) * (Z ⊗ₖ Z'))).re = (trace (X * Z)).re * (trace (Y * Z')).re := by
  rw [← mul_kronecker_mul, trace_kronecker, Complex.mul_re, h, zero_mul, sub_zero]

/-- The product law: under the domination `a₃ ≤ a₁`, `b₃ ≤ b₁` the inequality of the Schwarz
form passes to products of pairings. -/
theorem two_mul_le_add_of_dominated {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (ha₃ : 0 ≤ a₃) (ha : a₃ ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₃ : 0 ≤ b₃) (hb : b₃ ≤ b₁) (hb₂ : 0 ≤ b₂) (hA : 2 * a₃ ≤ a₁ + a₂)
    (hB : 2 * b₃ ≤ b₁ + b₂) : 2 * (a₃ * b₃) ≤ a₁ * b₁ + a₂ * b₂ := by
  have hu : 0 ≤ a₁ - a₃ := sub_nonneg.2 ha
  have hv : 0 ≤ b₁ - b₃ := sub_nonneg.2 hb
  have ha₁ : 0 ≤ a₁ := le_trans ha₃ ha
  have hb₁ : 0 ≤ b₁ := le_trans hb₃ hb
  rcases le_total a₁ (2 * a₃) with h₁ | h₁
  · rcases le_total b₁ (2 * b₃) with h₂ | h₂
    · have hp := mul_le_mul (show 2 * a₃ - a₁ ≤ a₂ by linarith)
        (show 2 * b₃ - b₁ ≤ b₂ by linarith) (by linarith) ha₂
      nlinarith [mul_nonneg hu hv]
    · nlinarith [mul_nonneg ha₂ hb₂, mul_le_mul_of_nonneg_left h₂ ha₁,
        mul_le_mul_of_nonneg_right ha hb₃]
  · nlinarith [mul_nonneg ha₂ hb₂, mul_le_mul_of_nonneg_right h₁ hb₁,
      mul_le_mul_of_nonneg_left hb ha₃]

end DepolarizingThreshold
