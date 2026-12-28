import DepolarizingThreshold.DressedMarginalCone
import DepolarizingThreshold.LiftedSOSLevels

/-!
Hermitian points of the Schwarz form, and the continuation of the maximally correlated moment.

For a trace-preserving `K`, `Φ = adjointMap K`, and a Hermitian `L` the Schwarz matrix
`Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ` is twice the Kadison-Schwarz matrix `Φ(L Lᴴ) - Φ(L) Φ(L)ᴴ`
(`schwarzMatrix_eq_of_conjTranspose_eq`), hence positive semidefinite
(`schwarzMatrix_posSemidef_of_conjTranspose_eq`). So the Schwarz value, its lifted form and its
second-level value are nonnegative at every Hermitian point
(`schwarzValue_nonneg_of_conjTranspose_eq`, `liftedForm_nonneg_of_conjTranspose_eq`,
`secondValue_nonneg_of_conjTranspose_eq`); the point moment `z z*` of the second level,
`z = x ⊗ x ⊗ conj vec L`, is positive semidefinite together with its partial transpose and is
symmetric in the two copies of `x` (`secondVec_moment_posSemidef`, `secondVec_swap`).

On `m` sites let `g` be the indicator of the constant strings (`constStringVec`) and
`L = g gᵀ` (`constStringGram`), a Hermitian point (`conjTranspose_constStringGram`). Its lifted
vector is the indicator of three constant strings (`liftVec_constStringVec`), that is
`Ω_m = ∑ₛ eₛ^{⊗m}` over the site `s = (a, i, y)`; at `m = 2` it is the maximally correlated
vector of `corrMoment` after the site reordering (`liftVec_constStringVec_two`,
`corrMoment_siteSplit`). Hence for every `m` and `0 ≤ p ≤ 1` the Schwarz matrix of `D_p^{⊗m}`
at `g gᵀ` is positive semidefinite (`schwarzMatrix_constString_posSemidef`) and the pairing of
`Ω_m Ω_m*` with the lifted operators of `D_p^{⊗m}` is nonnegative
(`liftedForm_constString_nonneg`).

At two sites `tr((X ⊗ Y) Z_Ω) = tr(X Yᵀ)` (`trace_kronecker_mul_corrMoment`). With any dressed
environment `dressedOp X` the dressed marginal of `Z_Ω` vanishes on the dirty block
(`dirtyCompress_envMarginal_dressedOp_corrMoment`), so every one-dirty pairing with it is `0`
(`trace_dirty_W_envMarginal_dressed_corrMoment`), and `tr(X Xᵀ)` is the sum of the dressed and
the dirty parts (`trace_mul_transpose_dressed`). For one use of `D_p`, `η = 1 - 4p/3`,
`rᵢ = (1 - P) Oᵢ (1 - P)`: the pairing of `Z_Ω` with `r₁ ⊗ r₁ + r₂ ⊗ r₂ - 2 r₃ ⊗ r₃` equals its
pairing with `O₁ ⊗ O₁ + O₂ ⊗ O₂ - 2 O₃ ⊗ O₃` (`trace_pairs_corrMoment_eq_dirty`) and is
`3 (1 + 3η²)(1 - η²)` (`trace_dirty_pairs_corrMoment`), nonnegative on `0 ≤ p ≤ 1`
(`dirty_pairs_value_nonneg`).

Tactic marks: `fin_cases` on two indices of `Fin 2`; `simp` on the entries of fixed 8 x 8 and
2 x 8 operators.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section HermitianPoints

variable {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]

/-- At a Hermitian `L` the Schwarz matrix is twice the Kadison-Schwarz matrix. -/
theorem schwarzMatrix_eq_of_conjTranspose_eq (K : κ → Matrix β α ℂ) {L : Matrix β β ℂ}
    (hL : Lᴴ = L) :
    adjointMap K (L * Lᴴ + Lᴴ * L) - (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ) =
      (2 : ℂ) • (adjointMap K (L * Lᴴ) - adjointMap K L * (adjointMap K L)ᴴ) := by
  rw [hL, ← two_smul ℂ (L * L), adjointMap_smul, smul_sub]

/-- At a Hermitian `L` the Schwarz matrix of a channel is positive semidefinite. -/
theorem schwarzMatrix_posSemidef_of_conjTranspose_eq [DecidableEq α] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) {L : Matrix β β ℂ} (hL : Lᴴ = L) :
    (adjointMap K (L * Lᴴ + Lᴴ * L) -
      (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)).PosSemidef := by
  rw [schwarzMatrix_eq_of_conjTranspose_eq K hL, two_smul ℂ]
  exact (kadisonSchwarz hK L).add (kadisonSchwarz hK L)

theorem schwarzValue_nonneg_of_conjTranspose_eq [DecidableEq α] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) (x : α → ℂ) {L : Matrix β β ℂ} (hL : Lᴴ = L) :
    0 ≤ schwarzValue K x L := by
  unfold schwarzValue
  exact (schwarzMatrix_posSemidef_of_conjTranspose_eq hK hL).dotProduct_mulVec_nonneg x

/-- The lifted form at a Hermitian point is nonnegative. -/
theorem liftedForm_nonneg_of_conjTranspose_eq [DecidableEq α] [DecidableEq β]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) (x : α → ℂ) {L : Matrix β β ℂ}
    (hL : Lᴴ = L) :
    0 ≤ star (liftVec x L) ⬝ᵥ (liftedOne K *ᵥ liftVec x L) +
        star (liftVecB x L) ⬝ᵥ (liftedTwo K *ᵥ liftVecB x L) -
        2 * (star (liftVec x L) ⬝ᵥ (liftedThree K *ᵥ liftVec x L)) := by
  rw [schwarz_lifted_form]
  exact schwarzValue_nonneg_of_conjTranspose_eq hK x hL

/-- The second-level value at a Hermitian point is nonnegative. -/
theorem secondValue_nonneg_of_conjTranspose_eq [DecidableEq α] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) (x : α → ℂ) {L : Matrix β β ℂ} (hL : Lᴴ = L) :
    0 ≤ (star x ⬝ᵥ x) * schwarzValue K x L :=
  mul_nonneg (dotProduct_star_self_nonneg x) (schwarzValue_nonneg_of_conjTranspose_eq hK x hL)

end HermitianPoints

section SecondPoints

variable {α β : Type*}

/-- The point moment of the second level and its partial transpose are positive
semidefinite. -/
theorem secondVec_moment_posSemidef [Finite α] [Finite β] (x : α → ℂ) (L : Matrix β β ℂ) :
    (vecMulVec (secondVec x L) (star (secondVec x L))).PosSemidef ∧
      (partialTransposeL (vecMulVec (secondVec x L) (star (secondVec x L)))).PosSemidef := by
  rw [partialTransposeL_vecMulVec]
  exact ⟨posSemidef_vecMulVec_self_star _, posSemidef_vecMulVec_self_star _⟩

/-- The point of the second level is symmetric in the two copies of `x`. -/
theorem secondVec_swap (x : α → ℂ) (L : Matrix β β ℂ) (a b : α) (q : β × β) :
    secondVec x L (a, b, q) = secondVec x L (b, a, q) := by
  simp only [secondVec, liftVec]
  ring

end SecondPoints

section ConstantStrings

/-- The indicator of the constant strings of `m` bits. -/
def constStringVec (m : ℕ) : (Fin m → Fin 2) → ℂ :=
  fun a => if ∀ i j, a i = a j then 1 else 0

/-- The point `L = g gᵀ` of the constant strings. -/
def constStringGram (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  vecMulVec (constStringVec m) (constStringVec m)

theorem star_constStringVec (m : ℕ) : star (constStringVec m) = constStringVec m := by
  ext a
  simp only [Pi.star_apply, constStringVec]
  split_ifs <;> simp

theorem conjTranspose_constStringGram (m : ℕ) : (constStringGram m)ᴴ = constStringGram m := by
  rw [constStringGram, conjTranspose_vecMulVec, star_constStringVec]

/-- `Ω_m = ∑ₛ eₛ^{⊗m}`: the lifted vector of the constant-string point is the indicator of three
constant strings. -/
theorem liftVec_constStringVec (m : ℕ)
    (s : (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)) :
    liftVec (constStringVec m) (constStringGram m) s =
      if (∀ i j, s.1 i = s.1 j) ∧ (∀ i j, s.2.1 i = s.2.1 j) ∧ (∀ i j, s.2.2 i = s.2.2 j)
      then 1 else 0 := by
  simp only [liftVec, constStringGram, vecMulVec_apply, constStringVec]
  split_ifs <;> first | (exfalso; tauto) | simp

/-- The site reordering of two sites. -/
def siteSplit (s : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2) :=
  ((s.1 0, s.2.1 0, s.2.2 0), (s.1 1, s.2.1 1, s.2.2 1))

theorem const_fin_two_iff (a : Fin 2 → Fin 2) : (∀ i j, a i = a j) ↔ a 0 = a 1 := by
  refine ⟨fun h => h 0 1, fun h i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [h]

/-- At two sites the lifted vector of the constant-string point is the maximally correlated
vector. -/
theorem liftVec_constStringVec_two
    (s : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    liftVec (constStringVec 2) (constStringGram 2) s = corrRow () (siteSplit s) := by
  rw [liftVec_constStringVec]
  simp only [corrRow, of_apply]
  exact if_congr (by
    rw [const_fin_two_iff, const_fin_two_iff, const_fin_two_iff, siteSplit, Prod.mk.injEq,
      Prod.mk.injEq]) rfl rfl

/-- At two sites the moment of the constant-string point is `Z_Ω`. -/
theorem corrMoment_siteSplit (s t : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    corrMoment (siteSplit s) (siteSplit t) =
      liftVec (constStringVec 2) (constStringGram 2) s *
        star (liftVec (constStringVec 2) (constStringGram 2) t) := by
  rw [liftVec_constStringVec_two, liftVec_constStringVec_two]
  simp only [corrMoment, corrRow, of_apply]
  split_ifs <;> simp_all

/-- For every `m` the Schwarz matrix of `D_p^{⊗m}` at the constant-string point is positive
semidefinite. -/
theorem schwarzMatrix_constString_posSemidef {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    (adjointMap (krausPow (depolarizing p) m)
        (constStringGram m * (constStringGram m)ᴴ + (constStringGram m)ᴴ * constStringGram m) -
      (2 : ℂ) • (adjointMap (krausPow (depolarizing p) m) (constStringGram m) *
        (adjointMap (krausPow (depolarizing p) m) (constStringGram m))ᴴ)).PosSemidef :=
  schwarzMatrix_posSemidef_of_conjTranspose_eq
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m)
    (conjTranspose_constStringGram m)

/-- For every `m` the pairing of `Ω_m Ω_m*` with the lifted operators of `D_p^{⊗m}` is
nonnegative. -/
theorem liftedForm_constString_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    0 ≤ star (liftVec (constStringVec m) (constStringGram m)) ⬝ᵥ
          (liftedOne (krausPow (depolarizing p) m) *ᵥ
            liftVec (constStringVec m) (constStringGram m)) +
        star (liftVecB (constStringVec m) (constStringGram m)) ⬝ᵥ
          (liftedTwo (krausPow (depolarizing p) m) *ᵥ
            liftVecB (constStringVec m) (constStringGram m)) -
        2 * (star (liftVec (constStringVec m) (constStringGram m)) ⬝ᵥ
          (liftedThree (krausPow (depolarizing p) m) *ᵥ
            liftVec (constStringVec m) (constStringGram m))) :=
  liftedForm_nonneg_of_conjTranspose_eq
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m) _
    (conjTranspose_constStringGram m)

end ConstantStrings

section TwoSitePairings

local notation "𝕊" => Fin 2 × Fin 2 × Fin 2
local notation "𝒬" => (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ)

/-- `tr((X ⊗ Y) Z_Ω) = tr(X Yᵀ)`. -/
theorem trace_kronecker_mul_corrMoment {σ : Type*} [Fintype σ] [DecidableEq σ]
    (X Y : Matrix σ σ ℂ) : trace ((X ⊗ₖ Y) * corrMoment) = trace (X * Yᵀ) := by
  simp only [trace, diag, mul_apply, kroneckerMap_apply, corrMoment, of_apply, transpose_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_single s]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_eq_single t]
    · exact if_pos ⟨rfl, rfl⟩
    · intro v hv
      exact if_neg fun h => hv h.1.symm
  · intro u hu
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun v _ =>
      if_neg fun h => hu h.2.symm

theorem dirtyProj_transpose : (𝒬)ᵀ = 𝒬 := by
  rw [transpose_sub, transpose_one, cleanProj_transpose]

/-- With any dressed environment the dressed marginal of `Z_Ω` vanishes on the dirty block. -/
theorem dirtyCompress_envMarginal_dressedOp_corrMoment (X : Matrix 𝕊 𝕊 ℂ) :
    𝒬 * envMarginal (dressedOp X) corrMoment * 𝒬 = 0 := by
  rw [envMarginal_corrMoment]
  calc 𝒬 * (dressedOp X)ᵀ * 𝒬 = (𝒬 * dressedOp X * 𝒬)ᵀ := by
        simp only [transpose_mul, dirtyProj_transpose, Matrix.mul_assoc]
    _ = 0 := by rw [dirtyCompress_dressedOp, transpose_zero]

/-- One use of `D_p`: with the dressed environment the one-dirty pairing of `Z_Ω` with
`W = r₁ + r₂ - 2 r₃` is `0`. -/
theorem trace_dirty_W_envMarginal_dressed_corrMoment (p : ℝ) :
    trace ((𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
        (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬)) *
          (𝒬 * envMarginal (dressedOp (liftedOne (depolarizing p))) corrMoment * 𝒬)) = 0 := by
  rw [dirtyCompress_envMarginal_dressedOp_corrMoment, Matrix.mul_zero, trace_zero]

/-- `tr(X Xᵀ)` is the sum of the dressed and the dirty parts. -/
theorem trace_mul_transpose_dressed (X : Matrix 𝕊 𝕊 ℂ) :
    trace (X * Xᵀ) = trace (dressedOp X * (dressedOp X)ᵀ) +
      trace (𝒬 * X * 𝒬 * (𝒬 * X * 𝒬)ᵀ) := by
  have hX : dressedOp X + 𝒬 * X * 𝒬 = X := by
    unfold dressedOp
    exact sub_add_cancel _ _
  have hRt : (𝒬 * X * 𝒬)ᵀ = 𝒬 * Xᵀ * 𝒬 := by
    simp only [transpose_mul, dirtyProj_transpose, Matrix.mul_assoc]
  have c1 : trace (dressedOp X * (𝒬 * X * 𝒬)ᵀ) = 0 := by
    have h : trace (dressedOp X * (𝒬 * Xᵀ * 𝒬)) = trace (𝒬 * dressedOp X * 𝒬 * Xᵀ) := by
      rw [show 𝒬 * dressedOp X * 𝒬 * Xᵀ = 𝒬 * (dressedOp X * 𝒬 * Xᵀ) by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ)]
      simp only [Matrix.mul_assoc]
    rw [hRt, h, dirtyCompress_dressedOp, Matrix.zero_mul, trace_zero]
  have c2 : trace (𝒬 * X * 𝒬 * (dressedOp X)ᵀ) = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
    exact c1
  conv_lhs => rw [← hX]
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [trace_add, c1, c2]
  ring

/-- The pairing of `Z_Ω` with `A ⊗ A + B ⊗ B - 2 C ⊗ C`. -/
theorem trace_pairForm_corrMoment {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A B C : Matrix σ σ ℂ) :
    trace ((A ⊗ₖ A + B ⊗ₖ B - (2 : ℂ) • (C ⊗ₖ C)) * corrMoment) =
      trace (A * Aᵀ) + trace (B * Bᵀ) - 2 * trace (C * Cᵀ) := by
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
    trace_kronecker_mul_corrMoment, trace_kronecker_mul_corrMoment,
    trace_kronecker_mul_corrMoment, smul_eq_mul]

/-- One use of `D_p`: the pairing of `Z_Ω` with the two-dirty operator equals the full
pairing. -/
theorem trace_pairs_corrMoment_eq_dirty {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    trace ((liftedOne (depolarizing p) ⊗ₖ liftedOne (depolarizing p) +
        swapL (liftedTwo (depolarizing p)) ⊗ₖ swapL (liftedTwo (depolarizing p)) -
        (2 : ℂ) • (liftedThree (depolarizing p) ⊗ₖ liftedThree (depolarizing p))) *
          corrMoment) =
      trace (((𝒬 * liftedOne (depolarizing p) * 𝒬) ⊗ₖ (𝒬 * liftedOne (depolarizing p) * 𝒬) +
        (𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬) ⊗ₖ
          (𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬) -
        (2 : ℂ) • ((𝒬 * liftedThree (depolarizing p) * 𝒬) ⊗ₖ
          (𝒬 * liftedThree (depolarizing p) * 𝒬))) * corrMoment) := by
  rw [trace_pairForm_corrMoment, trace_pairForm_corrMoment,
    trace_mul_transpose_dressed (liftedOne (depolarizing p)),
    trace_mul_transpose_dressed (swapL (liftedTwo (depolarizing p))),
    trace_mul_transpose_dressed (liftedThree (depolarizing p)),
    dressedOp_swapL_liftedTwo_eq_liftedOne,
    ← dressedOp_liftedOne_eq_liftedThree (depolarizing_isTracePreserving h0 h1)]
  ring

theorem trace_bellFamily_mul_transpose (a b : ℝ) :
    trace (((a : ℂ) • siteBellAI + (b : ℂ) • 1) * ((a : ℂ) • siteBellAI + (b : ℂ) • 1)ᵀ) =
      8 * (a : ℂ) ^ 2 + 8 * (a : ℂ) * b + 8 * (b : ℂ) ^ 2 := by
  simp [trace, mul_apply, siteBellAI, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem trace_swapFamily_mul_transpose (a b : ℝ) :
    trace (((a : ℂ) • siteSwapAY + (b : ℂ) • 1) * ((a : ℂ) • siteSwapAY + (b : ℂ) • 1)ᵀ) =
      8 * (a : ℂ) ^ 2 + 8 * (a : ℂ) * b + 8 * (b : ℂ) ^ 2 := by
  simp [trace, mul_apply, siteSwapAY, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem trace_rowFamily_gram (a b : ℝ) :
    trace (((a : ℂ) • bellRowAI + (b : ℂ) • cleanRow)ᴴ *
        ((a : ℂ) • bellRowAI + (b : ℂ) • cleanRow) *
      (((a : ℂ) • bellRowAI + (b : ℂ) • cleanRow)ᴴ *
        ((a : ℂ) • bellRowAI + (b : ℂ) • cleanRow))ᵀ) =
      8 * ((a : ℂ) ^ 2 + (a : ℂ) * b + (b : ℂ) ^ 2) ^ 2 := by
  simp [trace, mul_apply, bellRowAI, cleanRow, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- One use of `D_p`, `η = 1 - 4p/3`: the two-dirty pairing of `Z_Ω` is
`3 (1 + 3η²)(1 - η²)`. -/
theorem trace_dirty_pairs_corrMoment {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    trace (((𝒬 * liftedOne (depolarizing p) * 𝒬) ⊗ₖ (𝒬 * liftedOne (depolarizing p) * 𝒬) +
        (𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬) ⊗ₖ
          (𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬) -
        (2 : ℂ) • ((𝒬 * liftedThree (depolarizing p) * 𝒬) ⊗ₖ
          (𝒬 * liftedThree (depolarizing p) * 𝒬))) * corrMoment) =
      ((3 * (1 + 3 * (1 - 4 * p / 3) ^ 2) * (1 - (1 - 4 * p / 3) ^ 2) : ℝ) : ℂ) := by
  rw [← trace_pairs_corrMoment_eq_dirty h0 h1, trace_pairForm_corrMoment,
    liftedOne_depolarizing h0 h1, siteKernelOp_eq_family, trace_bellFamily_mul_transpose,
    swapL_liftedTwo_depolarizing_eq h0 h1, trace_swapFamily_mul_transpose, liftedThree,
    outMap_depolarizing_eq h0 h1, trace_rowFamily_gram]
  push_cast
  ring

theorem dirty_pairs_value_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ 3 * (1 + 3 * (1 - 4 * p / 3) ^ 2) * (1 - (1 - 4 * p / 3) ^ 2) := by
  have h : 0 ≤ 1 - (1 - 4 * p / 3) ^ 2 := by
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 3 - 2 * p by linarith)]
  exact mul_nonneg (by positivity) h

end TwoSitePairings

end DepolarizingThreshold
