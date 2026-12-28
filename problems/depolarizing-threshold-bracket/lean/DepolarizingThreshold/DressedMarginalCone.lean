import DepolarizingThreshold.DirtyCone

/-!
The cone of dressed one-site marginals at two sites, with environment weight the spectral
projector of the dressed site operator at its larger eigenvalue.

Two sites `(a₁, i₁, y₁)`, `(a₂, i₂, y₂)`. The map `swapLTwo` is `swapL` on both sites, the
partial transpose on all indices `(i, y)` (`swapLTwo_kronecker`). For an environment weight `M`
on the first site the dressed marginal of a two-site operator `Z` is `tr₁ ((M ⊗ 1) Z)`
(`envMarginal`, `envMarginal_eq_partialTrace`), and the cone of dressed marginals is
`K₂(M) = {(1 - P) tr₁ ((M ⊗ 1) Z) (1 - P) : Z ≥ 0, swapLTwo Z ≥ 0}` (`dressedMarginalCone`),
`P = cleanProj (Fin 2) (Fin 2)`.

The dressed site operator `O = dressedOp (siteKernelOp e)` satisfies `O³ = O²/2 + (3e²/4) O`.
With `λ₊ = (1/2 + √(1/4 + 3e²))/2` and `λ₋ = 1/2 - λ₊` the Lagrange polynomial
`Π₊ = O (O - λ₋) / (λ₊ (λ₊ - λ₋))` (`dressedProjPlus`) is the orthogonal projector on the
`λ₊`-eigenspace of `O`: `O Π₊ = λ₊ Π₊`, `Π₊² = Π₊`, `Π₊ᴴ = Π₊`, and `Π₊ v = v` iff
`O v = λ₊ v` (`dressedProjPlus_mulVec_eq_self_iff`). It is real symmetric, and its dirty
compression is `(e²/(λ₊ + 3e²)) Rᴴ R` (`dirtyCompress_dressedProjPlus`), `R` the two dirty rows
`q₀ = (e₀₀₀ - e₀₁₁)/2 + e₁₁₀`, `q₁ = e₀₀₁ + (e₁₁₁ - e₁₀₀)/2` (`dirtyRows`): the dirty block of
`O` vanishes, that of `O²` is `(1 - P) w P w (1 - P) = (e²/2) Rᴴ R`, and
`λ₊ (λ₊ - λ₋) = (λ₊ + 3e²)/2`.

The maximally correlated vector `Ω = ∑ₛ eₛ ⊗ eₛ` is a product of real vectors across the cut
`(a₁, a₂) | ((i₁, y₁), (i₂, y₂))`, so `Z_Ω = Ω Ω*` (`corrMoment`) is positive semidefinite,
fixed by `swapLTwo` and by the exchange of the sites; its dressed marginal is `Mᵀ`
(`envMarginal_corrMoment`). With `M = Π₊` the element `Y_Ω = (1 - P) Π₊ (1 - P)` of `K₂(Π₊)`
decides both doors of the one-site term:
* for `e ≠ 0` the operator `swapL Y_Ω` is not positive semidefinite: at the vector
  `e₀₀₀ - e₀₁₁ + e₁₀₁` of the dirty block its form is `-e²/(λ₊ + 3e²)`
  (`exists_dressedMarginalCone_not_swapL_posSemidef`);
* for one use of `D_p`, `η = 1 - 4p/3`, the pairing with `W = r₁ + r₂ - 2 r₃` is
  `3η² (1 - 3η²)/(λ₊ + 3η²)` (`re_trace_dirty_W_envMarginal_corrMoment`), negative iff
  `1 < 3η²`, hence negative for `0 ≤ p ≤ 1/4`
  (`exists_dressedMarginalCone_re_trace_dirty_W_neg`).

Tactic marks: `fin_cases` on the entries of fixed 8 x 8 and 2 x 8 identities.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section RingLaws

variable {R : Type*} [Ring R]

/-- `(1 - P) (X - (1 - P) X (1 - P)) = (1 - P) X P` for an idempotent `P`. -/
theorem compl_mul_peirce (P X : R) (hP : P * P = P) :
    (1 - P) * (X - (1 - P) * X * (1 - P)) = (1 - P) * X * P := by
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h : (1 - P) * (X - (1 - P) * X * (1 - P)) =
      (1 - P) * X * P + (1 - P) * P * (X - X * P) := by
    noncomm_ring
  rw [h, hQP, zero_mul, add_zero]

/-- `(X - (1 - P) X (1 - P)) (1 - P) = P X (1 - P)` for an idempotent `P`. -/
theorem peirce_mul_compl (P X : R) (hP : P * P = P) :
    (X - (1 - P) * X * (1 - P)) * (1 - P) = P * X * (1 - P) := by
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h : (X - (1 - P) * X * (1 - P)) * (1 - P) =
      P * X * (1 - P) + (X - P * X) * (P * (1 - P)) := by
    noncomm_ring
  rw [h, hPQ, mul_zero, add_zero]

/-- The dressed operator has no block on the complement of `P`. -/
theorem compl_peirce_compl (P X : R) (hP : P * P = P) :
    (1 - P) * (X - (1 - P) * X * (1 - P)) * (1 - P) = 0 := by
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  rw [compl_mul_peirce P X hP, mul_assoc ((1 - P) * X) P (1 - P), hPQ, mul_zero]

/-- The block of the square of the dressed operator on the complement of `P`. -/
theorem compl_peirce_sq_compl (P X : R) (hP : P * P = P) :
    (1 - P) * ((X - (1 - P) * X * (1 - P)) * (X - (1 - P) * X * (1 - P))) * (1 - P) =
      (1 - P) * X * P * X * (1 - P) := by
  have hPP : ∀ A : R, P * (P * A) = P * A := fun A => by rw [← mul_assoc, hP]
  rw [← mul_assoc, compl_mul_peirce P X hP, mul_assoc ((1 - P) * X * P),
    peirce_mul_compl P X hP]
  simp only [mul_assoc, hPP]

end RingLaws

section Lagrange

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `O³ = O²/2 + q O`, `λ₋ = 1/2 - λ₊` and `q = λ₊² - λ₊/2`, then `O (O - λ₋)` is an
eigenoperator of `O` at `λ₊`. -/
theorem lagrangeTwo_eigen (O : Matrix n n ℂ) (l m q : ℂ)
    (hc : O * O * O = (1 / 2 : ℂ) • (O * O) + q • O) (hm : m = 1 / 2 - l)
    (hq : q = l ^ 2 - l / 2) :
    O * (O * (O - m • 1)) = l • (O * (O - m • 1)) := by
  subst hm hq
  have h3 : O * (O * (O - (1 / 2 - l) • 1)) = O * O * O - (1 / 2 - l) • (O * O) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
  rw [h3, hc]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lagrangeTwo_mul_comm (O : Matrix n n ℂ) (m : ℂ) :
    O * (O - m • 1) * O = O * (O * (O - m • 1)) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_assoc]

/-- The normalised Lagrange polynomial is idempotent. -/
theorem lagrangeTwo_mul_self (O : Matrix n n ℂ) (l m c : ℂ)
    (hE : O * (O * (O - m • 1)) = l • (O * (O - m • 1))) (hc : c * (l * (l - m)) = 1) :
    (c • (O * (O - m • 1))) * (c • (O * (O - m • 1))) = c • (O * (O - m • 1)) := by
  have hAO : O * (O - m • 1) * O = l • (O * (O - m • 1)) := by rw [lagrangeTwo_mul_comm, hE]
  have hAB : O * (O - m • 1) * (O - m • 1) = (l - m) • (O * (O - m • 1)) := by
    rw [Matrix.mul_sub (O * (O - m • 1)) O (m • 1), hAO, Matrix.mul_smul, Matrix.mul_one,
      sub_smul]
  have hAA : O * (O - m • 1) * (O * (O - m • 1)) = (l * (l - m)) • (O * (O - m • 1)) := by
    rw [← Matrix.mul_assoc, hAO, Matrix.smul_mul, hAB, smul_smul]
  rw [Matrix.smul_mul, Matrix.mul_smul, hAA, smul_smul, smul_smul]
  congr 1
  linear_combination c * hc

end Lagrange

section TwoSites

/-- `swapL` on both sites: the partial transpose on the indices `(i, y)` of both sites. -/
def swapLTwo {α β : Type*}
    (Z : Matrix ((α × β × β) × (α × β × β)) ((α × β × β) × (α × β × β)) ℂ) :
    Matrix ((α × β × β) × (α × β × β)) ((α × β × β) × (α × β × β)) ℂ :=
  of fun s t => Z ((s.1.1, t.1.2.1, t.1.2.2), (s.2.1, t.2.2.1, t.2.2.2))
    ((t.1.1, s.1.2.1, s.1.2.2), (t.2.1, s.2.2.1, s.2.2.2))

/-- On products `swapLTwo` is `swapL ⊗ swapL`. -/
theorem swapLTwo_kronecker {α β : Type*} (X Y : Matrix (α × β × β) (α × β × β) ℂ) :
    swapLTwo (kroneckerMap (· * ·) X Y) = kroneckerMap (· * ·) (swapL X) (swapL Y) := by
  ext s t
  rfl

theorem swapL_smul {α β : Type*} (c : ℂ) (X : Matrix (α × β × β) (α × β × β) ℂ) :
    swapL (c • X) = c • swapL X := by
  ext s t
  rfl

/-- The dressed marginal `tr₁ ((M ⊗ 1) Z)`, environment weight `M` on the first site. -/
def envMarginal {σ : Type*} [Fintype σ] (M : Matrix σ σ ℂ) (Z : Matrix (σ × σ) (σ × σ) ℂ) :
    Matrix σ σ ℂ :=
  of fun s t => ∑ u, ∑ v, M u v * Z (v, s) (u, t)

theorem envMarginal_eq_partialTrace {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ ℂ) (Z : Matrix (σ × σ) (σ × σ) ℂ) (s t : σ) :
    envMarginal M Z s t =
      ∑ u, (kroneckerMap (· * ·) M (1 : Matrix σ σ ℂ) * Z) (u, s) (u, t) := by
  simp [envMarginal, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

/-- The row of the maximally correlated vector `Ω = ∑ₛ eₛ ⊗ eₛ`. -/
def corrRow {σ : Type*} [DecidableEq σ] : Matrix Unit (σ × σ) ℂ :=
  of fun _ q => if q.1 = q.2 then 1 else 0

/-- `Z_Ω = Ω Ω*`. -/
def corrMoment {σ : Type*} [DecidableEq σ] : Matrix (σ × σ) (σ × σ) ℂ :=
  of fun q r => if q.1 = q.2 ∧ r.1 = r.2 then 1 else 0

theorem corrMoment_eq_gram {σ : Type*} [DecidableEq σ] :
    (corrMoment : Matrix (σ × σ) (σ × σ) ℂ) = corrRowᴴ * corrRow := by
  ext q r
  by_cases hq : q.1 = q.2 <;> by_cases hr : r.1 = r.2 <;>
    simp [corrMoment, corrRow, Matrix.mul_apply, hq, hr]

theorem corrMoment_posSemidef {σ : Type*} [Finite σ] [DecidableEq σ] :
    (corrMoment : Matrix (σ × σ) (σ × σ) ℂ).PosSemidef := by
  rw [corrMoment_eq_gram]
  exact posSemidef_conjTranspose_mul_self _

/-- `Z_Ω` is invariant under the exchange of the two sites. -/
theorem corrMoment_swap {σ : Type*} [DecidableEq σ] (q r : σ × σ) :
    (corrMoment : Matrix (σ × σ) (σ × σ) ℂ) q.swap r.swap = corrMoment q r := by
  simp only [corrMoment, of_apply, Prod.fst_swap, Prod.snd_swap]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- `Z_Ω` is fixed by `swapLTwo`: `Ω` is a product of real vectors across the cut
`(a₁, a₂) | ((i₁, y₁), (i₂, y₂))`. -/
theorem swapLTwo_corrMoment {α β : Type*} [DecidableEq α] [DecidableEq β] :
    swapLTwo (corrMoment : Matrix ((α × β × β) × (α × β × β)) ((α × β × β) × (α × β × β)) ℂ) =
      corrMoment := by
  ext ⟨⟨a, i, y⟩, ⟨a', i', y'⟩⟩ ⟨⟨b, j, z⟩, ⟨b', j', z'⟩⟩
  simp only [swapLTwo, corrMoment, of_apply, Prod.mk.injEq]
  exact if_congr ⟨fun h => ⟨⟨h.1.1, h.2.2.1, h.2.2.2⟩, h.2.1, h.1.2.1, h.1.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.2.1, h.2.2.2⟩, h.2.1, h.1.2.1, h.1.2.2⟩⟩ rfl rfl

/-- The dressed marginal of `Z_Ω` is the transpose of the weight. -/
theorem envMarginal_corrMoment {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ ℂ) :
    envMarginal M corrMoment = Mᵀ := by
  ext s t
  simp only [envMarginal, corrMoment, of_apply, transpose_apply]
  rw [Fintype.sum_eq_single t, Fintype.sum_eq_single s]
  · simp
  all_goals
    intro x hx
    simp [hx]

end TwoSites

section DressedMarginalCone

local notation "𝕊" => Fin 2 × Fin 2 × Fin 2
local notation "𝒬" => (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ)

/-- The cone `K₂(M)` of dressed one-site marginals at two sites with environment weight `M`. -/
def dressedMarginalCone (M : Matrix 𝕊 𝕊 ℂ) : Set (Matrix 𝕊 𝕊 ℂ) :=
  {Y | ∃ Z : Matrix (𝕊 × 𝕊) (𝕊 × 𝕊) ℂ, Z.PosSemidef ∧ (swapLTwo Z).PosSemidef ∧
    Y = 𝒬 * envMarginal M Z * 𝒬}

theorem envMarginal_corrMoment_mem (M : Matrix 𝕊 𝕊 ℂ) :
    𝒬 * envMarginal M corrMoment * 𝒬 ∈ dressedMarginalCone M :=
  ⟨corrMoment, corrMoment_posSemidef, by rw [swapLTwo_corrMoment]; exact corrMoment_posSemidef,
    rfl⟩

/-! ### The spectral projector of the dressed site operator -/

/-- `λ₊ = (1/2 + √(1/4 + 3e²))/2`, the larger root of `x² - x/2 - 3e²/4`. -/
noncomputable def dressedRootPlus (e : ℝ) : ℝ := (1 / 2 + Real.sqrt (1 / 4 + 3 * e ^ 2)) / 2

/-- `λ₋ = 1/2 - λ₊`, the smaller root. -/
noncomputable def dressedRootMinus (e : ℝ) : ℝ := 1 / 2 - dressedRootPlus e

theorem dressedRootPlus_sq (e : ℝ) :
    dressedRootPlus e ^ 2 = dressedRootPlus e / 2 + 3 * e ^ 2 / 4 := by
  have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 4 + 3 * e ^ 2)
  unfold dressedRootPlus
  linear_combination h / 4

theorem dressedRootPlus_pos (e : ℝ) : 0 < dressedRootPlus e := by
  unfold dressedRootPlus
  positivity

theorem dressedRootPlus_sub_minus (e : ℝ) :
    dressedRootPlus e - dressedRootMinus e = Real.sqrt (1 / 4 + 3 * e ^ 2) := by
  unfold dressedRootMinus dressedRootPlus
  ring

theorem dressedRoot_gap (e : ℝ) :
    dressedRootPlus e * (dressedRootPlus e - dressedRootMinus e) =
      (dressedRootPlus e + 3 * e ^ 2) / 2 := by
  have h := dressedRootPlus_sq e
  unfold dressedRootMinus
  linear_combination 2 * h

theorem dressedRoot_gap_pos (e : ℝ) :
    0 < dressedRootPlus e * (dressedRootPlus e - dressedRootMinus e) := by
  rw [dressedRoot_gap]
  have h := dressedRootPlus_pos e
  positivity

theorem dressedRoot_coeff (e : ℝ) :
    (((dressedRootPlus e * (dressedRootPlus e - dressedRootMinus e))⁻¹ : ℝ) : ℂ) *
      ((dressedRootPlus e : ℂ) * ((dressedRootPlus e : ℂ) - (dressedRootMinus e : ℂ))) = 1 := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (dressedRoot_gap_pos e).ne', Complex.ofReal_one]

/-- The Lagrange polynomial `O (O - λ₋) / (λ₊ (λ₊ - λ₋))` of the dressed site operator. -/
noncomputable def dressedProjPlus (e : ℝ) : Matrix 𝕊 𝕊 ℂ :=
  (((dressedRootPlus e * (dressedRootPlus e - dressedRootMinus e))⁻¹ : ℝ) : ℂ) •
    (dressedOp (siteKernelOp e) *
      (dressedOp (siteKernelOp e) - (dressedRootMinus e : ℂ) • (1 : Matrix 𝕊 𝕊 ℂ)))

theorem dressedRoot_lagrange_eigen (e : ℝ) :
    dressedOp (siteKernelOp e) * (dressedOp (siteKernelOp e) *
        (dressedOp (siteKernelOp e) - (dressedRootMinus e : ℂ) • (1 : Matrix 𝕊 𝕊 ℂ))) =
      (dressedRootPlus e : ℂ) • (dressedOp (siteKernelOp e) *
        (dressedOp (siteKernelOp e) - (dressedRootMinus e : ℂ) • (1 : Matrix 𝕊 𝕊 ℂ))) := by
  refine lagrangeTwo_eigen _ _ _ _ (dressedOp_siteKernelOp_cube e) ?_ ?_
  · simp [dressedRootMinus]
  · have h := dressedRootPlus_sq e
    have h' : 3 * e ^ 2 / 4 = dressedRootPlus e ^ 2 - dressedRootPlus e / 2 := by linarith
    rw [h']
    push_cast
    ring

/-- `O Π₊ = λ₊ Π₊`. -/
theorem dressedOp_mul_dressedProjPlus (e : ℝ) :
    dressedOp (siteKernelOp e) * dressedProjPlus e =
      (dressedRootPlus e : ℂ) • dressedProjPlus e := by
  unfold dressedProjPlus
  rw [Matrix.mul_smul, dressedRoot_lagrange_eigen, smul_comm]

/-- `Π₊² = Π₊`. -/
theorem dressedProjPlus_mul_self (e : ℝ) :
    dressedProjPlus e * dressedProjPlus e = dressedProjPlus e := by
  unfold dressedProjPlus
  exact lagrangeTwo_mul_self _ _ _ _ (dressedRoot_lagrange_eigen e) (dressedRoot_coeff e)

theorem siteKernelOp_conjTranspose (e : ℝ) : (siteKernelOp e)ᴴ = siteKernelOp e := by
  rw [siteKernelOp_eq_family, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    siteBellAI_eq_gram, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem dressedOp_siteKernelOp_conjTranspose (e : ℝ) :
    (dressedOp (siteKernelOp e))ᴴ = dressedOp (siteKernelOp e) := by
  unfold dressedOp
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, cleanProj_conjTranspose,
    siteKernelOp_conjTranspose, Matrix.mul_assoc]

/-- `Π₊ᴴ = Π₊`. -/
theorem dressedProjPlus_conjTranspose (e : ℝ) : (dressedProjPlus e)ᴴ = dressedProjPlus e := by
  unfold dressedProjPlus
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one, dressedOp_siteKernelOp_conjTranspose]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem dressedProjPlus_posSemidef (e : ℝ) : (dressedProjPlus e).PosSemidef := by
  have h : dressedProjPlus e = (dressedProjPlus e)ᴴ * dressedProjPlus e := by
    rw [dressedProjPlus_conjTranspose, dressedProjPlus_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The range of `Π₊` is the `λ₊`-eigenspace of the dressed site operator. -/
theorem dressedProjPlus_mulVec_eq_self_iff (e : ℝ) (v : 𝕊 → ℂ) :
    dressedProjPlus e *ᵥ v = v ↔
      dressedOp (siteKernelOp e) *ᵥ v = (dressedRootPlus e : ℂ) • v := by
  constructor
  · intro h
    rw [← h, mulVec_mulVec, dressedOp_mul_dressedProjPlus, smul_mulVec]
  · intro h
    have h2 : (dressedOp (siteKernelOp e) - (dressedRootMinus e : ℂ) • (1 : Matrix 𝕊 𝕊 ℂ)) *ᵥ v =
        ((dressedRootPlus e : ℂ) - (dressedRootMinus e : ℂ)) • v := by
      rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_smul]
    unfold dressedProjPlus
    rw [smul_mulVec, ← mulVec_mulVec, h2, mulVec_smul, h, smul_smul, smul_smul]
    conv_rhs => rw [← one_smul ℂ v]
    congr 1
    linear_combination dressedRoot_coeff e

/-- The eigenvector `λ₊ u + q` of the dressed site operator lies in the range of `Π₊`. -/
theorem dressedProjPlus_mulVec_eigenVec (e : ℝ) :
    dressedProjPlus e *ᵥ ((dressedRootPlus e : ℂ) • cleanVec + dirtyVec e) =
      (dressedRootPlus e : ℂ) • cleanVec + dirtyVec e :=
  (dressedProjPlus_mulVec_eq_self_iff e _).2
    (dressedOp_siteKernelOp_mulVec_eigen e _ (by exact_mod_cast dressedRootPlus_sq e))

theorem siteBellAI_transpose : siteBellAIᵀ = siteBellAI := by
  ext s t
  simp only [transpose_apply, siteBellAI, of_apply]
  exact if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ rfl rfl

theorem cleanProj_transpose (α β : Type*) [Fintype β] [DecidableEq α] [DecidableEq β] :
    (cleanProj α β)ᵀ = cleanProj α β := by
  ext s t
  simp only [transpose_apply, cleanProj, of_apply]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ rfl rfl

theorem siteKernelOp_transpose (e : ℝ) : (siteKernelOp e)ᵀ = siteKernelOp e := by
  rw [siteKernelOp_eq_family, transpose_add, transpose_smul, transpose_smul, siteBellAI_transpose,
    transpose_one]

theorem dressedOp_siteKernelOp_transpose (e : ℝ) :
    (dressedOp (siteKernelOp e))ᵀ = dressedOp (siteKernelOp e) := by
  unfold dressedOp
  simp only [transpose_sub, transpose_mul, transpose_one, cleanProj_transpose,
    siteKernelOp_transpose, Matrix.mul_assoc]

/-- `Π₊` is real symmetric: `Π₊ᵀ = Π₊`. -/
theorem dressedProjPlus_transpose (e : ℝ) : (dressedProjPlus e)ᵀ = dressedProjPlus e := by
  unfold dressedProjPlus
  rw [transpose_smul, transpose_mul, transpose_sub, transpose_smul, transpose_one,
    dressedOp_siteKernelOp_transpose]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

/-! ### The dirty block of `Π₊` -/

/-- The dirty rows `q₀ = (e₀₀₀ - e₀₁₁)/2 + e₁₁₀` and `q₁ = e₀₀₁ + (e₁₁₁ - e₁₀₀)/2`. -/
noncomputable def dirtyRows : Matrix (Fin 2) 𝕊 ℂ :=
  of fun k s => if s.1 = k ∧ s.2.1 = s.2.2 then (if s.2.1 = k then 1 / 2 else -1 / 2)
    else if s.1 ≠ k ∧ s.2.1 = s.1 ∧ s.2.2 = k then 1 else 0

theorem dirtyProj_mul_self : 𝒬 * 𝒬 = 𝒬 := by
  rw [sub_mul, one_mul, mul_sub, mul_one, cleanProj_two_mul_self, sub_self, sub_zero]

theorem dirtyProj_mul_dirtyProj_mul (A : Matrix 𝕊 𝕊 ℂ) : 𝒬 * (𝒬 * A) = 𝒬 * A := by
  rw [← Matrix.mul_assoc, dirtyProj_mul_self]

theorem dirtyCompress_dirtyCompress (A : Matrix 𝕊 𝕊 ℂ) :
    𝒬 * (𝒬 * A * 𝒬) * 𝒬 = 𝒬 * A * 𝒬 := by
  simp only [Matrix.mul_assoc, dirtyProj_mul_self, dirtyProj_mul_dirtyProj_mul]

theorem dirtyCompress_dressedOp (X : Matrix 𝕊 𝕊 ℂ) : 𝒬 * dressedOp X * 𝒬 = 0 :=
  compl_peirce_compl _ X cleanProj_two_mul_self

theorem dirtyCompress_dressedOp_sq (X : Matrix 𝕊 𝕊 ℂ) :
    𝒬 * (dressedOp X * dressedOp X) * 𝒬 = 𝒬 * X * cleanProj (Fin 2) (Fin 2) * X * 𝒬 :=
  compl_peirce_sq_compl _ X cleanProj_two_mul_self

theorem cleanProj_eq_half_gram :
    cleanProj (Fin 2) (Fin 2) = (1 / 2 : ℂ) • (cleanRowᴴ * cleanRow) := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    norm_num [cleanProj, cleanRow, Matrix.mul_apply, Fin.sum_univ_two]

theorem dirtyRows_mul_dirtyProj : dirtyRows * 𝒬 = dirtyRows := by
  ext k ⟨b, j, z⟩
  fin_cases k <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    norm_num [dirtyRows, cleanProj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem cleanRow_siteBellAI_dirtyProj : cleanRow * siteBellAI * 𝒬 = dirtyRows := by
  ext k ⟨b, j, z⟩
  fin_cases k <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    norm_num [cleanRow, siteBellAI, cleanProj, dirtyRows, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem cleanRow_siteKernelOp_dirtyProj (e : ℝ) :
    cleanRow * siteKernelOp e * 𝒬 = (e : ℂ) • dirtyRows := by
  rw [siteKernelOp_eq_family, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, cleanRow_mul_dirtyProj, smul_zero, add_zero,
    cleanRow_siteBellAI_dirtyProj]

/-- `(1 - P) w P w (1 - P) = (e²/2) Rᴴ R`. -/
theorem dirtyCompress_siteKernelOp_clean (e : ℝ) :
    𝒬 * siteKernelOp e * cleanProj (Fin 2) (Fin 2) * siteKernelOp e * 𝒬 =
      ((e ^ 2 / 2 : ℝ) : ℂ) • (dirtyRowsᴴ * dirtyRows) := by
  have hQh : 𝒬ᴴ = 𝒬 := by rw [conjTranspose_sub, conjTranspose_one, cleanProj_conjTranspose]
  have hC := cleanRow_siteKernelOp_dirtyProj e
  have hCh : 𝒬 * siteKernelOp e * cleanRowᴴ = (e : ℂ) • dirtyRowsᴴ := by
    have h := congrArg conjTranspose hC
    rw [conjTranspose_mul, conjTranspose_mul, hQh, siteKernelOp_conjTranspose,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h
    rw [Matrix.mul_assoc]
    exact h
  calc 𝒬 * siteKernelOp e * cleanProj (Fin 2) (Fin 2) * siteKernelOp e * 𝒬
      = (1 / 2 : ℂ) • ((𝒬 * siteKernelOp e * cleanRowᴴ) * (cleanRow * siteKernelOp e * 𝒬)) := by
        rw [cleanProj_eq_half_gram]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((e ^ 2 / 2 : ℝ) : ℂ) • (dirtyRowsᴴ * dirtyRows) := by
        rw [hCh, hC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
        congr 1
        push_cast
        ring

/-- The dirty block of `Π₊`: `(1 - P) Π₊ (1 - P) = (e²/(λ₊ + 3e²)) Rᴴ R`. -/
theorem dirtyCompress_dressedProjPlus (e : ℝ) :
    𝒬 * dressedProjPlus e * 𝒬 =
      ((e ^ 2 / (dressedRootPlus e + 3 * e ^ 2) : ℝ) : ℂ) • (dirtyRowsᴴ * dirtyRows) := by
  have h : 𝒬 * dressedProjPlus e * 𝒬 =
      (((dressedRootPlus e * (dressedRootPlus e - dressedRootMinus e))⁻¹ : ℝ) : ℂ) •
        (𝒬 * (dressedOp (siteKernelOp e) * dressedOp (siteKernelOp e)) * 𝒬 -
          (dressedRootMinus e : ℂ) • (𝒬 * dressedOp (siteKernelOp e) * 𝒬)) := by
    unfold dressedProjPlus
    generalize (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ) = Q
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h, dirtyCompress_dressedOp_sq, dirtyCompress_dressedOp, smul_zero, sub_zero,
    dirtyCompress_siteKernelOp_clean, smul_smul, ← Complex.ofReal_mul, dressedRoot_gap, inv_div]
  congr 2
  ring

/-! ### The two doors at `Z_Ω` -/

/-- `Y_Ω = (1 - P) Π₊ (1 - P) = (e²/(λ₊ + 3e²)) Rᴴ R`. -/
theorem dirtyCompress_envMarginal_corrMoment (e : ℝ) :
    𝒬 * envMarginal (dressedProjPlus e) corrMoment * 𝒬 =
      ((e ^ 2 / (dressedRootPlus e + 3 * e ^ 2) : ℝ) : ℂ) • (dirtyRowsᴴ * dirtyRows) := by
  rw [envMarginal_corrMoment, dressedProjPlus_transpose, dirtyCompress_dressedProjPlus]

/-- The vector `e₀₀₀ - e₀₁₁ + e₁₀₁` of the dirty block. -/
def swapNegVec : 𝕊 → ℂ := fun s =>
  if s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 = 0 then 1
  else if s.1 = 0 ∧ s.2.1 = 1 ∧ s.2.2 = 1 then -1
  else if s.1 = 1 ∧ s.2.1 = 0 ∧ s.2.2 = 1 then 1 else 0

theorem cleanProj_mulVec_swapNegVec : cleanProj (Fin 2) (Fin 2) *ᵥ swapNegVec = 0 := by
  ext ⟨a, i, y⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;>
    norm_num [mulVec, dotProduct, cleanProj, swapNegVec, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem swapNegVec_form_swapL_dirtyGram :
    star swapNegVec ⬝ᵥ (swapL (dirtyRowsᴴ * dirtyRows) *ᵥ swapNegVec) = -1 := by
  norm_num [dotProduct, mulVec, swapL, Matrix.mul_apply, dirtyRows, swapNegVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofNat]

/-- For `e ≠ 0`, `swapL Y_Ω` is not positive semidefinite. -/
theorem not_swapL_posSemidef_envMarginal_corrMoment {e : ℝ} (he : e ≠ 0) :
    ¬ (swapL (𝒬 * envMarginal (dressedProjPlus e) corrMoment * 𝒬)).PosSemidef := by
  intro h
  have hv := h.dotProduct_mulVec_nonneg swapNegVec
  rw [dirtyCompress_envMarginal_corrMoment, swapL_smul, smul_mulVec, dotProduct_smul,
    swapNegVec_form_swapL_dirtyGram, smul_eq_mul, mul_neg_one, ← Complex.ofReal_neg,
    Complex.zero_le_real] at hv
  have hl := dressedRootPlus_pos e
  have he2 : 0 < e ^ 2 := lt_of_le_of_ne (sq_nonneg e) (Ne.symm (pow_ne_zero 2 he))
  have hpos : 0 < e ^ 2 / (dressedRootPlus e + 3 * e ^ 2) := div_pos he2 (by positivity)
  linarith

/-- The yes door `swapL Y ≥ 0` on `K₂(Π₊)` fails at every `e ≠ 0`. -/
theorem exists_dressedMarginalCone_not_swapL_posSemidef {e : ℝ} (he : e ≠ 0) :
    ∃ Y ∈ dressedMarginalCone (dressedProjPlus e), 𝒬 * Y * 𝒬 = Y ∧ ¬ (swapL Y).PosSemidef :=
  ⟨_, envMarginal_corrMoment_mem _, dirtyCompress_dirtyCompress _,
    not_swapL_posSemidef_envMarginal_corrMoment he⟩

theorem trace_dirtyCompress_mul_dirtyGram (X : Matrix 𝕊 𝕊 ℂ) :
    trace (𝒬 * X * 𝒬 * (dirtyRowsᴴ * dirtyRows)) = trace (X * (dirtyRowsᴴ * dirtyRows)) := by
  have hQh : 𝒬ᴴ = 𝒬 := by rw [conjTranspose_sub, conjTranspose_one, cleanProj_conjTranspose]
  have hR := dirtyRows_mul_dirtyProj
  have hRh : 𝒬 * dirtyRowsᴴ = dirtyRowsᴴ := by
    have h := congrArg conjTranspose hR
    rwa [conjTranspose_mul, hQh] at h
  calc trace (𝒬 * X * 𝒬 * (dirtyRowsᴴ * dirtyRows))
      = trace (𝒬 * (X * ((𝒬 * dirtyRowsᴴ) * dirtyRows))) := by simp only [Matrix.mul_assoc]
    _ = trace (𝒬 * (X * (dirtyRowsᴴ * dirtyRows))) := by rw [hRh]
    _ = trace (X * (dirtyRowsᴴ * dirtyRows) * 𝒬) := trace_mul_comm _ _
    _ = trace (X * (dirtyRowsᴴ * (dirtyRows * 𝒬))) := by simp only [Matrix.mul_assoc]
    _ = trace (X * (dirtyRowsᴴ * dirtyRows)) := by rw [hR]

theorem trace_dirtyGram : trace (dirtyRowsᴴ * dirtyRows) = 3 := by
  norm_num [Matrix.trace, Matrix.mul_apply, dirtyRows, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.conj_ofNat]

theorem trace_siteSwapAY_mul_dirtyGram :
    trace (siteSwapAY * (dirtyRowsᴴ * dirtyRows)) = -3 / 2 := by
  norm_num [Matrix.trace, Matrix.mul_apply, siteSwapAY, dirtyRows, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.conj_ofNat]

theorem trace_siteBellAI_mul_dirtyGram :
    trace (siteBellAI * (dirtyRowsᴴ * dirtyRows)) = 9 / 2 := by
  norm_num [Matrix.trace, Matrix.mul_apply, siteBellAI, dirtyRows, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.conj_ofNat]

/-- `tr (X(c, e, μ) Rᴴ R) = 3c - 3e/2 - 9μ/2`. -/
theorem trace_siteFamily_mul_dirtyGram (c e μ : ℝ) :
    trace (siteFamily c e μ * (dirtyRowsᴴ * dirtyRows)) =
      ((3 * c - 3 * e / 2 - 9 * μ / 2 : ℝ) : ℂ) := by
  simp only [siteFamily, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    trace_add, trace_sub, trace_smul, trace_dirtyGram, trace_siteSwapAY_mul_dirtyGram,
    trace_siteBellAI_mul_dirtyGram, smul_eq_mul]
  push_cast
  ring

/-- One use of `D_p`, `η = 1 - 4p/3`: the pairing of `W = r₁ + r₂ - 2 r₃` with `Y_Ω` is
`3η² (1 - 3η²)/(λ₊ + 3η²)`. -/
theorem re_trace_dirty_W_envMarginal_corrMoment {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (trace ((𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
        (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬)) *
          (𝒬 * envMarginal (dressedProjPlus (1 - 4 * p / 3)) corrMoment * 𝒬))).re =
      3 * (1 - 4 * p / 3) ^ 2 * (1 - 3 * (1 - 4 * p / 3) ^ 2) /
        (dressedRootPlus (1 - 4 * p / 3) + 3 * (1 - 4 * p / 3) ^ 2) := by
  rw [dirty_W_eq h0 h1, dirtyCompress_envMarginal_corrMoment, Matrix.mul_smul, trace_smul,
    trace_dirtyCompress_mul_dirtyGram, trace_siteFamily_mul_dirtyGram, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The sign law of the pairing at `Z_Ω`: negative iff `1 < 3η²`. -/
theorem re_trace_dirty_W_envMarginal_corrMoment_neg_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hη : 1 - 4 * p / 3 ≠ 0) :
    (trace ((𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
        (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬)) *
          (𝒬 * envMarginal (dressedProjPlus (1 - 4 * p / 3)) corrMoment * 𝒬))).re < 0 ↔
      1 < 3 * (1 - 4 * p / 3) ^ 2 := by
  rw [re_trace_dirty_W_envMarginal_corrMoment h0 h1]
  have hl := dressedRootPlus_pos (1 - 4 * p / 3)
  have hD : 0 < dressedRootPlus (1 - 4 * p / 3) + 3 * (1 - 4 * p / 3) ^ 2 := by positivity
  have hη2 : 0 < (1 - 4 * p / 3) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hη))
  rw [div_lt_iff₀ hD, zero_mul]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- On `0 ≤ p ≤ 1/4` some `Y` of `K₂(Π₊)` on the dirty block pairs negatively with `W`. -/
theorem exists_dressedMarginalCone_re_trace_dirty_W_neg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 4) :
    ∃ Y ∈ dressedMarginalCone (dressedProjPlus (1 - 4 * p / 3)), 𝒬 * Y * 𝒬 = Y ∧
      (trace ((𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
        (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬)) * Y)).re < 0 := by
  have hη : 2 / 3 ≤ 1 - 4 * p / 3 := by linarith
  refine ⟨_, envMarginal_corrMoment_mem _, dirtyCompress_dirtyCompress _, ?_⟩
  refine (re_trace_dirty_W_envMarginal_corrMoment_neg_iff h0 (by linarith) (by linarith)).2 ?_
  nlinarith

/-- The point `p = 23/100`. -/
theorem exists_dressedMarginalCone_re_trace_dirty_W_neg_at :
    ∃ Y ∈ dressedMarginalCone (dressedProjPlus (1 - 4 * (23 / 100) / 3)), 𝒬 * Y * 𝒬 = Y ∧
      (trace ((𝒬 * liftedOne (depolarizing (23 / 100)) * 𝒬 +
        𝒬 * swapL (liftedTwo (depolarizing (23 / 100))) * 𝒬 -
        (2 : ℂ) • (𝒬 * liftedThree (depolarizing (23 / 100)) * 𝒬)) * Y)).re < 0 :=
  exists_dressedMarginalCone_re_trace_dirty_W_neg (by norm_num) (by norm_num)

end DressedMarginalCone

end DepolarizingThreshold
