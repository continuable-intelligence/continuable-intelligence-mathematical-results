import DepolarizingThreshold.DressedPairings

/-!
The one-site cone of the dirty block and its exact threshold.

On the site `(a, i, y)` the map `swapL` is the partial transpose on the indices `(i, y)`.
An operator `X` is decomposable on the dirty block when
`(1 - P) X (1 - P) = (1 - P) (A + swapL B) (1 - P)` with `A`, `B` positive semidefinite,
`P = cleanProj (Fin 2) (Fin 2)`.

The family `X(c, e, μ) = c 1 + e F_ay - μ T_ai` (`siteFamily`; `F_ay` the swap of `a` and
`y`, `T_ai` the unnormalised projector on `∑ |a a⟩` of `(a, i)` tensor `1_y`) is `swapL`
of `B = e T_ay + (c - μ) 1 + μ (1 - F_ai)` (`swapL_siteFamilyCert`), positive
semidefinite for `0 ≤ e`, `0 ≤ μ ≤ c` (`siteFamilyCert_posSemidef`). The dirty compression
keeps the entry at the corner `s₀ = (0, 0, 1)` (`dirtyCompress_apply_corner`), where
`X(c, e, μ)` has `c - μ` and `A + swapL B` has `A s₀ s₀ + B s₀ s₀ ≥ 0`. Hence `X(c, e, μ)`
is decomposable on the dirty block iff `μ ≤ c` (`siteFamily_dirtyDecomposable_iff`); the
matrix unit at `s₀` (`cornerUnit`) is positive semidefinite, fixed by `swapL` and on the
dirty block, and pairs with `X(c, e, μ)` to `c - μ`. On the yes side the pairing with
every `Y` on the dirty block with `swapL Y ≥ 0` is nonnegative
(`re_trace_dirtyFamily_mul_nonneg`).

One use of `D_p`, `η = 1 - 4p/3`: `r₂ - r₃` is the dirty compression of
`X((1 - η)/2, η, η²)` (`dirty_two_sub_three_eq`) and `W = r₁ + r₂ - 2 r₃` that of
`X(1 - η, η, 2η² - η)` (`dirty_W_eq`). So `r₂ - r₃` is decomposable on the dirty
block iff `3/8 ≤ p` for `0 ≤ p ≤ 3/4` (`dirty_two_sub_three_decomposable_iff`), and
`W` iff `2η² ≤ 1` for `0 ≤ p ≤ 3/8` (`dirty_W_decomposable_iff`). At `p = 23/100`
the first fails, with pairing `-3683/11250` against `cornerUnit`; the second holds for
`22139/100000 ≤ p ≤ 3/8`, so there `0 ≤ re tr (W Y)` for every `Y` on the dirty block
with `swapL Y ≥ 0` (`re_trace_dirty_W_mul_nonneg`).

Tactic marks: `fin_cases` on the entries of fixed 8 x 8 and 2 x 8 identities.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section DirtyCone

local notation "𝕊" => Fin 2 × Fin 2 × Fin 2
local notation "𝒬" => (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ)

/-- `T_ai`: the unnormalised projector on `∑ |a a⟩` of `(a, i)`, tensor `1_y`. -/
def siteBellAI : Matrix 𝕊 𝕊 ℂ :=
  of fun s t => if s.1 = s.2.1 ∧ t.1 = t.2.1 ∧ s.2.2 = t.2.2 then 1 else 0

/-- `T_ay`: the unnormalised projector on `∑ |a a⟩` of `(a, y)`, tensor `1_i`. -/
def siteBellAY : Matrix 𝕊 𝕊 ℂ :=
  of fun s t => if s.1 = s.2.2 ∧ t.1 = t.2.2 ∧ s.2.1 = t.2.1 then 1 else 0

/-- `F_ai`: the swap of `a` and `i` at fixed `y`. -/
def siteSwapAI : Matrix 𝕊 𝕊 ℂ :=
  of fun s t => if t.1 = s.2.1 ∧ t.2.1 = s.1 ∧ t.2.2 = s.2.2 then 1 else 0

/-- The family `c 1 + e F_ay - μ T_ai`. -/
noncomputable def siteFamily (c e μ : ℝ) : Matrix 𝕊 𝕊 ℂ :=
  (c : ℂ) • 1 + (e : ℂ) • siteSwapAY - (μ : ℂ) • siteBellAI

/-- The operator `e T_ay + (c - μ) 1 + μ (1 - F_ai)`. -/
noncomputable def siteFamilyCert (c e μ : ℝ) : Matrix 𝕊 𝕊 ℂ :=
  (e : ℂ) • siteBellAY + ((c - μ : ℝ) : ℂ) • 1 + (μ : ℂ) • (1 - siteSwapAI)

/-- `swapL` of the certificate is the family. -/
theorem swapL_siteFamilyCert (c e μ : ℝ) : swapL (siteFamilyCert c e μ) = siteFamily c e μ := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [swapL, siteFamilyCert, siteFamily, siteBellAY, siteSwapAI, siteSwapAY, siteBellAI,
      Matrix.one_apply] <;> ring

/-- The Gram factor of `T_ay`: the row `k` is `∑_a e_(a, k, a)`. -/
def bellFactorAY : Matrix (Fin 2) 𝕊 ℂ :=
  of fun k s => if s.1 = s.2.2 ∧ s.2.1 = k then 1 else 0

theorem siteBellAY_eq_gram : siteBellAY = bellFactorAYᴴ * bellFactorAY := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [siteBellAY, bellFactorAY, Matrix.mul_apply]

/-- The Gram factor of `1 - F_ai`: the row `k` is `(e_(0,1) - e_(1,0)) ⊗ e_k`. -/
def oddFactorAI : Matrix (Fin 2) 𝕊 ℂ :=
  of fun k s => if s.2.2 = k then
    (if s.1 = 0 ∧ s.2.1 = 1 then 1 else if s.1 = 1 ∧ s.2.1 = 0 then -1 else 0) else 0

theorem one_sub_siteSwapAI_eq_gram : 1 - siteSwapAI = oddFactorAIᴴ * oddFactorAI := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [siteSwapAI, oddFactorAI, Matrix.mul_apply]

/-- The certificate is positive semidefinite for `0 ≤ e`, `0 ≤ μ ≤ c`. -/
theorem siteFamilyCert_posSemidef {c e μ : ℝ} (he : 0 ≤ e) (hμ : 0 ≤ μ) (hcμ : μ ≤ c) :
    (siteFamilyCert c e μ).PosSemidef := by
  rw [siteFamilyCert, siteBellAY_eq_gram, one_sub_siteSwapAI_eq_gram]
  refine (((posSemidef_conjTranspose_mul_self _).smul ?_).add (PosSemidef.one.smul ?_)).add
    ((posSemidef_conjTranspose_mul_self _).smul ?_)
  · exact Complex.zero_le_real.2 he
  · exact Complex.zero_le_real.2 (sub_nonneg.2 hcμ)
  · exact Complex.zero_le_real.2 hμ

/-- The corner `s₀ = (0, 0, 1)` of the dirty block. -/
def dirtyCorner : 𝕊 := (0, 0, 1)

theorem dirtyProj_corner_apply (u : 𝕊) :
    𝒬 dirtyCorner u = (1 : Matrix 𝕊 𝕊 ℂ) dirtyCorner u := by
  have h : cleanProj (Fin 2) (Fin 2) dirtyCorner u = 0 := by simp [cleanProj, dirtyCorner]
  rw [Matrix.sub_apply, h, sub_zero]

theorem dirtyProj_apply_corner (u : 𝕊) :
    𝒬 u dirtyCorner = (1 : Matrix 𝕊 𝕊 ℂ) u dirtyCorner := by
  have h : cleanProj (Fin 2) (Fin 2) u dirtyCorner = 0 := by simp [cleanProj, dirtyCorner]
  rw [Matrix.sub_apply, h, sub_zero]

/-- The dirty compression keeps the entry at the corner. -/
theorem dirtyCompress_apply_corner (X : Matrix 𝕊 𝕊 ℂ) :
    (𝒬 * X * 𝒬) dirtyCorner dirtyCorner = X dirtyCorner dirtyCorner := by
  rw [Matrix.mul_apply]
  simp_rw [dirtyProj_apply_corner, Matrix.mul_apply, dirtyProj_corner_apply]
  simp [Matrix.one_apply]

theorem siteFamily_apply_corner (c e μ : ℝ) :
    siteFamily c e μ dirtyCorner dirtyCorner = ((c - μ : ℝ) : ℂ) := by
  simp [siteFamily, siteSwapAY, siteBellAI, dirtyCorner]

/-- The exact law of the one-site cone for the family: decomposable on the dirty block iff
`μ ≤ c`. -/
theorem siteFamily_dirtyDecomposable_iff {c e μ : ℝ} (he : 0 ≤ e) (hμ : 0 ≤ μ) :
    (∃ A B : Matrix 𝕊 𝕊 ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        𝒬 * siteFamily c e μ * 𝒬 = 𝒬 * (A + swapL B) * 𝒬) ↔ μ ≤ c := by
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    have h0 := congrFun (congrFun h dirtyCorner) dirtyCorner
    rw [dirtyCompress_apply_corner, dirtyCompress_apply_corner, siteFamily_apply_corner,
      Matrix.add_apply] at h0
    have hs : swapL B dirtyCorner dirtyCorner = B dirtyCorner dirtyCorner := rfl
    have hn : (0 : ℂ) ≤ ((c - μ : ℝ) : ℂ) := by
      rw [h0, hs]
      exact add_nonneg hA.diag_nonneg hB.diag_nonneg
    linarith [Complex.zero_le_real.1 hn]
  · intro hc
    exact ⟨0, siteFamilyCert c e μ, PosSemidef.zero, siteFamilyCert_posSemidef he hμ hc,
      by rw [zero_add, swapL_siteFamilyCert]⟩

/-- The matrix unit at the corner. -/
def cornerUnit : Matrix 𝕊 𝕊 ℂ := diagonal (Pi.single dirtyCorner 1)

theorem cornerUnit_posSemidef : cornerUnit.PosSemidef :=
  PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)

theorem swapL_cornerUnit : swapL cornerUnit = cornerUnit := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [swapL, cornerUnit, dirtyCorner]

theorem dirtyCompress_cornerUnit : 𝒬 * cornerUnit * 𝒬 = cornerUnit := by
  have hl : 𝒬 * cornerUnit = cornerUnit := by
    ext s t
    rw [cornerUnit, mul_diagonal, diagonal_apply]
    by_cases ht : t = dirtyCorner
    · rw [ht, dirtyProj_apply_corner, Matrix.one_apply]
      by_cases hs : s = dirtyCorner <;> simp [hs]
    · by_cases hst : s = t
      · subst hst
        simp [ht]
      · simp [ht, hst]
  have hr : cornerUnit * 𝒬 = cornerUnit := by
    ext s t
    rw [cornerUnit, diagonal_mul, diagonal_apply]
    by_cases hs : s = dirtyCorner
    · rw [hs, dirtyProj_corner_apply, Matrix.one_apply]
      simp
    · simp [hs]
  rw [hl, hr]

theorem trace_mul_cornerUnit (X : Matrix 𝕊 𝕊 ℂ) :
    trace (X * cornerUnit) = X dirtyCorner dirtyCorner := by
  simp [cornerUnit, Matrix.trace, mul_diagonal, Pi.single_apply]

/-- The swap of the `L`-indices of a pair of sites. -/
def siteSwapLPair : (𝕊 × 𝕊) ≃ (𝕊 × 𝕊) where
  toFun q := ((q.1.1, q.2.2), (q.2.1, q.1.2))
  invFun q := ((q.1.1, q.2.2), (q.2.1, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `swapL` is self-adjoint in the trace pairing. -/
theorem trace_swapL_mul (X Y : Matrix 𝕊 𝕊 ℂ) : trace (swapL X * Y) = trace (X * swapL Y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp siteSwapLPair _)
  rfl

theorem trace_gram_mul_nonneg {m : Type*} [Fintype m] (G : Matrix m 𝕊 ℂ) {C : Matrix 𝕊 𝕊 ℂ}
    (hC : C.PosSemidef) : 0 ≤ trace (Gᴴ * G * C) := by
  rw [Matrix.mul_assoc, trace_mul_comm]
  exact (hC.mul_mul_conjTranspose_same G).trace_nonneg

theorem trace_siteFamilyCert_mul_nonneg {c e μ : ℝ} (he : 0 ≤ e) (hμ : 0 ≤ μ) (hcμ : μ ≤ c)
    {C : Matrix 𝕊 𝕊 ℂ} (hC : C.PosSemidef) : 0 ≤ trace (siteFamilyCert c e μ * C) := by
  rw [siteFamilyCert, siteBellAY_eq_gram, one_sub_siteSwapAI_eq_gram]
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, Matrix.one_mul]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (Complex.zero_le_real.2 he) (trace_gram_mul_nonneg _ hC)
  · exact mul_nonneg (Complex.zero_le_real.2 (sub_nonneg.2 hcμ)) hC.trace_nonneg
  · exact mul_nonneg (Complex.zero_le_real.2 hμ) (trace_gram_mul_nonneg _ hC)

/-- The yes side paired with the dirty one-site cone: for `Y` on the dirty block with
`swapL Y ≥ 0` the pairing with the dirty compression of the family is nonnegative. -/
theorem re_trace_dirtyFamily_mul_nonneg {c e μ : ℝ} (he : 0 ≤ e) (hμ : 0 ≤ μ) (hcμ : μ ≤ c)
    {Y : Matrix 𝕊 𝕊 ℂ} (hY : 𝒬 * Y * 𝒬 = Y) (hYs : (swapL Y).PosSemidef) :
    0 ≤ (trace (𝒬 * siteFamily c e μ * 𝒬 * Y)).re := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hY,
    ← swapL_siteFamilyCert, trace_swapL_mul]
  exact (Complex.nonneg_iff.1 (trace_siteFamilyCert_mul_nonneg he hμ hcμ hYs)).1

/-! ### One use of `D_p` -/

theorem siteKernelOp_eq_family (e : ℝ) :
    siteKernelOp e = (e : ℂ) • siteBellAI + (((1 - e) / 2 : ℝ) : ℂ) • 1 := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [siteKernelOp, scaleKernel, siteBellAI]

/-- The Bell rows `∑_a e_(a, a, k)` of the out map. -/
def bellRowAI : Matrix (Fin 2) 𝕊 ℂ :=
  of fun k s => if s.2.2 = k ∧ s.2.1 = s.1 then 1 else 0

/-- The clean rows `e_k ⊗ vec 1` of the out map. -/
def cleanRow : Matrix (Fin 2) 𝕊 ℂ :=
  of fun k s => if s.2.2 = s.2.1 ∧ k = s.1 then 1 else 0

theorem outMap_depolarizing_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    outMap (depolarizing p) = ((1 - 4 * p / 3 : ℝ) : ℂ) • bellRowAI +
      (((1 - (1 - 4 * p / 3)) / 2 : ℝ) : ℂ) • cleanRow := by
  ext k ⟨a, i, y⟩
  rw [outMap_apply, heisKernel_depolarizing h0 h1]
  fin_cases k <;> fin_cases a <;> fin_cases i <;> fin_cases y <;>
    simp [scaleKernel, bellRowAI, cleanRow]

theorem cleanRow_mul_dirtyProj : cleanRow * 𝒬 = 0 := by
  ext k ⟨b, j, z⟩
  fin_cases k <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [cleanRow, cleanProj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring

theorem siteBellAI_eq_gram : siteBellAI = bellRowAIᴴ * bellRowAI := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [siteBellAI, bellRowAI, Matrix.mul_apply]

/-- On the dirty block the third operator is `η² T_ai`. -/
theorem dirty_liftedThree_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    𝒬 * liftedThree (depolarizing p) * 𝒬 =
      (((1 - 4 * p / 3) ^ 2 : ℝ) : ℂ) • (𝒬 * siteBellAI * 𝒬) := by
  have hQ : 𝒬ᴴ = 𝒬 := by rw [conjTranspose_sub, conjTranspose_one, cleanProj_conjTranspose]
  have hO : outMap (depolarizing p) * 𝒬 = ((1 - 4 * p / 3 : ℝ) : ℂ) • (bellRowAI * 𝒬) := by
    rw [outMap_depolarizing_eq h0 h1, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      cleanRow_mul_dirtyProj, smul_zero, add_zero]
  have h3 : 𝒬 * liftedThree (depolarizing p) * 𝒬 =
      (outMap (depolarizing p) * 𝒬)ᴴ * (outMap (depolarizing p) * 𝒬) := by
    rw [liftedThree, conjTranspose_mul, hQ]
    simp only [Matrix.mul_assoc]
  rw [h3, hO, conjTranspose_smul, conjTranspose_mul, hQ, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, siteBellAI_eq_gram]
  congr 1
  · simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [Matrix.mul_assoc]

/-- `r₂ - r₃` is the dirty compression of `X((1 - η)/2, η, η²)`. -/
theorem dirty_two_sub_three_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 - 𝒬 * liftedThree (depolarizing p) * 𝒬 =
      𝒬 * siteFamily ((1 - (1 - 4 * p / 3)) / 2) (1 - 4 * p / 3) ((1 - 4 * p / 3) ^ 2) * 𝒬 := by
  rw [swapL_liftedTwo_depolarizing_eq h0 h1, dirty_liftedThree_depolarizing h0 h1]
  generalize (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ) = Q
  simp only [siteFamily, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  ext s t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `W = r₁ + r₂ - 2 r₃` is the dirty compression of `X(1 - η, η, 2η² - η)`. -/
theorem dirty_W_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
        (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬) =
      𝒬 * siteFamily (1 - (1 - 4 * p / 3)) (1 - 4 * p / 3)
        (2 * (1 - 4 * p / 3) ^ 2 - (1 - 4 * p / 3)) * 𝒬 := by
  rw [liftedOne_depolarizing h0 h1, siteKernelOp_eq_family,
    swapL_liftedTwo_depolarizing_eq h0 h1, dirty_liftedThree_depolarizing h0 h1]
  generalize (1 - cleanProj (Fin 2) (Fin 2) : Matrix 𝕊 𝕊 ℂ) = Q
  simp only [siteFamily, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  ext s t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The law in `p` for `r₂ - r₃`: decomposable on the dirty block iff `3/8 ≤ p`. -/
theorem dirty_two_sub_three_decomposable_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 3 / 4) :
    (∃ A B : Matrix 𝕊 𝕊 ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 - 𝒬 * liftedThree (depolarizing p) * 𝒬 =
          𝒬 * (A + swapL B) * 𝒬) ↔ 3 / 8 ≤ p := by
  rw [dirty_two_sub_three_eq h0 (by linarith),
    siteFamily_dirtyDecomposable_iff (by linarith) (sq_nonneg _)]
  constructor
  · intro h
    by_contra hp
    have hp' : p < 3 / 8 := not_le.1 hp
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 3 / 8 - p) (by linarith : (0 : ℝ) < 2 - 4 * p / 3)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 2 - 4 * p / 3)]

/-- The law in `p` for `W`: decomposable on the dirty block iff `2η² ≤ 1`. -/
theorem dirty_W_decomposable_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 3 / 8) :
    (∃ A B : Matrix 𝕊 𝕊 ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
            (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬) = 𝒬 * (A + swapL B) * 𝒬) ↔
      2 * (1 - 4 * p / 3) ^ 2 ≤ 1 := by
  have hη : 0 ≤ 1 - 4 * p / 3 := by linarith
  have hη2 : 0 ≤ 2 * (1 - 4 * p / 3) - 1 := by linarith
  have hμ : 0 ≤ 2 * (1 - 4 * p / 3) ^ 2 - (1 - 4 * p / 3) := by nlinarith [mul_nonneg hη hη2]
  rw [dirty_W_eq h0 (by linarith), siteFamily_dirtyDecomposable_iff hη hμ]
  constructor <;> intro h <;> linarith

/-- The pairing of `r₂ - r₃` with the corner unit is `(1 - η)/2 - η²`. -/
theorem re_trace_dirty_two_sub_three_cornerUnit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (trace ((𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
        𝒬 * liftedThree (depolarizing p) * 𝒬) * cornerUnit)).re =
      (1 - (1 - 4 * p / 3)) / 2 - (1 - 4 * p / 3) ^ 2 := by
  rw [dirty_two_sub_three_eq h0 h1, trace_mul_cornerUnit, dirtyCompress_apply_corner,
    siteFamily_apply_corner, Complex.ofReal_re]

/-- At `p = 23/100`: the corner unit pairs with `r₂ - r₃` to `-3683/11250`. -/
theorem re_trace_dirty_two_sub_three_cornerUnit_at :
    (trace ((𝒬 * swapL (liftedTwo (depolarizing (23 / 100))) * 𝒬 -
        𝒬 * liftedThree (depolarizing (23 / 100)) * 𝒬) * cornerUnit)).re = -3683 / 11250 := by
  rw [re_trace_dirty_two_sub_three_cornerUnit (by norm_num) (by norm_num)]
  norm_num

/-- At `p = 23/100` the operator `r₂ - r₃` is not decomposable on the dirty block. -/
theorem not_dirtyDecomposable_two_sub_three_at :
    ¬ ∃ A B : Matrix 𝕊 𝕊 ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        𝒬 * swapL (liftedTwo (depolarizing (23 / 100))) * 𝒬 -
            𝒬 * liftedThree (depolarizing (23 / 100)) * 𝒬 = 𝒬 * (A + swapL B) * 𝒬 := by
  rw [dirty_two_sub_three_decomposable_iff (by norm_num) (by norm_num)]
  norm_num

/-- On `22139/100000 ≤ p ≤ 3/8` the operator `W` is decomposable on the dirty block. -/
theorem dirtyDecomposable_W {p : ℝ} (h0 : 22139 / 100000 ≤ p) (h1 : p ≤ 3 / 8) :
    ∃ A B : Matrix 𝕊 𝕊 ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      𝒬 * liftedOne (depolarizing p) * 𝒬 + 𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
          (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬) = 𝒬 * (A + swapL B) * 𝒬 := by
  have hη0 : 0 ≤ 1 - 4 * p / 3 := by linarith
  have hη1 : 1 - 4 * p / 3 ≤ 211444 / 300000 := by linarith
  refine (dirty_W_decomposable_iff (by linarith) h1).2 ?_
  nlinarith [mul_le_mul hη1 hη1 hη0 (by norm_num)]

/-- On `22139/100000 ≤ p ≤ 3/8` the pairing of `W` with every `Y` on the dirty block with
`swapL Y ≥ 0` is nonnegative. -/
theorem re_trace_dirty_W_mul_nonneg {p : ℝ} (h0 : 22139 / 100000 ≤ p) (h1 : p ≤ 3 / 8)
    {Y : Matrix 𝕊 𝕊 ℂ} (hY : 𝒬 * Y * 𝒬 = Y) (hYs : (swapL Y).PosSemidef) :
    0 ≤ (trace ((𝒬 * liftedOne (depolarizing p) * 𝒬 +
        𝒬 * swapL (liftedTwo (depolarizing p)) * 𝒬 -
          (2 : ℂ) • (𝒬 * liftedThree (depolarizing p) * 𝒬)) * Y)).re := by
  have hη0 : 0 ≤ 1 - 4 * p / 3 := by linarith
  have hη1 : 1 - 4 * p / 3 ≤ 211444 / 300000 := by linarith
  rw [dirty_W_eq (by linarith) (by linarith)]
  refine re_trace_dirtyFamily_mul_nonneg hη0 ?_ ?_ hY hYs
  · nlinarith [mul_nonneg hη0 (by linarith : (0 : ℝ) ≤ 2 * (1 - 4 * p / 3) - 1)]
  · nlinarith [mul_le_mul hη1 hη1 hη0 (by norm_num)]

end DirtyCone

end DepolarizingThreshold
