import DepolarizingThreshold.FidelityLaw

/-! Satisfiability witness of the hypothesis of `kappaLaw_of_fidelityBound`:
`FidelityBound (3/4) m` for every `m`.

At `p = 3/4` every tensor power is completely depolarizing, `D(Y) = (tr Y / 2^m) 1`. With
`z = tr(αβᴴ)` and `β' = ± β` chosen so that `Re tr(αβ'ᴴ) = |Re z|`, the block operator
`[[D(ααᴴ), D(αβ'ᴴ)], [D(β'αᴴ), D(ββᴴ)]]` is the Gram matrix of `(α, β')` tensored with
`2^{-m} 1` (`gram_blockOp`), and `Re tr(M D(αβᴴ + βαᴴ)) / 2 = 2^{-m} Re z Re tr M ≤ |Re z|`
because `-2^m ≤ Re tr M ≤ 2^m` for a Hermitian contraction.

Decide sites: none. `fin_cases` sites: one, in `gram_blockOp` (`fin_cases i <;> fin_cases j` on the
4 blocks of one fixed `2 × 2` block identity). `omega` sites: none. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The block operator of a Gram pair: `[[r tr(ααᴴ), r tr(αβᴴ)], [·, r tr(ββᴴ)]] ⊗ 1 ⪰ 0`. -/
theorem gram_blockOp {n : Type*} [Fintype n] [DecidableEq n] (α β : n → ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    (blockOp (((r : ℂ) * (vecMulVec α (star α)).trace) • (1 : Matrix n n ℂ))
      (((r : ℂ) * (vecMulVec α (star β)).trace) • 1)
      (((r : ℂ) * (vecMulVec β (star β)).trace) • 1)).PosSemidef := by
  set A : Matrix (Fin 2) n ℂ := Matrix.of ![α, β] with hA
  have e : blockOp (((r : ℂ) * (vecMulVec α (star α)).trace) • (1 : Matrix n n ℂ))
      (((r : ℂ) * (vecMulVec α (star β)).trace) • 1)
      (((r : ℂ) * (vecMulVec β (star β)).trace) • 1) =
      (A * Aᴴ) ⊗ₖ ((r : ℂ) • (1 : Matrix n n ℂ)) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases j <;>
      simp [blockOp, hA, trace, vecMulVec_apply, one_apply, Finset.mul_sum, star_sum, vecMul,
        dotProduct, conjTranspose_apply, mul_comm, mul_left_comm, mul_assoc]
  rw [e]
  exact (posSemidef_self_mul_conjTranspose A).kronecker
    (PosSemidef.one.smul (Complex.zero_le_real.mpr hr))

/-- Satisfiability witness: the fidelity bound holds at `p = 3/4` for every `m`. -/
theorem fidelityBound_threeQuarter (m : ℕ) : FidelityBound (3 / 4) m := by
  intro α β M h1 h2
  have hc : ∀ Y : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      krausMap (krausPow (depolarizing (3 / 4)) m) Y = (((1 / 2 ^ m : ℝ) : ℂ) * Y.trace) • 1 :=
    fun Y => by
      rw [krausMap_krausPow_three_quarters]
      congr 1
      push_cast
      ring
  simp only [hc]
  have hr : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
  have hrN : (1 / 2 ^ m : ℝ) * 2 ^ m = 1 := by field_simp
  have hcard : ((Fintype.card (Fin m → Fin 2) : ℕ) : ℂ) = ((2 ^ m : ℝ) : ℂ) := by simp
  have t1 := h1.trace_nonneg
  have t2 := h2.trace_nonneg
  rw [trace_sub, trace_one, hcard] at t1
  rw [trace_add, trace_one, hcard] at t2
  obtain ⟨u1, v1⟩ := Complex.nonneg_iff.mp t1
  obtain ⟨u2, -⟩ := Complex.nonneg_iff.mp t2
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im] at u1 v1 u2
  have him : M.trace.im = 0 := by linarith
  have hz' : (vecMulVec β (star α)).trace = star (vecMulVec α (star β)).trace := by
    simp [trace, vecMulVec_apply, star_sum, mul_comm]
  have hgoal : ∀ w : ℂ, ((M * ((((1 / 2 ^ m : ℝ) : ℂ) * ((vecMulVec α (star β)).trace +
      star (vecMulVec α (star β)).trace)) • 1)).trace.re / 2 ≤
      ((((1 / 2 ^ m : ℝ) : ℂ) * w) • (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)).trace.re ↔
      (1 / 2 ^ m : ℝ) * (vecMulVec α (star β)).trace.re * M.trace.re ≤ w.re) := by
    intro w
    simp only [Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_one, hcard, smul_eq_mul,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, him, Complex.mul_im]
    have hw : (1 / 2 ^ m : ℝ) * 2 ^ m * w.re = w.re := by rw [hrN, one_mul]
    constructor <;> intro h <;> nlinarith [hw]
  by_cases hz : 0 ≤ (vecMulVec α (star β)).trace.re
  · refine ⟨(((1 / 2 ^ m : ℝ) : ℂ) * (vecMulVec α (star β)).trace) • 1, gram_blockOp α β hr, ?_⟩
    rw [trace_add, hz', hgoal]
    nlinarith [mul_nonneg (mul_nonneg hr hz) (sub_nonneg.mpr u1)]
  · have e3 : vecMulVec (-β) (star (-β)) = vecMulVec β (star β) := by
      ext x y
      simp [vecMulVec_apply]
    have e4 : (vecMulVec α (star (-β))).trace = -(vecMulVec α (star β)).trace := by
      simp [trace, vecMulVec_apply]
    have hg := gram_blockOp α (-β) hr
    rw [e3] at hg
    refine ⟨(((1 / 2 ^ m : ℝ) : ℂ) * (vecMulVec α (star (-β))).trace) • 1, hg, ?_⟩
    rw [trace_add, hz', hgoal, e4, Complex.neg_re]
    have hz2 : 0 ≤ -(vecMulVec α (star β)).trace.re := by linarith [not_le.mp hz]
    nlinarith [mul_nonneg (mul_nonneg hr hz2) u2]

end DepolarizingThreshold
