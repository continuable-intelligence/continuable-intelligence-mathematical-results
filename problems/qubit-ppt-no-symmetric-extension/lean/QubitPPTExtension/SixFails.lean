import QubitPPTExtension.Reduction
import QubitPPTExtension.Moment

/-!
# A PPT state on `ℂ² ⊗ ℂ⁶` without a symmetric extension

Consider the property: every state `ρ` on `ℂ² ⊗ ℂⁿ`
with `ρ ≥ 0` and `ρ^{T_A} ≥ 0` has a `B`-symmetric extension, i.e. some `σ ≥ 0` on
`ℂ² ⊗ ℂⁿ ⊗ ℂⁿ` with `(1 ⊗ F) σ (1 ⊗ F) = σ` (`F` the swap of the two copies of `ℂⁿ`) and
`tr_3 σ = ρ`. This file proves that the property fails for `n = 6`
(`exists_ppt_not_bSymExtendible_six`).

The state is `ρ = (1 ⊗ T) Δ H Δᵀ (1 ⊗ T)` with
`Δ e_p = ∑_{i+j=p} e_i ⊗ e_j`, `H = diag(4, 2, 1, 1, 1, 1, 1)` (the matrix `Hsix` of
`Moment`) and `T = diag(t)`, `t = (1, 9/4, 19/6, 19/6, 9/4, 1)`.

* `ρ ≥ 0` because `Hsix ≥ 0`; `ρ^{T_A} = (1 ⊗ T) M(Hsix) (1 ⊗ T)` and `M(Hsix) ≥ 0` is
  `pptMoment_hsix_posSemidef`.
* Non-extendibility uses only diagonal entries of a putative extension `σ`. The kernel of `ρ`
  contains `w_p = t_{p-1} e_{0,p} - t_p e_{1,p-1}` (`p = 1, ..., 5`). Since
  `∑_l ⟨w_p ⊗ e_l, σ (w_p ⊗ e_l)⟩ = ⟨w_p, ρ w_p⟩ = 0`, every `w_p ⊗ e_l` lies in the kernel
  of `σ` (`kernel_diag_rel`), which gives `t_p² σ_{(1,p-1,l)} = t_{p-1}² σ_{(0,p,l)}` on the
  diagonal. With the swap symmetry `σ_{(a,i,l)} = σ_{(a,l,i)}`, the normalized diagonal
  `σ_{(a,i,l)} / (t_i² t_l²)` depends only on the weight `a + i + l`; call it `μ_{a+i+l} ≥ 0`
  (`s = 0, ..., 11`). The partial trace then gives `m_p = ∑_l t_l² μ_{p+l}` (`p = 0, ..., 6`),
  and the dual vector `c = (1847, -9049, 28091, -40617, 38380, -23121, 7925)` yields
  `-52 = ∑_p c_p m_p = ∑_s (∑_{p+l=s} c_p t_l²) μ_s ≥ 0`, because every coefficient of
  `q(z) x(z)` (`q = ∑ c_p z^p`, `x = ∑ t_l² z^l`) is positive (the least coefficient is `4823/16`).
  The final step is one call of `linarith` on these fixed linear relations.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace QubitPPTExtension

/-- Conjugation by the swap `F` of the two copies of `ℂⁿ`: `((1 ⊗ F) σ (1 ⊗ F))`. -/
def swapBB {n : Type*} (σ : Matrix ((Fin 2 × n) × n) ((Fin 2 × n) × n) ℂ) :
    Matrix ((Fin 2 × n) × n) ((Fin 2 × n) × n) ℂ :=
  of fun x y => σ ((x.1.1, x.2), x.1.2) ((y.1.1, y.2), y.1.2)

/-- The partial trace over the third factor of `ℂ² ⊗ ℂⁿ ⊗ ℂⁿ` (the copy `B'`). -/
def trThird {n : Type*} [Fintype n] (σ : Matrix ((Fin 2 × n) × n) ((Fin 2 × n) × n) ℂ) :
    Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  of fun s t => ∑ l, σ (s, l) (t, l)

/-- `ρ` on `ℂ² ⊗ ℂⁿ` has a `B`-symmetric extension: `σ ≥ 0` on `ℂ² ⊗ ℂⁿ ⊗ ℂⁿ`, invariant under
the swap of the two copies of `ℂⁿ`, with `tr_3 σ = ρ`. -/
def BSymExtendible {n : Type*} [Fintype n] (ρ : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Prop :=
  ∃ σ : Matrix ((Fin 2 × n) × n) ((Fin 2 × n) × n) ℂ,
    σ.PosSemidef ∧ swapBB σ = σ ∧ trThird σ = ρ

section TwoTerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-term real vector `α e_x - β e_y`. -/
def tv (x y : ι) (α β : ℝ) : ι → ℂ := Pi.single x (α : ℂ) - Pi.single y (β : ℂ)

/-- The quadratic form of `M` on the two-term real vector `α e_x - β e_y`. -/
theorem quad_two (M : Matrix ι ι ℂ) (x y : ι) (α β : ℝ) :
    star (tv x y α β) ⬝ᵥ (M *ᵥ tv x y α β) =
      (α : ℂ) ^ 2 * M x x - α * β * M x y - α * β * M y x + (β : ℂ) ^ 2 * M y y := by
  have hs : star (tv x y α β) = tv x y α β := by
    rw [tv, star_sub, ← Pi.single_star, ← Pi.single_star, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  rw [hs, tv]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct]
  simp only [mulVec, dotProduct_single]
  ring

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- If the quadratic form of `M ≥ 0` vanishes on `α e_x - β e_y` (`α, β` real), then
`β² M_yy = α² M_xx`. -/
theorem diag_rel (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (x y : ι) (α β : ℝ)
    (h0 : (α : ℂ) ^ 2 * M x x - α * β * M x y - α * β * M y x + (β : ℂ) ^ 2 * M y y = 0) :
    (β : ℂ) ^ 2 * M y y = (α : ℂ) ^ 2 * M x x := by
  have hv : M *ᵥ tv x y α β = 0 :=
    (hM.dotProduct_mulVec_zero_iff _).1 (by rw [quad_two M x y]; exact h0)
  have ex : M x x * α - M x y * β = 0 := by
    have := congrFun hv x
    simpa [tv, mulVec, dotProduct, Pi.single_apply, Finset.sum_sub_distrib,
      mul_sub] using this
  have ey : M y x * α - M y y * β = 0 := by
    have := congrFun hv y
    simpa [tv, mulVec, dotProduct, Pi.single_apply, Finset.sum_sub_distrib,
      mul_sub] using this
  have hyx : star (M x y) = M y x := hM.1.apply y x
  have hxx : star (M x x) = M x x := hM.1.apply x x
  have ex' : M x x * α - M y x * β = 0 := by
    have := congrArg star ex
    simpa [star_sub, star_mul', hyx, hxx, Complex.star_def, Complex.conj_ofReal] using this
  linear_combination (-(β : ℂ)) * ey - (α : ℂ) * ex'

end TwoTerm

set_option linter.unusedDecidableInType false in
/-- **Kernel transfer.** Let `σ ≥ 0` on `ℂ² ⊗ ℂⁿ ⊗ ℂⁿ`. If the quadratic form of `tr_3 σ` vanishes
on `α e_X - β e_Y`, then for every `l` the quadratic form of `σ` vanishes on
`(α e_X - β e_Y) ⊗ e_l`, hence `β² σ_{(Y,l),(Y,l)} = α² σ_{(X,l),(X,l)}`. -/
theorem kernel_diag_rel {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix ((Fin 2 × n) × n) ((Fin 2 × n) × n) ℂ) (hσ : σ.PosSemidef)
    (X Y : Fin 2 × n) (α β : ℝ)
    (h : (α : ℂ) ^ 2 * trThird σ X X - α * β * trThird σ X Y - α * β * trThird σ Y X
        + (β : ℂ) ^ 2 * trThird σ Y Y = 0) (l : n) :
    (β : ℂ) ^ 2 * σ (Y, l) (Y, l) = (α : ℂ) ^ 2 * σ (X, l) (X, l) := by
  set Q : n → ℂ := fun k => (α : ℂ) ^ 2 * σ (X, k) (X, k) - α * β * σ (X, k) (Y, k)
      - α * β * σ (Y, k) (X, k) + (β : ℂ) ^ 2 * σ (Y, k) (Y, k) with hQ
  have hnn : ∀ k, 0 ≤ Q k := fun k => by
    have := hσ.dotProduct_mulVec_nonneg (tv (X, k) (Y, k) α β)
    rwa [quad_two σ (X, k) (Y, k)] at this
  have hsum : ∑ k, Q k = 0 := by
    rw [← h]
    simp only [hQ, trThird, of_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).1 hsum l (Finset.mem_univ l)
  exact diag_rel σ hσ (X, l) (Y, l) α β hz

/-! ### The witness -/

/-- The filter `t = (1, 9/4, 19/6, 19/6, 9/4, 1)`. -/
def tR : Fin 6 → ℝ := ![1, 9 / 4, 19 / 6, 19 / 6, 9 / 4, 1]

@[simp] theorem tR_zero : tR 0 = 1 := rfl
@[simp] theorem tR_one : tR 1 = 9 / 4 := rfl
@[simp] theorem tR_two : tR 2 = 19 / 6 := rfl
@[simp] theorem tR_three : tR 3 = 19 / 6 := rfl
@[simp] theorem tR_four : tR 4 = 9 / 4 := rfl
@[simp] theorem tR_five : tR 5 = 1 := rfl

/-- The local filter `1 ⊗ T`, `T = diag(t)`. -/
def Tsix : Matrix (Fin 2 × Fin 6) (Fin 2 × Fin 6) ℂ := diagonal fun s => (tR s.2 : ℂ)

/-- `Δ`, written as the matrix `ℂ⁷ → ℂ² ⊗ ℂ⁶`, `Δ e_p = ∑_{a+i=p} e_a ⊗ e_i`. -/
def DeltaSix : Matrix (Fin 2 × Fin 6) (Fin 7) ℂ :=
  of fun s p => if s.1.1 + s.2.1 = p.1 then 1 else 0

/-- The unfiltered symmetric-class state `Δ Hsix Δᵀ`. -/
def Gsix : Matrix (Fin 2 × Fin 6) (Fin 2 × Fin 6) ℂ := DeltaSix * Hsix * DeltaSixᴴ

/-- The counterexample `ρ = (1 ⊗ T) Δ Hsix Δᵀ (1 ⊗ T)`. -/
def rhoSix : Matrix (Fin 2 × Fin 6) (Fin 2 × Fin 6) ℂ := Tsix * Gsix * Tsix

/-- The diagonal `(4, 2, 1, 1, 1, 1, 1)` indexed by naturals. -/
def mN (k : ℕ) : ℂ := if k = 0 then 4 else if k = 1 then 2 else 1

theorem mSix_eq (p : Fin 7) : mSix p = mN p.1 := by
  fin_cases p <;> simp [mSix, mN]

theorem Tsix_conjTranspose : Tsixᴴ = Tsix := by
  rw [Tsix, diagonal_conjTranspose]
  congr 1
  funext s
  simp [Complex.conj_ofReal]

theorem Gsix_apply (s t : Fin 2 × Fin 6) :
    Gsix s t = if s.1.1 + s.2.1 = t.1.1 + t.2.1 then mN (s.1.1 + s.2.1) else 0 := by
  have hs : s.1.1 + s.2.1 < 7 := by have := s.1.isLt; have := s.2.isLt; omega
  rw [Gsix, mul_apply, Finset.sum_eq_single ⟨s.1.1 + s.2.1, hs⟩]
  · simp only [mul_diagonal, Hsix, conjTranspose_apply, DeltaSix, of_apply, mSix_eq]
    by_cases h : s.1.1 + s.2.1 = t.1.1 + t.2.1
    · simp [h]
    · have h' : ¬ t.1.1 + t.2.1 = s.1.1 + s.2.1 := fun h'' => h h''.symm
      simp [h, h']
  · intro p _ hp
    simp only [mul_diagonal, Hsix, conjTranspose_apply, DeltaSix, of_apply]
    have : ¬ s.1.1 + s.2.1 = p.1 := fun h => hp (Fin.ext h.symm)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rhoSix_apply (s t : Fin 2 × Fin 6) :
    rhoSix s t = (tR s.2 : ℂ) * (tR t.2 : ℂ) * Gsix s t := by
  simp only [rhoSix, Tsix, diagonal_mul, mul_diagonal]
  ring

theorem rhoSix_posSemidef : rhoSix.PosSemidef := by
  have hG : Gsix.PosSemidef := hsix_posSemidef.mul_mul_conjTranspose_same DeltaSix
  have := hG.mul_mul_conjTranspose_same Tsix
  rwa [Tsix_conjTranspose] at this

theorem ptA_Gsix : ptA Gsix = pptMoment Hsix := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [ptA, pptMoment, of_apply, Gsix_apply, Hsix, diagonal_apply, mSix_eq]
  by_cases h : b.1 + i.1 = a.1 + j.1
  · have h' : (⟨i.1 + b.1, by omega⟩ : Fin 7) = ⟨j.1 + a.1, by omega⟩ := Fin.ext (by
      simp only; omega)
    rw [if_pos h, if_pos h']
    congr 1
    omega
  · have h' : (⟨i.1 + b.1, by omega⟩ : Fin 7) ≠ ⟨j.1 + a.1, by omega⟩ := fun h'' => h (by
      have := congrArg Fin.val h''; simp only at this; omega)
    rw [if_neg h, if_neg h']

theorem ptA_rhoSix : ptA rhoSix = Tsix * pptMoment Hsix * Tsix := by
  rw [← ptA_Gsix]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [ptA, rhoSix, Tsix, diagonal_mul, mul_diagonal]

theorem ptA_rhoSix_posSemidef : (ptA rhoSix).PosSemidef := by
  have := pptMoment_hsix_posSemidef.mul_mul_conjTranspose_same Tsix
  rwa [Tsix_conjTranspose, ← ptA_rhoSix] at this

/-! ### Non-extendibility -/

theorem rhoSix_not_bSymExtendible : ¬ BSymExtendible rhoSix := by
  rintro ⟨σ, hσ, hsw, htr⟩
  set D : Fin 2 → Fin 6 → Fin 6 → ℝ := fun a i l => (σ ((a, i), l) ((a, i), l)).re with hD
  have hN : ∀ a i l, 0 ≤ D a i l := fun a i l =>
    (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := ((a, i), l)))).1
  have hS : ∀ a i l, D a i l = D a l i := by
    intro a i l
    have := congrFun (congrFun hsw ((a, l), i)) ((a, l), i)
    simp only [swapBB, of_apply] at this
    simp only [hD, this]
  have hT : ∀ s : Fin 2 × Fin 6, ∑ l, D s.1 s.2 l = (rhoSix s s).re := by
    intro s
    rw [← htr]
    simp [trThird, hD, Complex.re_sum]
  have hK : ∀ p q l : Fin 6, q.1 = p.1 + 1 →
      tR q ^ 2 * D 1 p l = tR p ^ 2 * D 0 q l := by
    intro p q l hq
    have h := kernel_diag_rel σ hσ (0, q) (1, p) (tR p) (tR q) (by
      rw [htr]
      fin_cases p <;> fin_cases q <;> simp at hq <;>
        simp [rhoSix_apply, Gsix_apply, mN] <;> ring) l
    have := congrArg Complex.re h
    simpa [hD, ← Complex.ofReal_pow, Complex.re_ofReal_mul] using this
  -- the seven partial-trace equations
  have t0 := hT (0, 0)
  have t1 := hT (0, 1)
  have t2 := hT (0, 2)
  have t3 := hT (0, 3)
  have t4 := hT (0, 4)
  have t5 := hT (0, 5)
  have t6 := hT (1, 5)
  simp only [Fin.sum_univ_six, rhoSix_apply, Gsix_apply] at t0 t1 t2 t3 t4 t5 t6
  norm_num [mN] at t0 t1 t2 t3 t4 t5 t6
  have k00 := hK 0 1 0 (by decide)
  have k01 := hK 0 1 1 (by decide)
  have k02 := hK 0 1 2 (by decide)
  have k03 := hK 0 1 3 (by decide)
  have k04 := hK 0 1 4 (by decide)
  have k05 := hK 0 1 5 (by decide)
  have k10 := hK 1 2 0 (by decide)
  have k11 := hK 1 2 1 (by decide)
  have k12 := hK 1 2 2 (by decide)
  have k13 := hK 1 2 3 (by decide)
  have k14 := hK 1 2 4 (by decide)
  have k15 := hK 1 2 5 (by decide)
  have k20 := hK 2 3 0 (by decide)
  have k21 := hK 2 3 1 (by decide)
  have k22 := hK 2 3 2 (by decide)
  have k23 := hK 2 3 3 (by decide)
  have k24 := hK 2 3 4 (by decide)
  have k25 := hK 2 3 5 (by decide)
  have k30 := hK 3 4 0 (by decide)
  have k31 := hK 3 4 1 (by decide)
  have k32 := hK 3 4 2 (by decide)
  have k33 := hK 3 4 3 (by decide)
  have k34 := hK 3 4 4 (by decide)
  have k35 := hK 3 4 5 (by decide)
  have k40 := hK 4 5 0 (by decide)
  have k41 := hK 4 5 1 (by decide)
  have k42 := hK 4 5 2 (by decide)
  have k43 := hK 4 5 3 (by decide)
  have k44 := hK 4 5 4 (by decide)
  have k45 := hK 4 5 5 (by decide)
  norm_num at k00 k01 k02 k03 k04 k05
  norm_num at k10 k11 k12 k13 k14 k15
  norm_num at k20 k21 k22 k23 k24 k25
  norm_num at k30 k31 k32 k33 k34 k35
  norm_num at k40 k41 k42 k43 k44 k45
  linarith [k00, k01, k02, k03, k04, k05, k10, k11, k12, k13, k14, k15, k20, k21, k22, k23, k24,
    k25, k30, k31, k32, k33, k34, k35, k40, k41, k42, k43, k44, k45, hS 0 0 1, hS 0 0 2, hS 0 0 3,
    hS 0 0 4, hS 0 0 5, hS 0 1 2, hS 0 1 3, hS 0 1 4, hS 0 1 5, hS 0 2 3, hS 0 2 4, hS 0 2 5,
    hS 0 3 4, hS 0 3 5, hS 0 4 5, hS 1 0 1, hS 1 0 2, hS 1 0 3, hS 1 0 4, hS 1 0 5, hS 1 1 2,
    hS 1 1 3, hS 1 1 4, hS 1 1 5, hS 1 2 3, hS 1 2 4, hS 1 2 5, hS 1 3 4, hS 1 3 5, hS 1 4 5,
    hN 0 0 0, hN 0 0 1, hN 0 0 2, hN 0 0 3, hN 0 0 4, hN 0 0 5, hN 0 1 0, hN 0 1 1, hN 0 1 2,
    hN 0 1 3, hN 0 1 4, hN 0 1 5, hN 0 2 0, hN 0 2 1, hN 0 2 2, hN 0 2 3, hN 0 2 4, hN 0 2 5,
    hN 0 3 0, hN 0 3 1, hN 0 3 2, hN 0 3 3, hN 0 3 4, hN 0 3 5, hN 0 4 0, hN 0 4 1, hN 0 4 2,
    hN 0 4 3, hN 0 4 4, hN 0 4 5, hN 0 5 0, hN 0 5 1, hN 0 5 2, hN 0 5 3, hN 0 5 4, hN 0 5 5,
    hN 1 0 0, hN 1 0 1, hN 1 0 2, hN 1 0 3, hN 1 0 4, hN 1 0 5, hN 1 1 0, hN 1 1 1, hN 1 1 2,
    hN 1 1 3, hN 1 1 4, hN 1 1 5, hN 1 2 0, hN 1 2 1, hN 1 2 2, hN 1 2 3, hN 1 2 4, hN 1 2 5,
    hN 1 3 0, hN 1 3 1, hN 1 3 2, hN 1 3 3, hN 1 3 4, hN 1 3 5, hN 1 4 0, hN 1 4 1, hN 1 4 2,
    hN 1 4 3, hN 1 4 4, hN 1 4 5, hN 1 5 0, hN 1 5 1, hN 1 5 2, hN 1 5 3, hN 1 5 4, hN 1 5 5]

/-- **No symmetric extension for `n = 6`.** There is a state `ρ` on `ℂ² ⊗ ℂ⁶` with
`ρ ≥ 0` and `ρ^{T_A} ≥ 0` that has no `B`-symmetric extension: no `σ ≥ 0` on
`ℂ² ⊗ ℂ⁶ ⊗ ℂ⁶` with `(1 ⊗ F) σ (1 ⊗ F) = σ` and `tr_3 σ = ρ`. -/
theorem exists_ppt_not_bSymExtendible_six :
    ∃ ρ : Matrix (Fin 2 × Fin 6) (Fin 2 × Fin 6) ℂ, ρ.PosSemidef ∧ (ptA ρ).PosSemidef ∧
      ¬ ∃ σ : Matrix ((Fin 2 × Fin 6) × Fin 6) ((Fin 2 × Fin 6) × Fin 6) ℂ,
        σ.PosSemidef ∧ swapBB σ = σ ∧ trThird σ = ρ :=
  ⟨rhoSix, rhoSix_posSemidef, ptA_rhoSix_posSemidef, rhoSix_not_bSymExtendible⟩


/-! ### The dual vector (remark "the dual vector" of the note; not used by `main`) -/

/-- The dual vector `c = (1847, -9049, 28091, -40617, 38380, -23121, 7925)`. -/
def dualC : Fin 7 → ℚ := ![1847, -9049, 28091, -40617, 38380, -23121, 7925]

/-- The diagonal `m = (4, 2, 1, 1, 1, 1, 1)` of `Hsix` over `ℚ`. -/
def mQ : Fin 7 → ℚ := ![4, 2, 1, 1, 1, 1, 1]

/-- The diagonal `t = (1, 9/4, 19/6, 19/6, 9/4, 1)` of `Tsix` over `ℚ`. -/
def tQ : Fin 6 → ℚ := ![1, 9 / 4, 19 / 6, 19 / 6, 9 / 4, 1]

/-- The coefficient of `z^s` in `q(z) x(z)`, `q = ∑_p c_p z^p`, `x = ∑_l t_l² z^l`. -/
def dualCoeff (s : Fin 12) : ℚ :=
  ∑ p : Fin 7, ∑ l : Fin 6, if p.val + l.val = s.val then dualC p * tQ l ^ 2 else 0

/-- `mQ` is the diagonal `mSix` of `Hsix`. -/
theorem mQ_cast (p : Fin 7) : ((mQ p : ℚ) : ℂ) = mSix p := by
  fin_cases p <;> simp [mQ, mSix]

/-- `tQ` is the diagonal `tR` of `Tsix`. -/
theorem tQ_cast (l : Fin 6) : ((tQ l : ℚ) : ℝ) = tR l := by
  fin_cases l <;> norm_num [tQ, tR]

/-- **The dual vector certificate** (a fixed instance in exact rational arithmetic):
`∑_p c_p m_p = -52`, every coefficient of `q(z) x(z)` is at least `4823/16`, and the coefficient of
`z` equals `4823/16`. -/
theorem dualVector_certificate :
    (∑ p : Fin 7, dualC p * mQ p = -52) ∧ (∀ s : Fin 12, 4823 / 16 ≤ dualCoeff s) ∧
      dualCoeff 1 = 4823 / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ, dualC, mQ]
    norm_num
  · intro s
    fin_cases s <;> simp [dualCoeff, Fin.sum_univ_succ, dualC, tQ] <;> norm_num
  · simp [dualCoeff, Fin.sum_univ_succ, dualC, tQ]
    norm_num

end QubitPPTExtension

end
