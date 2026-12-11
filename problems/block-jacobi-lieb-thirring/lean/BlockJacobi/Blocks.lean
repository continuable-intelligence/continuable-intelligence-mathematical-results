import BlockJacobi.Core
import BlockJacobi.Statement

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Blocks

The splitting `A = C + Y Z*` of one matrix into a contraction and a product with
`tr Y Y* = tr Z Z* = tr (|A| - 1)₊`, and the reduction of a block Jacobi matrix to
`BlockJacobi.core`.
-/

namespace BlockJacobi

open Finset Matrix
open scoped ComplexOrder

/-! ## One block -/

section One

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The sum of the squares of the entries. -/
noncomputable def frob (M : Matrix ι κ ℂ) : ℝ := ∑ r, ∑ i, ‖M i r‖ ^ 2

theorem frob_eq (M : Matrix ι κ ℂ) : frob M = ((Mᴴ * M).trace).re := by
  rw [frob, Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem frob_conjTranspose (M : Matrix ι κ ℂ) : frob Mᴴ = frob M := by
  rw [frob, frob, sum_comm]
  simp

theorem norm_act_le_of_posSemidef {C : Matrix ι ι ℂ} (h : (1 - Cᴴ * C).PosSemidef)
    (x : EuclideanSpace ℂ ι) : ‖act C x‖ ≤ ‖x‖ := by
  have h1 := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x.ofLp)).1
  rw [← inner_eq, sub_act, one_act, inner_sub_right, Complex.sub_re, ← act_act, inner_act,
    conjTranspose_conjTranspose] at h1
  have e1 : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have e2 : (inner ℂ (act C x) (act C x)).re = ‖act C x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (act C x)
  rw [e1, e2] at h1
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem norm_act_conjTranspose_le {C : Matrix ι ι ℂ} (h : ∀ x, ‖act C x‖ ≤ ‖x‖)
    (x : EuclideanSpace ℂ ι) : ‖act Cᴴ x‖ ≤ ‖x‖ := by
  have h1 : ‖act Cᴴ x‖ ^ 2 ≤ ‖x‖ * ‖act Cᴴ x‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (act Cᴴ x), inner_act', conjTranspose_conjTranspose]
    exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))
  rcases (norm_nonneg (act Cᴴ x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg x
  · nlinarith

/-- `A = C + Y Z*`, `C` a contraction. -/
theorem exists_split {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    ∃ C Y Z : Matrix (Fin q) (Fin q) ℂ, A = C + Y * Zᴴ ∧ (∀ x, ‖act C x‖ ≤ ‖x‖) ∧
      frob Y = excess A ∧ frob Z = excess A := by
  set hH := isHermitian_conjTranspose_mul_self A with hHdef
  have hl : ∀ i, 0 ≤ hH.eigenvalues i :=
    fun i => (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  set V : Matrix (Fin q) (Fin q) ℂ := (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) with hV
  have hVV : Vᴴ * V = 1 := unitary_mul hH
  have hVV' : V * Vᴴ = 1 := unitary_mul' hH
  set l := hH.eigenvalues with hldef
  let s : Fin q → ℝ := fun i => √(l i)
  have hs : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hs2 : ∀ i, s i ^ 2 = l i := fun i => Real.sq_sqrt (hl i)
  let g : Fin q → ℝ := fun i => if s i ≤ 1 then 0 else 1 - (s i)⁻¹
  have hg : ∀ i, 0 ≤ g i := by
    intro i
    simp only [g]
    split_ifs with h
    · exact le_rfl
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hsg : ∀ i, s i * g i = max (s i - 1) 0 := by
    intro i
    simp only [g]
    split_ifs with h
    · rw [mul_zero, max_eq_right (by linarith)]
    · rw [max_eq_left (by linarith)]
      have : s i ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
      field_simp
  have hf : ∀ i, (1 - g i) ^ 2 * l i ≤ 1 := by
    intro i
    rw [← hs2]
    have h1 : 0 ≤ (1 - g i) * s i := by
      have : (1 - g i) * s i = s i - max (s i - 1) 0 := by rw [← hsg]; ring
      rw [this]
      rcases le_total (s i - 1) 0 with h | h
      · rw [max_eq_right h]; linarith [hs i]
      · rw [max_eq_left h]; linarith
    have h2 : (1 - g i) * s i ≤ 1 := by
      have : (1 - g i) * s i = s i - max (s i - 1) 0 := by rw [← hsg]; ring
      rw [this]
      linarith [le_max_left (s i - 1) 0]
    rw [← mul_pow]
    exact pow_le_one₀ h1 h2
  have hA : Aᴴ * A = V * diagonal (fun i => (l i : ℂ)) * Vᴴ := spectral hH
  have hX : (A * V)ᴴ * (A * V) = diagonal (fun i => (l i : ℂ)) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.mul_assoc,
      Matrix.mul_assoc, hVV, Matrix.mul_one, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  let D : (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℂ := fun d => diagonal fun i => (d i : ℂ)
  have hDD : ∀ d e, D d * D e = D fun i => d i * e i := by
    intro d e
    simp [D, diagonal_mul_diagonal]
  have hDH : ∀ d, (D d)ᴴ = D d := by
    intro d
    simp only [D, diagonal_conjTranspose]
    congr 1
    ext i
    exact Complex.conj_ofReal _
  have htr : ∀ d, ((D d).trace).re = ∑ i, d i := by
    intro d
    simp [D, trace_diagonal]
  refine ⟨A * V * D (fun i => 1 - g i) * Vᴴ, A * V * D (fun i => √(g i / s i)),
    V * D (fun i => √(s i * g i)), ?_, ?_, ?_, ?_⟩
  · have e1 : A * V * D (fun i => √(g i / s i)) * (V * D fun i => √(s i * g i))ᴴ =
        A * V * D g * Vᴴ := by
      rw [conjTranspose_mul, hDH, ← Matrix.mul_assoc, Matrix.mul_assoc (A * V), hDD]
      congr 3
      ext i
      rw [← Real.sqrt_mul (div_nonneg (hg i) (hs i))]
      rcases eq_or_ne (s i) 0 with h0 | h0
      · have : g i = 0 := by simp only [g]; rw [if_pos (by rw [h0]; norm_num)]
        simp [this]
      · rw [show g i / s i * (s i * g i) = g i ^ 2 by field_simp, Real.sqrt_sq (hg i)]
    have e2 : D (fun i => 1 - g i) + D g = 1 := by
      simp only [D, diagonal_add]
      rw [← diagonal_one]
      congr 1
      ext i
      push_cast
      ring
    rw [e1, ← Matrix.add_mul, ← Matrix.mul_add, e2, Matrix.mul_one, Matrix.mul_assoc, hVV',
      Matrix.mul_one]
  · refine norm_act_le_of_posSemidef ?_
    have e1 : (A * V * D (fun i => 1 - g i) * Vᴴ)ᴴ * (A * V * D (fun i => 1 - g i) * Vᴴ) =
        V * D (fun i => (1 - g i) ^ 2 * l i) * Vᴴ := by
      have e2 : (A * V * D (fun i => 1 - g i) * Vᴴ)ᴴ * (A * V * D (fun i => 1 - g i) * Vᴴ) =
          V * (D (fun i => 1 - g i) * ((A * V)ᴴ * (A * V)) * D (fun i => 1 - g i)) * Vᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDH, Matrix.mul_assoc]
      rw [e2, hX, show (diagonal fun i => (l i : ℂ)) = D l from rfl, hDD, hDD]
      congr 3
      ext i
      ring
    have e3 : 1 - V * D (fun i => (1 - g i) ^ 2 * l i) * Vᴴ =
        V * D (fun i => 1 - (1 - g i) ^ 2 * l i) * Vᴴ := by
      have e4 : D (fun i => 1 - (1 - g i) ^ 2 * l i) = 1 - D (fun i => (1 - g i) ^ 2 * l i) := by
        simp only [D]
        rw [← diagonal_one, diagonal_sub]
        congr 1
        ext i
        push_cast
        ring
      rw [e4, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hVV']
    rw [e1, e3]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same V
    rw [Pi.zero_apply, Complex.zero_le_real]
    linarith [hf i]
  · rw [frob_eq]
    have e1 : (A * V * D fun i => √(g i / s i))ᴴ * (A * V * D fun i => √(g i / s i)) =
        D fun i => s i * g i := by
      rw [conjTranspose_mul, hDH, Matrix.mul_assoc, ← Matrix.mul_assoc (A * V)ᴴ, hX,
        show (diagonal fun i => (l i : ℂ)) = D l from rfl, hDD, hDD]
      congr 1
      ext i
      rw [mul_left_comm, Real.mul_self_sqrt (div_nonneg (hg i) (hs i)), ← hs2]
      rcases eq_or_ne (s i) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [e1, htr, excess]
    exact sum_congr rfl fun i _ => hsg i
  · rw [frob_eq]
    have e1 : (V * D fun i => √(s i * g i))ᴴ * (V * D fun i => √(s i * g i)) =
        D fun i => s i * g i := by
      rw [conjTranspose_mul, hDH, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV, Matrix.one_mul, hDD]
      congr 1
      ext i
      rw [Real.mul_self_sqrt (mul_nonneg (hs i) (hg i))]
    rw [e1, htr, excess]
    exact sum_congr rfl fun i _ => hsg i

/-- `K K* ≥ ε B`, for any `d ≥ ε λ`, `d ≥ 0`. -/
theorem exists_root {q : ℕ} {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) (ε : ℝ)
    (d : Fin q → ℝ) (h0 : ∀ i, 0 ≤ d i) (hd : ∀ i, ε * hB.eigenvalues i ≤ d i) :
    ∃ K : Matrix (Fin q) (Fin q) ℂ, (K * Kᴴ - (ε : ℂ) • B).PosSemidef ∧ frob K = ∑ i, d i := by
  set V : Matrix (Fin q) (Fin q) ℂ := (hB.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) with hV
  have hVV : Vᴴ * V = 1 := unitary_mul hB
  let D : (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℂ := fun d => diagonal fun i => (d i : ℂ)
  have hDD : ∀ d e, D d * D e = D fun i => d i * e i := by
    intro d e
    simp [D, diagonal_mul_diagonal]
  have hDH : ∀ d, (D d)ᴴ = D d := by
    intro d
    simp only [D, diagonal_conjTranspose]
    congr 1
    ext i
    exact Complex.conj_ofReal _
  have hsq : (D (fun i => √(d i)) * D fun i => √(d i)) = D d := by
    rw [hDD]
    congr 1
    ext i
    exact Real.mul_self_sqrt (h0 i)
  refine ⟨V * D (fun i => √(d i)), ?_, ?_⟩
  · have e : V * D (fun i => √(d i)) * (V * D (fun i => √(d i)))ᴴ - (ε : ℂ) • B =
        V * D (fun i => d i - ε * hB.eigenvalues i) * Vᴴ := by
      have e1 : (ε : ℂ) • B = V * D (fun i => ε * hB.eigenvalues i) * Vᴴ := by
        conv_lhs => rw [spectral hB]
        rw [← hV, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij]
      have e2 : D (fun i => d i - ε * hB.eigenvalues i) =
          D d - D (fun i => ε * hB.eigenvalues i) := by
        simp only [D, diagonal_sub]
        congr 1
        ext i
        push_cast
        ring
      rw [e1, e2, conjTranspose_mul, hDH, ← Matrix.mul_assoc, Matrix.mul_assoc V, hsq,
        Matrix.mul_sub, Matrix.sub_mul]
    rw [e]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same V
    rw [Pi.zero_apply, Complex.zero_le_real]
    linarith [hd i]
  · rw [frob_eq, conjTranspose_mul, hDH, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV,
      Matrix.one_mul, hsq]
    simp [D, trace_diagonal]

end One

/-! ## Block vectors -/

section Vectors

variable {N q : ℕ}

/-- The block number `n` of a vector, zero for `n ≥ N`. -/
noncomputable def blk (x : EuclideanSpace ℂ (Fin N × Fin q)) (n : ℕ) : EuclideanSpace ℂ (Fin q) :=
  WithLp.toLp 2 fun a => if h : n < N then x.ofLp (⟨n, h⟩, a) else 0

theorem blk_of_le (x : EuclideanSpace ℂ (Fin N × Fin q)) {n : ℕ} (h : N ≤ n) : blk x n = 0 := by
  ext a
  simp [blk, not_lt.mpr h]

theorem inner_blk (x y : EuclideanSpace ℂ (Fin N × Fin q)) :
    inner ℂ x y = ∑ n ∈ range N, inner ℂ (blk x n) (blk y n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => inner ℂ (blk x n) (blk y n)), PiLp.inner_apply,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun a _ => ?_
  simp [blk]

theorem norm_blk (x : EuclideanSpace ℂ (Fin N × Fin q)) :
    ‖x‖ ^ 2 = ∑ n ∈ range N, ‖blk x n‖ ^ 2 := by
  have e1 : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [← e1, inner_blk, Complex.re_sum]
  exact sum_congr rfl fun n _ => inner_self_eq_norm_sq (𝕜 := ℂ) (blk x n)

/-- The block diagonal matrix. -/
def dg (N : ℕ) (X : ℕ → Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin N × Fin q) (Fin N × Fin q) ℂ :=
  of fun i j => if (j.1 : ℕ) = i.1 then X i.1 i.2 j.2 else 0

/-- The block superdiagonal matrix. -/
def up (N : ℕ) (X : ℕ → Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin N × Fin q) (Fin N × Fin q) ℂ :=
  of fun i j => if (j.1 : ℕ) = i.1 + 1 then X i.1 i.2 j.2 else 0

theorem blk_dg (X : ℕ → Matrix (Fin q) (Fin q) ℂ) (x : EuclideanSpace ℂ (Fin N × Fin q)) {n : ℕ}
    (hn : n < N) : blk (act (dg N X) x) n = act (X n) (blk x n) := by
  ext a
  simp only [blk, act, dif_pos hn, mulVec, dotProduct, dg, of_apply, Fintype.sum_prod_type]
  rw [sum_eq_single ⟨n, hn⟩]
  · simp
  · intro m _ hm
    have : (m : ℕ) ≠ n := fun h => hm (Fin.ext h)
    simp [this]
  · simp

theorem blk_up (X : ℕ → Matrix (Fin q) (Fin q) ℂ) (x : EuclideanSpace ℂ (Fin N × Fin q)) {n : ℕ}
    (hn : n < N) : blk (act (up N X) x) n = act (X n) (blk x (n + 1)) := by
  ext a
  simp only [blk, act, dif_pos hn, mulVec, dotProduct, up, of_apply, Fintype.sum_prod_type]
  by_cases h1 : n + 1 < N
  · rw [sum_eq_single ⟨n + 1, h1⟩]
    · simp [h1]
    · intro m _ hm
      have : (m : ℕ) ≠ n + 1 := fun h => hm (Fin.ext h)
      simp [this]
    · simp
  · rw [sum_eq_zero]
    · simp [h1]
    · intro m _
      have : (m : ℕ) ≠ n + 1 := by omega
      simp [this]

theorem dg_conjTranspose (X : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    (dg N X)ᴴ = dg N fun n => (X n)ᴴ := by
  ext i j
  simp only [dg, conjTranspose_apply, of_apply]
  by_cases h : (j.1 : ℕ) = i.1
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem jacobi_eq (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    jacobi N A B = dg N B + (up N A + (up N A)ᴴ) := by
  ext i j
  simp only [jacobi, dg, up, Matrix.add_apply, conjTranspose_apply, of_apply]
  by_cases h1 : (j.1 : ℕ) = i.1
  · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega)]
    simp
  · by_cases h2 : (j.1 : ℕ) = i.1 + 1
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg (by omega)]
      simp
    · by_cases h3 : (i.1 : ℕ) = j.1 + 1
      · rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1, if_neg h2, if_pos h3]
        simp
      · simp [h1, h2, h3]

theorem form_jacobi (A B : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (x : EuclideanSpace ℂ (Fin N × Fin q)) :
    (inner ℂ x (act (jacobi N A B) x)).re =
      ∑ n ∈ range N, ((inner ℂ (blk x n) (act (B n) (blk x n))).re +
        2 * (inner ℂ (blk x n) (act (A n) (blk x (n + 1)))).re) := by
  have h : (inner ℂ x (act (up N A)ᴴ x)).re = (inner ℂ x (act (up N A) x)).re := by
    rw [inner_act, conjTranspose_conjTranspose]
    exact inner_re_symm (𝕜 := ℂ) _ _
  rw [jacobi_eq, add_act, add_act, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    h, inner_blk, inner_blk, Complex.re_sum, Complex.re_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [blk_dg B x (mem_range.mp hn), blk_up A x (mem_range.mp hn)]
  ring

theorem norm_up_le {C : ℕ → Matrix (Fin q) (Fin q) ℂ} (hC : ∀ n x, ‖act (C n) x‖ ≤ ‖x‖)
    (x : EuclideanSpace ℂ (Fin N × Fin q)) : ‖act (up N C) x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_blk, norm_blk x]
  have h1 : ∑ n ∈ range N, ‖blk (act (up N C) x) n‖ ^ 2 ≤ ∑ n ∈ range N, ‖blk x (n + 1)‖ ^ 2 := by
    refine sum_le_sum fun n hn => ?_
    rw [blk_up C x (mem_range.mp hn)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC n _) 2
  refine h1.trans ?_
  have h2 := sum_range_succ' (fun n => ‖blk x n‖ ^ 2) N
  have h3 := sum_range_succ (fun n => ‖blk x n‖ ^ 2) N
  rw [blk_of_le x le_rfl] at h3
  have h4 : (0 : ℝ) ≤ ‖blk x 0‖ ^ 2 := by positivity
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  linarith

theorem frob_dg (X : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    frob (dg N X) = ∑ n ∈ range N, frob (X n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => frob (X n))]
  simp only [frob, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single n]
  · simp [dg]
  · intro m _ hm
    have : (n : ℕ) ≠ m := fun h => hm (Fin.ext h.symm)
    simp [dg, this]
  · simp

theorem frob_up (X : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    frob (up N X) = ∑ n ∈ range (N - 1), frob (X n) := by
  have key : frob (up N X) = ∑ n ∈ range N, if n + 1 < N then frob (X n) else 0 := by
    rw [← frob_conjTranspose,
      ← Fin.sum_univ_eq_sum_range (fun n => if n + 1 < N then frob (X n) else 0)]
    simp only [← frob_conjTranspose (X _)]
    simp only [frob, Fintype.sum_prod_type]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : (n : ℕ) + 1 < N
    · rw [if_pos h]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single ⟨n + 1, h⟩]
      · simp [up]
      · intro m _ hm
        have : (m : ℕ) ≠ n + 1 := fun h => hm (Fin.ext h)
        simp [up, this]
      · simp
    · rw [if_neg h]
      refine sum_eq_zero fun a _ => sum_eq_zero fun m _ => ?_
      have : (m : ℕ) ≠ n + 1 := by omega
      simp [up, this]
  rw [key, ← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_range]
  omega

/-! ## The reduction -/

/-- The inequality above `2`, for vectors `f α` on which the form of the block Jacobi matrix is
large; `K n * (K n)ᴴ ≥ B n`. -/
theorem block_core {A B K : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hK : ∀ n, (K n * (K n)ᴴ - B n).PosSemidef) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (E : σ → ℝ) (hE : ∀ i, 2 < E i)
    (f : (σ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N × Fin q)) (hf0 : ∀ α, α ≠ 0 → f α ≠ 0)
    (hf : ∀ α : σ → ℂ, ∀ a, (∀ i, α i ≠ 0 → E a ≤ E i) →
      E a * ‖f α‖ ^ 2 ≤ (inner ℂ (f α) (act (jacobi N A B) (f α))).re) :
    ∑ i, √(E i ^ 2 - 4) ≤
      ∑ n ∈ range N, frob (K n) + 2 * ∑ n ∈ range (N - 1), excess (A n) := by
  choose C Y Z hA hC hY hZ using fun n => exists_split (A n)
  let Y' : ℕ → Matrix (Fin q) (Fin q) ℂ := fun n => if n + 1 < N then Y n else 0
  let Z' : ℕ → Matrix (Fin q) (Fin q) ℂ := fun n => (Z n)ᴴ
  let W : Matrix (Fin N × Fin q) ((Fin N × Fin q) ⊕ ((Fin N × Fin q) ⊕ (Fin N × Fin q))) ℂ :=
    fromCols (dg N K) (fromCols (dg N Y') (up N Z')ᴴ)
  let ℓ : Fin N × Fin q → ℕ := fun i => i.1
  let ℓ' : (Fin N × Fin q) ⊕ ((Fin N × Fin q) ⊕ (Fin N × Fin q)) → ℕ :=
    Sum.elim (fun i => i.1) (Sum.elim (fun i => i.1) (fun i => i.1 + 1))
  have hW : ∀ i r, W i r ≠ 0 → ℓ i = ℓ' r := by
    rintro i (r | r | r) h
    · simp only [W, fromCols_apply_inl, dg, of_apply] at h
      by_contra h'
      exact h (if_neg fun e => h' e.symm)
    · simp only [W, fromCols_apply_inr, fromCols_apply_inl, dg, of_apply] at h
      by_contra h'
      exact h (if_neg fun e => h' e.symm)
    · simp only [W, fromCols_apply_inr, up, conjTranspose_apply, of_apply] at h
      by_contra h'
      exact h ((congrArg star (if_neg h')).trans (star_zero ℂ))
  have hn' : ∀ r, ℓ' r < N + 1 := by
    rintro (r | r | r)
    · exact r.1.2.trans (Nat.lt_succ_self N)
    · exact r.1.2.trans (Nat.lt_succ_self N)
    · exact Nat.succ_lt_succ r.1.2
  have hS : ∀ i j, up N C i j ≠ 0 → ℓ j = ℓ i + 1 := by
    intro i j h
    by_contra h'
    exact h (if_neg h')
  have hfrob : ∑ r, ∑ i, ‖W i r‖ ^ 2 =
      ∑ n ∈ range N, frob (K n) + 2 * ∑ n ∈ range (N - 1), excess (A n) := by
    have e1 : ∑ r, ∑ i, ‖W i r‖ ^ 2 = frob (dg N K) + (frob (dg N Y') + frob (up N Z')ᴴ) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      rfl
    have e2 : ∑ n ∈ range N, frob (Y' n) = ∑ n ∈ range (N - 1), excess (A n) := by
      have : ∀ n, frob (Y' n) = if n + 1 < N then excess (A n) else 0 := by
        intro n
        by_cases h : n + 1 < N
        · simp only [Y', if_pos h, hY]
        · simp [Y', if_neg h, frob]
      rw [sum_congr rfl fun n _ => this n, ← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      omega
    have e3 : ∑ n ∈ range (N - 1), frob (Z' n) = ∑ n ∈ range (N - 1), excess (A n) :=
      sum_congr rfl fun n _ => by rw [frob_conjTranspose, hZ]
    rw [e1, frob_conjTranspose, frob_dg, frob_dg, frob_up, e2, e3]
    ring
  rw [← hfrob]
  refine core hS (n := N) (fun i => i.1.2) (norm_act_conjTranspose_le (norm_up_le hC)) hW hn' E hE
    f hf0 fun α a hα => (hf α a hα).trans ?_
  set x := f α
  have hWx : ‖act Wᴴ x‖ ^ 2 = ‖act (dg N fun n => (K n)ᴴ) x‖ ^ 2 +
      (‖act (dg N fun n => (Y' n)ᴴ) x‖ ^ 2 + ‖act (up N Z') x‖ ^ 2) := by
    rw [← dg_conjTranspose, ← dg_conjTranspose]
    conv_rhs => rw [← conjTranspose_conjTranspose (up N Z')]
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hSx : (inner ℂ (act (up N C)ᴴ x) x).re =
      ∑ n ∈ range N, (inner ℂ (blk x n) (act (C n) (blk x (n + 1)))).re := by
    rw [← inner_act, inner_blk, Complex.re_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [blk_up C x (mem_range.mp hn)]
  rw [form_jacobi, hWx, hSx, norm_blk, norm_blk (act (dg N fun n => (Y' n)ᴴ) x),
    norm_blk (act (up N Z') x), mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn := mem_range.mp hn
  rw [blk_dg _ x hn, blk_dg _ x hn, blk_up _ x hn]
  set u := blk x n
  have hB : (inner ℂ u (act (B n) u)).re ≤ ‖act (K n)ᴴ u‖ ^ 2 := by
    have h1 := (Complex.nonneg_iff.mp ((hK n).dotProduct_mulVec_nonneg u.ofLp)).1
    rw [← inner_eq, sub_act, inner_sub_right, Complex.sub_re, ← act_act, inner_act] at h1
    have e2 : (inner ℂ (act (K n)ᴴ u) (act (K n)ᴴ u)).re = ‖act (K n)ᴴ u‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    linarith
  have hoff : 2 * (inner ℂ u (act (A n) (blk x (n + 1)))).re ≤
      2 * (inner ℂ u (act (C n) (blk x (n + 1)))).re +
        (‖act (Y' n)ᴴ u‖ ^ 2 + ‖act (Z' n) (blk x (n + 1))‖ ^ 2) := by
    by_cases h : n + 1 < N
    · have e1 : Y' n = Y n := if_pos h
      rw [e1]
      conv_lhs => rw [hA n]
      rw [add_act, inner_add_right, Complex.add_re, ← act_act, inner_act (Y n)]
      have e2 := (Complex.re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) (act (Y n)ᴴ u) (act (Z n)ᴴ (blk x (n + 1))))
      have e3 := two_mul_le_add_sq ‖act (Y n)ᴴ u‖ ‖act (Z n)ᴴ (blk x (n + 1))‖
      simp only [Z']
      nlinarith
    · rw [blk_of_le x (by omega)]
      have e0 : ∀ M : Matrix (Fin q) (Fin q) ℂ, act M (0 : EuclideanSpace ℂ (Fin q)) = 0 := by
        intro M; ext; simp [act]
      simp only [e0, inner_zero_right, Complex.zero_re, mul_zero, zero_add]
      positivity
  linarith

end Vectors

end BlockJacobi
