import BlockJacobi.Blocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Finite block Jacobi matrices
-/

namespace BlockJacobi

open Finset Matrix
open scoped ComplexOrder

variable {N q : ℕ}

theorem excess_neg (A : Matrix (Fin q) (Fin q) ℂ) : excess (-A) = excess A := by
  have key : ∀ (M M' : Matrix (Fin q) (Fin q) ℂ) (hM : M.IsHermitian) (hM' : M'.IsHermitian),
      M = M' → hM.eigenvalues = hM'.eigenvalues := by
    rintro M M' hM hM' rfl
    rfl
  simp only [excess]
  rw [key _ _ (isHermitian_conjTranspose_mul_self (-A)) (isHermitian_conjTranspose_mul_self A)
    (by simp)]

theorem exists_pos {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) :
    ∃ K : Matrix (Fin q) (Fin q) ℂ, (K * Kᴴ - B).PosSemidef ∧ frob K = tracePos hB := by
  obtain ⟨K, h1, h2⟩ := exists_root hB 1 (fun i => max (hB.eigenvalues i) 0)
    (fun i => le_max_right _ _) (fun i => by rw [one_mul]; exact le_max_left _ _)
  exact ⟨K, by simpa using h1, h2⟩

theorem exists_neg {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) :
    ∃ K : Matrix (Fin q) (Fin q) ℂ, (K * Kᴴ - -B).PosSemidef ∧ frob K = traceNeg hB := by
  obtain ⟨K, h1, h2⟩ := exists_root hB (-1) (fun i => max (-hB.eigenvalues i) 0)
    (fun i => le_max_right _ _) (fun i => by rw [neg_one_mul]; exact le_max_left _ _)
  exact ⟨K, by simpa using h1, h2⟩

theorem pos_add_neg {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) :
    tracePos hB + traceNeg hB = traceAbs hB := by
  rw [tracePos, traceNeg, traceAbs, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (hB.eigenvalues i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

theorem excess_nonneg (A : Matrix (Fin q) (Fin q) ℂ) : 0 ≤ excess A :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem tracePos_nonneg {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) : 0 ≤ tracePos hB :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem traceNeg_nonneg {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) : 0 ≤ traceNeg hB :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem jacobi_neg (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    jacobi N (fun n => -A n) (fun n => -B n) = -jacobi N A B := by
  ext i j
  simp only [jacobi, of_apply, Matrix.neg_apply, conjTranspose_neg]
  split_ifs <;> simp

/-- The inequality above `2` for an orthonormal family of eigenvectors. -/
theorem finite_upper {A B K : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hK : ∀ n, (K n * (K n)ᴴ - B n).PosSemidef) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (E : σ → ℝ) (hE : ∀ i, 2 < E i) (u : σ → EuclideanSpace ℂ (Fin N × Fin q))
    (hu : Orthonormal ℂ u) (heig : ∀ i, act (jacobi N A B) (u i) = (E i : ℂ) • u i) :
    ∑ i, √(E i ^ 2 - 4) ≤
      ∑ n ∈ range N, frob (K n) + 2 * ∑ n ∈ range (N - 1), excess (A n) := by
  have hnorm : ∀ α : σ → ℂ, ‖Fintype.linearCombination ℂ u α‖ ^ 2 = ∑ i, ‖α i‖ ^ 2 := by
    intro α
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Fintype.linearCombination_apply, hu.inner_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.mul_conj]
    norm_cast
  refine block_core hK E hE (Fintype.linearCombination ℂ u) (fun α hα h => ?_) fun α a ha => ?_
  · have h1 := hnorm α
    rw [h, norm_zero, zero_pow two_ne_zero] at h1
    apply hα
    ext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h1.symm i (mem_univ i)
    simpa using this
  · have h1 : act (jacobi N A B) (Fintype.linearCombination ℂ u α) =
        ∑ i, ((E i : ℂ) * α i) • u i := by
      let g : EuclideanSpace ℂ (Fin N × Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin N × Fin q) :=
        { toFun := act (jacobi N A B), map_add' := act_add _, map_smul' := act_smul _ }
      change g _ = _
      rw [Fintype.linearCombination_apply, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, show g (u i) = (E i : ℂ) • u i from heig i, smul_smul, mul_comm]
    rw [hnorm, h1, Fintype.linearCombination_apply, hu.inner_sum, Complex.re_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h2 : ((starRingEnd ℂ) (α i) * ((E i : ℂ) * α i)).re = E i * ‖α i‖ ^ 2 := by
      rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h2]
    by_cases h : α i = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (ha i h) (by positivity)

theorem act_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (i : ι) :
    act M (hM.eigenvectorBasis i) = (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
  have h := hM.mulVec_eigenvectorBasis i
  ext j
  have := congrFun h j
  simpa [act] using this

theorem oneSidedBound : OneSidedBound := by
  intro N q A B hB
  set hJ := isHermitian_jacobi N A hB
  constructor
  · choose K hK hf using fun n => exists_pos (hB n)
    have h := finite_upper (N := N) (A := A) hK
      (fun i : {i // 2 < hJ.eigenvalues i} => hJ.eigenvalues i.1) (fun i => i.2)
      (fun i => hJ.eigenvectorBasis i.1)
      (hJ.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective)
      (fun i => act_eigenvector hJ i.1)
    rw [sum_congr rfl fun n _ => hf n] at h
    refine le_of_eq_of_le ?_ h
    exact (sum_subtype_eq_sum_filter (s := univ) (p := fun i => 2 < hJ.eigenvalues i)
      (fun i => √(hJ.eigenvalues i ^ 2 - 4))).symm.trans
        (sum_congr (by ext; simp) fun _ _ => rfl)
  · choose K hK hf using fun n => exists_neg (hB n)
    have h := finite_upper (N := N) (A := fun n => -A n) (B := fun n => -B n) hK
      (fun i : {i // hJ.eigenvalues i < -2} => -hJ.eigenvalues i.1)
      (fun i => by have := i.2; linarith)
      (fun i => hJ.eigenvectorBasis i.1)
      (hJ.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective)
      (fun i => by
        have h0 := act_eigenvector hJ i.1
        have h1 : act (-jacobi N A B) (hJ.eigenvectorBasis i.1) =
            -act (jacobi N A B) (hJ.eigenvectorBasis i.1) := by
          ext; simp [act, neg_mulVec]
        rw [jacobi_neg, h1, h0]
        push_cast
        rw [neg_smul])
    rw [sum_congr rfl fun n _ => hf n, sum_congr rfl fun n _ => excess_neg (A n)] at h
    refine le_of_eq_of_le ?_ h
    simp only [neg_sq]
    exact (sum_subtype_eq_sum_filter (s := univ) (p := fun i => hJ.eigenvalues i < -2)
      (fun i => √(hJ.eigenvalues i ^ 2 - 4))).symm.trans
        (sum_congr (by ext; simp) fun _ _ => rfl)

/-- The two sides of the spectrum together. -/
theorem sqrt_max_eq (e : ℝ) : √(max (e ^ 2 - 4) 0) =
    (if 2 < e then √(e ^ 2 - 4) else 0) + (if e < -2 then √(e ^ 2 - 4) else 0) := by
  by_cases h1 : 2 < e
  · rw [if_pos h1, if_neg (by linarith), add_zero, max_eq_left (by nlinarith)]
  · by_cases h2 : e < -2
    · rw [if_neg h1, if_pos h2, zero_add, max_eq_left (by nlinarith)]
    · rw [if_neg h1, if_neg h2, add_zero, max_eq_right (by nlinarith), Real.sqrt_zero]

theorem finiteBound : FiniteBound := by
  intro N q A B hB
  obtain ⟨h1, h2⟩ := oneSidedBound N q A B hB
  simp only [sqrt_max_eq, sum_add_distrib]
  rw [← sum_filter, ← sum_filter]
  have h3 : ∑ n ∈ range N, traceAbs (hB n) =
      ∑ n ∈ range N, tracePos (hB n) + ∑ n ∈ range N, traceNeg (hB n) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => (pos_add_neg (hB n)).symm
  linarith

end BlockJacobi
