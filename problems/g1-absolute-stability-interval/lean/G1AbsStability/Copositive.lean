import G1AbsStability.Cone

set_option autoImplicit false

/-!
# Node L1: the used direction of Theorem 2 of arXiv:2607.23599v1, with condition (9)

For `σ ∈ S_{N+1}` the matrix `L_σ` of (3) there (rows `i = 0, …, N-1`, gap columns `k`; here the
gap `k : Fin N` is the step from position `k` to position `k + 1` of `σ`, the column `k + 1` of
(3)): with `p = σ⁻¹(i)` and `q = σ⁻¹(N)`, the entry is `1` if `q ≤ k < p`, `-1` if `p ≤ k < q`,
`0` otherwise. On the cone of `σ` the window is `x = L_σ α` with the gaps
`α_k = x_{σ(k+1)} - x_{σ(k)} ≥ 0` (telescoping, `x_N = 0`). Hence, with `K_σ = diag(L_σ, L_σ)`:
if `K_σᵀ Π K_σ = P + Nn` with `P` positive semidefinite and `Nn ≥ 0` entrywise (condition (9)),
then `zᵀ Π z ≥ 0` for every pair `(x, y)` in the cone of `σ`, `z = (x_0..x_{N-1}, y_0..y_{N-1})`.
-/

namespace G1AbsStability

open Matrix

variable {N : ℕ}

/-- The matrix `L_σ` of (3) of arXiv:2607.23599v1 (gap columns indexed from `0`). -/
def Lmat (σ : Equiv.Perm (Fin (N + 1))) : Matrix (Fin N) (Fin N) ℝ := fun i k =>
  if (σ.symm (Fin.last N) : ℕ) ≤ k ∧ (k : ℕ) < σ.symm i.castSucc then 1
  else if (σ.symm i.castSucc : ℕ) ≤ k ∧ (k : ℕ) < σ.symm (Fin.last N) then -1 else 0

/-- The gaps of a window along `σ`. -/
def gap (σ : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : Fin N → ℝ := fun k =>
  x (σ k.succ) - x (σ k.castSucc)

theorem gap_nonneg {σ : Equiv.Perm (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (h : Monotone (x ∘ σ))
    (k : Fin N) : 0 ≤ gap σ x k := by
  have := h (Fin.castSucc_le_succ k)
  simp only [Function.comp_apply] at this
  simp only [gap]
  linarith

private theorem sum_Ico_tele (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- Telescoping: on the cone of `σ` (with `x_N = 0`) the window is `L_σ` applied to the gaps. -/
theorem mulVec_gap (σ : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → ℝ)
    (hx : x (Fin.last N) = 0) (i : Fin N) :
    (Lmat σ).mulVec (gap σ x) i = x i.castSucc := by
  set f : ℕ → ℝ := fun j => if h : j < N + 1 then x (σ ⟨j, h⟩) else 0 with hf
  have hgap : ∀ k : Fin N, gap σ x k = f (k + 1) - f k := by
    intro k
    simp only [gap, hf, dif_pos (Nat.succ_lt_succ k.isLt), dif_pos (Nat.lt_succ_of_lt k.isLt)]
    rfl
  set p : ℕ := ((σ.symm i.castSucc : Fin (N + 1)) : ℕ) with hp
  set q : ℕ := ((σ.symm (Fin.last N) : Fin (N + 1)) : ℕ) with hq
  have hpN : p ≤ N := Nat.lt_succ_iff.mp (σ.symm i.castSucc).isLt
  have hqN : q ≤ N := Nat.lt_succ_iff.mp (σ.symm (Fin.last N)).isLt
  have hfp : f p = x i.castSucc := by
    simp only [hf, hp, dif_pos (σ.symm i.castSucc).isLt]
    simp
  have hfq : f q = 0 := by
    simp only [hf, hq, dif_pos (σ.symm (Fin.last N)).isLt]
    simp [hx]
  have key : (Lmat σ).mulVec (gap σ x) i =
      ∑ k ∈ Finset.range N,
        ((if q ≤ k ∧ k < p then 1 else if p ≤ k ∧ k < q then -1 else 0) * (f (k + 1) - f k)) := by
    simp only [mulVec, dotProduct, Lmat, hgap]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (if q ≤ k ∧ k < p then (1 : ℝ) else if p ≤ k ∧ k < q then -1 else 0) *
        (f (k + 1) - f k)) N]
  rw [key, ← hfp]
  rcases le_total q p with hqp | hpq
  · have : ∀ k ∈ Finset.range N,
        ((if q ≤ k ∧ k < p then (1 : ℝ) else if p ≤ k ∧ k < q then -1 else 0) * (f (k + 1) - f k)) =
          if k ∈ Finset.Ico q p then f (k + 1) - f k else 0 := by
      intro k _
      by_cases h1 : q ≤ k ∧ k < p
      · simp [h1, Finset.mem_Ico]
      · have h2 : ¬ (p ≤ k ∧ k < q) := by omega
        simp [h1, h2, Finset.mem_Ico]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
    have hfil : (Finset.range N).filter (fun k => k ∈ Finset.Ico q p) = Finset.Ico q p := by
      ext k; simp [Finset.mem_Ico]; omega
    rw [hfil, sum_Ico_tele f hqp, hfq]
    ring
  · have : ∀ k ∈ Finset.range N,
        ((if q ≤ k ∧ k < p then (1 : ℝ) else if p ≤ k ∧ k < q then -1 else 0) * (f (k + 1) - f k)) =
          -(if k ∈ Finset.Ico p q then f (k + 1) - f k else 0) := by
      intro k _
      by_cases h2 : p ≤ k ∧ k < q
      · have h1 : ¬ (q ≤ k ∧ k < p) := by omega
        simp [h1, h2, Finset.mem_Ico]
      · have h1 : ¬ (q ≤ k ∧ k < p) := by omega
        simp [h1, h2, Finset.mem_Ico]
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.sum_filter]
    have hfil : (Finset.range N).filter (fun k => k ∈ Finset.Ico p q) = Finset.Ico p q := by
      ext k; simp [Finset.mem_Ico]; omega
    rw [hfil, sum_Ico_tele f hpq, hfq]
    ring

/-- `K_σ = diag(L_σ, L_σ)`. -/
def Kmat (σ : Equiv.Perm (Fin (N + 1))) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (Lmat σ) 0 0 (Lmat σ)

/-- The window pair `z = (x_0..x_{N-1}, y_0..y_{N-1})` without the appended zero. -/
def window (x y : Fin (N + 1) → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun i => x i.castSucc) (fun i => y i.castSucc)

theorem window_eq (σ : Equiv.Perm (Fin (N + 1))) (x y : Fin (N + 1) → ℝ)
    (hx : x (Fin.last N) = 0) (hy : y (Fin.last N) = 0) :
    window x y = (Kmat σ).mulVec (Sum.elim (gap σ x) (gap σ y)) := by
  ext (i | i) <;>
    simp [window, Kmat, Matrix.fromBlocks_mulVec, mulVec_gap σ x hx, mulVec_gap σ y hy]

/-- **L1** (the direction of Theorem 2 used by Corollary 1, with (9) in place of copositivity):
`K_σᵀ Π K_σ = P + Nn` with `P` positive semidefinite and `Nn ≥ 0` entrywise gives `zᵀ Π z ≥ 0` on
the cone of `σ`. -/
theorem quad_nonneg_of_cert (σ : Equiv.Perm (Fin (N + 1)))
    (Q P Nn : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hdec : (Kmat σ)ᵀ * Q * Kmat σ = P + Nn) (hP : ∀ w, 0 ≤ w ⬝ᵥ P.mulVec w)
    (hN : ∀ a b, 0 ≤ Nn a b) (x y : Fin (N + 1) → ℝ) (hc : InCone σ x y) :
    0 ≤ window x y ⬝ᵥ Q.mulVec (window x y) := by
  obtain ⟨hx0, hy0, hx, hy⟩ := hc
  set w := Sum.elim (gap σ x) (gap σ y) with hw
  have hw0 : ∀ a, 0 ≤ w a := by
    rintro (k | k)
    · exact gap_nonneg hx k
    · exact gap_nonneg hy k
  rw [window_eq σ x y hx0 hy0, ← hw]
  have e : (Kmat σ).mulVec w ⬝ᵥ Q.mulVec ((Kmat σ).mulVec w) =
      w ⬝ᵥ ((Kmat σ)ᵀ * Q * Kmat σ).mulVec w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w,
      Matrix.vecMul_transpose]
  rw [e, hdec, Matrix.add_mulVec, dotProduct_add]
  have hNn : 0 ≤ w ⬝ᵥ Nn.mulVec w := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (Finset.sum_nonneg fun b _ => ?_)
    exact mul_nonneg (hN a b) (hw0 b)
  linarith [hP w]

end G1AbsStability
