import Mathlib

set_option autoImplicit false

/-!
# An exact positive-semidefiniteness checker over `ℚ`, with its soundness theorem

A fixed rational certificate is checked in the kernel by evaluating `psdCheck` with
`decide +kernel` (no compiled code, no extra axiom). The checker is Gaussian elimination on a
symmetric matrix: `psdCheck (n + 1) A` asks `A 0 0 > 0` and recurses on the Schur complement
`A i' j' - A i' 0 A 0 j' / A 0 0`. Soundness (`psdCheck_sound`) is completing the square:
`uᵀ A u = A₀₀ (u₀ + ⟨A₀., u'⟩ / A₀₀)² + u'ᵀ S u'` (`quad_split`).

For the kernel each Schur level is materialized through `List.ofFn` (`memo2`, equal to the
identity by `memo2_eq`), so every entry is computed once; sums are structural over `Fin`
(`fsum`, equal to `Finset.sum` by `fsum_eq`).

`vform_nonneg_of_check` is the interface: for a matrix `A` over any finite index type, a
reindexing `e : Fin n ≃ ι`, a function `B` with `B i j = A (e i) (e j)` (the form the kernel
computes), and `psdCheck n (symF B) = true`, the real form `vᵀ A v` is nonnegative.
-/

namespace G1AbsStability.ExactPsd

open Matrix

/-- `∑_{i < n} f i` by structural recursion. -/
def fsum : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + fsum n (fun i => f i.succ)

theorem fsum_eq : ∀ (n : ℕ) (f : Fin n → ℚ), fsum n f = ∑ i, f i
  | 0, f => by simp [fsum]
  | n + 1, f => by rw [fsum, fsum_eq n, Fin.sum_univ_succ]

/-- The table of `A`, read back: the identity, computed once in the kernel. -/
def memo2 {m n : ℕ} (A : Fin m → Fin n → ℚ) : Fin m → Fin n → ℚ :=
  let t := List.ofFn fun i => List.ofFn fun j => A i j
  fun i j => (t.getD i []).getD j 0

theorem memo2_eq {m n : ℕ} (A : Fin m → Fin n → ℚ) : memo2 A = A := by
  funext i j
  simp [memo2, List.getD_eq_getElem?_getD]

/-- The matrix product, with structural sums and a materialized result. -/
def mulF {m n p : ℕ} (A : Fin m → Fin n → ℚ) (B : Fin n → Fin p → ℚ) : Fin m → Fin p → ℚ :=
  memo2 fun i k => fsum n fun j => A i j * B j k

theorem mulF_apply {m n p : ℕ} (A : Fin m → Fin n → ℚ) (B : Fin n → Fin p → ℚ) (i : Fin m)
    (k : Fin p) : mulF A B i k = ∑ j, A i j * B j k := by
  rw [mulF, memo2_eq, fsum_eq]

/-- The Schur complement of the entry `(0, 0)`. -/
def schur {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℚ) : Fin n → Fin n → ℚ :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- Gaussian elimination with positive pivots. -/
def psdCheck : (n : ℕ) → (Fin n → Fin n → ℚ) → Bool
  | 0, _ => true
  | n + 1, A => decide (0 < A 0 0) && psdCheck n (memo2 (schur A))

/-- The symmetric part. -/
def symF {n : ℕ} (B : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ := fun i j => (B i j + B j i) / 2

/-- Completing the square on the first coordinate. -/
theorem quad_split {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ) (hs : ∀ i j, A i j = A j i)
    (h0 : A 0 0 ≠ 0) (u : Fin (n + 1) → ℝ) :
    ∑ i, ∑ j, u i * A i j * u j =
      A 0 0 * (u 0 + (∑ j : Fin n, A 0 j.succ * u j.succ) / A 0 0) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n,
          u i.succ * (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) * u j.succ := by
  set b := ∑ j : Fin n, A 0 j.succ * u j.succ with hb
  have h1 : ∑ i : Fin n, u i.succ * A i.succ 0 * u 0 = u 0 * b := by
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i.succ 0]
    ring
  have h2 : ∑ j : Fin n, u 0 * A 0 j.succ * u j.succ = u 0 * b := by
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n,
      u i.succ * (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) * u j.succ =
        ∑ i : Fin n, ∑ j : Fin n, u i.succ * A i.succ j.succ * u j.succ - b * b / A 0 0 := by
    have e : ∀ i j : Fin n,
        u i.succ * (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) * u j.succ =
          u i.succ * A i.succ j.succ * u j.succ -
            (A 0 i.succ * u i.succ) * (A 0 j.succ * u j.succ) / A 0 0 := by
      intro i j
      rw [hs i.succ 0]
      ring
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    rw [hb, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
  have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * A i j * u j =
      u 0 * A 0 0 * u 0 + ∑ j : Fin n, u 0 * A 0 j.succ * u j.succ +
        (∑ i : Fin n, u i.succ * A i.succ 0 * u 0 +
          ∑ i : Fin n, ∑ j : Fin n, u i.succ * A i.succ j.succ * u j.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3]
  field_simp
  ring

theorem psdCheck_sound : ∀ (n : ℕ) (A : Fin n → Fin n → ℚ), (∀ i j, A i j = A j i) →
    psdCheck n A = true → ∀ u : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, u i * (A i j : ℝ) * u j
  | 0, A, _, _, u => by simp
  | n + 1, A, hs, h, u => by
    rw [psdCheck, Bool.and_eq_true, decide_eq_true_iff, memo2_eq] at h
    obtain ⟨h0, hS⟩ := h
    have hsS : ∀ i j, schur A i j = schur A j i := by
      intro i j
      simp only [schur]
      rw [hs i.succ j.succ, hs i.succ 0, hs 0 j.succ]
      ring
    have ih := psdCheck_sound n (schur A) hsS hS (fun i => u i.succ)
    have h0' : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast h0
    have hq := quad_split (fun i j => (A i j : ℝ)) (fun i j => by rw [hs]) h0'.ne' u
    rw [hq]
    have e : ∑ i : Fin n, ∑ j : Fin n, u i.succ *
        ((A i.succ j.succ : ℝ) - (A i.succ 0 : ℝ) * (A 0 j.succ : ℝ) / (A 0 0 : ℝ)) * u j.succ =
          ∑ i : Fin n, ∑ j : Fin n, u i.succ * (schur A i j : ℝ) * u j.succ := by
      simp [schur]
    rw [e]
    have := mul_nonneg h0'.le
      (sq_nonneg (u 0 + (∑ j : Fin n, (A 0 j.succ : ℝ) * u j.succ) / (A 0 0 : ℝ)))
    linarith

/-- **Interface.** A computed `psdCheck` of the symmetric part of a reindexed rational matrix
gives `vᵀ A v ≥ 0` for every real `v`. -/
theorem vform_nonneg_of_check {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι)
    (A : Matrix ι ι ℚ) (B : Fin n → Fin n → ℚ) (hB : ∀ i j, B i j = A (e i) (e j))
    (h : psdCheck n (symF B) = true) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ v := by
  have hs : ∀ i j, symF B i j = symF B j i := fun i j => by simp only [symF]; ring
  have key := psdCheck_sound n (symF B) hs h (fun i => v (e i))
  have e1 : v ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ v =
      ∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, hB]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc : ∑ i, ∑ j, v (e i) * (B j i : ℝ) * v (e j) =
      ∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, v (e i) * (symF B i j : ℝ) * v (e j) =
      ∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) := by
    calc ∑ i, ∑ j, v (e i) * (symF B i j : ℝ) * v (e j)
        = (∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) +
            ∑ i, ∑ j, v (e i) * (B j i : ℝ) * v (e j)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [symF]
          push_cast
          ring
      _ = _ := by rw [hc]; ring
  rw [e1, ← e2]
  exact key

end G1AbsStability.ExactPsd
