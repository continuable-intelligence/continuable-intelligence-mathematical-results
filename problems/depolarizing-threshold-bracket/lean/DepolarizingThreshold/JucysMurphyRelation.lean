import DepolarizingThreshold.JucysMurphyOrthogonal

/-!
The relation between neighbouring Jucys-Murphy elements and the transposition of the neighbours.

For positions `i` and `j` with `j = i + 1`, write `s` for `swapMatrix i j` and `X_k` for
`jucysMurphy k`.

* `swapMatrix_mul_apply`, `mul_swapMatrix_apply`: multiplication by a transposition matrix
  exchanges two letters of the row index or of the column index.
* `swapMatrix_mul_self`: a transposition matrix is an involution.
* `swapMatrix_mul_swapMatrix_of_ne`: for `l ≠ i` and `l ≠ j`,
  `swapMatrix l j * swapMatrix i j = swapMatrix i j * swapMatrix l i`.
* `jucysMurphy_transpose`: every Jucys-Murphy element is a symmetric matrix.
* `jucysMurphy_mul_swapMatrix`: `X_j * s = s * X_i + 1`.
* `swapMatrix_mul_jucysMurphy`: `s * X_j = X_i * s + 1`.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

variable {n : ℕ} {A : Type*} [DecidableEq A] [Fintype A] {K : Type*}

/-- Left multiplication by the transposition matrix of `i` and `k` exchanges the letters at `i`
and `k` in the row index. -/
theorem swapMatrix_mul_apply [NonAssocSemiring K] (i k : Fin n)
    (B : Matrix (Fin n → A) (Fin n → A) K) (t s : Fin n → A) :
    (swapMatrix i k * B : Matrix (Fin n → A) (Fin n → A) K) t s = B (t ∘ Equiv.swap i k) s := by
  have h : ∀ r, (swapMatrix i k : Matrix (Fin n → A) (Fin n → A) K) t r * B r s =
      if r = t ∘ Equiv.swap i k then B r s else 0 := by
    intro r
    simp only [swapMatrix]
    rw [if_congr (comp_swap_eq_iff i k r t) rfl rfl]
    split_ifs <;> simp
  simp only [mul_apply, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Right multiplication by the transposition matrix of `i` and `k` exchanges the letters at `i`
and `k` in the column index. -/
theorem mul_swapMatrix_apply [NonAssocSemiring K] (i k : Fin n)
    (B : Matrix (Fin n → A) (Fin n → A) K) (t s : Fin n → A) :
    (B * swapMatrix i k : Matrix (Fin n → A) (Fin n → A) K) t s = B t (s ∘ Equiv.swap i k) := by
  have h : ∀ r, B t r * (swapMatrix i k : Matrix (Fin n → A) (Fin n → A) K) r s =
      if r = s ∘ Equiv.swap i k then B t r else 0 := by
    intro r
    simp only [swapMatrix]
    split_ifs <;> simp
  simp only [mul_apply, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A transposition matrix is an involution. -/
theorem swapMatrix_mul_self [NonAssocSemiring K] (i k : Fin n) :
    (swapMatrix i k * swapMatrix i k : Matrix (Fin n → A) (Fin n → A) K) = 1 := by
  ext t s
  rw [swapMatrix_mul_apply, one_apply]
  simp only [swapMatrix]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  funext q
  have hq := congrFun h (Equiv.swap i k q)
  simpa using hq

/-- For positions `l ≠ i` and `l ≠ j`, the transposition `(l j)` followed by `(i j)` equals `(i j)`
followed by `(l i)`, as matrices on strings. -/
theorem swapMatrix_mul_swapMatrix_of_ne [NonAssocSemiring K] {l i j : Fin n} (hli : l ≠ i)
    (hlj : l ≠ j) :
    (swapMatrix l j * swapMatrix i j : Matrix (Fin n → A) (Fin n → A) K) =
      swapMatrix i j * swapMatrix l i := by
  have hρ : Equiv.swap l i = Equiv.swap i j * Equiv.swap l j * Equiv.swap i j := by
    have h := Equiv.swap_apply_apply (Equiv.swap i j) l j
    rwa [Equiv.swap_apply_of_ne_of_ne hli hlj, Equiv.swap_apply_right, Equiv.swap_inv] at h
  have h1 : ∀ q, Equiv.swap i j (Equiv.swap l j (Equiv.swap i j q)) = Equiv.swap l i q := by
    intro q
    rw [hρ]
    rfl
  have h2 : ∀ q, Equiv.swap l i (Equiv.swap i j (Equiv.swap l j q)) = Equiv.swap i j q := by
    intro q
    rw [hρ]
    simp [Equiv.Perm.mul_apply]
  ext t s
  rw [swapMatrix_mul_apply, swapMatrix_mul_apply]
  simp only [swapMatrix]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · funext q
    have hq := congrFun h (Equiv.swap l j (Equiv.swap i j q))
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hq
    simp only [Function.comp_apply]
    rw [hq, h1]
  · funext q
    have hq := congrFun h (Equiv.swap i j (Equiv.swap l j q))
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hq
    simp only [Function.comp_apply]
    rw [hq, h2]

omit [Fintype A] in
/-- Every Jucys-Murphy element is a symmetric matrix. -/
theorem jucysMurphy_transpose [AddCommMonoid K] [One K] (k : Fin n) :
    (jucysMurphy k : Matrix (Fin n → A) (Fin n → A) K)ᵀ = jucysMurphy k :=
  transpositionSum_transpose k _

/-- For neighbouring positions `i` and `j = i + 1`: `X_j * s = s * X_i + 1`. -/
theorem jucysMurphy_mul_swapMatrix [NonAssocSemiring K] {i j : Fin n}
    (hij : (j : ℕ) = i + 1) :
    (jucysMurphy j * swapMatrix i j : Matrix (Fin n → A) (Fin n → A) K) =
      swapMatrix i j * jucysMurphy i + 1 := by
  have hfil : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hi : i ∉ Finset.univ.filter (· < i) := by simp
  rw [jucysMurphy, jucysMurphy, transpositionSum, transpositionSum, hfil, Finset.sum_insert hi,
    add_mul, swapMatrix_mul_self, Finset.sum_mul, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hli : l < i := (Finset.mem_filter.mp hl).2
  have hlj : l ≠ j := by
    intro h
    rw [Fin.lt_def, h] at hli
    omega
  exact swapMatrix_mul_swapMatrix_of_ne hli.ne hlj

/-- For neighbouring positions `i` and `j = i + 1`: `s * X_j = X_i * s + 1`. -/
theorem swapMatrix_mul_jucysMurphy [CommSemiring K] {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (swapMatrix i j * jucysMurphy j : Matrix (Fin n → A) (Fin n → A) K) =
      jucysMurphy i * swapMatrix i j + 1 := by
  have h := congrArg Matrix.transpose (jucysMurphy_mul_swapMatrix (A := A) (K := K) hij)
  rwa [transpose_mul, transpose_add, transpose_mul, transpose_one, swapMatrix_transpose,
    jucysMurphy_transpose, jucysMurphy_transpose] at h

end DepolarizingThreshold
