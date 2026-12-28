import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

/-!
Orthogonality of Jucys-Murphy eigencolumns with distinct content vectors.

Functions of strings `Fin n → A` over a finite alphabet `A` are the coordinates of the tensor
space. The transposition of the positions `i` and `k` acts by the permutation matrix
`swapMatrix i k`, whose entry at `(t, s)` is `1` when `t` is `s` with the letters at `i` and
`k` exchanged. For a set of positions `S` the transposition sum `transpositionSum k S` is the
sum of `swapMatrix i k` over `i ∈ S`. The Jucys-Murphy element of the position `k` is the
transposition sum over the positions before `k` (`jucysMurphy`); the Jucys-Murphy elements of a
Young subgroup are the transposition sums over the earlier positions of one group.

* `dotProduct_mulVec_eq_zero_of_eigen_ne`: over a field, for a symmetric `X` commuting with `F`,
  eigenvectors of `X` with distinct eigenvalues are orthogonal in the form `u ⬝ᵥ F *ᵥ v`.
* `transpositionSum_transpose`: every transposition sum is a symmetric matrix.
* `swapMatrix_mul_comm_of_invariant`: a matrix invariant under the simultaneous exchange of the
  letters at `i` and `k` in both indices commutes with `swapMatrix i k`.
* `dotProduct_mulVec_eq_zero_of_content_ne`: joint eigencolumns of a family of transposition sums
  with distinct content vectors are orthogonal in the form of every matrix invariant under the
  exchanges of the family; `dotProduct_mulVec_eq_zero_of_jucysMurphy` is the case of the
  Jucys-Murphy elements and a matrix invariant under all permutations of the positions.
* `orthogonalFamily_transpositionOp`: over `ℝ` the joint eigenspaces of a family of transposition
  sums acting on `EuclideanSpace ℝ (Fin n → A)` form an orthogonal family indexed by content
  vectors, an instance of `LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces`.
* `jucysMurphy_two_nonvacuous`: at two positions over two letters the symmetric and the
  antisymmetric vector are eigenvectors of `jucysMurphy 1` with the contents `1` and `-1`.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

section EigenForm

variable {K ι : Type*} [Field K] [Fintype ι]

/-- For a symmetric `X` commuting with `F`, eigenvectors of `X` with distinct eigenvalues are
orthogonal in the form `u ⬝ᵥ F *ᵥ v`. -/
theorem dotProduct_mulVec_eq_zero_of_eigen_ne {X F : Matrix ι ι K} (hX : Xᵀ = X)
    (hXF : X * F = F * X) {u v : ι → K} {a b : K} (hu : X *ᵥ u = a • u)
    (hv : X *ᵥ v = b • v) (hab : a ≠ b) : u ⬝ᵥ (F *ᵥ v) = 0 := by
  have hl : u ᵥ* X = a • u := by rw [← mulVec_transpose, hX, hu]
  have h1 : u ⬝ᵥ (X *ᵥ (F *ᵥ v)) = a * (u ⬝ᵥ (F *ᵥ v)) := by
    rw [dotProduct_mulVec, hl, smul_dotProduct, smul_eq_mul]
  have h2 : u ⬝ᵥ (X *ᵥ (F *ᵥ v)) = b * (u ⬝ᵥ (F *ᵥ v)) := by
    rw [mulVec_mulVec, hXF, ← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h3 : (a - b) * (u ⬝ᵥ (F *ᵥ v)) = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hab)

/-- Joint eigenvectors of a family of symmetric matrices, each commuting with `F`, with distinct
eigenvalue functions are orthogonal in the form `u ⬝ᵥ F *ᵥ v`. -/
theorem dotProduct_mulVec_eq_zero_of_joint_ne {κ : Type*} {X : κ → Matrix ι ι K}
    {F : Matrix ι ι K} (hX : ∀ j, (X j)ᵀ = X j) (hXF : ∀ j, X j * F = F * X j)
    {u v : ι → K} {α β : κ → K} (hu : ∀ j, X j *ᵥ u = α j • u)
    (hv : ∀ j, X j *ᵥ v = β j • v) (hαβ : α ≠ β) : u ⬝ᵥ (F *ᵥ v) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hαβ
  exact dotProduct_mulVec_eq_zero_of_eigen_ne (hX j) (hXF j) (hu j) (hv j) hj

end EigenForm

section Strings

variable {n : ℕ} {A : Type*}

/-- Exchanging the letters at `i` and `k` is an involution on strings. -/
theorem comp_swap_eq_iff (i k : Fin n) (r s : Fin n → A) :
    s = r ∘ Equiv.swap i k ↔ r = s ∘ Equiv.swap i k := by
  constructor
  · rintro rfl
    funext q
    simp
  · rintro rfl
    funext q
    simp

variable {K : Type*} [DecidableEq A]

/-- The permutation matrix of the transposition of the positions `i` and `k` on strings. -/
def swapMatrix [Zero K] [One K] (i k : Fin n) : Matrix (Fin n → A) (Fin n → A) K :=
  fun t s => if t = s ∘ Equiv.swap i k then 1 else 0

/-- The sum of the transpositions `(i k)` over the positions `i ∈ S`. -/
def transpositionSum [AddCommMonoid K] [One K] (k : Fin n) (S : Finset (Fin n)) :
    Matrix (Fin n → A) (Fin n → A) K :=
  ∑ i ∈ S, swapMatrix i k

/-- The Jucys-Murphy element of the position `k`: the transposition sum over the positions
before `k`. -/
def jucysMurphy [AddCommMonoid K] [One K] (k : Fin n) : Matrix (Fin n → A) (Fin n → A) K :=
  transpositionSum k (Finset.univ.filter (· < k))

/-- The permutation matrix of a transposition of positions is symmetric. -/
theorem swapMatrix_transpose [Zero K] [One K] (i k : Fin n) :
    (swapMatrix i k : Matrix (Fin n → A) (Fin n → A) K)ᵀ = swapMatrix i k := by
  ext t s
  simp only [transpose_apply, swapMatrix]
  exact if_congr (comp_swap_eq_iff i k t s) rfl rfl

/-- Every transposition sum is a symmetric matrix. -/
theorem transpositionSum_transpose [AddCommMonoid K] [One K] (k : Fin n) (S : Finset (Fin n)) :
    (transpositionSum k S : Matrix (Fin n → A) (Fin n → A) K)ᵀ = transpositionSum k S := by
  rw [transpositionSum, transpose_sum]
  exact Finset.sum_congr rfl fun i _ => swapMatrix_transpose i k

/-- A matrix invariant under the simultaneous exchange of the letters at `i` and `k` in both
indices commutes with `swapMatrix i k`. -/
theorem swapMatrix_mul_comm_of_invariant [Fintype A] [Semiring K] (i k : Fin n)
    {F : Matrix (Fin n → A) (Fin n → A) K}
    (hF : ∀ t s, F (t ∘ Equiv.swap i k) (s ∘ Equiv.swap i k) = F t s) :
    swapMatrix i k * F = F * swapMatrix i k := by
  ext t s
  have hL : ∀ r, (if t = r ∘ Equiv.swap i k then (1 : K) else 0) * F r s =
      if r = t ∘ Equiv.swap i k then F r s else 0 := by
    intro r
    rw [if_congr (comp_swap_eq_iff i k r t) rfl rfl]
    split_ifs <;> simp
  have hR : ∀ r, F t r * (if r = s ∘ Equiv.swap i k then (1 : K) else 0) =
      if r = s ∘ Equiv.swap i k then F t r else 0 := by
    intro r
    split_ifs <;> simp
  simp only [mul_apply, swapMatrix, hL, hR, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← hF t (s ∘ Equiv.swap i k)]
  congr 1
  funext q
  simp

/-- A matrix invariant under the exchanges `(i k)`, `i ∈ S`, commutes with the transposition
sum of `k` over `S`. -/
theorem transpositionSum_mul_comm [Fintype A] [Semiring K] (k : Fin n) (S : Finset (Fin n))
    {F : Matrix (Fin n → A) (Fin n → A) K}
    (hF : ∀ i ∈ S, ∀ t s, F (t ∘ Equiv.swap i k) (s ∘ Equiv.swap i k) = F t s) :
    transpositionSum k S * F = F * transpositionSum k S := by
  rw [transpositionSum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => swapMatrix_mul_comm_of_invariant i k (hF i hi)

/-- Joint eigencolumns of a family of transposition sums with distinct content vectors are
orthogonal in the form of every matrix invariant under the exchanges of the family. -/
theorem dotProduct_mulVec_eq_zero_of_content_ne [Fintype A] [Field K] {κ : Type*}
    (k : κ → Fin n) (S : κ → Finset (Fin n)) {F : Matrix (Fin n → A) (Fin n → A) K}
    (hF : ∀ j, ∀ i ∈ S j, ∀ t s, F (t ∘ Equiv.swap i (k j)) (s ∘ Equiv.swap i (k j)) = F t s)
    {u v : (Fin n → A) → K} {α β : κ → K}
    (hu : ∀ j, transpositionSum (k j) (S j) *ᵥ u = α j • u)
    (hv : ∀ j, transpositionSum (k j) (S j) *ᵥ v = β j • v) (hαβ : α ≠ β) :
    u ⬝ᵥ (F *ᵥ v) = 0 :=
  dotProduct_mulVec_eq_zero_of_joint_ne (fun j => transpositionSum_transpose (k j) (S j))
    (fun j => transpositionSum_mul_comm (k j) (S j) (hF j)) hu hv hαβ

/-- Joint eigencolumns of the Jucys-Murphy elements with distinct content vectors are orthogonal
in the form of every matrix invariant under all permutations of the positions. -/
theorem dotProduct_mulVec_eq_zero_of_jucysMurphy [Fintype A] [Field K]
    {F : Matrix (Fin n → A) (Fin n → A) K}
    (hF : ∀ σ : Equiv.Perm (Fin n), ∀ t s, F (t ∘ σ) (s ∘ σ) = F t s)
    {u v : (Fin n → A) → K} {α β : Fin n → K}
    (hu : ∀ k, jucysMurphy k *ᵥ u = α k • u) (hv : ∀ k, jucysMurphy k *ᵥ v = β k • v)
    (hαβ : α ≠ β) : u ⬝ᵥ (F *ᵥ v) = 0 :=
  dotProduct_mulVec_eq_zero_of_content_ne id (fun k => Finset.univ.filter (· < k))
    (fun _ _ _ t s => hF _ t s) hu hv hαβ

/-- A transposition sum as an operator on `EuclideanSpace ℝ (Fin n → A)`. -/
noncomputable def transpositionOp [Fintype A] (k : Fin n) (S : Finset (Fin n)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin n → A)) :=
  toEuclideanLin (transpositionSum k S)

/-- Every transposition sum acts as a symmetric operator on `EuclideanSpace ℝ (Fin n → A)`. -/
theorem transpositionOp_isSymmetric [Fintype A] (k : Fin n) (S : Finset (Fin n)) :
    (transpositionOp (A := A) k S).IsSymmetric := by
  rw [transpositionOp, isSymmetric_toEuclideanLin_iff, IsHermitian,
    conjTranspose_eq_transpose_of_trivial, transpositionSum_transpose]

/-- The joint eigenspaces of a family of transposition sums acting on
`EuclideanSpace ℝ (Fin n → A)` form an orthogonal family indexed by content vectors. -/
theorem orthogonalFamily_transpositionOp [Fintype A] {κ : Type*} (k : κ → Fin n)
    (S : κ → Finset (Fin n)) :
    OrthogonalFamily ℝ
      (fun γ : κ → ℝ =>
        (⨅ j, Module.End.eigenspace (transpositionOp (A := A) (k j) (S j)) (γ j) :
          Submodule ℝ (EuclideanSpace ℝ (Fin n → A))))
      fun γ =>
        (⨅ j, Module.End.eigenspace (transpositionOp (A := A) (k j) (S j)) (γ j)).subtypeₗᵢ :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces fun j =>
    transpositionOp_isSymmetric (k j) (S j)

end Strings

/-- At two positions over two letters the symmetric vector `e₀₁ + e₁₀` and the antisymmetric
vector `e₀₁ - e₁₀` are nonzero eigenvectors of `jucysMurphy 1` with the distinct contents `1`
and `-1`, and their pairing vanishes. Checked by `decide +kernel` on this one fixed object. -/
theorem jucysMurphy_two_nonvacuous :
    jucysMurphy (1 : Fin 2) *ᵥ (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else 1) =
        (1 : ℚ) • (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else 1) ∧
      jucysMurphy (1 : Fin 2) *ᵥ
          (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else if s 0 = 0 then 1 else -1) =
        (-1 : ℚ) •
          (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else if s 0 = 0 then 1 else -1) ∧
      (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else 1) ≠ 0 ∧
      (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else if s 0 = 0 then 1 else -1) ≠ 0 ∧
      (fun s : Fin 2 → Fin 2 => if s 0 = s 1 then (0 : ℚ) else 1) ⬝ᵥ
        (fun s : Fin 2 → Fin 2 =>
          if s 0 = s 1 then (0 : ℚ) else if s 0 = 0 then 1 else -1) = 0 := by
  decide +kernel

end DepolarizingThreshold
