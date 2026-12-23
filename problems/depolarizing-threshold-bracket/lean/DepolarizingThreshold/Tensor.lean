import DepolarizingThreshold.Extension

/-! Tensor powers in the Heisenberg picture. The map of `K^{⊗n}` is the tensor power of the
single-site kernel `χ_K(y, y', a, b) = ∑_k conj(K_k y a) K_k y' b`; hence it depends on `K` only
through its Heisenberg-picture map, tensor powers commute with composition, and padding an operator
with the identity on one more site commutes with the map. The last fact gives the monotone ladder:
the test on `n + 1` uses implies the test on `n` uses. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Kernel

variable {κ μ α β γ : Type*} [Fintype κ] [Fintype μ] [Fintype β]

/-- The single-site kernel `χ_K(y, y', a, b) = ∑_k conj(K_k y a) K_k y' b` of the Heisenberg-picture
map: `Φ(X) a b = ∑_{y y'} X y y' χ_K(y, y', a, b)`. -/
noncomputable def heisKernel (K : κ → Matrix β α ℂ) (y y' : β) (a b : α) : ℂ :=
  ∑ k, star (K k y a) * K k y' b

theorem adjointMap_apply (K : κ → Matrix β α ℂ) (X : Matrix β β ℂ) (a b : α) :
    adjointMap K X a b = ∑ y, ∑ y', X y y' * heisKernel K y y' a b := by
  simp only [adjointMap, heisKernel, Matrix.sum_apply, mul_apply, conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit [Fintype β] in
/-- The kernel of a tensor power is the product of the single-site kernels. -/
theorem heisKernel_krausPow (K : κ → Matrix β α ℂ) (n : ℕ) (y y' : Fin n → β)
    (a b : Fin n → α) :
    heisKernel (krausPow K n) y y' a b = ∏ i, heisKernel K (y i) (y' i) (a i) (b i) := by
  simp only [heisKernel, krausPow, of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem adjointMap_krausPow_apply (K : κ → Matrix β α ℂ) (n : ℕ)
    (X : Matrix (Fin n → β) (Fin n → β) ℂ) (a b : Fin n → α) :
    adjointMap (krausPow K n) X a b =
      ∑ y, ∑ y', X y y' * ∏ i, heisKernel K (y i) (y' i) (a i) (b i) := by
  rw [adjointMap_apply]
  simp only [heisKernel_krausPow]

/-- The kernel is determined by the Heisenberg-picture map (evaluate at a matrix unit). -/
theorem heisKernel_eq_of_adjointMap {K : κ → Matrix β α ℂ}
    {K' : μ → Matrix β α ℂ} (h : ∀ X, adjointMap K X = adjointMap K' X) :
    heisKernel K = heisKernel K' := by
  classical
  funext y y' a b
  have e := congrFun (congrFun (h (Matrix.single y y' 1)) a) b
  rw [adjointMap_apply, adjointMap_apply] at e
  simpa [Matrix.single_apply, ite_and] using e

/-- Two Kraus families with the same Heisenberg-picture map have tensor powers with the same map. -/
theorem adjointMap_krausPow_congr {K : κ → Matrix β α ℂ} {K' : μ → Matrix β α ℂ}
    (h : ∀ X, adjointMap K X = adjointMap K' X) (n : ℕ) (X : Matrix (Fin n → β) (Fin n → β) ℂ) :
    adjointMap (krausPow K n) X = adjointMap (krausPow K' n) X := by
  ext a b
  simp only [adjointMap_krausPow_apply, heisKernel_eq_of_adjointMap h]

omit [Fintype κ] [Fintype μ] in
/-- The tensor power of a composition, operator by operator. -/
theorem krausPow_comp (K : κ → Matrix γ β ℂ) (L : μ → Matrix β α ℂ) (n : ℕ)
    (s : Fin n → κ × μ) :
    krausPow (comp K L) n s =
      comp (krausPow K n) (krausPow L n) (Equiv.arrowProdEquivProdArrow _ _ _ s) := by
  ext y x
  simp only [krausPow, comp, of_apply, mul_apply, Equiv.arrowProdEquivProdArrow_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Tensor powers commute with composition, in the Heisenberg picture. -/
theorem adjointMap_krausPow_comp [Fintype γ] (K : κ → Matrix γ β ℂ)
    (L : μ → Matrix β α ℂ) (n : ℕ) (X : Matrix (Fin n → γ) (Fin n → γ) ℂ) :
    adjointMap (krausPow (comp K L) n) X =
      adjointMap (krausPow L n) (adjointMap (krausPow K n) X) := by
  rw [← adjointMap_comp]
  simp only [adjointMap]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun s => by
    rw [krausPow_comp]

end Kernel

section Ladder

variable {κ α β : Type*} [DecidableEq β]

/-- `1 ⊗ A`: an operator on `n` sites padded with the identity on a new first site. -/
noncomputable def padFirst {n : ℕ} (A : Matrix (Fin n → β) (Fin n → β) ℂ) :
    Matrix (Fin (n + 1) → β) (Fin (n + 1) → β) ℂ :=
  ((1 : Matrix β β ℂ) ⊗ₖ A).submatrix (Fin.consEquiv fun _ => β).symm
    (Fin.consEquiv fun _ => β).symm

theorem padFirst_apply {n : ℕ} (A : Matrix (Fin n → β) (Fin n → β) ℂ)
    (y y' : Fin (n + 1) → β) :
    padFirst A y y' = (1 : Matrix β β ℂ) (y 0) (y' 0) * A (Fin.tail y) (Fin.tail y') := rfl

theorem padFirst_mul [Fintype β] {n : ℕ} (A B : Matrix (Fin n → β) (Fin n → β) ℂ) :
    padFirst A * padFirst B = padFirst (A * B) := by
  rw [padFirst, padFirst, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem padFirst_conjTranspose {n : ℕ} (A : Matrix (Fin n → β) (Fin n → β) ℂ) :
    (padFirst A)ᴴ = padFirst Aᴴ := by
  rw [padFirst, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  rfl

theorem padFirst_add {n : ℕ} (A B : Matrix (Fin n → β) (Fin n → β) ℂ) :
    padFirst (A + B) = padFirst A + padFirst B := by
  ext y y'
  simp only [padFirst_apply, Matrix.add_apply, mul_add]

theorem padFirst_sub {n : ℕ} (A B : Matrix (Fin n → β) (Fin n → β) ℂ) :
    padFirst (A - B) = padFirst A - padFirst B := by
  ext y y'
  simp only [padFirst_apply, Matrix.sub_apply, mul_sub]

theorem padFirst_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → β) (Fin n → β) ℂ) :
    padFirst (c • A) = c • padFirst A := by
  ext y y'
  simp only [padFirst_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq β] in
/-- A sum over strings of length `n + 1`, split at the first site. -/
theorem sum_cons {n : ℕ} {γ : Type*} [Fintype γ] (f : (Fin (n + 1) → γ) → ℂ) :
    ∑ y, f y = ∑ c, ∑ t : Fin n → γ, f (Fin.cons c t) := by
  rw [← (Fin.consEquiv fun _ => γ).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The Heisenberg-picture map of `K^{⊗(n+1)}` sends `1 ⊗ A` to `1 ⊗ Φ_{K^{⊗n}}(A)`, for a
trace-preserving `K`. -/
theorem adjointMap_padFirst [Fintype κ] [Fintype β] [DecidableEq α] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K)
    {n : ℕ} (A : Matrix (Fin n → β) (Fin n → β) ℂ) :
    adjointMap (krausPow K (n + 1)) (padFirst A) = padFirst (adjointMap (krausPow K n) A) := by
  ext a b
  have h1 : (1 : Matrix α α ℂ) (a 0) (b 0) =
      ∑ c, ∑ c', (1 : Matrix β β ℂ) c c' * heisKernel K c c' (a 0) (b 0) := by
    rw [← adjointMap_apply, adjointMap_one hK]
  rw [adjointMap_krausPow_apply, padFirst_apply, adjointMap_krausPow_apply, h1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [sum_cons, padFirst_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.tail_cons,
    Fin.cons_succ]
  conv_lhs => enter [2, c, 2, t]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, t]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [show (Fin.cons c t : Fin (n + 1) → β) 0 = c from rfl,
    show (Fin.cons c' t' : Fin (n + 1) → β) 0 = c' from rfl]
  simp only [Fin.tail]
  ring

omit [DecidableEq β] in
/-- The monotone ladder: for a trace-preserving `K`, the test on `n + 1` uses implies the test on
`n` uses (apply it to `1 ⊗ L` and restrict to the vectors `|a₀⟩ ⊗ x`). -/
theorem schwarzTest_krausPow_of_succ [Fintype κ] [Fintype β] [Fintype α] [DecidableEq α]
    [Nonempty α]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) {n : ℕ}
    (h : SchwarzTest (krausPow K (n + 1))) : SchwarzTest (krausPow K n) := by
  classical
  intro L
  have H := h (padFirst L)
  rw [padFirst_conjTranspose, padFirst_mul, padFirst_mul, ← padFirst_add, adjointMap_padFirst hK,
    adjointMap_padFirst hK, padFirst_conjTranspose, padFirst_mul, ← padFirst_smul,
    ← padFirst_sub] at H
  obtain ⟨a0⟩ := ‹Nonempty α›
  have H2 := H.submatrix (fun t : Fin n → α => (Fin.cons a0 t : Fin (n + 1) → α))
  convert H2 using 1
  ext t t'
  rw [submatrix_apply, padFirst_apply, show (Fin.cons a0 t : Fin (n + 1) → α) 0 = a0 from rfl,
    show (Fin.cons a0 t' : Fin (n + 1) → α) 0 = a0 from rfl, one_apply_eq, one_mul,
    Fin.tail_cons, Fin.tail_cons]

omit [DecidableEq β] in
/-- The ladder in closed form: the test on `n` uses implies the test on every `m ≤ n` uses. -/
theorem schwarzTest_krausPow_mono [Fintype κ] [Fintype β] [Fintype α] [DecidableEq α]
    [Nonempty α]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) {m n : ℕ} (hmn : m ≤ n)
    (h : SchwarzTest (krausPow K n)) : SchwarzTest (krausPow K m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (schwarzTest_krausPow_of_succ hK h)

end Ladder

end DepolarizingThreshold
