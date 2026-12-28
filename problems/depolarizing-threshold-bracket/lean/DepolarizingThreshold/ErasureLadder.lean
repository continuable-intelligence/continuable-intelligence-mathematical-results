import DepolarizingThreshold.ErasureTwoUses

/-! The ladder beside a fixed channel, and the threshold of two uses with the half-erasure channel.

The Heisenberg-picture map of a tensor product sends a product operator to the product of the maps
(`adjointMap_tensor_kronecker`); for a trace-preserving `K` it sends `1 ⊗ X` to `1 ⊗ N†(X)`, so the
test of `K ⊗ N` at `1 ⊗ L`, restricted to the vectors `|a₀⟩ ⊗ x`, is the test of `N` at `L`
(`schwarzTest_of_tensor_left`). With the split of one site (`krausPow_succ_eq_relabel`) and the
associativity of the tensor product up to reindexing (`tensor_assoc_eq_relabel`), the test of
`K^{⊗(n+1)} ⊗ E` implies the test of `K^{⊗n} ⊗ E` (`schwarzTest_tensor_krausPow_of_succ`).

Consumers: `cubic_nonpos_of_schwarzTest_uses` (for every `m ≥ 1` the test of `D_p^{⊗m} ⊗ E` on
`[0, 3/4]` forces `y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`: the threshold of every number of uses with the
half-erasure channel is at least `p_E`) and `schwarzTest_two_uses_iff` (on `[0, 3/4]` the test of
`D_p^{⊗2} ⊗ E` holds exactly when `y³ - 4y + 2 ≤ 0`: the threshold of two uses is `p_E`).

Tactic marks: `decide`: none; `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The Heisenberg-picture map of a tensor product on a product operator. -/
theorem adjointMap_tensor_kronecker {κ μ α β γ δ : Type*} [Fintype κ] [Fintype μ] [Fintype β]
    [Fintype δ] (K : κ → Matrix β α ℂ) (N : μ → Matrix δ γ ℂ) (A : Matrix β β ℂ)
    (B : Matrix δ δ ℂ) :
    adjointMap (tensor K N) (A ⊗ₖ B) = adjointMap K A ⊗ₖ adjointMap N B := by
  have hk : ∀ k : κ × μ, (tensor K N k)ᴴ * (A ⊗ₖ B) * tensor K N k =
      ((K k.1)ᴴ * A * K k.1) ⊗ₖ ((N k.2)ᴴ * B * N k.2) := by
    intro k
    simp only [tensor, conjTranspose_kronecker, ← mul_kronecker_mul]
  unfold adjointMap
  simp only [hk]
  ext i j
  simp only [Matrix.sum_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The test of `K ⊗ N` implies the test of `N` for a trace-preserving `K`: apply it to `1 ⊗ L`
and restrict to the vectors `|a₀⟩ ⊗ x`. -/
theorem schwarzTest_of_tensor_left {κ μ α β γ δ : Type*} [Fintype κ] [Fintype μ] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [Nonempty α]
    {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) {N : μ → Matrix δ γ ℂ}
    (h : SchwarzTest (tensor K N)) : SchwarzTest N := by
  classical
  intro L
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hA : adjointMap (tensor K N)
      ((1 : Matrix β β ℂ) ⊗ₖ L * (1 ⊗ₖ L)ᴴ + (1 ⊗ₖ L)ᴴ * (1 ⊗ₖ L)) =
      1 ⊗ₖ adjointMap N (L * Lᴴ + Lᴴ * L) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, ← kronecker_add, adjointMap_tensor_kronecker, adjointMap_one hK]
  have hB : adjointMap (tensor K N) ((1 : Matrix β β ℂ) ⊗ₖ L) = 1 ⊗ₖ adjointMap N L := by
    rw [adjointMap_tensor_kronecker, adjointMap_one hK]
  have hC : (1 : Matrix α α ℂ) ⊗ₖ adjointMap N L * (1 ⊗ₖ adjointMap N L)ᴴ =
      1 ⊗ₖ (adjointMap N L * (adjointMap N L)ᴴ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have H := h ((1 : Matrix β β ℂ) ⊗ₖ L)
  rw [hA, hB, hC] at H
  have H2 := H.submatrix (fun x : γ => (a₀, x))
  convert H2 using 1
  ext x x'
  simp [kroneckerMap_apply]

theorem relabelKraus_refl {κ α : Type*} (K : κ → Matrix α α ℂ) :
    relabelKraus (Equiv.refl κ) (Equiv.refl α) K = K := by
  funext k
  ext y x
  simp [relabelKraus]

/-- Associativity of the tensor product up to reindexing. -/
theorem tensor_assoc_eq_relabel {κ ν μ α β γ : Type*} (K : κ → Matrix α α ℂ)
    (P : ν → Matrix β β ℂ) (E : μ → Matrix γ γ ℂ) :
    tensor K (tensor P E) =
      relabelKraus (Equiv.prodAssoc κ ν μ) (Equiv.prodAssoc α β γ) (tensor (tensor K P) E) := by
  funext k
  ext y x
  simp [relabelKraus, tensor, kroneckerMap_apply, mul_assoc]

/-- The test beside a fixed channel is invariant under reindexing of the first factor. -/
theorem schwarzTest_tensor_relabel_left {κ κ' μ α α' γ : Type*} [Fintype κ] [Fintype κ']
    [Fintype μ] [Fintype α] [Fintype α'] [Fintype γ] (e : κ ≃ κ') (f : α ≃ α')
    {K : κ → Matrix α α ℂ} {E : μ → Matrix γ γ ℂ} (h : SchwarzTest (tensor K E)) :
    SchwarzTest (tensor (relabelKraus e f K) E) := by
  have H := schwarzTest_relabelKraus (e.prodCongr (Equiv.refl μ)) (f.prodCongr (Equiv.refl γ)) h
  rwa [← tensor_relabelKraus, relabelKraus_refl] at H

/-- The ladder beside a fixed channel: for a trace-preserving `K`, the test of
`K^{⊗(n+1)} ⊗ E` implies the test of `K^{⊗n} ⊗ E`. -/
theorem schwarzTest_tensor_krausPow_of_succ {κ μ α γ : Type*} [Fintype κ] [Fintype μ]
    [Fintype α] [Fintype γ] [DecidableEq α] [Nonempty α] {K : κ → Matrix α α ℂ}
    (hK : IsTracePreserving K) {E : μ → Matrix γ γ ℂ} {n : ℕ}
    (h : SchwarzTest (tensor (krausPow K (n + 1)) E)) :
    SchwarzTest (tensor (krausPow K n) E) := by
  rw [krausPow_succ_eq_relabel] at h
  have h1 := schwarzTest_tensor_relabel_left (Fin.consEquiv fun _ => κ).symm
    (Fin.consEquiv fun _ => α).symm h
  rw [relabelKraus_symm] at h1
  have h2 := schwarzTest_relabelKraus (Equiv.prodAssoc κ (Fin n → κ) μ)
    (Equiv.prodAssoc α (Fin n → α) γ) h1
  rw [← tensor_assoc_eq_relabel] at h2
  exact schwarzTest_of_tensor_left hK h2

namespace HalfErasure

/-- The test of `D_p ⊗ E` from the test of `D_p^{⊗1} ⊗ E`. -/
theorem schwarzTest_halfErasure_of_krausPow_one {p : ℝ}
    (h : SchwarzTest (tensor (krausPow (depolarizing p) 1) halfErasure)) :
    SchwarzTest (tensor (depolarizing p) halfErasure) := by
  rw [eq_relabel_krausPow_one (depolarizing p)]
  exact schwarzTest_tensor_relabel_left _ _ h

/-- For every number of uses `m ≥ 1` the test of `D_p^{⊗m} ⊗ E` on `[0, 3/4]` forces
`y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`. -/
theorem cubic_nonpos_of_schwarzTest_uses {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4) {m : ℕ}
    (hm : 1 ≤ m) (h : SchwarzTest (tensor (krausPow (depolarizing p) m) halfErasure)) :
    (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0 := by
  have hK := depolarizing_isTracePreserving h0 (by linarith)
  have h1 : SchwarzTest (tensor (krausPow (depolarizing p) 1) halfErasure) := by
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ n _ ih => exact ih (schwarzTest_tensor_krausPow_of_succ hK h)
  exact (schwarzTest_halfErasure_iff h0 hp).mp (schwarzTest_halfErasure_of_krausPow_one h1)

/-- The threshold of two uses with the half-erasure channel is the threshold `p_E` of one use: on
`[0, 3/4]` the test of `D_p^{⊗2} ⊗ E` holds exactly when `y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`. -/
theorem schwarzTest_two_uses_iff {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4) :
    SchwarzTest (tensor (krausPow (depolarizing p) 2) halfErasure) ↔
      (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0 :=
  ⟨cubic_nonpos_of_schwarzTest_uses h0 hp (by norm_num), schwarzTest_two_uses_of_cubic h0 hp⟩

end HalfErasure

end DepolarizingThreshold
