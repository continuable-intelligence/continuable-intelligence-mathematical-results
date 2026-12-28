import DepolarizingThreshold.NormErasure
import DepolarizingThreshold.ErasureLadder

/-! The ladder of the norm test beside a fixed channel.

`NormTest` is invariant under reindexing of the Kraus index and of the basis
(`normTest_relabelKraus`). For a trace-preserving `K` the Heisenberg map of `K ⊗ N` sends
`1 ⊗ A` to `1 ⊗ N†(A)`, and `1 ⊗ A` is a Hermitian contraction when `A` is; the block operator
of the test of `K ⊗ N` at `1 ⊗ A`, `1 ⊗ B`, restricted to the vectors `|a₀⟩ ⊗ x`, is the block
operator of the test of `N` at `A`, `B` (`normTest_of_tensor_left`). With the split of one site
and the associativity of the tensor product, the test of `K^{⊗(n+1)} ⊗ E` implies the test of
`K^{⊗n} ⊗ E` (`normTest_tensor_krausPow_of_succ`), hence of every smaller power
(`normTest_tensor_krausPow_of_le`): the set of `p` where `D_p^{⊗m} ⊗ E` passes the norm test
shrinks as `m` grows, and its infimum does not decrease in `m`.

Consumers beside the half-erasure channel `E`: for every `m ≥ 1` and `0 ≤ p ≤ 4423/20000` the
test of `D_p^{⊗m} ⊗ E` fails (`not_normTest_halfErasure_uses`); on the Schwarz side the tests of
`D_p ⊗ E` and `D_p^{⊗2} ⊗ E` hold whenever `y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`
(`normTest_halfErasure_of_cubic`, `normTest_two_uses_halfErasure_of_cubic`), in particular at
`p = 1/4`, a witness that the hypothesis of the ladder is satisfiable.

Tactic marks: `decide`: none; `fin_cases`: 2 sites (`blockOp_one_submatrix_equiv`,
`blockOp_one_kronecker_submatrix`: the four blocks of one identity); `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Ladder

variable {κ κ' μ α α' γ : Type*}

/-- Reindexing the basis of a block operator with identity diagonal blocks. -/
theorem blockOp_one_submatrix_equiv [DecidableEq α] [DecidableEq α'] (f : α ≃ α')
    (T : Matrix α α ℂ) :
    blockOp 1 (T.submatrix f.symm f.symm) 1 =
      (blockOp 1 T 1).submatrix (Prod.map id f.symm) (Prod.map id f.symm) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [blockOp, one_apply, conjTranspose_apply, f.symm.injective.eq_iff]

/-- The block operator of `1 ⊗ T` restricted to the vectors `|a₀⟩ ⊗ x`. -/
theorem blockOp_one_kronecker_submatrix [DecidableEq α] [DecidableEq γ] (a₀ : α)
    (T : Matrix γ γ ℂ) :
    (blockOp 1 ((1 : Matrix α α ℂ) ⊗ₖ T) 1).submatrix (fun z : Fin 2 × γ => (z.1, (a₀, z.2)))
      (fun z : Fin 2 × γ => (z.1, (a₀, z.2))) = blockOp 1 T 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [blockOp, one_apply, kroneckerMap_apply, conjTranspose_apply]

/-- `1 - 1 ⊗ Y = 1 ⊗ (1 - Y)`. -/
theorem one_sub_one_kronecker [DecidableEq α] [DecidableEq γ] (Y : Matrix γ γ ℂ) :
    (1 : Matrix (α × γ) (α × γ) ℂ) - (1 : Matrix α α ℂ) ⊗ₖ Y =
      (1 : Matrix α α ℂ) ⊗ₖ (1 - Y) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hab : a = b <;> by_cases hxy : x = y <;>
    simp [kroneckerMap_apply, one_apply, hab, hxy]

/-- The norm test is invariant under reindexing of the Kraus index and of the basis. -/
theorem normTest_relabelKraus [Fintype κ] [Fintype κ'] [Fintype α] [Fintype α'] [DecidableEq α]
    [DecidableEq α'] (e : κ ≃ κ') (f : α ≃ α') {K : κ → Matrix α α ℂ} (h : NormTest K) :
    NormTest (relabelKraus e f K) := by
  intro A B ha1 ha2 hb1 hb2 c s hcs
  have hs : ∀ {Y : Matrix α' α' ℂ}, (1 - Y).PosSemidef → (1 - Y.submatrix f f).PosSemidef :=
    fun hY => by simpa [submatrix_sub, submatrix_one_equiv] using hY.submatrix f
  have ha : ∀ {Y : Matrix α' α' ℂ}, (1 + Y).PosSemidef → (1 + Y.submatrix f f).PosSemidef :=
    fun hY => by simpa [submatrix_add, submatrix_one_equiv] using hY.submatrix f
  have H := (h _ _ (hs ha1) (ha ha2) (hs hb1) (ha hb2) c s hcs).submatrix (Prod.map id f.symm)
  rw [← blockOp_one_submatrix_equiv, submatrix_add, submatrix_smul, submatrix_smul] at H
  rwa [adjointMap_relabelKraus, adjointMap_relabelKraus]

/-- The test beside a fixed channel is invariant under reindexing of the first factor. -/
theorem normTest_tensor_relabel_left [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype α]
    [Fintype α'] [Fintype γ] [DecidableEq α] [DecidableEq α'] [DecidableEq γ] (e : κ ≃ κ')
    (f : α ≃ α') {K : κ → Matrix α α ℂ} {E : μ → Matrix γ γ ℂ} (h : NormTest (tensor K E)) :
    NormTest (tensor (relabelKraus e f K) E) := by
  have H := normTest_relabelKraus (e.prodCongr (Equiv.refl μ)) (f.prodCongr (Equiv.refl γ)) h
  rwa [← tensor_relabelKraus, relabelKraus_refl] at H

/-- The test of `K ⊗ N` gives the test of `N` for a trace-preserving `K`: apply it at `1 ⊗ A`,
`1 ⊗ B` and restrict to the vectors `|a₀⟩ ⊗ x`. -/
theorem normTest_of_tensor_left [Fintype κ] [Fintype μ] [Fintype α] [Fintype γ] [DecidableEq α]
    [DecidableEq γ] [Nonempty α] {K : κ → Matrix α α ℂ} (hK : IsTracePreserving K)
    {N : μ → Matrix γ γ ℂ} (h : NormTest (tensor K N)) : NormTest N := by
  intro A B ha1 ha2 hb1 hb2 c s hcs
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hs : ∀ {Y : Matrix γ γ ℂ}, (1 - Y).PosSemidef →
      (1 - (1 : Matrix α α ℂ) ⊗ₖ Y).PosSemidef := fun hY => by
    rw [one_sub_one_kronecker]
    exact PosSemidef.one.kronecker hY
  have ha : ∀ {Y : Matrix γ γ ℂ}, (1 + Y).PosSemidef →
      (1 + (1 : Matrix α α ℂ) ⊗ₖ Y).PosSemidef := fun hY => by
    rw [← one_kronecker_one, ← kronecker_add]
    exact PosSemidef.one.kronecker hY
  have hk : ∀ Y : Matrix γ γ ℂ,
      adjointMap (tensor K N) ((1 : Matrix α α ℂ) ⊗ₖ Y) = 1 ⊗ₖ adjointMap N Y := fun Y => by
    rw [adjointMap_tensor_kronecker, adjointMap_one hK]
  have H := h _ _ (hs ha1) (ha ha2) (hs hb1) (ha hb2) c s hcs
  rw [hk, hk, ← kronecker_smul, ← kronecker_smul, ← kronecker_add] at H
  have H2 := H.submatrix (fun z : Fin 2 × γ => (z.1, (a₀, z.2)))
  rwa [blockOp_one_kronecker_submatrix] at H2

/-- The ladder of the norm test beside a fixed channel: for a trace-preserving `K`, the test of
`K^{⊗(n+1)} ⊗ E` implies the test of `K^{⊗n} ⊗ E`. -/
theorem normTest_tensor_krausPow_of_succ [Fintype κ] [Fintype μ] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [Nonempty α] {K : κ → Matrix α α ℂ}
    (hK : IsTracePreserving K) {E : μ → Matrix γ γ ℂ} {n : ℕ}
    (h : NormTest (tensor (krausPow K (n + 1)) E)) : NormTest (tensor (krausPow K n) E) := by
  rw [krausPow_succ_eq_relabel] at h
  have h1 := normTest_tensor_relabel_left (Fin.consEquiv fun _ => κ).symm
    (Fin.consEquiv fun _ => α).symm h
  rw [relabelKraus_symm] at h1
  have h2 := normTest_relabelKraus (Equiv.prodAssoc κ (Fin n → κ) μ)
    (Equiv.prodAssoc α (Fin n → α) γ) h1
  rw [← tensor_assoc_eq_relabel] at h2
  exact normTest_of_tensor_left hK h2

/-- The ladder iterated: the test of `K^{⊗m} ⊗ E` implies the test of `K^{⊗n} ⊗ E` for `n ≤ m`. -/
theorem normTest_tensor_krausPow_of_le [Fintype κ] [Fintype μ] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [Nonempty α] {K : κ → Matrix α α ℂ}
    (hK : IsTracePreserving K) {E : μ → Matrix γ γ ℂ} {n m : ℕ} (hnm : n ≤ m)
    (h : NormTest (tensor (krausPow K m) E)) : NormTest (tensor (krausPow K n) E) := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (normTest_tensor_krausPow_of_succ hK h)

end Ladder

section Uses

/-- The test of `D_p ⊗ E` from the test of `D_p^{⊗1} ⊗ E`. -/
theorem normTest_halfErasure_of_krausPow_one {p : ℝ}
    (h : NormTest (tensor (krausPow (depolarizing p) 1) halfErasure)) :
    NormTest (tensor (depolarizing p) halfErasure) := by
  rw [eq_relabel_krausPow_one (depolarizing p)]
  exact normTest_tensor_relabel_left _ _ h

/-- For every `m ≥ 1` and `0 ≤ p ≤ 4423/20000`, `D_p^{⊗m} ⊗ E` fails the norm test. -/
theorem not_normTest_halfErasure_uses {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 4423 / 20000) {m : ℕ}
    (hm : 1 ≤ m) : ¬ NormTest (tensor (krausPow (depolarizing p) m) halfErasure) := fun h =>
  not_normTest_halfErasure_of_le h0 hp (normTest_halfErasure_of_krausPow_one
    (normTest_tensor_krausPow_of_le (depolarizing_isTracePreserving h0 (by linarith)) hm h))

/-- Frontier for every number of uses: the norm test of `D_p^{⊗m} ⊗ E`, `m ≥ 1`, forces
`4423/20000 < p`. -/
theorem lt_of_normTest_halfErasure_uses {p : ℝ} (h0 : 0 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (h : NormTest (tensor (krausPow (depolarizing p) m) halfErasure)) : 4423 / 20000 < p := by
  by_contra hp
  exact not_normTest_halfErasure_uses h0 (not_lt.mp hp) hm h

/-- The Schwarz side: `D_p ⊗ E` passes the norm test whenever `y³ - 4y + 2 ≤ 0`,
`y = 2 - 4p/3`. -/
theorem normTest_halfErasure_of_cubic {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hc : (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0) :
    NormTest (tensor (depolarizing p) halfErasure) :=
  normTest_of_schwarzTest
    (isTracePreserving_tensor (depolarizing_isTracePreserving h0 (by linarith))
      isTracePreserving_halfErasure)
    ((HalfErasure.schwarzTest_halfErasure_iff h0 hp).mpr hc)

/-- The Schwarz side at two uses: `D_p^{⊗2} ⊗ E` passes the norm test whenever
`y³ - 4y + 2 ≤ 0`. -/
theorem normTest_two_uses_halfErasure_of_cubic {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hc : (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0) :
    NormTest (tensor (krausPow (depolarizing p) 2) halfErasure) :=
  normTest_of_schwarzTest
    (isTracePreserving_tensor
      (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 (by linarith)) 2)
      isTracePreserving_halfErasure)
    (HalfErasure.schwarzTest_two_uses_of_cubic h0 hp hc)

/-- At `p = 1/4` one use and two uses beside the half-erasure channel pass the norm test. -/
theorem normTest_halfErasure_quarter :
    NormTest (tensor (depolarizing (1 / 4)) halfErasure) ∧
      NormTest (tensor (krausPow (depolarizing (1 / 4)) 2) halfErasure) :=
  ⟨normTest_halfErasure_of_cubic (by norm_num) (by norm_num) (by norm_num),
    normTest_two_uses_halfErasure_of_cubic (by norm_num) (by norm_num) (by norm_num)⟩

end Uses

end DepolarizingThreshold
