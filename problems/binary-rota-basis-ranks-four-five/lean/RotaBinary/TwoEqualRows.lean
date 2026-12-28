import RotaBinary.PairWindow
import RotaBinary.TwoEqualFour
import RotaBinary.RungTwoParity
import RotaBinary.SplitFour

/-!
# Two equal rows and the parity of completions

**Completions of a row come in pairs.** Fix a frame `A` of `n` bases of `𝔽₂ⁿ⁺¹`, a row `i0`
with independent vectors and orders `σ` of the other rows. The determinants of the column normals
of `Function.update σ i0 β` sum to zero over all orders `β` of row `i0`
(`sum_det_columnNormal_update_eq_zero`). With `B` the matrix of the vectors of row `i0`,
`det N = det (N * B)`; entry `(c, k)` of `N * B` is the determinant of column `c` completed by
`A i0 k` (`normal_mul_entry`), and over `𝔽₂` the permanent is the determinant
(`sum_prod_eq_det`). So the sum runs over pairs `(β, τ)` of products of determinants of column
`c` holding `A i0 (β c)` in row `i0` and `A i0 (τ c)` as last row (`completionProduct`). The
swap `(β, τ) ↦ (τ, β)` exchanges two rows of every factor (`det_snocRows_update_swap`), and on
the diagonal two rows are equal. Hence the orders of row `i0` with independent column normals
are even in number (`even_card_completions`), and every placement has a second one differing
only in row `i0` (`exists_completion_ne`).

**Two equal rows.** `TwoEqualRowsAt n`: every frame of `n + 2` bases of `𝔽₂ⁿ⁺³` whose rows `0`
and `1` are equal is placed. Its first case is `r2'_three_of_eq` (`twoEqualRowsAt_one`). A
renumbering of the rows and orders inside them are absorbed
(`exists_columnNormal_of_twoEqualRowsAt`), and outside the remainder, with a chain or with a pair
window every frame of order six is placed (`exists_columnNormal_of_remainder_placed`). So the
placement of the members of the remainder after the chain law with no pair window and two rows
equal as sets is `TwoEqualRowsAt 3` (`onePair_iff_twoEqualRowsAt`), and `R2' 5` is
`TwoEqualRowsAt 3` together with the placement of the remainder whose rows are pairwise distinct
as sets (`r2'_five_iff_twoEqualRows_and_distinctRows`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Exchanging the entry of row `i0` with the last row keeps the determinant over `𝔽₂`. -/
theorem det_snocRows_update_swap {n : ℕ} (v : Fin n → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (x y : Fin (n + 1) → ZMod 2) :
    (snocRows (Function.update v i0 x) y).det = (snocRows (Function.update v i0 y) x).det := by
  have h : snocRows (Function.update v i0 y) x =
      (snocRows (Function.update v i0 x) y).submatrix
        (Equiv.swap (Fin.castSucc i0) (Fin.last n)) id := by
    ext r j
    induction r using Fin.lastCases with
    | last =>
      simp only [snocRows, Matrix.of_apply, Matrix.submatrix_apply, Equiv.swap_apply_right,
        Fin.snoc_last, Fin.snoc_castSucc, Function.update_self, id]
    | cast i =>
      by_cases hi : i = i0
      · subst hi
        simp only [snocRows, Matrix.of_apply, Matrix.submatrix_apply, Equiv.swap_apply_left,
          Fin.snoc_last, Fin.snoc_castSucc, Function.update_self, id]
      · have h1 : Fin.castSucc i ≠ Fin.castSucc i0 := fun h => hi (Fin.castSucc_injective _ h)
        have h2 : Fin.castSucc i ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
        simp only [snocRows, Matrix.of_apply, Matrix.submatrix_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.snoc_castSucc, Function.update_of_ne hi, id]
  rw [h, Matrix.det_permute, intCast_sign_zmod_two, one_mul]

/-- The product over the columns of the determinants of column `c` of the placement with row
`i0` ordered by `β`, completed by the vector `τ c` of row `i0`. -/
def completionProduct {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n) (β τ : Equiv.Perm (Fin (n + 1))) :
    ZMod 2 :=
  ∏ c, (snocRows (fun i => A i (Function.update σ i0 β i c)) (A i0 (τ c))).det

theorem update_rows_eq {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n) (β : Equiv.Perm (Fin (n + 1)))
    (c : Fin (n + 1)) :
    (fun i => A i (Function.update σ i0 β i c)) =
      Function.update (fun i => A i (σ i c)) i0 (A i0 (β c)) := by
  funext i
  by_cases hi : i = i0
  · subst hi
    simp
  · simp [hi]

/-- The product is symmetric in the two orders of row `i0`. -/
theorem completionProduct_comm {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n) (β τ : Equiv.Perm (Fin (n + 1))) :
    completionProduct A σ i0 β τ = completionProduct A σ i0 τ β := by
  unfold completionProduct
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [update_rows_eq A σ i0 β c, update_rows_eq A σ i0 τ c]
  exact det_snocRows_update_swap _ _ _ _

/-- On the diagonal a column holds the same vector twice. -/
theorem completionProduct_self {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n) (β : Equiv.Perm (Fin (n + 1))) :
    completionProduct A σ i0 β β = 0 := by
  unfold completionProduct
  refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
  refine Matrix.det_zero_of_row_eq (i := Fin.castSucc i0) (j := Fin.last n)
    (Fin.castSucc_lt_last i0).ne ?_
  funext j
  simp [snocRows]

/-- The determinant of the column normals is the sum of the products over the orders of the
completing row `i0`. -/
theorem det_columnNormal_update_eq_sum {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n)
    (hA : LinearIndependent (ZMod 2) (A i0)) (β : Equiv.Perm (Fin (n + 1))) :
    (Matrix.of (columnNormal A (Function.update σ i0 β))).det =
      ∑ τ, completionProduct A σ i0 β τ := by
  have hB : (Matrix.of fun j k => A i0 k j).det = 1 := by
    have h := (linearIndependent_iff_det_ne_zero (Matrix.of (A i0))).1 hA
    rw [← Matrix.det_transpose] at h
    exact zmod_two_eq_one_of_ne_zero _ h
  have e : (Matrix.of (columnNormal A (Function.update σ i0 β))).det =
      (Matrix.of (columnNormal A (Function.update σ i0 β)) *
        Matrix.of fun j k => A i0 k j).det := by
    rw [Matrix.det_mul, hB, mul_one]
  rw [e, ← sum_prod_eq_det]
  refine Finset.sum_congr rfl fun τ _ => Finset.prod_congr rfl fun c _ => ?_
  exact normal_mul_entry A (Function.update σ i0 β) (A i0) c (τ c)

/-- **Completions of a row come in pairs.** The determinants of the column normals sum to zero over
all orders of one row with independent vectors. -/
theorem sum_det_columnNormal_update_eq_zero {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (i0 : Fin n) (hA : LinearIndependent (ZMod 2) (A i0)) :
    ∑ β : Equiv.Perm (Fin (n + 1)),
      (Matrix.of (columnNormal A (Function.update σ i0 β))).det = 0 := by
  classical
  simp_rw [det_columnNormal_update_eq_sum A σ i0 hA]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    rw [Prod.fst_swap, Prod.snd_swap, completionProduct_comm A σ i0 p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · intro p _ hp h
    have h12 : p.1 = p.2 := by
      have h' := congrArg Prod.snd h
      rwa [Prod.snd_swap] at h'
    rw [h12, completionProduct_self] at hp
    exact hp rfl
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    exact Prod.swap_swap p

open scoped Classical in
/-- **The orders of one row with independent column normals are even in number.** -/
theorem even_card_completions {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n)
    (hA : LinearIndependent (ZMod 2) (A i0)) :
    Even (univ.filter fun β : Equiv.Perm (Fin (n + 1)) =>
      LinearIndependent (ZMod 2) (columnNormal A (Function.update σ i0 β))).card := by
  classical
  have h := sum_det_columnNormal_update_eq_zero A σ i0 hA
  have hdet : ∀ β : Equiv.Perm (Fin (n + 1)),
      (Matrix.of (columnNormal A (Function.update σ i0 β))).det =
        if LinearIndependent (ZMod 2) (columnNormal A (Function.update σ i0 β)) then 1 else 0 := by
    intro β
    split_ifs with hli
    · exact zmod_two_eq_one_of_ne_zero _
        ((linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal A _))).1 hli)
    · by_contra hne
      exact hli ((linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal A _))).2 hne)
  rw [Finset.sum_congr rfl fun β _ => hdet β, Finset.sum_boole] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- **A placement is never alone in its row**: a placement with independent column normals has a
second one with another order of any given row. -/
theorem exists_completion_ne {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (i0 : Fin n)
    (hA : LinearIndependent (ZMod 2) (A i0)) (hσ : LinearIndependent (ZMod 2) (columnNormal A σ)) :
    ∃ β, β ≠ σ i0 ∧ LinearIndependent (ZMod 2) (columnNormal A (Function.update σ i0 β)) := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hsub : (univ.filter fun β : Equiv.Perm (Fin (n + 1)) =>
      LinearIndependent (ZMod 2) (columnNormal A (Function.update σ i0 β))) = {σ i0} := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact hno β hne h
    · rintro rfl
      rw [Function.update_eq_self]
      exact hσ
  have h := even_card_completions A σ i0 hA
  rw [hsub, Finset.card_singleton] at h
  exact Nat.not_even_one h

/-- **Two equal rows**: every frame of `n + 2` bases of `𝔽₂ⁿ⁺³` whose rows `0` and `1` are equal
admits a placement with independent column normals. -/
def TwoEqualRowsAt (n : ℕ) : Prop :=
  ∀ A : Fin (n + 2) → Fin (n + 2 + 1) → Fin (n + 2 + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) → A 1 = A 0 →
      ∃ σ : Fin (n + 2) → Equiv.Perm (Fin (n + 2 + 1)),
        LinearIndependent (ZMod 2) (columnNormal A σ)

/-- The first case: three bases of `𝔽₂⁴` with two equal rows. -/
theorem twoEqualRowsAt_one : TwoEqualRowsAt 1 :=
  fun A hA h10 => r2'_three_of_eq A hA h10

/-- **Rows equal as sets.** Two rows of a frame of order six equal as sets of vectors, in any
positions and orders, give a placement as soon as `TwoEqualRowsAt 3` holds. -/
theorem exists_columnNormal_of_twoEqualRowsAt (h : TwoEqualRowsAt 3)
    (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6))
    (hτπ : ∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, hσ⟩ := h (fun i k => A (τ i) (π i k))
    (fun i => (hA (τ i)).comp (π i) (π i).injective) (funext hτπ)
  refine exists_columnNormal_of_perm_rows A τ ⟨fun i => (σ i).trans (π i), ?_⟩
  rw [← columnNormal_reorder (fun i => A (τ i)) π σ]
  exact hσ

/-- **Outside the window remainder every frame of order six is placed**: outside the remainder of
`R2' 5`, with a chain or with a pair window at some row. -/
theorem exists_columnNormal_of_remainder_placed (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (h : ChainRemainderSix A → (∀ i0, ¬ PairWindow A i0) →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  by_cases hR : RemainderSix A
  · by_cases hc : ∃ i0, CodimTwoChain A i0
    · obtain ⟨i0, hi0⟩ := hc
      exact exists_columnNormal_of_codimTwoChain A i0 hi0 (hA i0)
    · by_cases hw : ∃ i0, PairWindow A i0
      · obtain ⟨i0, hi0⟩ := hw
        exact exists_columnNormal_of_pairWindow A i0 hi0 (hA i0)
      · exact h ⟨hR, fun i0 hi0 => hc ⟨i0, hi0⟩⟩ fun i0 hi0 => hw ⟨i0, hi0⟩
  · exact exists_columnNormal_of_not_remainderSix A hA hR

/-- **The remainder with two rows equal as sets is the stratum of two equal rows.** -/
theorem onePair_iff_twoEqualRowsAt :
    (∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → (∀ i0, ¬ PairWindow A i0) →
      (∃ (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)),
        ∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)) →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ)) ↔
    TwoEqualRowsAt 3 := by
  constructor
  · intro h A hA h10
    exact exists_columnNormal_of_remainder_placed A hA fun hR hw =>
      h A hR hw ⟨1, fun _ => 1, fun k => by
        simp only [Equiv.Perm.one_apply]
        exact congrFun h10 k⟩
  · intro h A hA _ hτπ
    obtain ⟨τ, π, hτπ⟩ := hτπ
    exact exists_columnNormal_of_twoEqualRowsAt h A hA.1.1 τ π hτπ

/-- **`R2' 5` is the stratum of two equal rows together with the remainder whose
rows are pairwise distinct as sets.** -/
theorem r2'_five_iff_twoEqualRows_and_distinctRows :
    R2' 5 ↔ TwoEqualRowsAt 3 ∧
      ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → (∀ i0, ¬ PairWindow A i0) →
        (∀ (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)),
          ¬ ∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)) →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  constructor
  · intro h
    exact ⟨fun A hA _ => h A hA, fun A hA _ _ => h A hA.1.1⟩
  · rintro ⟨h2, hd⟩ A hA
    refine exists_columnNormal_of_remainder_placed A hA fun hR hw => ?_
    by_cases he : ∃ (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)),
        ∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)
    · obtain ⟨τ, π, hτπ⟩ := he
      exact exists_columnNormal_of_twoEqualRowsAt h2 A hA τ π hτπ
    · exact hd A hR hw fun τ π hτπ => he ⟨τ, π, hτπ⟩

end RotaBinary
