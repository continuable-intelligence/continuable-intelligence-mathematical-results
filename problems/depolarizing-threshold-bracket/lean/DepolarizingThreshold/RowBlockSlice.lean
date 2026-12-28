import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
The slice identity of the row-block indicator matrix.

Strings are maps `Fin n → A`; a labelling `g : Fin n → ι` splits the positions into row blocks.
For two strings `s`, `t`:

* `pairType s t a b` is the number of positions carrying `a` in `s` and `b` in `t` (the orbit
  of the pair of strings under the simultaneous permutations of the positions);
* `blockContent g s r a` is the number of positions of the block `r` carrying `a` in `s`;
* `blockPairCount g s t r a b` is the number of positions of the block `r` carrying `a` in `s` and
  `b` in `t`.

`rowBlockMatrix K g` is the matrix `R` with `R s α = 1` exactly when `blockContent g s = α`, and
`typeMatrix P` is the matrix `M(P)` with entries `P (pairType s t)`.

* `card_blockPairCount_eq`: the number of pairs of strings with block pair type `U` is the
  product over the blocks of the multinomial coefficients of `U r` when every `U r` sums to the size
  of its block, and `0` otherwise (orbit and stabilizer for the permutations preserving `g`).
* `rowBlockMatrix_slice`: `(Rᵀ * M(P) * R) α α'` is the sum over block pair types `U` with row
  sums `α` and column sums `α'` of `P (∑ r, U r)` times that product.
* `rowBlockMatrix_slice_type`: the same sum grouped by the pair type `T = ∑ r, U r`,
  `∑ T, P T * sliceCount g α α' T`.
-/

set_option autoImplicit false

open Finset Matrix

namespace DepolarizingThreshold

variable {n : ℕ} {ι A : Type*}

/-- The number of positions carrying `a` in `s` and `b` in `t`. -/
def pairType [DecidableEq A] (s t : Fin n → A) (a b : A) : ℕ :=
  (univ.filter fun k => s k = a ∧ t k = b).card

/-- The number of positions of the block `r` carrying `a` in `s`. -/
def blockContent [DecidableEq ι] [DecidableEq A] (g : Fin n → ι) (s : Fin n → A) (r : ι) (a : A) :
    ℕ :=
  (univ.filter fun k => g k = r ∧ s k = a).card

/-- The number of positions of the block `r` carrying `a` in `s` and `b` in `t`. -/
def blockPairCount [DecidableEq ι] [DecidableEq A] (g : Fin n → ι) (s t : Fin n → A) (r : ι)
    (a b : A) : ℕ :=
  (univ.filter fun k => g k = r ∧ s k = a ∧ t k = b).card

/-- The number of positions of the block `r`. -/
def blockSize [DecidableEq ι] (g : Fin n → ι) (r : ι) : ℕ :=
  (univ.filter fun k => g k = r).card

/-- The string of the block labels and the letters of two strings. -/
def jointString (g : Fin n → ι) (s t : Fin n → A) (k : Fin n) : ι × A × A :=
  (g k, s k, t k)

/-- The product over the blocks of the multinomial coefficients of a block pair type, with the
factor `0` for a block whose table does not sum to the size of the block. -/
def blockMultinomial [Fintype ι] [DecidableEq ι] [Fintype A] (g : Fin n → ι)
    (U : ι → A → A → ℕ) : ℕ :=
  ∏ r, if ∑ ab : A × A, U r ab.1 ab.2 = blockSize g r then
    Nat.multinomial univ (fun ab : A × A => U r ab.1 ab.2) else 0

/-- The row-block indicator matrix: the entry at `(s, α)` is `1` exactly when the block content of
`s` is `α`. -/
def rowBlockMatrix (K : Type*) [Zero K] [One K] [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] (g : Fin n → ι) : Matrix (Fin n → A) (ι → A → ℕ) K :=
  fun s α => if blockContent g s = α then 1 else 0

/-- The matrix of a function of the pair type. -/
def typeMatrix {K : Type*} [DecidableEq A] (P : (A → A → ℕ) → K) :
    Matrix (Fin n → A) (Fin n → A) K :=
  fun s t => P (pairType s t)

/-- Block pair types with entries at most `m`. -/
def tableBox (ι A : Type*) [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] (m : ℕ) :
    Finset (ι → A → A → ℕ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (m + 1)

/-- Pair types with entries at most `m`. -/
def typeBox (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) : Finset (A → A → ℕ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (m + 1)

/-- The number of pairs of strings with block contents `α`, `α'` and pair type `T`, as the sum over
the block pair types `U` with row sums `α`, column sums `α'` and `∑ r, U r = T` of their
multinomial products. -/
def sliceCount [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] (g : Fin n → ι)
    (α α' : ι → A → ℕ) (T : A → A → ℕ) : ℕ :=
  ∑ U ∈ tableBox ι A n,
    if (fun r a => ∑ b, U r a b) = α ∧ (fun r b => ∑ a, U r a b) = α' ∧
        (fun a b => ∑ r, U r a b) = T then blockMultinomial g U else 0

/-- Counting the elements of a filter by the fibres of a map. -/
theorem filterCard_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (f : α → β) :
    (univ.filter P).card = ∑ c, (univ.filter fun x => P x ∧ f x = c).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (s := univ.filter P) (t := univ)
    (fun x _ => Finset.mem_coe.mpr (mem_univ (f x)))]
  exact sum_congr rfl fun c _ => by rw [filter_filter]

/-- The block content of the first string is a row sum of the block pair type. -/
theorem blockContent_eq_sum_left [DecidableEq ι] [Fintype A] [DecidableEq A] (g : Fin n → ι)
    (s t : Fin n → A) (r : ι) (a : A) :
    blockContent g s r a = ∑ b, blockPairCount g s t r a b := by
  rw [blockContent, filterCard_eq_sum_fiber _ t]
  refine sum_congr rfl fun b _ => ?_
  rw [blockPairCount]
  exact congrArg Finset.card (filter_congr fun k _ => and_assoc)

/-- The block content of the second string is a column sum of the block pair type. -/
theorem blockContent_eq_sum_right [DecidableEq ι] [Fintype A] [DecidableEq A] (g : Fin n → ι)
    (s t : Fin n → A) (r : ι) (b : A) :
    blockContent g t r b = ∑ a, blockPairCount g s t r a b := by
  rw [blockContent, filterCard_eq_sum_fiber _ s]
  refine sum_congr rfl fun a _ => ?_
  rw [blockPairCount]
  exact congrArg Finset.card (filter_congr fun k _ =>
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩)

/-- The pair type is the sum over the blocks of the block pair type. -/
theorem pairType_eq_sum [Fintype ι] [DecidableEq ι] [DecidableEq A] (g : Fin n → ι)
    (s t : Fin n → A) (a b : A) :
    pairType s t a b = ∑ r, blockPairCount g s t r a b := by
  rw [pairType, filterCard_eq_sum_fiber _ g]
  refine sum_congr rfl fun r _ => ?_
  rw [blockPairCount]
  exact congrArg Finset.card (filter_congr fun k _ =>
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩)

/-- The size of a block is the total of its block pair type. -/
theorem blockSize_eq_sum [DecidableEq ι] [Fintype A] [DecidableEq A] (g : Fin n → ι)
    (s t : Fin n → A) (r : ι) :
    blockSize g r = ∑ ab : A × A, blockPairCount g s t r ab.1 ab.2 := by
  rw [blockSize, filterCard_eq_sum_fiber _ fun k => (s k, t k)]
  refine sum_congr rfl fun ab _ => ?_
  rw [blockPairCount]
  exact congrArg Finset.card (filter_congr fun k _ => by simp only [Prod.ext_iff])

/-- The block pair type counts the positions where the joint string takes a value. -/
theorem blockPairCount_eq_card [DecidableEq ι] [DecidableEq A] (g : Fin n → ι)
    (s t : Fin n → A) (r : ι) (a b : A) :
    blockPairCount g s t r a b = Fintype.card {k // jointString g s t k = (r, a, b)} := by
  rw [Fintype.card_subtype, blockPairCount]
  exact congrArg Finset.card (filter_congr fun k _ => by simp only [jointString, Prod.mk.injEq])

/-- A permutation preserving the blocks preserves the block pair type. -/
theorem blockPairCount_comp [DecidableEq ι] [DecidableEq A] (g : Fin n → ι) (s t : Fin n → A)
    {σ : Equiv.Perm (Fin n)} (hσ : g ∘ σ = g) :
    blockPairCount g (s ∘ σ) (t ∘ σ) = blockPairCount g s t := by
  funext r a b
  rw [blockPairCount, blockPairCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv σ fun k => ?_)
  have hk : g (σ k) = g k := congrFun hσ k
  simp only [Function.comp_apply, hk]

/-- Two maps with the same fibre sizes: the permutations carrying the first to the second are as
many as the permutations fixing the first, the product of the factorials of its fibre sizes. -/
theorem card_perm_comp_eq_of_fiber {C : Type*} [Fintype C] [DecidableEq C] {f h : Fin n → C}
    (hfh : ∀ c, Fintype.card {k // h k = c} = Fintype.card {k // f k = c}) :
    (univ.filter fun π : Equiv.Perm (Fin n) => f ∘ π = h).card =
      ∏ c, (Fintype.card {k // f k = c}).factorial := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = h i :=
    ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hfh c),
      fun i => Equiv.ofFiberEquiv_map _ i⟩
  rw [← Fintype.card_subtype]
  have e : {π : Equiv.Perm (Fin n) // f ∘ π = h} ≃ {π : Equiv.Perm (Fin n) // f ∘ π = f} :=
    Equiv.subtypeEquiv (Equiv.mulRight σ⁻¹) fun π => by
      constructor
      · intro hπ
        funext i
        have h1 : f (π (σ⁻¹ i)) = h (σ⁻¹ i) := congrFun hπ (σ⁻¹ i)
        have h2 := hσ (σ⁻¹ i)
        have h3 : σ (σ⁻¹ i) = i := Equiv.apply_symm_apply σ i
        rw [h3] at h2
        change f (π (σ⁻¹ i)) = f i
        rw [h1, ← h2]
      · intro hπ
        funext i
        have h1 : f (π (σ⁻¹ (σ i))) = f (σ i) := congrFun hπ (σ i)
        have h3 : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
        rw [h3] at h1
        change f (π i) = h i
        rw [h1, hσ]
  rw [Fintype.card_congr e, DomMulAct.stabilizer_card]

/-- A block pair type whose blocks sum to the block sizes is the block pair type of a pair of
strings. -/
theorem exists_blockPairCount_eq [DecidableEq ι] [Fintype A] [DecidableEq A] (g : Fin n → ι)
    (U : ι → A → A → ℕ) (hU : ∀ r, ∑ ab : A × A, U r ab.1 ab.2 = blockSize g r) :
    ∃ s t : Fin n → A, blockPairCount g s t = U := by
  have e : ∀ r, {k // g k = r} ≃ Σ ab : A × A, Fin (U r ab.1 ab.2) := fun r =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sigma, Fintype.card_subtype]
      simp only [Fintype.card_fin]
      exact (hU r).symm)
  obtain ⟨h, hh⟩ : ∃ h : Fin n → A × A, ∀ r (x : {k // g k = r}), h x.1 = (e r x).1 :=
    ⟨fun k => (e (g k) ⟨k, rfl⟩).1, by rintro r ⟨k, rfl⟩; rfl⟩
  refine ⟨fun k => (h k).1, fun k => (h k).2, ?_⟩
  funext r a b
  rw [blockPairCount, ← Fintype.card_subtype]
  have e1 : {k // g k = r ∧ (h k).1 = a ∧ (h k).2 = b} ≃
      {x : {k // g k = r} // (e r x).1 = (a, b)} :=
    { toFun := fun k => ⟨⟨k.1, k.2.1⟩, by
        rw [← hh r ⟨k.1, k.2.1⟩]
        exact Prod.ext k.2.2.1 k.2.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, by rw [hh r x.1, x.2], by rw [hh r x.1, x.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e1,
    Fintype.card_congr ((e r).subtypeEquiv (p := fun x => (e r x).1 = (a, b))
      (q := fun y => y.1 = (a, b)) fun _ => Iff.rfl),
    Fintype.card_congr (Equiv.sigmaSubtype (β := fun ab : A × A => Fin (U r ab.1 ab.2)) (a, b)),
    Fintype.card_fin]

/-- The number of pairs of strings with block pair type `U`: the product over the blocks of the
multinomial coefficients of `U r`, for every number of positions. -/
theorem card_blockPairCount_eq [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (g : Fin n → ι) (U : ι → A → A → ℕ) :
    (univ.filter fun p : (Fin n → A) × (Fin n → A) => blockPairCount g p.1 p.2 = U).card =
      blockMultinomial g U := by
  by_cases hU : ∀ r, ∑ ab : A × A, U r ab.1 ab.2 = blockSize g r
  · have hM : blockMultinomial g U =
        ∏ r, Nat.multinomial univ (fun ab : A × A => U r ab.1 ab.2) :=
      prod_congr rfl fun r _ => if_pos (hU r)
    obtain ⟨s0, t0, h0⟩ := exists_blockPairCount_eq g U hU
    have hmaps : ((univ.filter fun σ : Equiv.Perm (Fin n) => g ∘ σ = g :
        Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).MapsTo
        (fun σ : Equiv.Perm (Fin n) => (s0 ∘ ⇑σ, t0 ∘ ⇑σ))
        (univ.filter fun p : (Fin n → A) × (Fin n → A) => blockPairCount g p.1 p.2 = U) := by
      intro σ hσ
      rw [Finset.mem_coe, mem_filter] at hσ
      exact mem_filter.mpr ⟨mem_univ _, (blockPairCount_comp g s0 t0 hσ.2).trans h0⟩
    have hfib : ∀ p ∈ (univ.filter fun p : (Fin n → A) × (Fin n → A) =>
        blockPairCount g p.1 p.2 = U),
        ((univ.filter fun σ : Equiv.Perm (Fin n) => g ∘ σ = g).filter
          fun σ : Equiv.Perm (Fin n) => (s0 ∘ ⇑σ, t0 ∘ ⇑σ) = p).card =
          ∏ x : ι × A × A, (U x.1 x.2.1 x.2.2).factorial := by
      intro p hp
      have hpU := (mem_filter.mp hp).2
      rw [filter_filter]
      have hc : (univ.filter fun σ : Equiv.Perm (Fin n) => g ∘ σ = g ∧ (s0 ∘ σ, t0 ∘ σ) = p) =
          univ.filter fun σ : Equiv.Perm (Fin n) =>
            jointString g s0 t0 ∘ σ = jointString g p.1 p.2 :=
        filter_congr fun σ _ => by
          simp only [funext_iff, Function.comp_apply, jointString, Prod.ext_iff, forall_and]
      rw [hc, card_perm_comp_eq_of_fiber]
      · refine prod_congr rfl fun x _ => ?_
        obtain ⟨r, a, b⟩ := x
        rw [← blockPairCount_eq_card, h0]
      · rintro ⟨r, a, b⟩
        rw [← blockPairCount_eq_card, ← blockPairCount_eq_card, hpU, h0]
    have hsum := card_eq_sum_card_fiberwise hmaps
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul] at hsum
    have hY : (univ.filter fun σ : Equiv.Perm (Fin n) => g ∘ σ = g).card =
        ∏ r, (blockSize g r).factorial := by
      rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
      exact prod_congr rfl fun r _ => by rw [blockSize, Fintype.card_subtype]
    have hprod : ∏ x : ι × A × A, (U x.1 x.2.1 x.2.2).factorial =
        ∏ r, ∏ ab : A × A, (U r ab.1 ab.2).factorial :=
      Fintype.prod_prod_type' (fun r (ab : A × A) => (U r ab.1 ab.2).factorial)
    have hspec : ∏ r, (blockSize g r).factorial =
        (∏ x : ι × A × A, (U x.1 x.2.1 x.2.2).factorial) *
          ∏ r, Nat.multinomial univ (fun ab : A × A => U r ab.1 ab.2) := by
      rw [hprod, ← prod_mul_distrib]
      exact prod_congr rfl fun r _ => by rw [Nat.multinomial_spec, hU r]
    have hpos : 0 < ∏ x : ι × A × A, (U x.1 x.2.1 x.2.2).factorial :=
      prod_pos fun x _ => Nat.factorial_pos _
    rw [hM]
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← hsum, hY, hspec, mul_comm]
  · obtain ⟨r, hr⟩ := not_forall.mp hU
    rw [blockMultinomial, prod_eq_zero (mem_univ r) (if_neg hr), card_eq_zero,
      filter_eq_empty_iff]
    intro p _ hp
    exact hr (by rw [blockSize_eq_sum g p.1 p.2 r, hp])

/-- The slice identity: the entry `(α, α')` of `Rᵀ * M(P) * R` is the sum over the block pair types
with row sums `α` and column sums `α'` of `P` at their pair type times their multinomial
product, for every number of positions. -/
theorem rowBlockMatrix_slice {K : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] (g : Fin n → ι) (P : (A → A → ℕ) → K) (α α' : ι → A → ℕ) :
    ((Matrix.transpose (rowBlockMatrix (A := A) K g) * typeMatrix P :
        Matrix (ι → A → ℕ) (Fin n → A) K) * rowBlockMatrix (A := A) K g :
        Matrix (ι → A → ℕ) (ι → A → ℕ) K) α α' =
      ∑ U ∈ tableBox ι A n,
        if (fun r a => ∑ b, U r a b) = α ∧ (fun r b => ∑ a, U r a b) = α' then
          P (fun a b => ∑ r, U r a b) * (blockMultinomial g U : K) else 0 := by
  have hterm : ∀ p : (Fin n → A) × (Fin n → A),
      rowBlockMatrix K g p.1 α * typeMatrix P p.1 p.2 * rowBlockMatrix K g p.2 α' =
        if (fun r a => ∑ b, blockPairCount g p.1 p.2 r a b) = α ∧
            (fun r b => ∑ a, blockPairCount g p.1 p.2 r a b) = α' then
          P (fun a b => ∑ r, blockPairCount g p.1 p.2 r a b) else 0 := by
    rintro ⟨s, t⟩
    have hl : blockContent g s = fun r a => ∑ b, blockPairCount g s t r a b :=
      funext fun r => funext fun a => blockContent_eq_sum_left g s t r a
    have hr : blockContent g t = fun r b => ∑ a, blockPairCount g s t r a b :=
      funext fun r => funext fun b => blockContent_eq_sum_right g s t r b
    have hp : pairType s t = fun a b => ∑ r, blockPairCount g s t r a b :=
      funext fun a => funext fun b => pairType_eq_sum g s t a b
    simp only [rowBlockMatrix, typeMatrix]
    rw [hl, hr, hp]
    rcases em ((fun r a => ∑ b, blockPairCount g s t r a b) = α) with h1 | h1 <;>
      rcases em ((fun r b => ∑ a, blockPairCount g s t r a b) = α') with h2 | h2
    · rw [if_pos h1, if_pos h2, if_pos (And.intro h1 h2), one_mul, mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (not_and_of_not_right _ h2), mul_zero]
    · rw [if_neg h1, if_pos h2, if_neg (not_and_of_not_left _ h1), zero_mul, zero_mul]
    · rw [if_neg h1, if_neg h2, if_neg (not_and_of_not_left _ h1), mul_zero]
  have hmaps : ∀ p ∈ (univ : Finset ((Fin n → A) × (Fin n → A))),
      blockPairCount g p.1 p.2 ∈ tableBox ι A n := by
    intro p _
    simp only [tableBox, Fintype.mem_piFinset, mem_range]
    intro r a b
    unfold blockPairCount
    exact Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))
  calc ((Matrix.transpose (rowBlockMatrix (A := A) K g) * typeMatrix P :
        Matrix (ι → A → ℕ) (Fin n → A) K) * rowBlockMatrix (A := A) K g :
        Matrix (ι → A → ℕ) (ι → A → ℕ) K) α α'
      = ∑ t, (∑ s, rowBlockMatrix K g s α * typeMatrix P s t) * rowBlockMatrix K g t α' := rfl
    _ = ∑ p : (Fin n → A) × (Fin n → A),
          rowBlockMatrix K g p.1 α * typeMatrix P p.1 p.2 * rowBlockMatrix K g p.2 α' := by
        refine Eq.trans ?_ (Fintype.sum_prod_type' fun s t =>
          rowBlockMatrix K g s α * typeMatrix P s t * rowBlockMatrix K g t α').symm
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ U ∈ tableBox ι A n, ∑ p ∈ univ.filter fun p : (Fin n → A) × (Fin n → A) =>
          blockPairCount g p.1 p.2 = U,
          rowBlockMatrix K g p.1 α * typeMatrix P p.1 p.2 * rowBlockMatrix K g p.2 α' :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
        refine sum_congr rfl fun U _ => ?_
        have hc : ∀ p ∈ univ.filter fun p : (Fin n → A) × (Fin n → A) =>
            blockPairCount g p.1 p.2 = U,
            rowBlockMatrix K g p.1 α * typeMatrix P p.1 p.2 * rowBlockMatrix K g p.2 α' =
              if (fun r a => ∑ b, U r a b) = α ∧ (fun r b => ∑ a, U r a b) = α' then
                P (fun a b => ∑ r, U r a b) else 0 := by
          intro p hp
          rw [hterm p, (mem_filter.mp hp).2]
        rw [sum_congr rfl hc, sum_const, card_blockPairCount_eq, nsmul_eq_mul]
        split_ifs
        · exact mul_comm _ _
        · exact mul_zero _

/-- The slice identity grouped by the pair type: the entry `(α, α')` of `Rᵀ * M(P) * R` is
`∑ T, P T * sliceCount g α α' T`, for every number of positions. -/
theorem rowBlockMatrix_slice_type {K : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (g : Fin n → ι) (P : (A → A → ℕ) → K) (α α' : ι → A → ℕ) :
    ((Matrix.transpose (rowBlockMatrix (A := A) K g) * typeMatrix P :
        Matrix (ι → A → ℕ) (Fin n → A) K) * rowBlockMatrix (A := A) K g :
        Matrix (ι → A → ℕ) (ι → A → ℕ) K) α α' =
      ∑ T ∈ typeBox A (Fintype.card ι * n), P T * (sliceCount g α α' T : K) := by
  rw [rowBlockMatrix_slice]
  simp only [sliceCount, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U hU => ?_
  have hT : (fun a b => ∑ r, U r a b) ∈ typeBox A (Fintype.card ι * n) := by
    simp only [tableBox, Fintype.mem_piFinset, mem_range] at hU
    simp only [typeBox, Fintype.mem_piFinset, mem_range]
    intro a b
    refine Nat.lt_succ_of_le ?_
    calc ∑ r, U r a b ≤ ∑ _r : ι, n := sum_le_sum fun r _ => Nat.le_of_lt_succ (hU r a b)
      _ = Fintype.card ι * n := by rw [sum_const, card_univ, smul_eq_mul]
  by_cases h : (fun r a => ∑ b, U r a b) = α ∧ (fun r b => ∑ a, U r a b) = α'
  · rw [if_pos h]
    symm
    calc ∑ T ∈ typeBox A (Fintype.card ι * n), P T * ((if (fun r a => ∑ b, U r a b) = α ∧
            (fun r b => ∑ a, U r a b) = α' ∧ (fun a b => ∑ r, U r a b) = T
            then blockMultinomial g U else 0 : ℕ) : K)
        = ∑ T ∈ typeBox A (Fintype.card ι * n),
            if (fun a b => ∑ r, U r a b) = T then P T * (blockMultinomial g U : K) else 0 := by
          refine sum_congr rfl fun T _ => ?_
          by_cases hT' : (fun a b => ∑ r, U r a b) = T
          · rw [if_pos (And.intro h.1 (And.intro h.2 hT')), if_pos hT']
          · rw [if_neg (fun h' => hT' h'.2.2), if_neg hT', Nat.cast_zero, mul_zero]
      _ = P (fun a b => ∑ r, U r a b) * (blockMultinomial g U : K) := by
          rw [sum_ite_eq, if_pos hT]
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun T _ => ?_
    rw [if_neg (fun h' => h (And.intro h'.1 h'.2.1)), Nat.cast_zero, mul_zero]

/-- At two positions in one block over two letters, the block pair type with one position
`(0, 0)` and one position `(1, 1)` is carried by exactly two pairs of strings. The value of
`blockMultinomial` is checked by `decide` on this one fixed object. -/
theorem card_blockPairCount_two_nonvacuous :
    (univ.filter fun p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) =>
      blockPairCount (fun _ : Fin 2 => ()) p.1 p.2 =
        fun _ a b => if a = b then 1 else 0).card = 2 := by
  rw [card_blockPairCount_eq]
  decide

end DepolarizingThreshold
