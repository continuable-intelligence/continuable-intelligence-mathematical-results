import RotaBinary.OnesExchangeOrbit
import RotaBinary.LaplacePartition

/-!
# Pair windows

The chain law (`exists_columnNormal_of_chain`) fills the windows `(c, c + 1)` of an invertible
`Φ`, a cycle through the six coordinates. The same proof runs on the windows
`(c, pairPartner c)` of the perfect matching `{0, 1}, {2, 3}, {4, 5}`, where the columns `c` and
`pairPartner c` share one window (`PairWindow`).

**Pair window law** (`exists_columnNormal_of_pairWindow`): if the rows other than `i0` are placed
by `σ0` so that every column is independent and lies in the kernels of the rows `c` and
`pairPartner c` of an invertible `Φ`, every basis as row `i0` completes the placement to one
with independent column normals. The Laplace partition over `𝔽₂`, applied twice
(`exists_perm_pairPartner_minor`), orders the basis so that the minor of `Φ` times the basis on
the rows `c, pairPartner c` and the columns `f c, f (pairPartner c)` is one for every `c`; column
`c` then lies in the kernel of one form on its window, and the two forms of one window are
independent.

**A member of the remainder after the chain law.** The frame `(e, e, J - I, uJ_0, uJ_0)` has no
chain at any row (`chainRemainderSix_allOnesFrame`) and no meeting triple
(`not_meetingTriple_allOnesFrame`), and it has a pair window at the row `2`
(`pairWindow_allOnesFrame`), with the windows `span (e_0, e_1, e_2, e_3)`,
`span (e_2, e_3, e_4, e_5)` and `span (e_4, e_5, J, e_1)`. So `R2' 5` is the
placement of the members of the remainder after the chain law with no pair window at any row
(`r2'_five_iff_pairWindowRemainder`), and the same reduction holds on the frames without a
meeting triple (`noMeetingTriple_iff_pairWindowRemainder`).

**Three distinct alphabet rows give a meeting triple** (`meetingTriple_of_alphabet_rows`),
whatever the other two rows are.

## decide sites

`pairBlocks` and `pairPartner_pairPartner` (one fixed equivalence and one fixed involution),
`allOnesPairWindowPlacement` (inverse laws of five fixed permutations),
`allOnesPairWindowFormsInv_spec` (a fixed inverse), `allOnesPairWindow_ker` (the window entries
of the fixed frame), `allOnesPairWindowLeftInverse_spec` (fixed left inverses of the six columns),
the fixed value `(2 : ZMod 2) = 0` and the inequalities of fixed indices `(0 : Fin 3) ≠ 1`,
`(0 : Fin 3) ≠ 2`, `(1 : Fin 3) ≠ 2`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The partner of a coordinate in the perfect matching `{0, 1}, {2, 3}, {4, 5}`. -/
def pairPartner (c : Fin 6) : Fin 6 :=
  (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6) c

/-- The partner of the partner is the coordinate itself. -/
theorem pairPartner_pairPartner (c : Fin 6) : pairPartner (pairPartner c) = c := by
  fin_cases c <;> rfl

/-- **Pair window** at the row `i0`: the other rows are placed by `σ0` with every column
independent and inside the kernels of the rows `c` and `pairPartner c` of one invertible `Φ`. -/
def PairWindow (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i0 : Fin 5) : Prop :=
  ∃ (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (σ0 : Fin 5 → Equiv.Perm (Fin 6)),
    Φ.det ≠ 0 ∧
    (∀ c i, i ≠ i0 →
      (Φ *ᵥ A i (σ0 i c)) c = 0 ∧ (Φ *ᵥ A i (σ0 i c)) (pairPartner c) = 0) ∧
    ∀ c, LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c)

/-- The coordinates in three blocks of two: `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def pairBlocks : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | Sum.inl a => (![0, 1] : Fin 2 → Fin 6) a
    | Sum.inr (Sum.inl a) => (![2, 3] : Fin 2 → Fin 6) a
    | Sum.inr (Sum.inr a) => (![4, 5] : Fin 2 → Fin 6) a
  invFun c := (![Sum.inl 0, Sum.inl 1, Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
    Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)] : Fin 6 → Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) c
  left_inv x := by
    rcases x with a | a | a <;> fin_cases a <;> rfl
  right_inv c := by
    fin_cases c <;> rfl

/-- A `2 × 2` matrix over `𝔽₂` with nonzero determinant has minor one. -/
theorem minor_two_eq_one_of_det_ne_zero (N : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h : N.det ≠ 0) :
    N 0 0 * N 1 1 + N 0 1 * N 1 0 = 1 := by
  rw [Matrix.det_fin_two, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] at h
  exact zmod_two_eq_one_of_ne_zero _ h

/-- **Three blocks of the Laplace partition.** For an invertible `M` over `𝔽₂` some bijection
`f` makes every minor on the rows `c, pairPartner c` and the columns `f c, f (pairPartner c)`
equal to one. -/
theorem exists_perm_pairPartner_minor (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ f : Equiv.Perm (Fin 6), ∀ c,
      M c (f c) * M (pairPartner c) (f (pairPartner c)) +
        M c (f (pairPartner c)) * M (pairPartner c) (f c) = 1 := by
  have hM' : (M.submatrix pairBlocks pairBlocks).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hM
  obtain ⟨τ, hτ1, hτ2⟩ := exists_laplace_partition _ hM'
  obtain ⟨τ', hτ1', hτ2'⟩ := exists_laplace_partition _ hτ2
  let f : Equiv.Perm (Fin 6) :=
    pairBlocks.symm.trans (((Equiv.sumCongr (Equiv.refl (Fin 2)) τ').trans τ).trans pairBlocks)
  have e0 : M 0 (f 0) * M 1 (f 1) + M 0 (f 1) * M 1 (f 0) = 1 :=
    minor_two_eq_one_of_det_ne_zero _ hτ1
  have e1 : M 2 (f 2) * M 3 (f 3) + M 2 (f 3) * M 3 (f 2) = 1 :=
    minor_two_eq_one_of_det_ne_zero _ hτ1'
  have e2 : M 4 (f 4) * M 5 (f 5) + M 4 (f 5) * M 5 (f 4) = 1 :=
    minor_two_eq_one_of_det_ne_zero _ hτ2'
  refine ⟨f, fun c => ?_⟩
  fin_cases c
  · exact e0
  · change M 1 (f 1) * M 0 (f 0) + M 1 (f 0) * M 0 (f 1) = 1
    linear_combination e0
  · exact e1
  · change M 3 (f 3) * M 2 (f 2) + M 3 (f 2) * M 2 (f 3) = 1
    linear_combination e1
  · exact e2
  · change M 5 (f 5) * M 4 (f 4) + M 5 (f 4) * M 4 (f 5) = 1
    linear_combination e2

/-- **Pair window law.** If the rows other than `i0` are placed by `σ0` so that every column is
independent and lies in the kernels of the rows `c` and `pairPartner c` of an invertible `Φ`,
every basis as row `i0` completes the placement to one with independent column normals. -/
theorem exists_columnNormal_of_pairWindow (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i0 : Fin 5)
    (h : PairWindow A i0) (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  have hP : (Φ * colMat (A i0)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hΦ (det_colMat_ne_zero hA0)
  obtain ⟨f, hf⟩ := exists_perm_pairPartner_minor _ hP
  have hPe : ∀ s t, (Φ * colMat (A i0)) s t = (Φ *ᵥ A i0 t) s := fun s t => by
    simp only [Matrix.mul_apply, colMat, of_apply, mulVec, dotProduct]
  have hm : ∀ c, (Φ *ᵥ A i0 (f c)) c * (Φ *ᵥ A i0 (f (pairPartner c))) (pairPartner c) +
      (Φ *ᵥ A i0 (f (pairPartner c))) c * (Φ *ᵥ A i0 (f c)) (pairPartner c) = 1 := fun c => by
    rw [← hPe, ← hPe, ← hPe, ← hPe]
    exact hf c
  set σ : Fin 5 → Equiv.Perm (Fin 6) := fun i => if i = i0 then f else σ0 i with hσdef
  have hσ0 : σ i0 = f := by simp only [hσdef, if_pos rfl]
  have hσi : ∀ i, i ≠ i0 → σ i = σ0 i := fun i hi => by simp only [hσdef, if_neg hi]
  have hmv : ∀ (c : Fin 6) (l : Fin 5 → ZMod 2) (v : Fin 5 → Fin 6 → ZMod 2),
      (Φ *ᵥ ∑ i, l i • v i) c = ∑ i, l i * (Φ *ᵥ v i) c := fun c l v => by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨σ, (linearIndependent_columnNormal_iff A σ).2 ⟨fun c => ?_, fun z hz => ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro l hl
    have hca : l i0 * (Φ *ᵥ A i0 (f c)) c = 0 := by
      have h : (Φ *ᵥ ∑ i, l i • A i (σ i c)) c = (Φ *ᵥ 0) c := by rw [hl]
      rw [hmv c l (fun i => A i (σ i c)), Matrix.mulVec_zero, Pi.zero_apply,
        Finset.sum_eq_single i0 (fun j _ hj => by rw [hσi j hj, (hker c j hj).1, mul_zero])
          (fun h => absurd (Finset.mem_univ i0) h), hσ0] at h
      exact h
    have hcb : l i0 * (Φ *ᵥ A i0 (f c)) (pairPartner c) = 0 := by
      have h : (Φ *ᵥ ∑ i, l i • A i (σ i c)) (pairPartner c) =
          (Φ *ᵥ 0) (pairPartner c) := by rw [hl]
      rw [hmv (pairPartner c) l (fun i => A i (σ i c)), Matrix.mulVec_zero, Pi.zero_apply,
        Finset.sum_eq_single i0 (fun j _ hj => by rw [hσi j hj, (hker c j hj).2, mul_zero])
          (fun h => absurd (Finset.mem_univ i0) h), hσ0] at h
      exact h
    have hl0 : l i0 = 0 := by
      by_contra hne
      rw [zmod_two_eq_one_of_ne_zero _ hne, one_mul] at hca hcb
      have h1 := hm c
      rw [hca, hcb, zero_mul, mul_zero, zero_add] at h1
      exact zero_ne_one h1
    have hsub : ∑ i : {i // i ≠ i0}, l i.1 • A i.1 (σ0 i.1 c) = 0 := by
      have h1 : ∑ i ∈ univ.erase i0, l i • A i (σ i c) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hl0, zero_smul, zero_add] at hl
        exact hl
      rw [Finset.sum_subtype (univ.erase i0) (p := fun i => i ≠ i0) (F := inferInstance)
        (fun x => by simp)] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [hσi i.1 i.2]
    have h2 := (Fintype.linearIndependent_iff.1 (hind c)) (fun i => l i.1) hsub
    intro i
    by_cases hi : i = i0
    · rw [hi]
      exact hl0
    · exact h2 ⟨i, hi⟩
  · set ν : Fin 6 → (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun c =>
      (Φ *ᵥ A i0 (f c)) (pairPartner c) • (LinearMap.proj c).comp (Matrix.mulVecLin Φ) +
        (Φ *ᵥ A i0 (f c)) c • (LinearMap.proj (pairPartner c)).comp (Matrix.mulVecLin Φ)
      with hνdef
    have hν : ∀ c v, ν c v = (Φ *ᵥ A i0 (f c)) (pairPartner c) * (Φ *ᵥ v) c +
        (Φ *ᵥ A i0 (f c)) c * (Φ *ᵥ v) (pairPartner c) := fun c v => by
      simp only [hνdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Matrix.mulVecLin_apply, smul_eq_mul]
    have hkerν : ∀ c, Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) ≤
        LinearMap.ker (ν c) := fun c => by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hν]
      by_cases hi : i = i0
      · rw [hi, hσ0, mul_comm]
        exact CharTwo.add_self_eq_zero _
      · rw [hσi i hi, (hker c i hi).1, (hker c i hi).2, mul_zero, mul_zero, add_zero]
    have hw : ∀ c, (Φ *ᵥ z) c = 0 := fun c => by
      have h1 := LinearMap.mem_ker.1 (hkerν c (hz c))
      have h2 := LinearMap.mem_ker.1 (hkerν (pairPartner c) (hz (pairPartner c)))
      rw [hν] at h1 h2
      rw [pairPartner_pairPartner] at h2
      have h3 := hm c
      have h4 : (2 : ZMod 2) = 0 := by decide
      linear_combination (Φ *ᵥ A i0 (f (pairPartner c))) c * h1 +
        (Φ *ᵥ A i0 (f c)) c * h2 - (Φ *ᵥ z) c * h3 -
        ((Φ *ᵥ A i0 (f c)) c * (Φ *ᵥ A i0 (f (pairPartner c))) c * (Φ *ᵥ z) (pairPartner c)) * h4
    exact Matrix.eq_zero_of_mulVec_eq_zero hΦ (funext hw)

/-- The forms of the pair window of `(e, e, J - I, uJ_0, uJ_0)` at the row `2`:
`x_4, x_5, x_0, x_1, x_0 + x_2, x_0 + x_3`. -/
def allOnesPairWindowForms : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0]]

/-- The inverse of the forms. -/
def allOnesPairWindowFormsInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]]

/-- The inverse reads the identity. -/
theorem allOnesPairWindowFormsInv_spec : ∀ i j : Fin 6,
    (allOnesPairWindowFormsInv * allOnesPairWindowForms) i j = if i = j then 1 else 0 := by
  decide

theorem allOnesPairWindowForms_det : allOnesPairWindowForms.det ≠ 0 := by
  have h : allOnesPairWindowFormsInv * allOnesPairWindowForms = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact allOnesPairWindowFormsInv_spec i j
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

/-- The pair window placement of `(e, e, J - I, uJ_0, uJ_0)`: row `i` puts its vector `σ i c`
into column `c`; the row `2` is free. -/
def allOnesPairWindowPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![0, 1, 2, 3, 4, 5],
    ![2, 3, 4, 5, 0, 1], ![3, 2, 5, 4, 1, 0]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![0, 1, 2, 3, 4, 5],
    ![4, 5, 0, 1, 2, 3], ![5, 4, 1, 0, 3, 2]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every entry of column `c` off the row `2` lies in the window of `c`. -/
theorem allOnesPairWindow_ker : ∀ (c : Fin 6) (i : Fin 5), i ≠ 2 →
    (allOnesPairWindowForms *ᵥ
      twoWindowFrame complementBasis allOnesRow allOnesRow i (allOnesPairWindowPlacement i c)) c =
        0 ∧
    (allOnesPairWindowForms *ᵥ
      twoWindowFrame complementBasis allOnesRow allOnesRow i (allOnesPairWindowPlacement i c))
        (pairPartner c) = 0 := by
  decide

/-- A left inverse of column `c` off the row `2`: row `i` reads the coefficient of the entry of
row `i`. -/
def allOnesPairWindowLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0]],
    ![![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c`. -/
theorem allOnesPairWindowLeftInverse_spec : ∀ (c : Fin 6) (i : Fin 5), i ≠ 2 → ∀ j : Fin 5,
    (allOnesPairWindowLeftInverse c *ᵥ
      twoWindowFrame complementBasis allOnesRow allOnesRow i (allOnesPairWindowPlacement i c)) j =
        if i = j then 1 else 0 := by
  decide

theorem allOnesPairWindow_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 2} =>
      twoWindowFrame complementBasis allOnesRow allOnesRow i.1
        (allOnesPairWindowPlacement i.1 c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  have hsub := hstd.comp (Subtype.val : {i : Fin 5 // i ≠ 2} → Fin 5) Subtype.val_injective
  refine LinearIndependent.of_comp (Matrix.mulVecLin (allOnesPairWindowLeftInverse c)) ?_
  convert hsub using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact allOnesPairWindowLeftInverse_spec c i.1 i.2 j

/-- **The frame `(e, e, J - I, uJ_0, uJ_0)` has a pair window at the row `2`.** -/
theorem pairWindow_allOnesFrame :
    PairWindow (twoWindowFrame complementBasis allOnesRow allOnesRow) 2 :=
  ⟨allOnesPairWindowForms, allOnesPairWindowPlacement, allOnesPairWindowForms_det,
    allOnesPairWindow_ker, allOnesPairWindow_column_indep⟩

/-- **The pair window law places a member of the remainder after the chain law with no meeting
triple.** -/
theorem allOnesFrame_pairWindow_placed :
    ChainRemainderSix (twoWindowFrame complementBasis allOnesRow allOnesRow) ∧
      ¬ MeetingTriple (twoWindowFrame complementBasis allOnesRow allOnesRow) ∧
        PairWindow (twoWindowFrame complementBasis allOnesRow allOnesRow) 2 ∧
          ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
            (columnNormal (twoWindowFrame complementBasis allOnesRow allOnesRow) σ) :=
  ⟨chainRemainderSix_allOnesFrame, not_meetingTriple_allOnesFrame, pairWindow_allOnesFrame,
    exists_columnNormal_of_pairWindow _ 2 pairWindow_allOnesFrame
      (chainRemainderSix_allOnesFrame.1.1 2)⟩

/-- **`R2' 5` is the placement of the remainder after the chain law with no pair
window at any row.** -/
theorem r2'_five_iff_pairWindowRemainder :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A →
      (∀ i0, ¬ PairWindow A i0) →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_chainRemainderSix]
  constructor
  · intro h A hA _
    exact h A hA
  · intro h A hA
    by_cases hw : ∃ i0, PairWindow A i0
    · obtain ⟨i0, hi0⟩ := hw
      exact exists_columnNormal_of_pairWindow A i0 hi0 (hA.1.1 i0)
    · exact h A hA fun i0 hi0 => hw ⟨i0, hi0⟩

/-- **The frames without a meeting triple reduce to those with no pair window at any row.** -/
theorem noMeetingTriple_iff_pairWindowRemainder :
    (∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → ¬ MeetingTriple A →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ)) ↔
    ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → (∀ i0, ¬ PairWindow A i0) →
      ¬ MeetingTriple A →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  constructor
  · intro h A hA _ hM
    exact h A hA hM
  · intro h A hA hM
    by_cases hw : ∃ i0, PairWindow A i0
    · obtain ⟨i0, hi0⟩ := hw
      exact exists_columnNormal_of_pairWindow A i0 hi0 (hA.1.1 i0)
    · exact h A hA (fun i0 hi0 => hw ⟨i0, hi0⟩) hM

/-- **Three distinct alphabet rows give a meeting triple**, whatever the other rows are. -/
theorem meetingTriple_of_alphabet_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i j l : Fin 5)
    (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b) (hi : A i = alphabetBasis (b 0))
    (hj : A j = alphabetBasis (b 1)) (hl : A l = alphabetBasis (b 2)) : MeetingTriple A := by
  refine ⟨i, j, l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RowsMeet
    rw [hi, hj]
    exact alphabetBasis_rowsMeet _ _
  · unfold RowsMeet
    rw [hi, hl]
    exact alphabetBasis_rowsMeet _ _
  · unfold RowsMeet
    rw [hj, hl]
    exact alphabetBasis_rowsMeet _ _
  · unfold RowNotIn
    rw [hi, hj]
    exact alphabetBasis_rowNotIn (hb.ne (by decide))
  · unfold RowNotIn
    rw [hi, hl]
    exact alphabetBasis_rowNotIn (hb.ne (by decide))
  · unfold RowNotIn
    rw [hj, hl]
    exact alphabetBasis_rowNotIn (hb.ne (by decide))

end RotaBinary
