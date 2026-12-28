import RotaBinary.PairWindow

/-!
# Windows on two cycles

Let an equivalence `e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)` split the coordinates into two
cycles, `splitNext e c` being the next coordinate on the cycle of `c`. A **window on two cycles**
at the row `i0` (`SplitWindow`) places the other rows by `σ0` so that every column is independent
and lies in the kernels of the rows `c` and `splitNext e c` of one invertible `Φ`. At order six the
cycle types `4 + 2` (`a = 3, b = 1`) and `3 + 3` (`a = b = 2`) are of this form; the chain law
covers the single cycle `6` and the pair window law the type `2 + 2 + 2`.

**Split support law** (`exists_perm_ones_split_zero`): for an invertible `P` over `𝔽₂` and two
cycles of length at least two there is a bijection `f` with `P c (f c) = 1` for every `c` and one
zero `P (next s) (f s) = 0` on each cycle. The Laplace partition along the two cycles gives two
invertible diagonal blocks, and the support cycle law on each block gives the ones and the zero.

**Window law on two cycles** (`exists_columnNormal_of_splitWindow`): a window on two cycles at `i0`
and any basis as row `i0` give a placement with independent column normals. Column `c` together
with `C (f c)` lies in the kernel of `φ (next c) + P (next c) (f c) • φ c`, so the
`Φ`-coordinates of a vector in every column span obey `w (next c) = P (next c) (f c) * w c` and
vanish on each cycle from its zero onwards.

Hence `R2' 5` is the placement of the members of the remainder after the chain law
with no pair window and no window on two cycles at any row
(`r2'_five_iff_splitWindowRemainder`), and the same reduction holds on the frames without a
meeting triple (`noMeetingTriple_iff_splitWindowRemainder`). The frame whose rows are all the
coordinate basis has a window on the cycles `(0 1 2) (3 4 5)` at the row `4`
(`splitWindow_coordRowsFrame`).

## decide sites

One fixed certificate: the values of the fixed equivalence `splitThreeThree` and of the four
fixed permutations `coordSplitPlacement` (their inverse laws, the window entries
`coordSplitPlacement_ker` and the injectivity of each column `coordSplitPlacement_injective`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The next coordinate on its cycle when `e` splits the coordinates into two cycles. -/
def splitNext {N a b : ℕ} (e : Fin N ≃ Fin (a + 1) ⊕ Fin (b + 1)) (c : Fin N) : Fin N :=
  e.symm (Sum.map (· + 1) (· + 1) (e c))

theorem splitNext_inl {N a b : ℕ} (e : Fin N ≃ Fin (a + 1) ⊕ Fin (b + 1)) (s : Fin (a + 1)) :
    splitNext e (e.symm (Sum.inl s)) = e.symm (Sum.inl (s + 1)) := by
  simp [splitNext]

theorem splitNext_inr {N a b : ℕ} (e : Fin N ≃ Fin (a + 1) ⊕ Fin (b + 1)) (s : Fin (b + 1)) :
    splitNext e (e.symm (Sum.inr s)) = e.symm (Sum.inr (s + 1)) := by
  simp [splitNext]

/-- **Window on two cycles** at the row `i0`: the other rows are placed by `σ0` with every column
independent and inside the kernels of the rows `c` and `splitNext e c` of one invertible `Φ`. -/
def SplitWindow {n a b : ℕ} (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n) : Prop :=
  ∃ (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (σ0 : Fin n → Equiv.Perm (Fin (n + 1))),
    Φ.det ≠ 0 ∧
    (∀ c i, i ≠ i0 →
      (Φ *ᵥ A i (σ0 i c)) c = 0 ∧ (Φ *ᵥ A i (σ0 i c)) (splitNext e c) = 0) ∧
    ∀ c, LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c)

/-- **Split support law.** For an invertible `P` over `𝔽₂` and two cycles of length at least two
there is a bijection `f` with `P c (f c) = 1` for every `c` and one zero `P (next s) (f s) = 0` on
each cycle. -/
theorem exists_perm_ones_split_zero {N a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : Fin N ≃ Fin (a + 1) ⊕ Fin (b + 1))
    (P : Matrix (Fin N) (Fin N) (ZMod 2)) (hP : P.det ≠ 0) :
    ∃ f : Equiv.Perm (Fin N), (∀ c, P c (f c) = 1) ∧
      (∃ s, P (e.symm (Sum.inl (s + 1))) (f (e.symm (Sum.inl s))) = 0) ∧
      ∃ s, P (e.symm (Sum.inr (s + 1))) (f (e.symm (Sum.inr s))) = 0 := by
  classical
  have hQ : (P.submatrix e.symm e.symm).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hP
  obtain ⟨τ, h1, h2⟩ := exists_laplace_partition _ hQ
  obtain ⟨g, hg, s, hs⟩ := exists_perm_ones_shift_zero ha _ h1
  obtain ⟨g', hg', s', hs'⟩ := exists_perm_ones_shift_zero hb _ h2
  set f : Equiv.Perm (Fin N) := e.trans (((Equiv.sumCongr g g').trans τ).trans e.symm) with hfdef
  have hfl : ∀ t, f (e.symm (Sum.inl t)) = e.symm (τ (Sum.inl (g t))) := fun t => by
    simp [hfdef]
  have hfr : ∀ t, f (e.symm (Sum.inr t)) = e.symm (τ (Sum.inr (g' t))) := fun t => by
    simp [hfdef]
  refine ⟨f, fun c => ?_, ⟨s, ?_⟩, ⟨s', ?_⟩⟩
  · obtain ⟨x, rfl⟩ := e.symm.surjective c
    rcases x with t | t
    · rw [hfl]
      simpa [Matrix.of_apply] using hg t
    · rw [hfr]
      simpa [Matrix.of_apply] using hg' t
  · rw [hfl]
    simpa [Matrix.of_apply] using hs
  · rw [hfr]
    simpa [Matrix.of_apply] using hs'

/-- **Window law on two cycles.** A window on two cycles of length at least two at the row `i0`
and any basis as row `i0` give a placement with independent column normals. -/
theorem exists_columnNormal_of_splitWindow {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n) (h : SplitWindow e A i0)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  have hP : (Φ * colMat (A i0)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hΦ (det_colMat_ne_zero hA0)
  obtain ⟨f, hf1, ⟨s0, hs0⟩, ⟨s1, hs1⟩⟩ := exists_perm_ones_split_zero ha hb e _ hP
  have hPe : ∀ s t, (Φ * colMat (A i0)) s t = (Φ *ᵥ A i0 t) s := fun s t => by
    simp only [Matrix.mul_apply, colMat, of_apply, mulVec, dotProduct]
  have hf : ∀ c, (Φ *ᵥ A i0 (f c)) c = 1 := fun c => by
    rw [← hPe]
    exact hf1 c
  set σ : Fin n → Equiv.Perm (Fin (n + 1)) := fun i => if i = i0 then f else σ0 i with hσdef
  have hσ0 : σ i0 = f := by simp only [hσdef, if_pos rfl]
  have hσi : ∀ i, i ≠ i0 → σ i = σ0 i := fun i hi => by simp only [hσdef, if_neg hi]
  have hmv : ∀ (c : Fin (n + 1)) (l : Fin n → ZMod 2) (v : Fin n → Fin (n + 1) → ZMod 2),
      (Φ *ᵥ ∑ i, l i • v i) c = ∑ i, l i * (Φ *ᵥ v i) c := fun c l v => by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨σ, (linearIndependent_columnNormal_iff A σ).2 ⟨fun c => ?_, fun z hz => ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro l hl
    have hl0 : l i0 = 0 := by
      have h : (Φ *ᵥ ∑ i, l i • A i (σ i c)) c = (Φ *ᵥ 0) c := by rw [hl]
      rw [hmv c l (fun i => A i (σ i c)), Matrix.mulVec_zero, Pi.zero_apply,
        Finset.sum_eq_single i0 (fun j _ hj => by rw [hσi j hj, (hker c j hj).1, mul_zero])
          (fun h => absurd (Finset.mem_univ i0) h), hσ0, hf, mul_one] at h
      exact h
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
  · set ν : Fin (n + 1) → (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun c =>
      (LinearMap.proj (splitNext e c)).comp (Matrix.mulVecLin Φ) +
        (Φ *ᵥ A i0 (f c)) (splitNext e c) • (LinearMap.proj c).comp (Matrix.mulVecLin Φ)
      with hνdef
    have hν : ∀ c v, ν c v =
        (Φ *ᵥ v) (splitNext e c) + (Φ *ᵥ A i0 (f c)) (splitNext e c) * (Φ *ᵥ v) c :=
      fun c v => by
        simp only [hνdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Matrix.mulVecLin_apply, smul_eq_mul]
    have hkerν : ∀ c, Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) ≤
        LinearMap.ker (ν c) := fun c => by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hν]
      by_cases hi : i = i0
      · rw [hi, hσ0, hf, mul_one]
        exact CharTwo.add_self_eq_zero _
      · rw [hσi i hi, (hker c i hi).1, (hker c i hi).2, mul_zero, add_zero]
    have hw : ∀ c, (Φ *ᵥ z) (splitNext e c) =
        (Φ *ᵥ A i0 (f c)) (splitNext e c) * (Φ *ᵥ z) c := fun c => by
      have h := LinearMap.mem_ker.1 (hkerν c (hz c))
      rw [hν] at h
      exact (CharTwo.neg_eq _).symm.trans (neg_eq_of_add_eq_zero_right h)
    have hl : (fun t : Fin (a + 1) => (Φ *ᵥ z) (e.symm (Sum.inl t))) = 0 := by
      refine eq_zero_of_bidiag_mulVec
        (fun t => (Φ *ᵥ A i0 (f (e.symm (Sum.inl t)))) (e.symm (Sum.inl (t + 1)))) s0 ?_ _ ?_
      · rw [← hPe]
        exact hs0
      · funext t
        rw [bidiag_mulVec, Pi.zero_apply]
        have h := hw (e.symm (Sum.inl t))
        rw [splitNext_inl] at h
        rw [h]
        exact CharTwo.add_self_eq_zero _
    have hr : (fun t : Fin (b + 1) => (Φ *ᵥ z) (e.symm (Sum.inr t))) = 0 := by
      refine eq_zero_of_bidiag_mulVec
        (fun t => (Φ *ᵥ A i0 (f (e.symm (Sum.inr t)))) (e.symm (Sum.inr (t + 1)))) s1 ?_ _ ?_
      · rw [← hPe]
        exact hs1
      · funext t
        rw [bidiag_mulVec, Pi.zero_apply]
        have h := hw (e.symm (Sum.inr t))
        rw [splitNext_inr] at h
        rw [h]
        exact CharTwo.add_self_eq_zero _
    have hw0 : Φ *ᵥ z = 0 := by
      funext c
      obtain ⟨x, rfl⟩ := e.symm.surjective c
      rcases x with t | t
      · exact congrFun hl t
      · exact congrFun hr t
    exact Matrix.eq_zero_of_mulVec_eq_zero hΦ hw0

/-- **`R2' 5` is the placement of the remainder after the chain law with no pair
window and no window on two cycles at any row.** -/
theorem r2'_five_iff_splitWindowRemainder :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A →
      (∀ i0, ¬ PairWindow A i0) →
      (∀ (a b : ℕ) (e : Fin 6 ≃ Fin (a + 1) ⊕ Fin (b + 1)) (i0 : Fin 5), 1 ≤ a → 1 ≤ b →
        ¬ SplitWindow e A i0) →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_pairWindowRemainder]
  constructor
  · intro h A hA hW _
    exact h A hA hW
  · intro h A hA hW
    by_cases hs : ∃ (a b : ℕ) (e : Fin 6 ≃ Fin (a + 1) ⊕ Fin (b + 1)) (i0 : Fin 5),
        1 ≤ a ∧ 1 ≤ b ∧ SplitWindow e A i0
    · obtain ⟨a, b, e, i0, ha, hb, he⟩ := hs
      exact exists_columnNormal_of_splitWindow ha hb e A i0 he (hA.1.1 i0)
    · exact h A hA hW fun a b e i0 ha hb he => hs ⟨a, b, e, i0, ha, hb, he⟩

/-- **The frames without a meeting triple reduce to those with no pair window and no window on two
cycles at any row.** -/
theorem noMeetingTriple_iff_splitWindowRemainder :
    (∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → ¬ MeetingTriple A →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ)) ↔
    ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → (∀ i0, ¬ PairWindow A i0) →
      (∀ (a b : ℕ) (e : Fin 6 ≃ Fin (a + 1) ⊕ Fin (b + 1)) (i0 : Fin 5), 1 ≤ a → 1 ≤ b →
        ¬ SplitWindow e A i0) →
      ¬ MeetingTriple A →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [noMeetingTriple_iff_pairWindowRemainder]
  constructor
  · intro h A hA hW _ hM
    exact h A hA hW hM
  · intro h A hA hW hM
    by_cases hs : ∃ (a b : ℕ) (e : Fin 6 ≃ Fin (a + 1) ⊕ Fin (b + 1)) (i0 : Fin 5),
        1 ≤ a ∧ 1 ≤ b ∧ SplitWindow e A i0
    · obtain ⟨a, b, e, i0, ha, hb, he⟩ := hs
      exact exists_columnNormal_of_splitWindow ha hb e A i0 he (hA.1.1 i0)
    · exact h A hA hW (fun a b e i0 ha hb he => hs ⟨a, b, e, i0, ha, hb, he⟩) hM

/-- The coordinates in two cycles of three, `(0 1 2)` and `(3 4 5)`. -/
def splitThreeThree : Fin 6 ≃ Fin (2 + 1) ⊕ Fin (2 + 1) where
  toFun c := (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2] :
    Fin 6 → Fin (2 + 1) ⊕ Fin (2 + 1)) c
  invFun
    | Sum.inl t => (![0, 1, 2] : Fin 3 → Fin 6) t
    | Sum.inr t => (![3, 4, 5] : Fin 3 → Fin 6) t
  left_inv c := by fin_cases c <;> rfl
  right_inv x := by rcases x with t | t <;> fin_cases t <;> rfl

/-- The frame whose five rows are the coordinate basis. -/
def coordRowsFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 := fun _ k => Pi.single k 1

/-- The placement of the window on the cycles `(0 1 2) (3 4 5)`: row `i` puts the coordinate
vector `σ i c` into column `c`; the row `4` is free. -/
def coordSplitPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![2, 0, 1, 5, 3, 4], ![3, 4, 5, 0, 1, 2], ![4, 5, 3, 1, 2, 0],
    ![5, 3, 4, 2, 0, 1], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![1, 2, 0, 4, 5, 3], ![3, 4, 5, 0, 1, 2], ![5, 3, 4, 2, 0, 1],
    ![4, 5, 3, 1, 2, 0], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every entry of column `c` off the row `4` lies in the kernels of the coordinates `c` and
`splitNext splitThreeThree c`. -/
theorem coordSplitPlacement_ker : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (Pi.single (coordSplitPlacement i c) 1 : Fin 6 → ZMod 2) c = 0 ∧
      (Pi.single (coordSplitPlacement i c) 1 : Fin 6 → ZMod 2) (splitNext splitThreeThree c) =
        0 := by
  decide

/-- The four entries of a column off the row `4` are distinct coordinates. -/
theorem coordSplitPlacement_injective : ∀ c : Fin 6,
    Function.Injective fun i : {i : Fin 5 // i ≠ 4} => coordSplitPlacement i.1 c := by
  decide

/-- **The coordinate frame has a window on the cycles `(0 1 2) (3 4 5)` at the row `4`.** -/
theorem splitWindow_coordRowsFrame : SplitWindow splitThreeThree coordRowsFrame 4 := by
  refine ⟨1, coordSplitPlacement, by rw [Matrix.det_one]; exact one_ne_zero,
    fun c i hi => ?_, fun c => ?_⟩
  · simp only [Matrix.one_mulVec, coordRowsFrame]
    exact coordSplitPlacement_ker c i hi
  · have hb := (Pi.basisFun (ZMod 2) (Fin 6)).linearIndependent.comp _
      (coordSplitPlacement_injective c)
    convert hb using 1
    funext i
    simp [coordRowsFrame, Pi.basisFun_apply]

end RotaBinary
