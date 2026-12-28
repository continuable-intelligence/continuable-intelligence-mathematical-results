import RotaBinary.ComplementFrame
import RotaBinary.CycleFramePivot

/-!
# Two column forms without a supporting flat

`XColumnPair A φ0 φ1`: two distinct nonzero forms, each with a linearly independent transversal of
its zero sets in the rows, the two transversals taking distinct indices in every row
(`XColumnsAt` without the flat and without occupancy); `XColumns2 A`: such a pair exists.

* `PairLocusStatementAt n`: every frame has `XColumns2`; `PairCouplingStatementAt n`: every such
  pair is two rows of an invertible `g` with a full arrangement.
* `r2'_of_pairCoupling`: the two give `R2' n`; `pairLocusStatementAt_of_r2'`: `R2' n` gives the
  locus.
* **Common vector law** `eq_of_common_vector`: in a full arrangement a vector held by every row is
  nonzero under at most one row of `g` (the multiplicity law `card_le_card_zeros_of_placement`).
* `endPairFrame`: row `i` is the standard basis with one end vector replaced by `e_0 + e_n`.
* **`endPairFrame_not_pairCoupled`**, **`not_pairCouplingStatementAt`**: the coordinate forms at
  `0` and at `n` are a pair with X-columns, both nonzero at the common vector, so the coupling law
  for pairs fails at every `n ≥ 2`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Two distinct nonzero forms, each with a linearly independent transversal of its zero sets in
the rows, the two transversals taking distinct indices in every row. -/
def XColumnPair {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  φ0 ≠ 0 ∧ φ1 ≠ 0 ∧ φ0 ≠ φ1 ∧
    ∃ κ0 κ1 : Fin m → Fin N,
      (∀ i, κ0 i ≠ κ1 i ∧ φ0 (A i (κ0 i)) = 0 ∧ φ1 (A i (κ1 i)) = 0) ∧
        LinearIndependent (ZMod 2) (fun i => A i (κ0 i)) ∧
          LinearIndependent (ZMod 2) (fun i => A i (κ1 i))

/-- Some pair of forms has X-columns. -/
def XColumns2 {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2) : Prop :=
  ∃ φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2), XColumnPair A φ0 φ1

/-- The two forms are two rows of an invertible `g` with a full arrangement. -/
def PairCoupled {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  ∃ g : Matrix (Fin N) (Fin N) (ZMod 2), g.det ≠ 0 ∧
    (∃ c0 c1, c0 ≠ c1 ∧ rowForm g c0 = φ0 ∧ rowForm g c1 = φ1) ∧
    ∃ σ : Fin m → Equiv.Perm (Fin N), (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)

/-- Every frame of `n` bases of `𝔽₂ⁿ⁺¹` has a pair of forms with X-columns. -/
def PairLocusStatementAt (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) → XColumns2 A

/-- Every pair of forms with X-columns is two rows of an invertible `g` with a full
arrangement. -/
def PairCouplingStatementAt (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∀ φ0 φ1 : Module.Dual (ZMod 2) (Fin (n + 1) → ZMod 2), XColumnPair A φ0 φ1 →
      PairCoupled A φ0 φ1

/-- The coupling law for pairs for every `n ≥ 4`. -/
def PairCouplingStatement : Prop :=
  ∀ n, 4 ≤ n → PairCouplingStatementAt n

/-- **The coupling law for pairs and its locus give `R2' n`.** -/
theorem r2'_of_pairCoupling {n : ℕ} (hC : PairCouplingStatementAt n)
    (hL : PairLocusStatementAt n) : R2' n := by
  intro A hA
  obtain ⟨φ0, φ1, hx⟩ := hL A hA
  obtain ⟨g, hg, -, σ, hzero, hcol⟩ := hC A hA φ0 φ1 hx
  exact ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hcol, g, hg, hzero⟩⟩

/-- Two rows of a full arrangement are a pair with X-columns. -/
theorem xColumnPair_of_coupling {N m : ℕ} {A : Fin m → Fin N → Fin N → ZMod 2}
    (g : Matrix (Fin N) (Fin N) (ZMod 2)) (hg : g.det ≠ 0) {c0 c1 : Fin N} (hc : c0 ≠ c1)
    (σ : Fin m → Equiv.Perm (Fin N)) (hz : ∀ i c, (g *ᵥ A i (σ i c)) c = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) :
    XColumnPair A (rowForm g c0) (rowForm g c1) := by
  have hcol : ∀ c t, rowForm g c (Pi.single t 1) = g c t := fun c t => by
    rw [rowForm_apply]
    simp
  have hne : ∀ c, rowForm g c ≠ 0 := fun c h =>
    hg (det_eq_zero_of_row_eq_zero c fun t => by rw [← hcol, h, LinearMap.zero_apply])
  have hdist : rowForm g c0 ≠ rowForm g c1 := fun h =>
    hg (det_zero_of_row_eq hc (funext fun t => by rw [← hcol c0 t, ← hcol c1 t, h]))
  exact ⟨hne c0, hne c1, hdist, fun i => σ i c0, fun i => σ i c1,
    fun i => ⟨(σ i).injective.ne hc, hz i c0, hz i c1⟩, hli c0, hli c1⟩

theorem zero_ne_last_of_pos {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_last] at h'
  omega

/-- `R2' n` gives the locus of pairs. -/
theorem pairLocusStatementAt_of_r2' {n : ℕ} (hn : 1 ≤ n) (h : R2' n) :
    PairLocusStatementAt n := by
  intro A hA
  obtain ⟨σ, hσ⟩ := h A hA
  obtain ⟨hcol, g, hg, hzero⟩ := (linearIndependent_columnNormal_iff_coord A σ).1 hσ
  exact ⟨_, _, xColumnPair_of_coupling g hg (zero_ne_last_of_pos hn) σ hzero hcol⟩

/-- **Common vector law.** In a full arrangement of `n` rows in `𝔽₂ⁿ⁺¹`, a vector held by every
row is nonzero under at most one row of `g`. -/
theorem eq_of_common_vector {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (hz : ∀ i c, (g *ᵥ A i (σ i c)) c = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (v : Fin (n + 1) → ZMod 2) (hv : ∀ i, ∃ k, A i k = v) {c0 c1 : Fin (n + 1)}
    (h0 : (g *ᵥ v) c0 ≠ 0) (h1 : (g *ᵥ v) c1 ≠ 0) : c0 = c1 := by
  by_contra hne
  have hn : n ≠ 0 := by
    rintro rfl
    exact hne (Fin.ext (by have := c0.isLt; have := c1.isLt; omega))
  have hcard := card_le_card_zeros_of_placement A (fun y => g *ᵥ y) σ hz hli v Finset.univ
    (fun i _ => hv i)
  have h2 : (Finset.univ : Finset (Fin n)).card ≤ ((Finset.univ.erase c0).erase c1).card := by
    refine hcard.trans (Finset.card_le_card fun c hc => ?_)
    have hc' : (g *ᵥ v) c = 0 := (Finset.mem_filter.1 hc).2
    refine Finset.mem_erase.2 ⟨fun h => h1 (by rw [← h]; exact hc'), ?_⟩
    exact Finset.mem_erase.2 ⟨fun h => h0 (by rw [← h]; exact hc'), Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at h2
  omega

/-- In a frame with a vector held by every row, no pair of forms nonzero at that vector is two
rows of an invertible `g` with a full arrangement. -/
theorem not_pairCoupled_of_common {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (v : Fin (n + 1) → ZMod 2) (hv : ∀ i, ∃ k, A i k = v)
    {φ0 φ1 : Module.Dual (ZMod 2) (Fin (n + 1) → ZMod 2)} (h0 : φ0 v ≠ 0) (h1 : φ1 v ≠ 0) :
    ¬ PairCoupled A φ0 φ1 := by
  rintro ⟨g, -, ⟨c0, c1, hc, r0, r1⟩, σ, hz, hli⟩
  refine hc (eq_of_common_vector A g σ hz hli v hv ?_ ?_)
  · rw [← rowForm_apply g c0, r0]
    exact h0
  · rw [← rowForm_apply g c1, r1]
    exact h1

/-- The standard basis with the vector at `p` replaced by `v`, `v p = 1`, is a basis. -/
theorem linearIndependent_update_single {N : ℕ} (p : Fin N) (v : Fin N → ZMod 2)
    (hv : v p = 1) :
    LinearIndependent (ZMod 2)
      (fun t => if t = p then v else (Pi.single t 1 : Fin N → ZMod 2)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hp : g p = 0 := by
    have h := congrFun hg p
    rw [Finset.sum_apply, Finset.sum_eq_single p (fun t _ htp => by
      simp [htp, Ne.symm htp]) (fun h => absurd (Finset.mem_univ p) h)] at h
    simpa [hv] using h
  intro s
  by_cases hs : s = p
  · rw [hs]
    exact hp
  · have h := congrFun hg s
    rw [Finset.sum_apply, Fintype.sum_eq_add p s (Ne.symm hs) (fun t ht => by
      simp [ht.1, Ne.symm ht.2])] at h
    simpa [hp, hs] using h

/-- The coordinate form at `k`. -/
def coordForm {N : ℕ} (k : Fin N) : Module.Dual (ZMod 2) (Fin N → ZMod 2) :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin N => ZMod 2) k

theorem coordForm_apply {N : ℕ} (k : Fin N) (x : Fin N → ZMod 2) : coordForm k x = x k :=
  rfl

/-- The end vector `e_0 + e_n`. -/
def endPairVector (n : ℕ) : Fin (n + 1) → ZMod 2 :=
  Pi.single 0 1 + Pi.single (Fin.last n) 1

/-- The index of the end vector in row `i`: `n` in row `0`, `0` in the other rows. -/
def endPairIndex {n : ℕ} (i : Fin n) : Fin (n + 1) :=
  if (i : ℕ) = 0 then Fin.last n else 0

/-- Row `i` is the standard basis with the vector at `endPairIndex i` replaced by
`e_0 + e_n`. -/
def endPairFrame {n : ℕ} : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun i t =>
  if t = endPairIndex i then endPairVector n else Pi.single t 1

theorem endPairVector_zero {n : ℕ} (hn : 1 ≤ n) : endPairVector n 0 = 1 := by
  simp [endPairVector, zero_ne_last_of_pos hn]

theorem endPairVector_last {n : ℕ} (hn : 1 ≤ n) : endPairVector n (Fin.last n) = 1 := by
  simp [endPairVector, (zero_ne_last_of_pos hn).symm]

theorem endPairFrame_indep {n : ℕ} (i : Fin n) :
    LinearIndependent (ZMod 2) (endPairFrame i : Fin (n + 1) → Fin (n + 1) → ZMod 2) := by
  have hn : 1 ≤ n := by
    have := i.isLt
    omega
  refine linearIndependent_update_single (endPairIndex i) (endPairVector n) ?_
  unfold endPairIndex
  split_ifs
  · exact endPairVector_last hn
  · exact endPairVector_zero hn

/-- The end vector lies in every row. -/
theorem endPairFrame_common {n : ℕ} (i : Fin n) :
    endPairFrame i (endPairIndex i) = endPairVector n := by
  simp [endPairFrame]

theorem endPairFrame_succ {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    endPairFrame i i.succ = Pi.single i.succ 1 := by
  have h : i.succ ≠ endPairIndex i := by
    unfold endPairIndex
    split_ifs with h0
    · intro h
      have h' := congrArg Fin.val h
      rw [Fin.val_succ, Fin.val_last] at h'
      omega
    · exact Fin.succ_ne_zero i
  simp [endPairFrame, h]

theorem endPairFrame_castSucc {n : ℕ} (i : Fin n) :
    endPairFrame i i.castSucc = Pi.single i.castSucc 1 := by
  have h : i.castSucc ≠ endPairIndex i := by
    unfold endPairIndex
    split_ifs with h0
    · exact (Fin.castSucc_lt_last i).ne
    · intro h
      have h' := congrArg Fin.val h
      rw [Fin.val_castSucc, Fin.val_zero] at h'
      exact h0 h'
  simp [endPairFrame, h]

/-- **The coordinate forms at `0` and at `n` are a pair with X-columns** in the end-pair
frame: `e_(i+1)` and `e_i` of row `i`. -/
theorem endPairFrame_xColumnPair {n : ℕ} (hn : 2 ≤ n) :
    XColumnPair (endPairFrame (n := n)) (coordForm 0) (coordForm (Fin.last n)) := by
  have h0l := zero_ne_last_of_pos (n := n) (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, Fin.succ, Fin.castSucc,
    fun i => ⟨Fin.castSucc_lt_succ.ne', ?_, ?_⟩, ?_, ?_⟩
  · have := LinearMap.congr_fun h (Pi.single 0 1)
    simp [coordForm_apply] at this
  · have := LinearMap.congr_fun h (Pi.single (Fin.last n) 1)
    simp [coordForm_apply] at this
  · have := LinearMap.congr_fun h (Pi.single 0 1)
    simp [coordForm_apply, h0l.symm] at this
  · rw [endPairFrame_succ hn, coordForm_apply]
    simp [(Fin.succ_ne_zero i).symm]
  · rw [endPairFrame_castSucc, coordForm_apply]
    simp [(Fin.castSucc_lt_last i).ne']
  · have e : (fun i => endPairFrame i i.succ) =
        fun i : Fin n => (Pi.single i.succ 1 : Fin (n + 1) → ZMod 2) :=
      funext fun i => endPairFrame_succ hn i
    rw [e]
    exact (Pi.linearIndependent_single_one (Fin (n + 1)) (ZMod 2)).comp Fin.succ
      (Fin.succ_injective n)
  · have e : (fun i => endPairFrame i i.castSucc) =
        fun i : Fin n => (Pi.single i.castSucc 1 : Fin (n + 1) → ZMod 2) :=
      funext fun i => endPairFrame_castSucc i
    rw [e]
    exact (Pi.linearIndependent_single_one (Fin (n + 1)) (ZMod 2)).comp Fin.castSucc
      (Fin.castSucc_injective n)

/-- **No full arrangement of the end-pair frame has both coordinate forms as rows.** -/
theorem endPairFrame_not_pairCoupled {n : ℕ} (hn : 1 ≤ n) :
    ¬ PairCoupled (endPairFrame (n := n)) (coordForm 0) (coordForm (Fin.last n)) :=
  not_pairCoupled_of_common endPairFrame (endPairVector n)
    (fun i => ⟨endPairIndex i, endPairFrame_common i⟩)
    (by rw [coordForm_apply, endPairVector_zero hn]; exact one_ne_zero)
    (by rw [coordForm_apply, endPairVector_last hn]; exact one_ne_zero)

/-- **The coupling law for pairs fails at every `n ≥ 2`.** -/
theorem not_pairCouplingStatementAt {n : ℕ} (hn : 2 ≤ n) : ¬ PairCouplingStatementAt n :=
  fun h => endPairFrame_not_pairCoupled (by omega)
    (h endPairFrame endPairFrame_indep _ _ (endPairFrame_xColumnPair hn))

theorem not_pairCouplingStatement : ¬ PairCouplingStatement := fun h =>
  not_pairCouplingStatementAt (n := 4) (by norm_num) (h 4 le_rfl)

end RotaBinary
