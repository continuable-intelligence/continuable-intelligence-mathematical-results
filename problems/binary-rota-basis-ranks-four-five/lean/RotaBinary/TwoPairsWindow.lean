import RotaBinary.ZeroMinorWindow

/-!
# Two pairs of equal rows give a pair window

Rows `τ 0, τ 1` of a frame hold one basis `X` and rows `τ 2, τ 3` one basis `Y`, in any orders.
In the coordinates of `X` the basis `Y` is the matrix `M = X⁻¹ Y`.

**Parity law** (`sum_det_offdiag_parityFamily`): for the fixed family `parityFamily` of eighteen
balanced labellings `l` of the columns by the row blocks `{0, 1}, {2, 3}, {4, 5}`, the
determinants of the matrices `offdiag M l` (the entry of row `r` and column `p` set to zero when
`l p` is the block of `r`) sum to `det M` over `𝔽₂`, for every `M`. The Laplace expansion over
the permutations `σ` (`det_eq_sum_prod_zmod_two`) counts the term of `σ` once for every member
avoiding the balanced map `pairBlock ∘ σ⁻¹`, and this number is odd
(`parityFamily_certificate`). So an invertible `M` has an invertible `offdiag M l` with `l` in
the family (`exists_det_offdiag_ne_zero`).

**Pair forms** (`pairWindow_of_offdiag`): if `offdiag M l` is invertible for a balanced `l`, the
columns ordered by `l` give three windows `span (x_{R_k}) + span (y_{C_k})`. The forms of window
`k` are the Cramer forms of the two free rows over a pivot minor of its two columns
(`exists_window_forms`, the pivot from the Laplace partition in `exists_pivot_minor`); the six
forms are invertible because a vector in all three windows is `N' β_k` outside block `k` for
every `k`, so `N' (β_0 + β_1 + β_2) = 2 v = 0` (`exists_forms_of_blockZero`).

Together: every frame with two pairs of equal rows has a pair window at its fifth row
(`pairWindow_of_two_pairs`), the remainder after the pair windows has no such frame
(`not_twoPairs_of_pairWindowRemainder`), and `R2' 5` is the placement of the
remainder with no pair window and no two pairs of equal rows
(`r2'_five_iff_noTwoPairsRemainder`).

## decide sites

`parityFamily_certificate_table` (one fixed table: the 729 maps `Fin 6 → Fin 3` against the 18
members of `parityFamily`), `parityFamily_balanced` and `sum_pairBlock_eq` (fibre counts of
fixed maps), `pairBlock_eq_iff`, `pairBlock_pairPartner`, `pairPartner_ne`,
`card_filter_pairBlock_ne`, `pairBlock_blockHead`, `exists_blockHead_blockBit` (relations of
fixed maps on `Fin 6`), the fixed value `(2 : ZMod 2) = 0`, the fixed values
`pairBlock (blockHead 0) = 0`, `pairBlock (blockHead 2) = 1`, `pairBlock (blockHead 4) = 2`,
the inequality `(0 : Fin 6) ≠ 1` and the inequalities of fixed elements of `Fin 3`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The block of a coordinate in the pairs `{0, 1}, {2, 3}, {4, 5}`. -/
def pairBlock (r : Fin 6) : Fin 3 :=
  ⟨r.val / 2, by omega⟩

/-- The matrix `M` with the entry of row `r` and column `p` set to zero when the label of `p`
is the block of `r`. -/
def offdiag (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (l : Fin 6 → Fin 3) :
    Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun r p => if l p = pairBlock r then 0 else M r p

/-- Eighteen balanced labellings of the six columns by the three row blocks: six classes of three
under the rotation of the blocks. -/
def parityFamily : Fin 18 → Fin 6 → Fin 3 :=
  ![![0, 2, 1, 0, 2, 1],
    ![0, 1, 2, 1, 0, 2],
    ![0, 2, 2, 1, 0, 1],
    ![0, 1, 2, 1, 2, 0],
    ![0, 1, 2, 2, 1, 0],
    ![0, 2, 1, 1, 2, 0],
    ![1, 0, 0, 2, 1, 2],
    ![2, 0, 1, 0, 1, 2],
    ![2, 0, 1, 0, 2, 1],
    ![1, 0, 2, 1, 0, 2],
    ![1, 0, 2, 2, 0, 1],
    ![2, 0, 1, 1, 0, 2],
    ![1, 2, 0, 0, 2, 1],
    ![2, 1, 0, 0, 1, 2],
    ![1, 2, 0, 2, 0, 1],
    ![1, 2, 0, 2, 1, 0],
    ![2, 1, 0, 2, 1, 0],
    ![2, 1, 1, 0, 2, 0]]

/-- The certificate on the fixed table of the maps `Fin 6 → Fin 3`: every balanced map is avoided
by an odd number of members of `parityFamily` (`decide` on this one fixed table). -/
theorem parityFamily_certificate_table : ∀ a0 a1 a2 a3 a4 a5 : Fin 3,
    (∀ k : Fin 3, ∑ p : Fin 6,
      (if (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 3) p = k then 1 else 0 : ℕ) = 2) →
    ∑ j : Fin 18, (if ∀ p : Fin 6, parityFamily j p ≠ (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 3) p
      then (1 : ZMod 2) else 0) = 1 := by
  decide +kernel

/-- The certificate for every balanced map: an odd number of members of `parityFamily` avoid it. -/
theorem parityFamily_certificate (g : Fin 6 → Fin 3)
    (hg : ∀ k : Fin 3, ∑ p : Fin 6, (if g p = k then 1 else 0 : ℕ) = 2) :
    ∑ j : Fin 18, (if ∀ p : Fin 6, parityFamily j p ≠ g p then (1 : ZMod 2) else 0) = 1 := by
  have e : g = ![g 0, g 1, g 2, g 3, g 4, g 5] := by
    funext p
    fin_cases p <;> rfl
  rw [e] at hg ⊢
  exact parityFamily_certificate_table _ _ _ _ _ _ hg

/-- A product with the factors of the indices in `P` set to zero. -/
theorem prod_ite_zero_eq (P : Fin 6 → Prop) [DecidablePred P] (x : Fin 6 → ZMod 2) :
    ∏ i, (if P i then 0 else x i) = (if ∀ i, ¬ P i then 1 else 0) * ∏ i, x i := by
  by_cases h : ∀ i, ¬ P i
  · rw [if_pos h, one_mul]
    exact Finset.prod_congr rfl fun i _ => if_neg (h i)
  · rw [if_neg h, zero_mul]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos (not_not.1 hi))

/-- Every block has two coordinates. -/
theorem sum_pairBlock_eq :
    ∀ k : Fin 3, ∑ r : Fin 6, (if pairBlock r = k then 1 else 0 : ℕ) = 2 := by
  decide

/-- **Parity law.** Over `𝔽₂` the determinants of the eighteen matrices `offdiag M (parityFamily j)`
sum to `det M`, for every `M`: in the Laplace expansion over the permutations `σ` the term of
`σ` is counted once for every member avoiding the balanced map `pairBlock ∘ σ⁻¹`, an odd number
of times by the certificate. -/
theorem sum_det_offdiag_parityFamily (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    ∑ j : Fin 18, (offdiag M (parityFamily j)).det = M.det := by
  simp only [det_eq_sum_prod_zmod_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ j, ∏ i, offdiag M (parityFamily j) i (σ i) =
      (if ∀ p, parityFamily j p ≠ pairBlock (σ.symm p) then 1 else 0) * ∏ i, M i (σ i) := by
    intro j
    simp only [offdiag, Matrix.of_apply]
    rw [prod_ite_zero_eq (fun i => parityFamily j (σ i) = pairBlock i)]
    congr 1
    have hiff : (∀ i, ¬ parityFamily j (σ i) = pairBlock i) ↔
        ∀ p, parityFamily j p ≠ pairBlock (σ.symm p) := by
      constructor
      · intro h p
        have h' := h (σ.symm p)
        rwa [Equiv.apply_symm_apply] at h'
      · intro h i
        have h' := h (σ i)
        rwa [Equiv.symm_apply_apply] at h'
    by_cases h : ∀ p, parityFamily j p ≠ pairBlock (σ.symm p)
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, parityFamily_certificate, one_mul]
  intro k
  rw [Equiv.sum_comp σ.symm (fun r => if pairBlock r = k then 1 else 0)]
  exact sum_pairBlock_eq k

/-- **The premise of the pair forms holds for every invertible `M`**: one of the eighteen matrices
is invertible. -/
theorem exists_det_offdiag_ne_zero (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ j : Fin 18, (offdiag M (parityFamily j)).det ≠ 0 := by
  rw [← sum_det_offdiag_parityFamily] at hM
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  exact ⟨j, hj⟩

/-- Every member of `parityFamily` labels two columns by each block. -/
theorem parityFamily_balanced :
    ∀ (j : Fin 18) (k : Fin 3), ∑ p : Fin 6, (if parityFamily j p = k then 1 else 0 : ℕ) = 2 := by
  decide

/-- The blocks of a coordinate and of its partner agree, and they are the only coordinates of the
block. -/
theorem pairBlock_eq_iff :
    ∀ r c : Fin 6, pairBlock r = pairBlock c ↔ r = c ∨ r = pairPartner c := by
  decide

theorem pairBlock_pairPartner : ∀ c : Fin 6, pairBlock (pairPartner c) = pairBlock c := by
  decide

theorem pairPartner_ne : ∀ c : Fin 6, c ≠ pairPartner c := by
  decide

/-- Four coordinates lie outside each block. -/
theorem card_filter_pairBlock_ne :
    ∀ k : Fin 3, (Finset.univ.filter fun r : Fin 6 => pairBlock r ≠ k).card = 4 := by
  decide

/-- **Pivot minor.** Two distinct columns of an invertible matrix over `𝔽₂` carry a `2 × 2` minor
equal to one, by the Laplace partition along these columns. -/
theorem exists_pivot_minor (A : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hA : A.det ≠ 0) {c c' : Fin 6}
    (hcc' : c ≠ c') : ∃ t t' : Fin 6, A t c * A t' c' + A t c' * A t' c = 1 := by
  obtain ⟨π, hπ0, hπ1, -⟩ := exists_perm_two_points (a := (0 : Fin 6)) (b := 1) (by decide) hcc'
  set e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv.trans π with he
  have hB : (A.transpose.submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
    exact hA
  obtain ⟨τ, h1, -⟩ := exists_laplace_partition _ hB
  have h2 := minor_two_eq_one_of_det_ne_zero _ h1
  have e0 : e (Sum.inl 0) = c := hπ0
  have e1 : e (Sum.inl 1) = c' := hπ1
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, e0, e1] at h2
  exact ⟨e (τ (Sum.inl 0)), e (τ (Sum.inl 1)), by linear_combination h2⟩

/-- **The forms of one window.** Let `N'` be invertible with zero blocks on the diagonal pairs. For
the block of `c` there are two forms vanishing on the coordinates of the block and on the columns
of the block, and every vector on which both vanish lies in the window: outside the block it is
`N' β` with `β` carried by the block. The forms are the Cramer forms of the two free rows over a
pivot minor of the two columns. -/
theorem exists_window_forms (N' : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hN' : N'.det ≠ 0)
    (hz : ∀ r d, pairBlock r = pairBlock d → N' r d = 0) (c : Fin 6) :
    ∃ ψ : Fin 2 → Fin 6 → ZMod 2,
      (∀ i r, pairBlock r = pairBlock c → ψ i r = 0) ∧
      (∀ i d, pairBlock d = pairBlock c → ψ i ⬝ᵥ (fun r => N' r d) = 0) ∧
      ∀ v : Fin 6 → ZMod 2, (∀ i, ψ i ⬝ᵥ v = 0) →
        ∃ β : Fin 6 → ZMod 2, (∀ d, pairBlock d ≠ pairBlock c → β d = 0) ∧
          ∀ r, pairBlock r ≠ pairBlock c → v r = (N' *ᵥ β) r := by
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨c', hc'⟩ : ∃ c', c' = pairPartner c := ⟨_, rfl⟩
  have hbc' : pairBlock c' = pairBlock c := hc' ▸ pairBlock_pairPartner c
  have hcc' : c ≠ c' := hc' ▸ pairPartner_ne c
  obtain ⟨t, t', hm⟩ := exists_pivot_minor N' hN' hcc'
  have hzc : ∀ r, pairBlock r = pairBlock c → N' r c = 0 := fun r hr => hz r c hr
  have hzc' : ∀ r, pairBlock r = pairBlock c → N' r c' = 0 :=
    fun r hr => hz r c' (hr.trans hbc'.symm)
  have ht : pairBlock t ≠ pairBlock c := by
    intro h
    rw [hzc t h, hzc' t h, zero_mul, zero_mul, zero_add] at hm
    exact zero_ne_one hm
  have ht' : pairBlock t' ≠ pairBlock c := by
    intro h
    rw [hzc t' h, hzc' t' h, mul_zero, mul_zero, zero_add] at hm
    exact zero_ne_one hm
  have htt' : t ≠ t' := by
    intro h
    rw [← h] at hm
    have : (1 : ZMod 2) = 0 := by linear_combination -hm + N' t c * N' t c' * h2
    exact one_ne_zero this
  set O := Finset.univ.filter fun r : Fin 6 => pairBlock r ≠ pairBlock c with hO
  have hsub : ({t, t'} : Finset (Fin 6)) ⊆ O := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
    · rw [Finset.mem_singleton.1 hx]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩
  have hcard : (O \ {t, t'}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hO, card_filter_pairBlock_ne, Finset.card_pair htt']
  obtain ⟨f, f', hff', hS⟩ := Finset.card_eq_two.1 hcard
  have hmemS : ∀ x, x ∈ O \ {t, t'} ↔ pairBlock x ≠ pairBlock c ∧ x ≠ t ∧ x ≠ t' := by
    intro x
    simp [hO, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  have hf := (hmemS f).1 (by rw [hS]; exact Finset.mem_insert_self _ _)
  have hf' := (hmemS f').1 (by rw [hS]; simp)
  have hcover : ∀ r, pairBlock r ≠ pairBlock c → r = t ∨ r = t' ∨ r = f ∨ r = f' := by
    intro r hr
    by_cases hrt : r = t
    · exact Or.inl hrt
    by_cases hrt' : r = t'
    · exact Or.inr (Or.inl hrt')
    have hrS : r ∈ O \ {t, t'} := (hmemS r).2 ⟨hr, hrt, hrt'⟩
    rw [hS] at hrS
    rcases Finset.mem_insert.1 hrS with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.1 h)))
  let φ : Fin 6 → Fin 6 → ZMod 2 := fun g =>
    Pi.single g 1 + (N' g c * N' t' c' + N' g c' * N' t' c) • Pi.single t 1 +
      (N' g c * N' t c' + N' g c' * N' t c) • Pi.single t' 1
  have hφdot : ∀ g w, φ g ⬝ᵥ w =
      w g + (N' g c * N' t' c' + N' g c' * N' t' c) * w t +
        (N' g c * N' t c' + N' g c' * N' t c) * w t' := by
    intro g w
    simp only [φ, add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
  have hφd : ∀ g d, pairBlock d = pairBlock c → φ g ⬝ᵥ (fun r => N' r d) = 0 := by
    intro g d hd
    rw [hφdot]
    rcases (pairBlock_eq_iff d c).1 hd with h | h
    · rw [h]
      linear_combination N' g c * hm + (N' g c + N' g c' * N' t c * N' t' c) * h2
    · rw [h, ← hc']
      linear_combination N' g c' * hm + (N' g c' + N' g c * N' t c' * N' t' c') * h2
  refine ⟨![φ f, φ f'], fun i r hr => ?_, fun i d hd => ?_, fun v hv => ?_⟩
  · have hrt : r ≠ t := fun h => ht (h ▸ hr)
    have hrt' : r ≠ t' := fun h => ht' (h ▸ hr)
    have hrf : r ≠ f := fun h => hf.1 (h ▸ hr)
    have hrf' : r ≠ f' := fun h => hf'.1 (h ▸ hr)
    fin_cases i <;> simp [φ, hrt, hrt', hrf, hrf']
  · fin_cases i
    · exact hφd f d hd
    · exact hφd f' d hd
  · have hv0 := hv 0
    have hv1 := hv 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
    rw [hφdot] at hv0 hv1
    set b1 := N' t' c' * v t + N' t c' * v t' with hb1
    set b2 := N' t' c * v t + N' t c * v t' with hb2
    have hNβ : ∀ r, (N' *ᵥ (b1 • Pi.single c 1 + b2 • Pi.single c' 1)) r =
        N' r c * b1 + N' r c' * b2 := by
      intro r
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.add_apply,
        Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
      ring
    refine ⟨b1 • Pi.single c 1 + b2 • Pi.single c' 1, fun d hd => ?_, fun r hr => ?_⟩
    · have hdc : d ≠ c := fun h => hd (h ▸ rfl)
      have hdc' : d ≠ c' := fun h => hd (h ▸ hbc')
      simp [hdc, hdc']
    · rw [hNβ]
      rcases hcover r hr with rfl | rfl | rfl | rfl
      · linear_combination (-v r) * hm - N' r c * N' r c' * v t' * h2
      · linear_combination (-v r) * hm - N' r c * N' r c' * v t * h2
      · linear_combination hv0 - (N' r c * N' t' c' * v t + N' r c * N' t c' * v t' +
          N' r c' * N' t' c * v t + N' r c' * N' t c * v t') * h2
      · linear_combination hv1 - (N' r c * N' t' c' * v t + N' r c * N' t c' * v t' +
          N' r c' * N' t' c * v t + N' r c' * N' t c * v t') * h2

/-- The first coordinate of the block of `r`. -/
def blockHead (r : Fin 6) : Fin 6 :=
  ⟨2 * (r.val / 2), by omega⟩

/-- The position of `r` in its block. -/
def blockBit (r : Fin 6) : Fin 2 :=
  ⟨r.val % 2, by omega⟩

theorem pairBlock_blockHead : ∀ r : Fin 6, pairBlock (blockHead r) = pairBlock r := by
  decide

theorem exists_blockHead_blockBit :
    ∀ (c : Fin 6) (i : Fin 2), ∃ r, blockHead r = blockHead c ∧ blockBit r = i := by
  decide

/-- The matrix `N` with its three diagonal `2 × 2` blocks set to zero. -/
def blockZero (N : Matrix (Fin 6) (Fin 6) (ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun r c => if pairBlock r = pairBlock c then 0 else N r c

/-- A form vanishing on a block reads two vectors that agree outside the block alike. -/
theorem dotProduct_eq_of_block (ψ w w' : Fin 6 → ZMod 2) (k : Fin 3)
    (hψ : ∀ r, pairBlock r = k → ψ r = 0) (hw : ∀ r, pairBlock r ≠ k → w r = w' r) :
    ψ ⬝ᵥ w = ψ ⬝ᵥ w' := by
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : pairBlock r = k
  · rw [hψ r h, zero_mul, zero_mul]
  · rw [hw r h]

/-- A vector carried by one block has image zero on that block under `blockZero N`. -/
theorem blockZero_mulVec_of_block (N : Matrix (Fin 6) (Fin 6) (ZMod 2)) (β : Fin 6 → ZMod 2)
    (k : Fin 3) (hβ : ∀ d, pairBlock d ≠ k → β d = 0) (r : Fin 6) (hr : pairBlock r = k) :
    (blockZero N *ᵥ β) r = 0 := by
  change ∑ d, blockZero N r d * β d = 0
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases h : pairBlock d = k
  · simp only [blockZero, Matrix.of_apply, if_pos (hr.trans h.symm), zero_mul]
  · rw [hβ d h, mul_zero]

/-- **Pair forms.** If `blockZero N` is invertible, an invertible `Ψ` has its rows `c` and
`pairPartner c` vanishing on the coordinate vectors `c`, `pairPartner c` and on the columns `c`,
`pairPartner c` of `N`: three pair windows. Invertibility is the characteristic-two count: a vector
in all three windows is `N' β_k` outside block `k` for each `k`, so
`N' (β_0 + β_1 + β_2) = 2 v = 0`. -/
theorem exists_forms_of_blockZero (N : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hN : (blockZero N).det ≠ 0) :
    ∃ Ψ : Matrix (Fin 6) (Fin 6) (ZMod 2), Ψ.det ≠ 0 ∧
      (∀ c, (Ψ *ᵥ Pi.single c 1) c = 0 ∧ (Ψ *ᵥ Pi.single c 1) (pairPartner c) = 0) ∧
      ∀ c, (Ψ *ᵥ fun r => N r c) c = 0 ∧ (Ψ *ᵥ fun r => N r c) (pairPartner c) = 0 := by
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hz : ∀ r d, pairBlock r = pairBlock d → blockZero N r d = 0 := fun r d h => by
    simp only [blockZero, Matrix.of_apply, if_pos h]
  choose ψ hψa hψb hψc using fun c => exists_window_forms (blockZero N) hN hz c
  set Ψ : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun r => ψ (blockHead r) (blockBit r)
    with hΨ
  have hrow : ∀ r v, (Ψ *ᵥ v) r = ψ (blockHead r) (blockBit r) ⬝ᵥ v := fun r v => rfl
  have hcol : ∀ r c, pairBlock c = pairBlock r →
      ψ (blockHead r) (blockBit r) ⬝ᵥ (fun s => N s c) = 0 := by
    intro r c hc
    have hk : pairBlock c = pairBlock (blockHead r) := hc.trans (pairBlock_blockHead r).symm
    rw [dotProduct_eq_of_block _ _ (fun s => blockZero N s c) (pairBlock (blockHead r))
      (fun s hs => hψa _ _ s hs) (fun s hs => ?_)]
    · exact hψb _ _ c hk
    · simp only [blockZero, Matrix.of_apply,
        if_neg (fun h : pairBlock s = pairBlock c => hs (h.trans hk))]
  have hsingle : ∀ r c, pairBlock c = pairBlock r → (Ψ *ᵥ Pi.single c 1) r = 0 := by
    intro r c hc
    rw [hrow, dotProduct_single, mul_one]
    exact hψa _ _ c (hc.trans (pairBlock_blockHead r).symm)
  refine ⟨Ψ, ?_, fun c => ⟨hsingle c c rfl, hsingle _ c (pairBlock_pairPartner c).symm⟩,
    fun c => ⟨hcol c c rfl, hcol _ c (pairBlock_pairPartner c).symm⟩⟩
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  have hforms : ∀ c, ∀ i, ψ (blockHead c) i ⬝ᵥ v = 0 := by
    intro c i
    obtain ⟨r, hr, hi⟩ := exists_blockHead_blockBit c i
    have h := congrFun hv r
    rw [hrow, hr, hi] at h
    exact h
  choose β hβs hβv using fun c => hψc (blockHead c) v (hforms c)
  have hb0 : pairBlock (blockHead 0) = 0 := by decide
  have hb2 : pairBlock (blockHead 2) = 1 := by decide
  have hb4 : pairBlock (blockHead 4) = 2 := by decide
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hNu : blockZero N *ᵥ (β 0 + β 2 + β 4) = 0 := by
    funext r
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, Pi.zero_apply]
    rcases h3 (pairBlock r) with h | h | h
    · rw [blockZero_mulVec_of_block N (β 0) _ (hβs 0) r (h.trans hb0.symm),
        ← hβv 2 r (by rw [h, hb2]; decide), ← hβv 4 r (by rw [h, hb4]; decide)]
      linear_combination v r * h2
    · rw [blockZero_mulVec_of_block N (β 2) _ (hβs 2) r (h.trans hb2.symm),
        ← hβv 0 r (by rw [h, hb0]; decide), ← hβv 4 r (by rw [h, hb4]; decide)]
      linear_combination v r * h2
    · rw [blockZero_mulVec_of_block N (β 4) _ (hβs 4) r (h.trans hb4.symm),
        ← hβv 0 r (by rw [h, hb0]; decide), ← hβv 2 r (by rw [h, hb2]; decide)]
      linear_combination v r * h2
  have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hN hNu
  have hβz : ∀ d, β 0 d = 0 ∧ β 2 d = 0 := by
    intro d
    have hs := congrFun hu0 d
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply] at hs
    rcases h3 (pairBlock d) with h | h | h
    · have e2 := hβs 2 d (by rw [h, hb2]; decide)
      have e4 := hβs 4 d (by rw [h, hb4]; decide)
      rw [e2, e4, add_zero, add_zero] at hs
      exact ⟨hs, e2⟩
    · have e0 := hβs 0 d (by rw [h, hb0]; decide)
      have e4 := hβs 4 d (by rw [h, hb4]; decide)
      rw [e0, e4, zero_add, add_zero] at hs
      exact ⟨e0, hs⟩
    · exact ⟨hβs 0 d (by rw [h, hb0]; decide), hβs 2 d (by rw [h, hb2]; decide)⟩
  have hβ0 : β 0 = 0 := funext fun d => (hβz d).1
  have hβ2 : β 2 = 0 := funext fun d => (hβz d).2
  funext r
  rcases h3 (pairBlock r) with h | h | h
  · rw [hβv 2 r (by rw [h, hb2]; decide), hβ2, Matrix.mulVec_zero]
  · rw [hβv 0 r (by rw [h, hb0]; decide), hβ0, Matrix.mulVec_zero]
  · rw [hβv 0 r (by rw [h, hb0]; decide), hβ0, Matrix.mulVec_zero]

/-- The four vectors of a window are independent when `blockZero N` is invertible: a pivot minor of
the columns `c`, `pairPartner c` lies outside their block. -/
theorem linearIndependent_window_of_blockZero (N : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hN : (blockZero N).det ≠ 0) (c : Fin 6) :
    LinearIndependent (ZMod 2) ![Pi.single c 1, Pi.single (pairPartner c) 1,
      fun r => N r c, fun r => N r (pairPartner c)] := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hcc' : c ≠ pairPartner c := pairPartner_ne c
  obtain ⟨t, t', hm⟩ := exists_pivot_minor (blockZero N) hN hcc'
  have hb : ∀ s d, pairBlock d = pairBlock c → pairBlock s = pairBlock c → blockZero N s d = 0 :=
    fun s d hd hs => by simp only [blockZero, Matrix.of_apply, if_pos (hs.trans hd.symm)]
  have hbp : pairBlock (pairPartner c) = pairBlock c := pairBlock_pairPartner c
  have ht : pairBlock t ≠ pairBlock c := by
    intro h
    rw [hb t c rfl h, hb t _ hbp h, zero_mul, zero_mul, zero_add] at hm
    exact zero_ne_one hm
  have ht' : pairBlock t' ≠ pairBlock c := by
    intro h
    rw [hb t' c rfl h, hb t' _ hbp h, mul_zero, mul_zero, zero_add] at hm
    exact zero_ne_one hm
  have hoff : ∀ s d, pairBlock d = pairBlock c → pairBlock s ≠ pairBlock c →
      blockZero N s d = N s d := fun s d hd hs => by
    simp only [blockZero, Matrix.of_apply,
      if_neg (fun h : pairBlock s = pairBlock d => hs (h.trans hd))]
  rw [hoff t c rfl ht, hoff t' _ hbp ht', hoff t _ hbp ht, hoff t' c rfl ht'] at hm
  have hne : ∀ s, pairBlock s ≠ pairBlock c → s ≠ c ∧ s ≠ pairPartner c := fun s hs =>
    ⟨fun h => hs (h ▸ rfl), fun h => hs (h ▸ hbp)⟩
  exact linearIndependent_single_single_of_minor (r := t) (r' := t') hcc' (hne t ht).1 (hne t ht).2
    (hne t' ht').1 (hne t' ht').2 _ _
    (fun h0 => one_ne_zero (by linear_combination -hm + h0 + N t (pairPartner c) * N t' c * h2 :
      (1 : ZMod 2) = 0))

/-- **Pair forms.** Rows `τ 0, τ 1` of a frame hold the basis `X` and rows `τ 2, τ 3` the basis
`Y`, in any orders. If the matrix `X⁻¹ Y` with the entries of a balanced labelling `l` zeroed is
invertible, the frame has a pair window at the row `τ 4`; the basis `Y` needs no hypothesis. -/
theorem pairWindow_of_offdiag (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (τ : Equiv.Perm (Fin 5))
    (π : Fin 5 → Equiv.Perm (Fin 6)) (X Y : Fin 6 → Fin 6 → ZMod 2)
    (hX : LinearIndependent (ZMod 2) X)
    (hA : ∀ k, A (τ 0) (π 0 k) = X k ∧ A (τ 1) (π 1 k) = X k ∧ A (τ 2) (π 2 k) = Y k ∧
      A (τ 3) (π 3 k) = Y k)
    (l : Fin 6 → Fin 3) (hl : ∀ k : Fin 3, ∑ p : Fin 6, (if l p = k then 1 else 0 : ℕ) = 2)
    (hdet : (offdiag ((colMat X)⁻¹ * colMat Y) l).det ≠ 0) : PairWindow A (τ 4) := by
  classical
  set Q := (colMat X)⁻¹ with hQdef
  have hQX : Q * colMat X = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_colMat_ne_zero hX))
  have hdQ : Q.det ≠ 0 := by
    have h := congrArg Matrix.det hQX
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hQe : ∀ k, Q *ᵥ X k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single X k, Matrix.mulVec_mulVec, hQX, Matrix.one_mulVec]
  have hMc : ∀ k r, (Q *ᵥ Y k) r = (Q * colMat Y) r k := fun k r => by
    rw [← colMat_mulVec_single Y k, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcard : ∀ k : Fin 3, Fintype.card {c // pairBlock c = k} = Fintype.card {p // l p = k} := by
    intro k
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter, hl k,
      sum_pairBlock_eq k]
  let κ : Fin 6 ≃ Fin 6 := Equiv.ofFiberEquiv fun k => Fintype.equivOfCardEq (hcard k)
  have hκ : ∀ c, l (κ c) = pairBlock c := fun c => Equiv.ofFiberEquiv_map _ c
  set N := (Q * colMat Y).submatrix id κ with hNdef
  have hNz : blockZero N = (offdiag (Q * colMat Y) l).submatrix id κ := by
    ext r c
    simp only [blockZero, offdiag, Matrix.of_apply, Matrix.submatrix_apply, id, hNdef, hκ, eq_comm]
  have hN : (blockZero N).det ≠ 0 := by
    rw [hNz, Matrix.det_permute']
    exact mul_ne_zero (sign_cast_ne_zero _) hdet
  obtain ⟨Ψ, hΨ, hΨx, hΨy⟩ := exists_forms_of_blockZero N hN
  have hYc : ∀ c, Q *ᵥ Y (κ c) = fun r => N r c := fun c => by
    funext r
    rw [hMc]
    rfl
  refine pairWindow_of_perm_rows A τ 4
    (pairWindow_of_pairData (fun i => A (τ i)) X Y π hA (Ψ * Q)
      (by rw [Matrix.det_mul]; exact mul_ne_zero hΨ hdQ) (Equiv.refl _) κ
      (fun c => ?_) (fun c => ?_) (fun c => ?_))
  · rw [← Matrix.mulVec_mulVec, Equiv.refl_apply, hQe]
    exact hΨx c
  · rw [← Matrix.mulVec_mulVec, hYc]
    exact hΨy c
  · refine LinearIndependent.of_comp (Matrix.mulVecLin Q) ?_
    convert linearIndependent_window_of_blockZero N hN c using 1
    funext k
    fin_cases k
    · exact hQe c
    · exact hQe (pairPartner c)
    · exact hYc c
    · exact hYc (pairPartner c)

/-- **Two pairs of equal rows give a pair window.** Rows `τ 0, τ 1` of a frame hold the basis `X`
and rows `τ 2, τ 3` the basis `Y`, in any orders: the frame has a pair window at the row `τ 4`,
whatever that row is: the parity law supplies the labelling, the pair forms the window. -/
theorem pairWindow_of_two_pairs (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (τ : Equiv.Perm (Fin 5))
    (π : Fin 5 → Equiv.Perm (Fin 6)) (X Y : Fin 6 → Fin 6 → ZMod 2)
    (hX : LinearIndependent (ZMod 2) X) (hY : LinearIndependent (ZMod 2) Y)
    (hA : ∀ k, A (τ 0) (π 0 k) = X k ∧ A (τ 1) (π 1 k) = X k ∧ A (τ 2) (π 2 k) = Y k ∧
      A (τ 3) (π 3 k) = Y k) : PairWindow A (τ 4) := by
  have hQX : (colMat X)⁻¹ * colMat X = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_colMat_ne_zero hX))
  have hdQ : ((colMat X)⁻¹).det ≠ 0 := by
    have h := congrArg Matrix.det hQX
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hM : ((colMat X)⁻¹ * colMat Y).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdQ (det_colMat_ne_zero hY)
  obtain ⟨j, hj⟩ := exists_det_offdiag_ne_zero _ hM
  exact pairWindow_of_offdiag A τ π X Y hX hA (parityFamily j) (parityFamily_balanced j) hj

/-- **The remainder after the pair windows has no two pairs of equal rows.** -/
theorem not_twoPairs_of_pairWindowRemainder (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hw : ∀ i0, ¬ PairWindow A i0)
    (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)) :
    ¬ ((∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)) ∧ ∀ k, A (τ 3) (π 3 k) = A (τ 2) (π 2 k)) := by
  rintro ⟨h1, h2⟩
  exact hw (τ 4) (pairWindow_of_two_pairs A τ π (fun k => A (τ 0) (π 0 k))
    (fun k => A (τ 2) (π 2 k)) ((hA (τ 0)).comp _ (π 0).injective)
    ((hA (τ 2)).comp _ (π 2).injective) fun k => ⟨rfl, h1 k, rfl, h2 k⟩)

/-- **`R2' 5` is the placement of the remainder after the chain law with no pair
window and no two pairs of equal rows.** -/
theorem r2'_five_iff_noTwoPairsRemainder :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A →
      (∀ i0, ¬ PairWindow A i0) →
      (∀ (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)),
        ¬ ((∀ k, A (τ 1) (π 1 k) = A (τ 0) (π 0 k)) ∧ ∀ k, A (τ 3) (π 3 k) = A (τ 2) (π 2 k))) →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_pairWindowRemainder]
  constructor
  · intro h A hA hw _
    exact h A hA hw
  · intro h A hA hw
    exact h A hA hw (not_twoPairs_of_pairWindowRemainder A hA.1.1 hw)

end RotaBinary
