import RotaBinary.AllOnesPairPlaced

/-!
# A member of the remainder with five distinct rows, placed

**Rows of coordinate vectors and `J`.** The vector `unitOrOnes o` is `J` for `o = none` and
`e_t` for `o = some t`. In the window `c` of `Φ` (the common kernel of the rows `c` and `c + 1`)
the vector `e_t` is the common zero `t` of the window.

**The window count with the complement basis** (`false_of_complement_unitOrOnes_windows`). If
every window holds the vector `J - e_r` of the complement basis and three companions of the form
`unitOrOnes`, all four independent, the window has three common zeros: the coordinates of the
companions, with `r` in place of `J` (`J + (J - e_r) = e_r`), distinct by independence. Every row
of `Φ` kills two distinct vectors of the complement basis, so has weight at least two, and one
row is odd. The column count `sum_card_row_add_sum_card_window_le` reads `13 + 18 ≤ 30`.

**The window count without it** (`false_of_unitOrOnes_windows`). With four companions of the
form `unitOrOnes` a window has four common zeros, or three when it holds `J`; the rows of `Φ` next
to a window with `J` have even nonzero weight. A nonempty proper set `D` of windows and its shift
cover at least `|D| + 1` rows (`card_lt_card_union_image_succ`), so the count reads
`(6 + |D| + 1) + (24 - |D|) ≤ 30`.

**The frame** `(J - I, e, uJ_0, uJ_1, uJ_2)` (`complementUnitFrame`) has five pairwise distinct
rows, lies in the remainder of `R2' 5` (rows `e` and `J - I`, no three equal rows)
and has no chain at any row: at row `0` by the second count, at the other rows by the first
(`chainRemainderSix_complementUnitFrame`). So the remainder after the chain law holds a frame with
five distinct rows (`not_forall_rows_ne_remainderSix_exists_codimTwoChain`). The frame is placed
with the normals of a rooted tree (`complementUnitFrame_placed`): root `3`, edges `3 - 1`,
`1 - 0`, `1 - 2`, `2 - 4`, `2 - 5`.

## decide sites

The fixed frame: `complementUnitFrame_eq_unitOrOnes`, `complementUnitKind_eq_none`,
`complementUnitFrame_cover`, `complementUnitFrame_rows_ne`. The fixed placement:
`complementUnitPlacement` (inverse laws of five fixed permutations),
`complementUnitParent_depth`, `complementUnit_orth`, `complementUnitLeftInverse_spec`. The
equality `(1 : ZMod 2) + 1 * 1 = 0`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A vector of a row of coordinate vectors and the all-ones vector: `J` for `none`, `e_t` for
`some t`. -/
def unitOrOnes : Option (Fin 6) → Fin 6 → ZMod 2
  | none => fun _ => 1
  | some t => Pi.single t 1

theorem mulVec_unitOrOnes_some (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (t x : Fin 6) :
    (Φ *ᵥ unitOrOnes (some t)) x = Φ x t :=
  mulVec_coord_apply Φ t x

theorem mulVec_unitOrOnes_none (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (x : Fin 6) :
    (Φ *ᵥ unitOrOnes none) x = ∑ d, Φ x d := by
  simp [unitOrOnes, Matrix.mulVec, dotProduct]

/-- In an independent family no three distinct members sum to zero. -/
theorem add_add_ne_zero_of_linearIndependent {ι : Type}
    (v : ι → Fin 6 → ZMod 2) (hv : LinearIndependent (ZMod 2) v) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : v i + v j + v k ≠ 0 := by
  classical
  intro h
  have hs : ∑ l ∈ ({i, j, k} : Finset ι), (fun _ => (1 : ZMod 2)) l • v l = 0 := by
    rw [sum_insert (by simp [hij, hik]), sum_pair hjk]
    simpa [add_assoc] using h
  exact one_ne_zero (linearIndependent_iff'.1 hv _ _ hs i (by simp))

/-- **The window count with the complement basis**: no invertible `Φ` holds in every window `c`
the vector `J - e_(r c)` and three vectors `unitOrOnes (κ j c)`, four independent vectors in every
window, when every coordinate is a common zero of some window. -/
theorem false_of_complement_unitOrOnes_windows (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hΦ : Φ.det ≠ 0) (r : Equiv.Perm (Fin 6)) (κ : Fin 3 → Fin 6 → Option (Fin 6))
    (hr : ∀ c, (Φ *ᵥ complementBasis (r c)) c = 0 ∧ (Φ *ᵥ complementBasis (r c)) (c + 1) = 0)
    (hκ : ∀ j c, (Φ *ᵥ unitOrOnes (κ j c)) c = 0 ∧ (Φ *ᵥ unitOrOnes (κ j c)) (c + 1) = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2)
      (vecCons (complementBasis (r c)) fun j => unitOrOnes (κ j c)))
    (hz : ∀ t, ∃ x, Φ x t = 0) : False := by
  have hmem : ∀ c j, (κ j c).getD (r c) ∈ windowZeros Φ c := by
    intro c j
    rw [mem_windowZeros]
    rcases h : κ j c with _ | t
    · have hJ := hκ j c
      rw [h, mulVec_unitOrOnes_none, mulVec_unitOrOnes_none] at hJ
      have h1 := (hr c).1
      have h2 := (hr c).2
      rw [mulVec_complementBasis_apply, hJ.1, zero_sub, neg_eq_zero] at h1
      rw [mulVec_complementBasis_apply, hJ.2, zero_sub, neg_eq_zero] at h2
      exact ⟨h1, h2⟩
    · have ht := hκ j c
      rw [h, mulVec_unitOrOnes_some, mulVec_unitOrOnes_some] at ht
      exact ht
  have hinj : ∀ c, Function.Injective fun j => (κ j c).getD (r c) := by
    intro c j j' hjj
    by_contra hne
    have hv := hli c
    have hs : (j.succ : Fin 4) ≠ j'.succ := fun h => hne (Fin.succ_injective _ h)
    have h0j : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have h0j' : (0 : Fin 4) ≠ j'.succ := (Fin.succ_ne_zero j').symm
    simp only at hjj
    rcases h : κ j c with _ | t <;> rcases h' : κ j' c with _ | t' <;>
      simp only [h, h', Option.getD_none, Option.getD_some] at hjj
    · apply hv.injective.ne hs
      simp only [cons_val_succ, h, h']
    · subst hjj
      apply add_add_ne_zero_of_linearIndependent _ hv h0j h0j' hs
      funext d
      simp only [cons_val_zero, cons_val_succ, h, h', Pi.add_apply, Pi.zero_apply, unitOrOnes]
      linear_combination single_add_complementBasis_add_one (r c) d
    · subst hjj
      apply add_add_ne_zero_of_linearIndependent _ hv h0j h0j' hs
      funext d
      simp only [cons_val_zero, cons_val_succ, h, h', Pi.add_apply, Pi.zero_apply, unitOrOnes]
      linear_combination single_add_complementBasis_add_one (r c) d
    · subst hjj
      apply hv.injective.ne hs
      simp only [cons_val_succ, h, h']
  have hD : ∀ c, 3 ≤ (windowZeros Φ c).card := by
    intro c
    have hsub : univ.image (fun j => (κ j c).getD (r c)) ⊆ windowZeros Φ c := by
      intro t ht
      obtain ⟨j, -, rfl⟩ := mem_image.1 ht
      exact hmem c j
    have h3 := card_le_card hsub
    rwa [card_image_of_injective _ (hinj c), card_univ, Fintype.card_fin] at h3
  have hsum := sum_card_row_add_sum_card_window_le Φ hz (exists_ne_zero_column Φ hΦ)
  have hW : 18 ≤ ∑ w, (windowZeros Φ w).card := by
    calc 18 = ∑ _w : Fin 6, 3 := by simp
      _ ≤ _ := sum_le_sum fun w _ => hD w
  obtain ⟨c0, hc0⟩ := exists_sum_ne_zero_of_det_ne_zero Φ hΦ
  have h2 := one_lt_card_support_of_complementWindows Φ hΦ r hr
  have hS : 12 < ∑ x, (rowSupport Φ x).card := by
    calc 12 = ∑ _x : Fin 6, 2 := by simp
      _ < _ := sum_lt_sum (fun x _ => h2 x)
        ⟨c0, mem_univ _, three_le_card_support_of_sum_ne_zero (Φ c0) (h2 c0) hc0⟩
  omega

/-- **A nonempty proper set of windows and its shift cover more rows than it has windows.** -/
theorem card_lt_card_union_image_succ (D : Finset (Fin 6)) (hne : D.Nonempty)
    (hu : D ≠ univ) : D.card < (D ∪ D.image (· + 1)).card := by
  by_contra hle
  have heq : D = D ∪ D.image (· + 1) :=
    eq_of_subset_of_card_le subset_union_left (not_lt.1 hle)
  have hcl : ∀ c ∈ D, c + 1 ∈ D := by
    intro c hc
    rw [heq]
    exact mem_union_right _ (mem_image_of_mem _ hc)
  obtain ⟨c, hc⟩ := hne
  have hall : ∀ m : Fin 6, c + m ∈ D := by
    intro m
    induction m using Fin.induction with
    | zero => simpa using hc
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ, ← add_assoc]
      exact hcl _ ih
  apply hu
  rw [eq_univ_iff_forall]
  intro t
  simpa using hall (t - c)

/-- **The window count without the complement basis**: no invertible `Φ` holds in every window
`c` four independent vectors `unitOrOnes (κ j c)`, when every coordinate is a common zero of some
window and the windows holding `J` form a nonempty proper set. -/
theorem false_of_unitOrOnes_windows (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hΦ : Φ.det ≠ 0)
    (κ : Fin 4 → Fin 6 → Option (Fin 6))
    (hκ : ∀ j c, (Φ *ᵥ unitOrOnes (κ j c)) c = 0 ∧ (Φ *ᵥ unitOrOnes (κ j c)) (c + 1) = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2) fun j => unitOrOnes (κ j c))
    (hz : ∀ t, ∃ x, Φ x t = 0)
    (hne : (univ.filter fun c => ∃ j, κ j c = none).Nonempty)
    (hu : (univ.filter fun c => ∃ j, κ j c = none) ≠ univ) : False := by
  have hDR := card_lt_card_union_image_succ _ hne hu
  set D := univ.filter fun c => ∃ j, κ j c = none with hDdef
  have hwin : ∀ c, 4 ≤ (windowZeros Φ c).card + (if c ∈ D then 1 else 0) := by
    intro c
    have hsplit : (univ.filter fun j => κ j c = none).card +
        (univ.filter fun j => ¬ κ j c = none).card = 4 := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    have hnone : (univ.filter fun j => κ j c = none).card ≤ (if c ∈ D then 1 else 0) := by
      split_ifs with hc
      · rw [card_le_one]
        intro a ha b hb
        rw [mem_filter] at ha hb
        apply (hli c).injective
        simp only [ha.2, hb.2]
      · refine Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ hj => ?_))
        exact hc (mem_filter.2 ⟨mem_univ c, j, hj⟩)
    have hsub : (univ.filter fun j => ¬ κ j c = none).image (fun j => (κ j c).getD 0) ⊆
        windowZeros Φ c := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
      rw [mem_filter] at hj
      show (κ j c).getD 0 ∈ windowZeros Φ c
      rcases h : κ j c with _ | t'
      · exact absurd h hj.2
      · have ht' := hκ j c
        rw [h, mulVec_unitOrOnes_some, mulVec_unitOrOnes_some] at ht'
        exact (mem_windowZeros Φ c t').2 ht'
    have hinj : Set.InjOn (fun j => (κ j c).getD 0) (univ.filter fun j => ¬ κ j c = none) := by
      intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      apply (hli c).injective
      simp only at hab
      rcases h : κ a c with _ | t
      · exact absurd h ha'
      rcases h' : κ b c with _ | t'
      · exact absurd h' hb'
      rw [h, h'] at hab
      simp only [Option.getD_some] at hab
      simp only [h, h', hab]
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj] at h1
    generalize (if c ∈ D then 1 else 0) = m at hnone ⊢
    omega
  have hWsum : 24 ≤ ∑ w, (windowZeros Φ w).card + D.card := by
    have h := sum_le_sum fun c (_ : c ∈ univ) => hwin c
    have hDc : ∑ c, (if c ∈ D then 1 else 0 : ℕ) = D.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    rw [sum_add_distrib, hDc] at h
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  set R := D ∪ D.image (· + 1) with hRdef
  have hJrow : ∀ x ∈ R, ∑ d, Φ x d = 0 := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨j, hj⟩ := (mem_filter.1 hx).2
      have h := (hκ j x).1
      rwa [hj, mulVec_unitOrOnes_none] at h
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj⟩ := (mem_filter.1 hc).2
      have h := (hκ j c).2
      rwa [hj, mulVec_unitOrOnes_none] at h
  have hrow : ∀ x, 1 + (if x ∈ R then 1 else 0) ≤ (rowSupport Φ x).card := by
    intro x
    have hnz := exists_ne_zero_row Φ hΦ x
    by_cases hx : x ∈ R
    · rw [if_pos hx]
      exact two_le_card_support_of_sum_eq_zero (Φ x) hnz (hJrow x hx)
    · rw [if_neg hx]
      obtain ⟨d, hd⟩ := hnz
      exact card_pos.2 ⟨d, mem_filter.2 ⟨mem_univ d, hd⟩⟩
  have hRc : ∑ x, (if x ∈ R then 1 else 0 : ℕ) = R.card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  have hS : 6 + R.card ≤ ∑ x, (rowSupport Φ x).card := by
    have h := sum_le_sum fun x (_ : x ∈ univ) => hrow x
    rw [sum_add_distrib, hRc] at h
    simpa using h
  have hsum := sum_card_row_add_sum_card_window_le Φ hz (exists_ne_zero_column Φ hΦ)
  omega

theorem allOnesRowAt_self (s : Fin 6) : allOnesRowAt s s = fun _ => 1 := by
  simp [allOnesRowAt]

theorem allOnesRowAt_of_ne {s k : Fin 6} (hk : k ≠ s) : allOnesRowAt s k = Pi.single k 1 := by
  simp [allOnesRowAt, hk]

/-- **The row with `J` at `s` is a basis**: the map `x ↦ x + x_s (J - e_s)` carries it to the
coordinate basis. -/
theorem linearIndependent_allOnesRowAt (s : Fin 6) :
    LinearIndependent (ZMod 2) (allOnesRowAt s) := by
  have hf : ∀ k d, allOnesRowAt s k d + allOnesRowAt s k s * complementBasis s d =
      (Pi.single k 1 : Fin 6 → ZMod 2) d := by
    intro k d
    by_cases hk : k = s
    · subst hk
      rw [allOnesRowAt_self, complementBasis_apply]
      by_cases hd : d = k
      · subst hd
        rw [if_pos rfl, Pi.single_eq_same, mul_zero, add_zero]
      · rw [if_neg hd, Pi.single_eq_of_ne hd]
        change (1 : ZMod 2) + 1 * 1 = 0
        decide
    · rw [allOnesRowAt_of_ne hk, Pi.single_eq_of_ne (Ne.symm hk), zero_mul, add_zero]
  refine LinearIndependent.of_comp
    (LinearMap.id + (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) s).smulRight
      (complementBasis s)) ?_
  convert Pi.linearIndependent_single_one (Fin 6) (ZMod 2) using 1
  all_goals first
    | (funext k d
       simp only [Function.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
         LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
       exact hf k d)
    | rfl

/-- The frame `(J - I, e, uJ_0, uJ_1, uJ_2)`: the complement basis, the coordinate basis, and the
coordinate basis with `e_s` replaced by `J` for `s = 0, 1, 2`. -/
def complementUnitFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, fun t => Pi.single t 1, allOnesRowAt 0, allOnesRowAt 1, allOnesRowAt 2]

/-- The kinds of the vectors of the rows `1, ..., 4`: `none` for `J`, `some k` for `e_k`. -/
def complementUnitKind (i : Fin 5) (k : Fin 6) : Option (Fin 6) :=
  if (i : ℕ) = (k : ℕ) + 2 then none else some k

/-- The rows `1, ..., 4` read through their kinds (decide site). -/
theorem complementUnitFrame_eq_unitOrOnes : ∀ i : Fin 5, i ≠ 0 → ∀ k : Fin 6,
    complementUnitFrame i k = unitOrOnes (complementUnitKind i k) := by
  decide

/-- The kind `none` marks the vector `J` of the rows `2, 3, 4` (decide site). -/
theorem complementUnitKind_eq_none : ∀ (i : Fin 5) (k : Fin 6), complementUnitKind i k = none →
    (i = 2 ∧ k = 0) ∨ (i = 3 ∧ k = 1) ∨ (i = 4 ∧ k = 2) := by
  decide

/-- Every coordinate vector lies in two rows of the frame (decide site). -/
theorem complementUnitFrame_cover : ∀ (t : Fin 6) (i0 : Fin 5), ∃ i, i ≠ i0 ∧ ∃ k,
    complementUnitFrame i k = Pi.single t 1 := by
  decide

/-- The five rows are pairwise distinct as sets (decide site). -/
theorem complementUnitFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', complementUnitFrame i k ≠ complementUnitFrame j k' := by
  decide

/-- **No chain at the rows `1, ..., 4`**: the companions are `J - I` and three rows of
coordinate vectors and `J`. -/
theorem not_codimTwoChain_complementUnitFrame_of_ne_zero (i0 : Fin 5) (hi0 : i0 ≠ 0) :
    ¬ CodimTwoChain complementUnitFrame i0 := by
  rintro ⟨Φ, σ0, hΦ, hker, hind⟩
  have he0 : ((finSuccAboveEquiv i0 0 : {x // x ≠ i0}) : Fin 5) = 0 := by
    simp only [finSuccAboveEquiv_apply]
    exact Fin.succAbove_ne_zero_zero hi0
  have hes : ∀ j : Fin 3, ((finSuccAboveEquiv i0 j.succ : {x // x ≠ i0}) : Fin 5) ≠ 0 := by
    intro j h
    simp only [finSuccAboveEquiv_apply] at h
    apply Fin.succ_ne_zero j
    apply Fin.succAbove_right_injective (p := i0)
    rw [h, Fin.succAbove_ne_zero_zero hi0]
  refine false_of_complement_unitOrOnes_windows Φ hΦ (σ0 0)
    (fun j c => complementUnitKind (finSuccAboveEquiv i0 j.succ)
      (σ0 (finSuccAboveEquiv i0 j.succ) c))
    (fun c => hker c 0 (Ne.symm hi0)) (fun j c => ?_) (fun c => ?_) (fun t => ?_)
  · have h := hker c (finSuccAboveEquiv i0 j.succ) (finSuccAboveEquiv i0 j.succ).2
    rwa [complementUnitFrame_eq_unitOrOnes _ (hes j)] at h
  · have h := (linearIndependent_equiv (finSuccAboveEquiv i0)).2 (hind c)
    convert h using 1
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [cons_val_zero, Function.comp_apply]
      rw [he0]
      rfl
    | succ j =>
      simp only [cons_val_succ, Function.comp_apply]
      exact (complementUnitFrame_eq_unitOrOnes _ (hes j) _).symm
  · obtain ⟨i, hi, k, hk⟩ := complementUnitFrame_cover t i0
    refine ⟨(σ0 i).symm k, ?_⟩
    have h := (hker ((σ0 i).symm k) i hi).1
    rwa [Equiv.apply_symm_apply, hk, mulVec_coord_apply] at h

/-- **No chain at row `0`**: the companions are `e, uJ_0, uJ_1, uJ_2`, with `J` in three
windows. -/
theorem not_codimTwoChain_complementUnitFrame_zero :
    ¬ CodimTwoChain complementUnitFrame 0 := by
  rintro ⟨Φ, σ0, hΦ, hker, hind⟩
  have hc : ∀ j : Fin 4,
      ((finSuccAboveEquiv (0 : Fin 5) j : {x : Fin 5 // x ≠ 0}) : Fin 5) = j.succ := by
    intro j
    simp only [finSuccAboveEquiv_apply]
    rfl
  refine false_of_unitOrOnes_windows Φ hΦ (fun j c => complementUnitKind j.succ (σ0 j.succ c))
    (fun j c => ?_) (fun c => ?_) (fun t => ?_) ?_ ?_
  · have h := hker c j.succ (Fin.succ_ne_zero j)
    rwa [complementUnitFrame_eq_unitOrOnes _ (Fin.succ_ne_zero j)] at h
  · have h := (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 5))).2 (hind c)
    convert h using 1
    funext j
    simp only [Function.comp_apply]
    rw [hc j]
    exact (complementUnitFrame_eq_unitOrOnes _ (Fin.succ_ne_zero j) _).symm
  · obtain ⟨i, hi, k, hk⟩ := complementUnitFrame_cover t 0
    refine ⟨(σ0 i).symm k, ?_⟩
    have h := (hker ((σ0 i).symm k) i hi).1
    rwa [Equiv.apply_symm_apply, hk, mulVec_coord_apply] at h
  · refine ⟨(σ0 2).symm 0, mem_filter.2 ⟨mem_univ _, 1, ?_⟩⟩
    change complementUnitKind 2 (σ0 2 ((σ0 2).symm 0)) = none
    rw [Equiv.apply_symm_apply]
    rfl
  · intro hD
    rw [eq_univ_iff_forall] at hD
    have hsub : (univ : Finset (Fin 6)) ⊆ {(σ0 2).symm 0, (σ0 3).symm 1, (σ0 4).symm 2} := by
      intro c _
      obtain ⟨j, hj⟩ := (mem_filter.1 (hD c)).2
      simp only [mem_insert, mem_singleton]
      rcases complementUnitKind_eq_none _ _ hj with ⟨hi, hk⟩ | ⟨hi, hk⟩ | ⟨hi, hk⟩
      · exact Or.inl (by rw [← hi, ← hk, Equiv.symm_apply_apply])
      · exact Or.inr (Or.inl (by rw [← hi, ← hk, Equiv.symm_apply_apply]))
      · exact Or.inr (Or.inr (by rw [← hi, ← hk, Equiv.symm_apply_apply]))
    have h1 := card_le_card hsub
    rw [card_univ, Fintype.card_fin] at h1
    have h2 : ({(σ0 2).symm 0, (σ0 3).symm 1, (σ0 4).symm 2} : Finset (Fin 6)).card ≤ 3 :=
      card_le_three
    omega

/-- **The frame lies in the remainder of `R2' 5`**: it has the rows `e` and
`J - I` and five pairwise distinct rows. -/
theorem remainderSix_complementUnitFrame : RemainderSix complementUnitFrame := by
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 1 0 rfl rfl P hP π,
    fun e P hP π => not_graded_of_complementPair _ 1 0 rfl rfl e P hP π, fun e b π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)
    · exact linearIndependent_allOnesRowAt 0
    · exact linearIndependent_allOnesRowAt 1
    · exact linearIndependent_allOnesRowAt 2
  · have hc : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hc
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (complementUnitFrame_rows_ne j1 j2 h12) b π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- **The frame `(J - I, e, uJ_0, uJ_1, uJ_2)` lies in the remainder after the chain law.** -/
theorem chainRemainderSix_complementUnitFrame : ChainRemainderSix complementUnitFrame := by
  refine ⟨remainderSix_complementUnitFrame, fun i0 => ?_⟩
  by_cases h : i0 = 0
  · subst h
    exact not_codimTwoChain_complementUnitFrame_zero
  · exact not_codimTwoChain_complementUnitFrame_of_ne_zero i0 h

/-- **Five distinct rows do not force a chain**: the remainder after the chain law holds a frame
with five pairwise distinct rows. -/
theorem not_forall_rows_ne_remainderSix_exists_codimTwoChain :
    ¬ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, RemainderSix A →
      (∀ i j, i ≠ j → ∃ k, ∀ k', A i k ≠ A j k') → ∃ i0, CodimTwoChain A i0 := by
  intro h
  obtain ⟨i0, hi0⟩ := h _ remainderSix_complementUnitFrame complementUnitFrame_rows_ne
  exact chainRemainderSix_complementUnitFrame.2 i0 hi0

/-- The placement of the frame: row `i` puts its vector `σ i c` into column `c`. -/
def complementUnitPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![5, 2, 0, 3, 1, 4], ![2, 4, 3, 5, 0, 1], ![3, 2, 5, 4, 1, 0], ![1, 0, 4, 2, 5, 3],
    ![4, 5, 2, 1, 3, 0]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![2, 4, 1, 3, 5, 0], ![4, 5, 0, 2, 1, 3], ![5, 4, 1, 0, 3, 2], ![1, 0, 3, 5, 2, 4],
    ![5, 3, 2, 4, 0, 1]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The tree of the normals: root `3`, edges `3 - 1`, `1 - 0`, `1 - 2`, `2 - 4`, `2 - 5`; vertex
`c` is the lower end of the edge of column `c`. -/
def complementUnitParent : Fin 6 → Option (Fin 6) :=
  ![some 1, some 3, some 1, none, some 2, some 2]

/-- The depth of a vertex in the tree `complementUnitParent`. -/
def complementUnitDepth : Fin 6 → ℕ := ![2, 1, 2, 0, 3, 3]

/-- The parent lies one level higher (decide site). -/
theorem complementUnitParent_depth : ∀ x y : Fin 6,
    complementUnitParent x = some y → complementUnitDepth y < complementUnitDepth x := by
  decide

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` (decide site). -/
theorem complementUnit_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (complementUnitParent c) j *
      complementUnitFrame i (complementUnitPlacement i c) j = 0 := by
  decide

/-- A left inverse of column `c` of the placement: row `i` reads the coefficient of the entry of
row `i`. -/
def complementUnitLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 1, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 1],
      ![0, 1, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0],
      ![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 1, 0, 0]],
    ![![0, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem complementUnitLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (complementUnitLeftInverse c *ᵥ complementUnitFrame i (complementUnitPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem complementUnitPlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i =>
      complementUnitFrame i (complementUnitPlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (complementUnitLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact complementUnitLeftInverse_spec c i j

/-- **The frame `(J - I, e, uJ_0, uJ_1, uJ_2)` is placed** with the normals of a rooted tree. -/
theorem complementUnitFrame_placed :
    LinearIndependent (ZMod 2) (columnNormal complementUnitFrame complementUnitPlacement) :=
  linearIndependent_columnNormal_of_forest _ _ complementUnitParent complementUnitDepth
    complementUnitParent_depth 1 complementUnitPlacement_column_indep
    fun i c => complementUnit_orth i c

/-- **The remainder after the chain law with five distinct rows is not empty, and its member is
placed**: `R2' 5` holds at the frame `(J - I, e, uJ_0, uJ_1, uJ_2)`. -/
theorem exists_chainRemainderSix_rows_ne_placed :
    ∃ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', A i k ≠ A j k') ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  ⟨complementUnitFrame, chainRemainderSix_complementUnitFrame, complementUnitFrame_rows_ne,
    complementUnitPlacement, complementUnitFrame_placed⟩

end RotaBinary
