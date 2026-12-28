import DepolarizingThreshold.DualSixChecker
import DepolarizingThreshold.SecondLevelSixLaw

/-! A dual certificate of the second-level program on six uses at the noise `23/100`.

The program asks for label coordinates `c` of frame P and `d` of frame B, each nonnegative
against every Gram family with nonnegative weights (the dual form of the positive semidefinite
cones of both frames), such that at every even-even label string `f`
`c f + Σ_g d g ∏_i gammaB (f i) (g i)` is the target `lowFrameWeight f` at `23/100`.

A dual certificate is a pair of Gram families: the Reynolds family of the blocks of frame B of a
search tree gives `τP`, that of frame P gives `τB`; when `τB g = Σ_f τP f ∏_i gammaB (f i) (g i)`
for every `g`, `τP` vanishes off the even-even strings and `Σ_f τP f lowFrameWeight f < 0`, the
program has no solution: `0 ≤ Σ c τP + Σ d τB = Σ τP lowFrameWeight < 0`.

The checkers read: the transfer column by column (`wsum_gammaKeysColumn`), the orbit sum of a
symmetric function at a key (`sum_orbit_key`), the values of a tree as sums over its keys
(`KeyTree.findB_eq_sum`), the keys with nonzero values (`KeyTree.exists_keyValue_findB`), and the
parities of a string from its key (`prod_eq_of_labelKey`). The program is infeasible from the
checkers (`labelDual_of_checks`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

/-- The target of the second-level identity at `23/100` on a label string. -/
def lowFrameWeight {m : ℕ} (f : Fin m → Fin 14) : ℤ :=
  ∏ i, lowWOneN (f i) + ∏ i, lowWTwoN (f i) - 2 * ∏ i, lowWThreeN (f i)

theorem lowFrameWeight_comp {m : ℕ} (f : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    lowFrameWeight (fun i => f (σ i)) = lowFrameWeight f := by
  simp only [lowFrameWeight]
  rw [Equiv.prod_comp σ (fun i => lowWOneN (f i)), Equiv.prod_comp σ (fun i => lowWTwoN (f i)),
    Equiv.prod_comp σ (fun i => lowWThreeN (f i))]

theorem lowFrameW_ofFn {m : ℕ} (f : Fin m → Fin 14) :
    lowFrameW (List.ofFn fun i => (f i : ℕ)) = lowFrameWeight f := by
  simp [lowFrameW, lowFrameWeight, List.prod_ofFn]

theorem evenList_ofFn {m : ℕ} (f : Fin m → Fin 14) :
    evenList (List.ofFn fun i => (f i : ℕ)) = true ↔
      (∏ i, stateParity (rowState (f i)) = 1 ∧ ∏ i, stateParity (colState (f i)) = 1) := by
  simp [evenList, List.prod_ofFn, rowParityN_eq, colParityN_eq]

theorem gammaColumn_eq : ∀ b : Fin 14, gammaColumn b =
    ((List.finRange 14).map fun a : Fin 14 => ((a : ℕ), gammaB a b)).filter fun p => p.2 != 0 := by
  decide +kernel

/-- The columns of `gammaB`. -/
theorem sum_gammaColumn (b : Fin 14) (F : ℕ → ℝ) :
    ((gammaColumn b).map fun e => (e.2 : ℝ) * F e.1).sum =
      ∑ a : Fin 14, (gammaB a b : ℝ) * F a := by
  rw [gammaColumn_eq, sum_filter_ne_zero _ _ (fun p hp => by simp [hp]), List.map_map,
    Fin.sum_univ_def]
  rfl

/-- The keys of the transposed transfer: a weighted sum of `gammaKeysColumn` is the sum over all
label strings of the weight at the key times the product of the entries of `gammaB`. -/
theorem wsum_gammaKeysColumn : ∀ (n : ℕ) (g : Fin n → Fin 14) (φ : ℕ → ℝ),
    wsum φ (gammaKeysColumn (List.ofFn fun i => (g i : ℕ))) =
      ∑ f : Fin n → Fin 14, φ (labelKey f) * ∏ i, (gammaB (f i) (g i) : ℝ)
  | 0, g, φ => by simp [gammaKeysColumn, wsum, labelKey]
  | n + 1, g, φ => by
    rw [List.ofFn_succ, gammaKeysColumn, wsum_foldl, wsum, List.map_nil, List.sum_nil, zero_add]
    simp only [wsum_gammaKeysColumn n (fun i => g i.succ)]
    rw [sum_gammaColumn (g 0) (fun e => ∑ f : Fin n → Fin 14, φ (labelWeight e + labelKey f) *
      ∏ i, (gammaB (f i) (g i.succ) : ℝ))]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 14)
      (fun p => φ (labelKey (Fin.cons p.1 p.2 : Fin (n + 1) → Fin 14)) *
        ∏ i, (gammaB ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin 14) i) (g i) : ℝ)) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [labelKey, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

/-- The transposed transfer `Σ_f Q f ∏_i gammaB (f i) (g i)` of an invariant `Q` is invariant. -/
theorem gammaSumColumn_comp {m : ℕ} (Q : (Fin m → Fin 14) → ℝ)
    (hQ : ∀ (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin 14), Q (fun i => f (σ i)) = Q f)
    (g : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    ∑ f : Fin m → Fin 14, Q f * ∏ i, (gammaB (f i) (g (σ i)) : ℝ) =
      ∑ f : Fin m → Fin 14, Q f * ∏ i, (gammaB (f i) (g i) : ℝ) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 14))) _ _ fun f => ?_
  have hf : (Equiv.arrowCongr σ (Equiv.refl (Fin 14))) f = fun j => f (σ.symm j) := rfl
  rw [hf, hQ σ.symm f]
  congr 1
  rw [← Equiv.prod_comp σ (fun j => (gammaB (f (σ.symm j)) (g j) : ℝ))]
  simp only [Equiv.symm_apply_apply]

/-- `gammaB` keeps both parities of a label. -/
theorem gammaB_parity : ∀ a b : Fin 14, gammaB a b ≠ 0 →
    stateParity (rowState a) = stateParity (rowState b) ∧
      stateParity (colState a) = stateParity (colState b) := by
  decide

/-- A nonzero transfer between two strings keeps both parities. -/
theorem parity_of_gamma {m : ℕ} {f g : Fin m → Fin 14}
    (h : ∏ i, (gammaB (f i) (g i) : ℝ) ≠ 0) :
    ∏ i, stateParity (rowState (f i)) = ∏ i, stateParity (rowState (g i)) ∧
      ∏ i, stateParity (colState (f i)) = ∏ i, stateParity (colState (g i)) := by
  have hi : ∀ i, gammaB (f i) (g i) ≠ 0 := by
    intro i hi
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  exact ⟨Finset.prod_congr rfl fun i _ => (gammaB_parity _ _ (hi i)).1,
    Finset.prod_congr rfl fun i _ => (gammaB_parity _ _ (hi i)).2⟩

/-- Products over the sites agree on two strings with the same key. -/
theorem prod_eq_of_labelKey {f g : Fin 6 → Fin 14} (h : labelKey f = labelKey g)
    (p : Fin 14 → ℤ) : ∏ i, p (f i) = ∏ i, p (g i) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_labelMult (f := g) (g := f)
    (labelMult_eq_of_labelKey (by norm_num) h)
  calc ∏ i, p (f i) = ∏ i, p (g (σ i)) := Finset.prod_congr rfl fun i _ => by rw [hσ i]
    _ = ∏ i, p (g i) := Equiv.prod_comp σ fun i => p (g i)

/-- The orbit sum at a key: the strings with the key of `g`, each weighted by the number of
permutations fixing it, carry a symmetric function `720` times its value at `g`. -/
theorem sum_orbit_key (g : Fin 6 → Fin 14) (G : (Fin 6 → Fin 14) → ℝ)
    (hG : ∀ (σ : Equiv.Perm (Fin 6)) (f : Fin 6 → Fin 14), G (fun i => f (σ i)) = G f) :
    ∑ f : Fin 6 → Fin 14,
        (if labelKey f = labelKey g then (stabDigits 14 (labelKey g) : ℝ) else 0) * G f =
      720 * G g := by
  have hc : ∀ f : Fin 6 → Fin 14,
      (if labelKey f = labelKey g then (stabDigits 14 (labelKey g) : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin 6), if (fun i => g (π i)) = f then (1 : ℝ) else 0 := by
    intro f
    rw [Finset.sum_boole, card_perm_comp (by norm_num) g f]
    split_ifs <;> simp
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl fun π _ => hG π g, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

theorem keyLabels_lt (k : ℕ) : ∀ x ∈ keyLabels k, x < 14 := by
  intro x hx
  simp only [keyLabels, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
  obtain ⟨l, hl, -, rfl⟩ := hx
  exact hl

/-- A key read back from its label list of length six is the key of a label string. -/
theorem exists_label_of_keyLabels {k : ℕ} (hlen : (keyLabels k).length = 6)
    (hkey : listKey (keyLabels k) = k) :
    ∃ g : Fin 6 → Fin 14, labelKey g = k ∧ (List.ofFn fun i => (g i : ℕ)) = keyLabels k := by
  have hL : (List.ofFn fun i : Fin 6 => (keyLabels k)[i.1]'(by rw [hlen]; exact i.2)) =
      keyLabels k := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      rw [List.getElem_ofFn]
  refine ⟨fun i => ⟨(keyLabels k)[i.1]'(by rw [hlen]; exact i.2),
    keyLabels_lt k _ (List.getElem_mem _)⟩, ?_, hL⟩
  rw [← listKey_ofFn]
  change listKey (List.ofFn fun i : Fin 6 => (keyLabels k)[i.1]'(by rw [hlen]; exact i.2)) = k
  rw [hL, hkey]

/-- A key with a nonzero value of frame B is a key of the tree. -/
theorem KeyTree.exists_keyValue_findB (k : ℕ) : ∀ t : KeyTree, t.findB k ≠ 0 →
    ∃ n ∈ t.keyValues, n.1 = k ∧ n.2.1 = t.findB k
  | .leaf, h => absurd rfl h
  | .node l k' b w p r, h => by
    simp only [KeyTree.findB, KeyTree.keyValues, nat_blt_eq_decide, Bool.cond_decide] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · obtain ⟨n, hn, h3, h4⟩ := KeyTree.exists_keyValue_findB k l h
      exact ⟨n, by simp [hn], h3, h4⟩
    · obtain ⟨n, hn, h3, h4⟩ := KeyTree.exists_keyValue_findB k r h
      exact ⟨n, by simp [hn], h3, h4⟩
    · exact ⟨(k', b, p), by simp, by omega, rfl⟩

/-- A key with a nonzero value of frame P is a key of the tree. -/
theorem KeyTree.exists_keyValue_findP (k : ℕ) : ∀ t : KeyTree, t.findP k ≠ 0 →
    ∃ n ∈ t.keyValues, n.1 = k ∧ n.2.2 = t.findP k
  | .leaf, h => absurd rfl h
  | .node l k' b w p r, h => by
    simp only [KeyTree.findP, KeyTree.keyValues, nat_blt_eq_decide, Bool.cond_decide] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · obtain ⟨n, hn, h3, h4⟩ := KeyTree.exists_keyValue_findP k l h
      exact ⟨n, by simp [hn], h3, h4⟩
    · obtain ⟨n, hn, h3, h4⟩ := KeyTree.exists_keyValue_findP k r h
      exact ⟨n, by simp [hn], h3, h4⟩
    · exact ⟨(k', b, p), by simp, by omega, rfl⟩

/-- A search tree in order: the value of frame B at a key is the sum over the keys of the tree. -/
theorem KeyTree.findB_eq_sum (k : ℕ) : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOk lo hi = true →
    t.findB k = (t.keyValues.map fun n => if n.1 = k then n.2.1 else 0).sum
  | .leaf, _, _, _ => rfl
  | .node l k' b w p r, lo, hi, h => by
    obtain ⟨-, -, -, hl, hr⟩ := KeyTree.searchOk_node.mp h
    have el : k' ≤ k → l.findB k = 0 := fun hk => KeyTree.findB_out l hl (Or.inr hk)
    have er : k < k' + 1 → r.findB k = 0 := fun hk => KeyTree.findB_out r hr (Or.inl hk)
    rw [KeyTree.keyValues, List.map_append, List.map_append, List.sum_append, List.sum_append,
      ← KeyTree.findB_eq_sum k l hl, ← KeyTree.findB_eq_sum k r hr, KeyTree.findB_node]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases lt_trichotomy k k' with hk | rfl | hk
    · rw [if_pos hk, if_neg (by omega), er (by omega)]
      ring
    · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl, el le_rfl, er (by omega)]
      ring
    · rw [if_neg (by omega), if_pos hk, if_neg (by omega), el hk.le]
      ring

/-- The keys of the tree with a nonzero value are the keys of even-even strings. -/
theorem even_of_keyValue {t : KeyTree} (hnodes : t.keyValues.all dualNodeOk = true)
    {n : ℕ × ℤ × ℤ} (hn : n ∈ t.keyValues) (hne : n.2.1 ≠ 0 ∨ n.2.2 ≠ 0)
    (f : Fin 6 → Fin 14) (hf : labelKey f = n.1) :
    ∏ i, stateParity (rowState (f i)) = 1 ∧ ∏ i, stateParity (colState (f i)) = 1 := by
  have h := List.all_eq_true.mp hnodes n hn
  simp only [dualNodeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hkey⟩, hev⟩ := h
  have hev' : evenList (keyLabels n.1) = true := by
    rcases hev with ⟨h1, h2⟩ | h
    · exact absurd (hne.elim (fun h => absurd h1 h) (fun h => absurd h2 h)) id
    · exact h
  obtain ⟨g, hg, hL⟩ := exists_label_of_keyLabels hlen hkey
  rw [← hL, evenList_ofFn] at hev'
  rw [prod_eq_of_labelKey (hf.trans hg.symm) (fun l => stateParity (rowState l)),
    prod_eq_of_labelKey (hf.trans hg.symm) (fun l => stateParity (colState l))]
  exact hev'

/-- The second-level program on six uses at `23/100` has no solution when the checkers pass: the
blocks of a search tree (frame B of the blocks for `τP`, frame P for `τB`), their weighted tables
read from the tree, every key of the tree the key of its label list with values only on even-even
lists, the transposed identity at every nondecreasing label list, and a negative value of the
target against frame B. -/
theorem labelDual_of_checks (bs : List SixBlock) (t : KeyTree) (dX dY : ℕ) (hdX : 0 < dX)
    (hdY : 0 < dY) (hblocks : ∀ B ∈ bs, blockOk dX dY B = true)
    (htree : t.searchOk 0 70368744177664 = true)
    (hP : ∀ k < 70368744177664, sumKey k (contribP bs) = t.findP k)
    (hB : ∀ k < 70368744177664, sumKey k (contribB bs) = t.findB k)
    (hnodes : t.keyValues.all dualNodeOk = true) (hval : dualValue t < 0)
    (hrows : (monoLists 6 0).all (dualRowOk dY dX t) = true)
    (c d : (Fin 6 → Fin 14) → ℝ)
    (hc : ∀ (K : Type) [Fintype K] (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ), (∀ k, 0 ≤ ω k) →
      0 ≤ ∑ f, c f * gramWeight ω v f)
    (hd : ∀ (K : Type) [Fintype K] (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ), (∀ k, 0 ≤ ω k) →
      0 ≤ ∑ g, d g * gramWeight ω v g)
    (hid : ∀ f : Fin 6 → Fin 14, ∏ i, stateParity (rowState (f i)) = 1 →
      ∏ i, stateParity (colState (f i)) = 1 →
      c f + ∑ g, d g * ∏ i, (gammaB (f i) (g i) : ℝ) = lowFrameWeight f) : False := by
  have hok : ∀ B ∈ bs, colsOk B.cols = true ∧
      (B.entries.map fun e => (e.1, e.2.1)) = upperPairs B.cols.length ∧
      B.entries.all (entryOk B.cols) = true ∧ B.denP * B.mulP = dX ∧ B.denB * B.mulB = dY ∧
      ddOk B.denP B.upP B.lowP B.pivP B.cols.length = true ∧
      ddOk B.denB B.upB B.lowB B.pivB B.cols.length = true := by
    intro B hB
    have h := hblocks B hB
    simp only [blockOk, blockShapeOk, blockDdOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩ := h
    exact ⟨h1, h2, h7, h3, h4, h5, h6⟩
  obtain ⟨K₁, _, ω₁, v₁, hω₁, hw₁⟩ := exists_frame_family bs SixBlock.upB SixBlock.denB
    SixBlock.mulB SixBlock.lowB SixBlock.pivB dY hdY
    (fun B hB => ⟨(hok B hB).1, (hok B hB).2.1, (hok B hB).2.2.1, (hok B hB).2.2.2.2.1,
      (hok B hB).2.2.2.2.2.2⟩) ((1 : ℝ) / 720) (by positivity)
  obtain ⟨K₂, _, ω₂, v₂, hω₂, hw₂⟩ := exists_frame_family bs SixBlock.upP SixBlock.denP
    SixBlock.mulP SixBlock.lowP SixBlock.pivP dX hdX
    (fun B hB => ⟨(hok B hB).1, (hok B hB).2.1, (hok B hB).2.2.1, (hok B hB).2.2.2.1,
      (hok B hB).2.2.2.2.2.1⟩) ((282429536481000000000000 : ℝ) / 720) (by positivity)
  have hdY' : (0 : ℝ) < dY := Nat.cast_pos.mpr hdY
  have hdX' : (0 : ℝ) < dX := Nat.cast_pos.mpr hdX
  set τP : (Fin 6 → Fin 14) → ℝ := fun f => gramWeight (reynoldsWeight ω₁) (reynoldsVec v₁) f
    with hτP
  set τB : (Fin 6 → Fin 14) → ℝ := fun g => gramWeight (reynoldsWeight ω₂) (reynoldsVec v₂) g
    with hτB
  have hY : ∀ f, τP f = (stabDigits 14 (labelKey f) : ℝ) * t.findB (labelKey f) / (720 * dY) := by
    intro f
    have h := hB _ (labelKey_lt f)
    rw [contribB] at h
    simp only [hτP]
    rw [hw₁ f, h]
    field_simp
  have hX : ∀ g, τB g = 282429536481000000000000 * (stabDigits 14 (labelKey g) : ℝ) *
      t.findP (labelKey g) / (720 * dX) := by
    intro g
    have h := hP _ (labelKey_lt g)
    rw [contribP] at h
    simp only [hτB]
    rw [hw₂ g, h]
    field_simp
  have hτP_comp : ∀ (σ : Equiv.Perm (Fin 6)) (f : Fin 6 → Fin 14), τP (fun i => f (σ i)) = τP f :=
    fun σ f => gramWeight_reynolds_comp ω₁ v₁ f σ
  have hτB_comp : ∀ (σ : Equiv.Perm (Fin 6)) (g : Fin 6 → Fin 14), τB (fun i => g (σ i)) = τB g :=
    fun σ g => gramWeight_reynolds_comp ω₂ v₂ g σ
  -- the values vanish off the even-even strings
  have hzP : ∀ f : Fin 6 → Fin 14, ¬ (∏ i, stateParity (rowState (f i)) = 1 ∧
      ∏ i, stateParity (colState (f i)) = 1) → τP f = 0 := by
    intro f hf
    by_cases h0 : t.findB (labelKey f) = 0
    · rw [hY f, h0]
      simp
    · obtain ⟨n, hn, h1, h2⟩ := KeyTree.exists_keyValue_findB _ t h0
      exact absurd (even_of_keyValue hnodes hn (Or.inl (by rw [h2]; exact h0)) f h1.symm) hf
  have hzB : ∀ g : Fin 6 → Fin 14, ¬ (∏ i, stateParity (rowState (g i)) = 1 ∧
      ∏ i, stateParity (colState (g i)) = 1) → τB g = 0 := by
    intro g hg
    by_cases h0 : t.findP (labelKey g) = 0
    · rw [hX g, h0]
      simp
    · obtain ⟨n, hn, h1, h2⟩ := KeyTree.exists_keyValue_findP _ t h0
      exact absurd (even_of_keyValue hnodes hn (Or.inr (by rw [h2]; exact h0)) g h1.symm) hg
  -- the transposed identity at every string
  have hrow_mono : ∀ g : Fin 6 → Fin 14, Monotone g →
      (∏ i, stateParity (rowState (g i)) = 1 ∧ ∏ i, stateParity (colState (g i)) = 1) →
      τB g = ∑ f, τP f * ∏ i, (gammaB (f i) (g i) : ℝ) := by
    intro g hg hee
    have h := List.all_eq_true.mp hrows _ (ofFn_mem_monoLists g hg)
    have hev : evenList (List.ofFn fun i => (g i : ℕ)) = true := (evenList_ofFn g).mpr hee
    simp only [dualRowOk, hev, cond_true, beq_iff_eq] at h
    rw [listKey_ofFn] at h
    have hws := wsum_gammaKeysColumn 6 g (fun k => (t.findW k : ℝ))
    have hsum : ∑ f, τP f * ∏ i, (gammaB (f i) (g i) : ℝ) =
        wsum (fun k => (t.findW k : ℝ)) (gammaKeysColumn (List.ofFn fun i => (g i : ℕ))) /
          (720 * dY) := by
      rw [hws, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hY f, KeyTree.findW_eq t htree]
      push_cast
      ring
    rw [hsum, hX g]
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast
    rw [cast_list_sum_map] at hcast
    have hw : wsum (fun k => (t.findW k : ℝ)) (gammaKeysColumn (List.ofFn fun i => (g i : ℕ))) =
        ((gammaKeysColumn (List.ofFn fun i => (g i : ℕ))).map fun p =>
          ((t.findW p.1 * p.2 : ℤ) : ℝ)).sum := by
      simp only [wsum, Int.cast_mul]
    rw [hw]
    field_simp
    linear_combination hcast
  have hrow : ∀ g : Fin 6 → Fin 14, τB g = ∑ f, τP f * ∏ i, (gammaB (f i) (g i) : ℝ) := by
    intro g
    by_cases hee : ∏ i, stateParity (rowState (g i)) = 1 ∧ ∏ i, stateParity (colState (g i)) = 1
    · have hmono : Monotone fun i => g (Tuple.sort g i) := Tuple.monotone_sort g
      have hee' : ∏ i, stateParity (rowState (g (Tuple.sort g i))) = 1 ∧
          ∏ i, stateParity (colState (g (Tuple.sort g i))) = 1 := by
        rw [prod_parity_comp (fun l => stateParity (rowState l)) g (Tuple.sort g),
          prod_parity_comp (fun l => stateParity (colState l)) g (Tuple.sort g)]
        exact hee
      have h := hrow_mono _ hmono hee'
      rw [hτB_comp, gammaSumColumn_comp τP hτP_comp g (Tuple.sort g)] at h
      exact h
    · rw [hzB g hee]
      symm
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hg : ∏ i, (gammaB (f i) (g i) : ℝ) = 0
      · rw [hg, mul_zero]
      · have hpar := parity_of_gamma hg
        rw [hzP f (by rw [hpar.1, hpar.2]; exact hee), zero_mul]
  -- the value of the target
  have hvalue : ∑ f, τP f * (lowFrameWeight f : ℝ) = (dualValue t : ℝ) / dY := by
    have hnode : ∀ n ∈ t.keyValues, ∑ f : Fin 6 → Fin 14,
        (if n.1 = labelKey f then (n.2.1 : ℝ) else 0) * (stabDigits 14 (labelKey f) : ℝ) *
          (lowFrameWeight f : ℝ) = 720 * ((n.2.1 * lowFrameW (keyLabels n.1) : ℤ) : ℝ) := by
      intro n hn
      have h := List.all_eq_true.mp hnodes n hn
      simp only [dualNodeOk, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨g, hg, hL⟩ := exists_label_of_keyLabels h.1.1 h.1.2
      have ho := sum_orbit_key g (fun f => (lowFrameWeight f : ℝ))
        (fun σ f => by simp only [lowFrameWeight_comp])
      calc ∑ f : Fin 6 → Fin 14,
            (if n.1 = labelKey f then (n.2.1 : ℝ) else 0) * (stabDigits 14 (labelKey f) : ℝ) *
              (lowFrameWeight f : ℝ)
          = ∑ f : Fin 6 → Fin 14, (n.2.1 : ℝ) *
              ((if labelKey f = labelKey g then (stabDigits 14 (labelKey g) : ℝ) else 0) *
                (lowFrameWeight f : ℝ)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hf : labelKey f = labelKey g
            · rw [if_pos (by rw [hf, hg]), if_pos hf, hf]
              ring
            · rw [if_neg (by intro h'; exact hf (by rw [← h', hg])), if_neg hf]
              ring
        _ = 720 * ((n.2.1 * lowFrameW (keyLabels n.1) : ℤ) : ℝ) := by
            rw [← Finset.mul_sum, ho, ← hL, lowFrameW_ofFn]
            push_cast
            ring
    have hexp : ∀ f : Fin 6 → Fin 14, τP f * (lowFrameWeight f : ℝ) =
        (t.keyValues.map fun n => (if n.1 = labelKey f then (n.2.1 : ℝ) else 0) *
          (stabDigits 14 (labelKey f) : ℝ) * (lowFrameWeight f : ℝ)).sum / (720 * dY) := by
      intro f
      rw [hY f, KeyTree.findB_eq_sum (labelKey f) t htree, cast_list_sum_map,
        List.sum_map_mul_right, List.sum_map_mul_right]
      have hm : (t.keyValues.map fun a => ((if a.1 = labelKey f then a.2.1 else 0 : ℤ) : ℝ)) =
          t.keyValues.map fun n => if n.1 = labelKey f then (n.2.1 : ℝ) else 0 := by
        refine List.map_congr_left fun n _ => ?_
        split_ifs <;> simp
      rw [hm]
      ring
    simp only [hexp]
    rw [← Finset.sum_div, finset_sum_list_sum]
    rw [List.map_congr_left hnode, dualValue, cast_list_sum_map]
    rw [List.sum_map_mul_left]
    field_simp
  -- the chain
  have h1 : 0 ≤ ∑ f, c f * τP f := hc _ (reynoldsWeight ω₁) (reynoldsVec v₁)
    (reynoldsWeight_nonneg ω₁ hω₁)
  have h2 : 0 ≤ ∑ g, d g * τB g := hd _ (reynoldsWeight ω₂) (reynoldsVec v₂)
    (reynoldsWeight_nonneg ω₂ hω₂)
  have h3 : ∑ g, d g * τB g = ∑ f, τP f * ∑ g, d g * ∏ i, (gammaB (f i) (g i) : ℝ) := by
    simp only [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  have h4 : ∑ f, c f * τP f + ∑ g, d g * τB g = ∑ f, τP f * (lowFrameWeight f : ℝ) := by
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hee : ∏ i, stateParity (rowState (f i)) = 1 ∧ ∏ i, stateParity (colState (f i)) = 1
    · rw [← hid f hee.1 hee.2]
      ring
    · rw [hzP f hee]
      ring
  have hneg : (dualValue t : ℝ) / dY < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hval) hdY'
  linarith [h4, hvalue]

end DepolarizingThreshold
