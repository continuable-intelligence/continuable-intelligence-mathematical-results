import DepolarizingThreshold.SecondLevelBaseRows
import DepolarizingThreshold.SecondLevelReynolds
import DepolarizingThreshold.SecondLevelSixGram

/-! The second-level law on `m` uses from the checkers, keys in base `b > m`.

For one frame, the blocks with passing checks give a Gram family with nonnegative weights whose
Reynolds family weighs a label string `f` by the scale times the number of permutations fixing `f`
(the product of the factorials of the base-`b` digits of its key) times the weighted tables of all
blocks at the key of `f` over the common denominator (`exists_frame_familyW`). With the weighted
tables of both frames read from a search tree in order and the identity checked at the
nondecreasing label lists of length `m`, the second-level law gives the Schwarz test of `m` uses of
`D_{47/200}` (`schwarzTest_of_baseChecks`). The theorem holds for every `m` and every base `b > m`;
the law of the six uses is its instance `m = 6`, `b = 7`.
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

theorem sumKey_entryContribW (w : ℕ → ℕ) (cols : List SixColumn) (up : List (List ℤ)) (mul : ℕ)
    (e : SixEntry) (he : entryOkW w cols e = true) (k : ℕ) :
    sumKey k (entryContrib up mul e) =
      upAt up e.1 e.2.1 * mul * tabSumW w (cols.getD e.1 []) (cols.getD e.2.1 []) k +
        if e.1 < e.2.1 then
          upAt up e.2.1 e.1 * mul * tabSumW w (cols.getD e.2.1 []) (cols.getD e.1 []) k
        else 0 := by
  obtain ⟨i, j, t1, t2⟩ := e
  simp only [entryOkW, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨h1, h2⟩ := he
  simp only [entryContrib, nat_blt_eq_decide, Bool.cond_decide, sumKey_append, sumKey_scaleTable]
  rw [← h1, ← h2, sumKey_pairTablesW_fst]
  split_ifs
  · rw [sumKey_scaleTable, sumKey_pairTablesW_snd]
  · rw [sumKey_nil]

/-- The weighted tables of the entries of a block: the tables of all ordered pairs of columns
weighted by the matrix. -/
theorem sumKey_entriesW (w : ℕ → ℕ) (cols : List SixColumn) (entries : List SixEntry)
    (up : List (List ℤ)) (mul : ℕ)
    (hshape : (entries.map fun e => (e.1, e.2.1)) = upperPairs cols.length)
    (hent : entries.all (entryOkW w cols) = true) (k : ℕ) :
    sumKey k (entries.flatMap (entryContrib up mul)) =
      ∑ i ∈ Finset.range cols.length, ∑ j ∈ Finset.range cols.length,
        upAt up i j * mul * tabSumW w (cols.getD i []) (cols.getD j []) k := by
  rw [sumKey_flatMap, ← sum_upperPairs, ← hshape, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [sumKey_entryContribW w cols up mul e (List.all_eq_true.mp hent e he)]
  rfl

/-- The blocks of one frame with passing checks give a Gram family whose Reynolds family weighs a
label string by the scale, the number of permutations fixing it and the weighted tables at its
key over the common denominator. -/
theorem exists_frame_familyW {w : ℕ → ℕ} {b m : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l)
    (hmb : m < b) (bs : List SixBlock) (upF : SixBlock → List (List ℤ))
    (denF mulF : SixBlock → ℕ) (lowF : SixBlock → List (List ℤ)) (pivF : SixBlock → List ℕ)
    (d : ℕ) (hd : 0 < d)
    (hB : ∀ B ∈ bs, colsOkM m B.cols = true ∧
      (B.entries.map fun e => (e.1, e.2.1)) = upperPairs B.cols.length ∧
      B.entries.all (entryOkW w B.cols) = true ∧ denF B * mulF B = d ∧
      ddOk (denF B) (upF B) (lowF B) (pivF B) B.cols.length = true)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ (K : Type) (_ : Fintype K) (ω : K → ℝ) (v : K → (Fin m → Fin 6) → ℝ), (∀ k, 0 ≤ ω k) ∧
      ∀ f : Fin m → Fin 14, gramWeight (reynoldsWeight ω) (reynoldsVec v) f =
        s * (baseStab b 14 (weightKey w f) : ℝ) *
          (sumKey (weightKey w f) (bs.flatMap fun B => B.entries.flatMap
            (entryContrib (upF B) (mulF B))) : ℝ) / d := by
  have hb : ∀ q : Fin bs.length, colsOkM m bs[q.1].cols = true ∧
      (bs[q.1].entries.map fun e => (e.1, e.2.1)) = upperPairs bs[q.1].cols.length ∧
      bs[q.1].entries.all (entryOkW w bs[q.1].cols) = true ∧ denF bs[q.1] * mulF bs[q.1] = d ∧
      ddOk (denF bs[q.1]) (upF bs[q.1]) (lowF bs[q.1]) (pivF bs[q.1]) bs[q.1].cols.length =
        true :=
    fun q => hB _ (List.getElem_mem _)
  have hden : ∀ q : Fin bs.length, 0 < denF bs[q.1] := fun q => by
    rcases Nat.eq_zero_or_pos (denF bs[q.1]) with h0 | h0
    · have := (hb q).2.2.2.1
      rw [h0, zero_mul] at this
      omega
    · exact h0
  have hgram : ∀ q : Fin bs.length, ∃ (n : ℕ) (v : Fin n → Fin bs[q.1].cols.length → ℝ),
      ∀ i j : Fin bs[q.1].cols.length,
        (upAt (upF bs[q.1]) i j : ℝ) / denF bs[q.1] = ∑ k, v k i * v k j :=
    fun q => exists_gram_of_ddOk (hden q) (hb q).2.2.2.2
  choose n v hv using hgram
  set u : (q : Fin bs.length) → Fin bs[q.1].cols.length → (Fin m → Fin 6) → ℝ :=
    fun q c ρ => colVec (bs[q.1].cols.getD c []) ρ with hu
  set A : (q : Fin bs.length) → Fin bs[q.1].cols.length → Fin bs[q.1].cols.length → ℝ :=
    fun q i j => (upAt (upF bs[q.1]) i j : ℝ) / denF bs[q.1] with hA
  refine ⟨(q : Fin bs.length) × Fin (n q), inferInstance, fun _ => s,
    fun p ρ => ∑ c, v p.1 p.2 c * u p.1 c ρ, fun _ => hs, fun f => ?_⟩
  have hgw : ∀ g : Fin m → Fin 14, gramWeight (fun _ : (q : Fin bs.length) × Fin (n q) => s)
      (fun p ρ => ∑ c, v p.1 p.2 c * u p.1 c ρ) g =
        s * ∑ q, ∑ c, ∑ c', A q c c' *
          (u q c (fun i => rowState (g i)) * u q c' (fun i => colState (g i))) := by
    intro g
    rw [gramWeight, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h := gramWeight_factor (fun _ : Fin (n q) => (1 : ℝ)) (fun c k => v q k c) (u q) g
    simp only [gramWeight, one_mul] at h
    rw [← Finset.mul_sum, h]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [← hv q c c', hA]
  have hcol : ∀ q : Fin bs.length, ∀ c : Fin bs[q.1].cols.length,
      ∀ e ∈ bs[q.1].cols.getD c [], e.1.length = m := by
    intro q c e he
    have h1 := (hb q).1
    simp only [colsOkM, List.all_eq_true, beq_iff_eq] at h1
    rw [List.getD_eq_getElem _ _ c.2] at he
    exact h1 _ (List.getElem_mem _) e he
  have hrey : gramWeight (reynoldsWeight fun _ : (q : Fin bs.length) × Fin (n q) => s)
      (reynoldsVec fun p ρ => ∑ c, v p.1 p.2 c * u p.1 c ρ) f =
        s * (baseStab b 14 (weightKey w f) : ℝ) * ∑ q, ∑ c, ∑ c', A q c c' *
          (tabSumW w (bs[q.1].cols.getD c []) (bs[q.1].cols.getD c' []) (weightKey w f) : ℝ) := by
    rw [gramWeight_reynolds]
    simp only [hgw, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.mul_sum]
    simp only [hu]
    rw [sum_perm_colVecW hw hmb f _ _ (hcol q c)]
    ring
  rw [hrey, sumKey_flatMap, cast_list_sum_map, ← Fin.sum_univ_fun_getElem]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hblock : ∀ q : Fin bs.length,
      (sumKey (weightKey w f)
        (bs[q.1].entries.flatMap (entryContrib (upF bs[q.1]) (mulF bs[q.1]))) : ℝ) =
        d * ∑ c, ∑ c', A q c c' *
          (tabSumW w (bs[q.1].cols.getD c []) (bs[q.1].cols.getD c' []) (weightKey w f) : ℝ) := by
    intro q
    rw [sumKey_entriesW w _ _ _ _ (hb q).2.1 (hb q).2.2.1]
    push_cast
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hdm : (d : ℝ) = denF bs[q.1] * mulF bs[q.1] := by exact_mod_cast (hb q).2.2.2.1.symm
    have hden' : (0 : ℝ) < denF bs[q.1] := Nat.cast_pos.mpr (hden q)
    simp only [hA]
    rw [hdm]
    field_simp
  simp only [hblock, ← Finset.mul_sum]
  field_simp

/-- A zero check of a key range: the weighted tables of frame P of the blocks are the values of
the tree on the range and vanish outside it. -/
theorem contribP_of_zeroCheckB {b : ℕ} {bs : List SixBlock} {t : KeyTree} {lo hi a c : ℕ}
    (ht : t.searchOkB b lo hi = true) (h : zeroCheck (contribP bs ++ t.negP a c) = true) (k : ℕ) :
    sumKey k (contribP bs) = if a ≤ k ∧ k < c then t.findP k else 0 := by
  have h0 := sumKey_of_zeroCheck h k
  rw [sumKey_append, KeyTree.sumKey_negP_base t ht] at h0
  split_ifs at h0 ⊢ <;> omega

/-- A zero check of a key range, frame B. -/
theorem contribB_of_zeroCheckB {b : ℕ} {bs : List SixBlock} {t : KeyTree} {lo hi a c : ℕ}
    (ht : t.searchOkB b lo hi = true) (h : zeroCheck (contribB bs ++ t.negB a c) = true) (k : ℕ) :
    sumKey k (contribB bs) = if a ≤ k ∧ k < c then t.findB k else 0 := by
  have h0 := sumKey_of_zeroCheck h k
  rw [sumKey_append, KeyTree.sumKey_negB_base t ht] at h0
  split_ifs at h0 ⊢ <;> omega

/-- The rows by first label, for lists of every length. -/
theorem monoLists_all_of_first_succ (n : ℕ) (p : List ℕ → Bool)
    (h : ∀ a < 14, ((monoLists n a).map (a :: ·)).all p = true) :
    (monoLists (n + 1) 0).all p = true := by
  change ((List.range' 0 (14 - 0)).flatMap fun a => (monoLists n a).map (a :: ·)).all p = true
  rw [List.all_flatMap, List.all_eq_true]
  intro a ha
  rw [List.mem_range'_1] at ha
  exact h a (by omega)

/-- The keys of the label strings of length `m` lie below `N` when every weight is at most `W`
and `m W < N`. -/
theorem weightKey_lt {w : ℕ → ℕ} {W N m : ℕ} (hW : ∀ l : Fin 14, w l ≤ W) (hN : m * W < N)
    (g : Fin m → Fin 14) : weightKey w g < N := by
  have h : weightKey w g ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => hW (g i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact lt_of_le_of_lt h hN

/-- The second-level law on `m` uses from the checkers, keys in base `b > m`: blocks with passing
checks, the weighted tables of both frames read from a search tree in order on the keys below `N`,
and the identity at the nondecreasing label lists of length `m` give the Schwarz test of `m` uses of
`D_{47/200}`. -/
theorem schwarzTest_of_baseChecks {m b : ℕ} (hmb : m < b) (w : ℕ → ℕ)
    (hw : ∀ l : Fin 14, w l = baseWeight b l) (W N : ℕ) (hW : ∀ l : Fin 14, w l ≤ W)
    (hN : m * W < N) (bs : List SixBlock) (t : KeyTree) (dP dB : ℕ) (hdP : 0 < dP)
    (hdB : 0 < dB) (hblocks : ∀ B ∈ bs, blockOkW w m dP dB B = true)
    (htree : t.searchOkB b 0 N = true)
    (hP : ∀ k < N, sumKey k (contribP bs) = t.findP k)
    (hBk : ∀ k < N, sumKey k (contribB bs) = t.findB k)
    (hrows : (monoLists m 0).all (rowOkW w b dP dB t) = true) :
    SchwarzTest (krausPow (depolarizing (47 / 200)) m) := by
  have hok : ∀ B ∈ bs, colsOkM m B.cols = true ∧
      (B.entries.map fun e => (e.1, e.2.1)) = upperPairs B.cols.length ∧
      B.entries.all (entryOkW w B.cols) = true ∧ B.denP * B.mulP = dP ∧ B.denB * B.mulB = dB ∧
      ddOk B.denP B.upP B.lowP B.pivP B.cols.length = true ∧
      ddOk B.denB B.upB B.lowB B.pivB B.cols.length = true := by
    intro B hB
    have h := hblocks B hB
    simp only [blockOkW, blockShapeOkM, blockDdOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩ := h
    exact ⟨h1, h2, h7, h3, h4, h5, h6⟩
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  obtain ⟨K₁, _, ω₁, v₁, hω₁, hw₁⟩ := exists_frame_familyW hw hmb bs SixBlock.upP SixBlock.denP
    SixBlock.mulP SixBlock.lowP SixBlock.pivP dP hdP
    (fun B hB => ⟨(hok B hB).1, (hok B hB).2.1, (hok B hB).2.2.1, (hok B hB).2.2.2.1,
      (hok B hB).2.2.2.2.2.1⟩) (((10125000 ^ m : ℕ) : ℝ) / m.factorial) (by positivity)
  obtain ⟨K₂, _, ω₂, v₂, hω₂, hw₂⟩ := exists_frame_familyW hw hmb bs SixBlock.upB SixBlock.denB
    SixBlock.mulB SixBlock.lowB SixBlock.pivB dB hdB
    (fun B hB => ⟨(hok B hB).1, (hok B hB).2.1, (hok B hB).2.2.1, (hok B hB).2.2.2.2.1,
      (hok B hB).2.2.2.2.2.2⟩) (((1250 ^ m : ℕ) : ℝ) / m.factorial) (by positivity)
  refine schwarzTest_of_monotone ω₁ v₁ ω₂ v₂ hω₁ hω₂ fun f hf h1 h2 => ?_
  have hrow := rowOkW_ofFn (dP : ℤ) (dB : ℤ) t f h1 h2
    (List.all_eq_true.mp hrows _ (ofFn_mem_monoLists f hf))
  have hP' : (sumKey (weightKey w f) (contribP bs) : ℝ) = t.findP (weightKey w f) := by
    rw [hP _ (weightKey_lt hW hN f)]
  have hgam : ∑ g : Fin m → Fin 14, gramWeight (reynoldsWeight ω₂) (reynoldsVec v₂) g *
      ∏ i, (gammaB (f i) (g i) : ℝ) = ((1250 ^ m : ℕ) : ℝ) / m.factorial / dB *
        wsum (fun k => (t.findW k : ℝ)) (gammaKeysW w (List.ofFn fun i => (f i : ℕ))) := by
    rw [wsum_gammaKeysW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hw₂ g]
    have hB' : (sumKey (weightKey w g) (bs.flatMap fun B => B.entries.flatMap
        (entryContrib B.upB B.mulB)) : ℝ) = t.findB (weightKey w g) := by
      have := hBk _ (weightKey_lt hW hN g)
      rw [contribB] at this
      rw [this]
    rw [hB', KeyTree.findW_eq_base t htree]
    push_cast
    field_simp
  rw [hw₁ f, hgam]
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hrow
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
  rw [cast_list_sum_map] at hcast
  have hws : wsum (fun k => (t.findW k : ℝ)) (gammaKeysW w (List.ofFn fun i => (f i : ℕ))) =
      ((gammaKeysW w (List.ofFn fun i => (f i : ℕ))).map fun p =>
        ((t.findW p.1 * p.2 : ℤ) : ℝ)).sum := by
    simp only [wsum, Int.cast_mul]
  rw [hws]
  have hcontrib : (sumKey (weightKey w f) (bs.flatMap fun B => B.entries.flatMap
      (entryContrib B.upP B.mulP)) : ℝ) = t.findP (weightKey w f) := hP'
  rw [hcontrib]
  have hdP' : (0 : ℝ) < dP := Nat.cast_pos.mpr hdP
  have hdB' : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  set S := ((gammaKeysW w (List.ofFn fun i => (f i : ℕ))).map fun p =>
    ((t.findW p.1 * p.2 : ℤ) : ℝ)).sum with hS
  have key : (frameWeight f : ℝ) =
      (((10125000 ^ m : ℕ) : ℝ) * (baseStab b 14 (weightKey w f) : ℝ) *
        (t.findP (weightKey w f) : ℝ) * dB + ((1250 ^ m : ℕ) : ℝ) * dP * S) /
          ((m.factorial : ℝ) * dP * dB) := by
    rw [hcast]
    field_simp
  rw [key]
  field_simp

/-- The rows with a given prefix, by the next label: the nondecreasing lists from `a` of length
`n + 1` after a prefix `P` are those of length `n` from `c` after `P ++ [c]`, for `a ≤ c < 14`. -/
theorem monoLists_all_of_next (n a : ℕ) (P : List ℕ) (p : List ℕ → Bool)
    (h : ∀ c, a ≤ c → c < 14 → ((monoLists n c).map fun L => P ++ c :: L).all p = true) :
    ((monoLists (n + 1) a).map fun L => P ++ L).all p = true := by
  change (((List.range' a (14 - a)).flatMap fun c => (monoLists n c).map (c :: ·)).map
    (P ++ ·)).all p = true
  rw [List.map_flatMap, List.all_flatMap, List.all_eq_true]
  intro c hc
  rw [List.mem_range'_1] at hc
  rw [List.map_map]
  exact h c hc.1 (by omega)

theorem sumKey_rangeFilter (a c k : ℕ) : ∀ l : List (ℕ × ℤ),
    sumKey k (rangeFilter a c l) = if a ≤ k ∧ k < c then sumKey k l else 0
  | [] => by simp [rangeFilter, sumKey_nil]
  | e :: l => by
    have ih := sumKey_rangeFilter a c k l
    rw [rangeFilter] at ih ⊢
    rw [List.filter_cons]
    by_cases he : a ≤ e.1 ∧ e.1 < c
    · have hb : (Nat.ble a e.1 && Nat.blt e.1 c) = true := by
        simp [nat_ble_eq_decide, nat_blt_eq_decide, he.1, he.2]
      rw [if_pos hb, sumKey_cons, sumKey_cons, ih]
      by_cases hk : a ≤ k ∧ k < c
      · rw [if_pos hk, if_pos hk]
      · rw [if_neg hk, if_neg hk]
        have hne : e.1 ≠ k := fun h => hk (by rw [← h]; exact he)
        rw [if_neg hne, add_zero]
    · have hb : (Nat.ble a e.1 && Nat.blt e.1 c) = false := by
        simp only [nat_ble_eq_decide, nat_blt_eq_decide, ← Bool.decide_and]
        exact decide_eq_false he
      rw [if_neg (by rw [hb]; exact Bool.false_ne_true), ih, sumKey_cons]
      by_cases hk : a ≤ k ∧ k < c
      · rw [if_pos hk, if_pos hk]
        have hne : e.1 ≠ k := fun h => he (by rw [h]; exact hk)
        rw [if_neg hne, zero_add]
      · rw [if_neg hk, if_neg hk]

theorem sumKey_eq_zero_of_rangeOk {a c k : ℕ} {l : List (ℕ × ℤ)} (h : rangeOk a c l = true)
    (hk : ¬(a ≤ k ∧ k < c)) : sumKey k l = 0 := by
  have h' : rangeFilter a c l = l := by
    rw [rangeFilter, List.filter_eq_self]
    intro e he
    exact List.all_eq_true.mp h e he
  rw [← h', sumKey_rangeFilter, if_neg hk]

/-- A zero check of the entries of a table in a key range against the values of frame P of a
search tree in order: the sums of the table on the range are the values of the tree. -/
theorem sumKey_of_rangeCheckP {b lo hi a c : ℕ} {t : KeyTree} {l : List (ℕ × ℤ)}
    (ht : t.searchOkB b lo hi = true) (h : zeroCheck (rangeFilter a c l ++ t.negP a c) = true)
    (k : ℕ) (hk : a ≤ k) (hk' : k < c) : sumKey k l = t.findP k := by
  have h0 := sumKey_of_zeroCheck h k
  rw [sumKey_append, KeyTree.sumKey_negP_base t ht, sumKey_rangeFilter, if_pos ⟨hk, hk'⟩,
    if_pos ⟨hk, hk'⟩] at h0
  omega

/-- A zero check of the entries of a table in a key range, frame B. -/
theorem sumKey_of_rangeCheckB {b lo hi a c : ℕ} {t : KeyTree} {l : List (ℕ × ℤ)}
    (ht : t.searchOkB b lo hi = true) (h : zeroCheck (rangeFilter a c l ++ t.negB a c) = true)
    (k : ℕ) (hk : a ≤ k) (hk' : k < c) : sumKey k l = t.findB k := by
  have h0 := sumKey_of_zeroCheck h k
  rw [sumKey_append, KeyTree.sumKey_negB_base t ht, sumKey_rangeFilter, if_pos ⟨hk, hk'⟩,
    if_pos ⟨hk, hk'⟩] at h0
  omega

/-- Two consecutive key ranges. -/
theorem range_append {P : ℕ → Prop} {a c d : ℕ} (h1 : ∀ k, a ≤ k → k < c → P k)
    (h2 : ∀ k, c ≤ k → k < d → P k) : ∀ k, a ≤ k → k < d → P k := fun k hk hk' => by
  by_cases hc : k < c
  · exact h1 k hk hc
  · exact h2 k (by omega) hk'

/-- The weighted tables of frame P of blocks with keys in `[lo, hi)` that agree with the tree on
the range. -/
theorem contribP_of_ranges {lo hi : ℕ} {bs : List SixBlock} {t : KeyTree}
    (hall : rangeOk lo hi (contribP bs) = true)
    (hin : ∀ k, lo ≤ k → k < hi → sumKey k (contribP bs) = t.findP k) (k : ℕ) :
    sumKey k (contribP bs) = if lo ≤ k ∧ k < hi then t.findP k else 0 := by
  split_ifs with hk
  · exact hin k hk.1 hk.2
  · exact sumKey_eq_zero_of_rangeOk hall hk

/-- The weighted tables of frame B of blocks with keys in `[lo, hi)` that agree with the tree on
the range. -/
theorem contribB_of_ranges {lo hi : ℕ} {bs : List SixBlock} {t : KeyTree}
    (hall : rangeOk lo hi (contribB bs) = true)
    (hin : ∀ k, lo ≤ k → k < hi → sumKey k (contribB bs) = t.findB k) (k : ℕ) :
    sumKey k (contribB bs) = if lo ≤ k ∧ k < hi then t.findB k else 0 := by
  split_ifs with hk
  · exact hin k hk.1 hk.2
  · exact sumKey_eq_zero_of_rangeOk hall hk

end DepolarizingThreshold
