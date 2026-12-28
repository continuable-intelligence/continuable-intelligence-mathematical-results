import DepolarizingThreshold.SecondLevelReynolds
import DepolarizingThreshold.SecondLevelSixGram
import DepolarizingThreshold.SecondLevelSixRows

/-! The second-level law on six uses from the checkers.

For one frame, the blocks with passing checks give a Gram family with nonnegative weights whose
Reynolds family weighs a label string `f` by the scale times the number of permutations fixing `f`
times the weighted tables of all blocks at the key of `f` over the common denominator
(`exists_frame_family`). With the weighted tables of both frames read from a search tree in order
and the identity checked at the nondecreasing label lists, the second-level law gives the Schwarz
test of six uses of `D_{47/200}` (`schwarzTest_six_of_checks`). The zero checks of consecutive key
ranges combine into the reading of the weighted tables from the tree (`contribP_append`,
`contribB_append`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

/-- The blocks of one frame with passing checks give a Gram family whose Reynolds family weighs a
label string by the scale, the number of permutations fixing it and the weighted tables at its
key over the common denominator. -/
theorem exists_frame_family (bs : List SixBlock) (upF : SixBlock → List (List ℤ))
    (denF mulF : SixBlock → ℕ) (lowF : SixBlock → List (List ℤ)) (pivF : SixBlock → List ℕ)
    (d : ℕ) (hd : 0 < d)
    (hB : ∀ B ∈ bs, colsOk B.cols = true ∧
      (B.entries.map fun e => (e.1, e.2.1)) = upperPairs B.cols.length ∧
      B.entries.all (entryOk B.cols) = true ∧ denF B * mulF B = d ∧
      ddOk (denF B) (upF B) (lowF B) (pivF B) B.cols.length = true)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ (K : Type) (_ : Fintype K) (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ), (∀ k, 0 ≤ ω k) ∧
      ∀ f : Fin 6 → Fin 14, gramWeight (reynoldsWeight ω) (reynoldsVec v) f =
        s * (stabDigits 14 (labelKey f) : ℝ) *
          (sumKey (labelKey f) (bs.flatMap fun B => B.entries.flatMap
            (entryContrib (upF B) (mulF B))) : ℝ) / d := by
  have hb : ∀ b : Fin bs.length, colsOk bs[b.1].cols = true ∧
      (bs[b.1].entries.map fun e => (e.1, e.2.1)) = upperPairs bs[b.1].cols.length ∧
      bs[b.1].entries.all (entryOk bs[b.1].cols) = true ∧ denF bs[b.1] * mulF bs[b.1] = d ∧
      ddOk (denF bs[b.1]) (upF bs[b.1]) (lowF bs[b.1]) (pivF bs[b.1]) bs[b.1].cols.length = true :=
    fun b => hB _ (List.getElem_mem _)
  have hden : ∀ b : Fin bs.length, 0 < denF bs[b.1] := fun b => by
    rcases Nat.eq_zero_or_pos (denF bs[b.1]) with h0 | h0
    · have := (hb b).2.2.2.1
      rw [h0, zero_mul] at this
      omega
    · exact h0
  have hgram : ∀ b : Fin bs.length, ∃ (n : ℕ) (v : Fin n → Fin bs[b.1].cols.length → ℝ),
      ∀ i j : Fin bs[b.1].cols.length,
        (upAt (upF bs[b.1]) i j : ℝ) / denF bs[b.1] = ∑ k, v k i * v k j :=
    fun b => exists_gram_of_ddOk (hden b) (hb b).2.2.2.2
  choose n v hv using hgram
  set u : (b : Fin bs.length) → Fin bs[b.1].cols.length → (Fin 6 → Fin 6) → ℝ :=
    fun b c ρ => colVec (bs[b.1].cols.getD c []) ρ with hu
  set A : (b : Fin bs.length) → Fin bs[b.1].cols.length → Fin bs[b.1].cols.length → ℝ :=
    fun b i j => (upAt (upF bs[b.1]) i j : ℝ) / denF bs[b.1] with hA
  refine ⟨(b : Fin bs.length) × Fin (n b), inferInstance, fun _ => s,
    fun p ρ => ∑ c, v p.1 p.2 c * u p.1 c ρ, fun _ => hs, fun f => ?_⟩
  have hgw : ∀ g : Fin 6 → Fin 14, gramWeight (fun _ : (b : Fin bs.length) × Fin (n b) => s)
      (fun p ρ => ∑ c, v p.1 p.2 c * u p.1 c ρ) g =
        s * ∑ b, ∑ c, ∑ c', A b c c' *
          (u b c (fun i => rowState (g i)) * u b c' (fun i => colState (g i))) := by
    intro g
    rw [gramWeight, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := gramWeight_factor (fun _ : Fin (n b) => (1 : ℝ)) (fun c k => v b k c) (u b) g
    simp only [gramWeight, one_mul] at h
    rw [← Finset.mul_sum, h]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [← hv b c c', hA]
  have hcol : ∀ b : Fin bs.length, ∀ c : Fin bs[b.1].cols.length,
      ∀ e ∈ bs[b.1].cols.getD c [], e.1.length = 6 := by
    intro b c e he
    have h1 := (hb b).1
    simp only [colsOk, List.all_eq_true, beq_iff_eq] at h1
    rw [List.getD_eq_getElem _ _ c.2] at he
    exact h1 _ (List.getElem_mem _) e he
  have hrey : gramWeight (reynoldsWeight fun _ : (b : Fin bs.length) × Fin (n b) => s)
      (reynoldsVec fun p ρ => ∑ c, v p.1 p.2 c * u p.1 c ρ) f =
        s * (stabDigits 14 (labelKey f) : ℝ) * ∑ b, ∑ c, ∑ c', A b c c' *
          (tabSum (bs[b.1].cols.getD c []) (bs[b.1].cols.getD c' []) (labelKey f) : ℝ) := by
    rw [gramWeight_reynolds]
    simp only [hgw, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.mul_sum]
    simp only [hu]
    rw [sum_perm_colVec f _ _ (hcol b c)]
    ring
  rw [hrey, sumKey_flatMap, cast_list_sum_map, ← Fin.sum_univ_fun_getElem]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hblock : ∀ b : Fin bs.length,
      (sumKey (labelKey f) (bs[b.1].entries.flatMap (entryContrib (upF bs[b.1]) (mulF bs[b.1]))) :
        ℝ) = d * ∑ c, ∑ c', A b c c' *
          (tabSum (bs[b.1].cols.getD c []) (bs[b.1].cols.getD c' []) (labelKey f) : ℝ) := by
    intro b
    rw [sumKey_entries _ _ _ _ (hb b).2.1 (hb b).2.2.1]
    push_cast
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hdm : (d : ℝ) = denF bs[b.1] * mulF bs[b.1] := by exact_mod_cast (hb b).2.2.2.1.symm
    have hden' : (0 : ℝ) < denF bs[b.1] := Nat.cast_pos.mpr (hden b)
    simp only [hA]
    rw [hdm]
    field_simp
  simp only [hblock, ← Finset.mul_sum]
  field_simp

/-- A zero check of a key range: the weighted tables of frame P of the blocks are the values of
the tree on the range and vanish outside it. -/
theorem contribP_of_zeroCheck {bs : List SixBlock} {t : KeyTree} {lo hi a b : ℕ}
    (ht : t.searchOk lo hi = true) (h : zeroCheck (contribP bs ++ t.negP a b) = true) (k : ℕ) :
    sumKey k (contribP bs) = if a ≤ k ∧ k < b then t.findP k else 0 := by
  have h0 := sumKey_of_zeroCheck h k
  rw [sumKey_append, KeyTree.sumKey_negP t ht] at h0
  split_ifs at h0 ⊢ <;> omega

/-- A zero check of a key range, frame B. -/
theorem contribB_of_zeroCheck {bs : List SixBlock} {t : KeyTree} {lo hi a b : ℕ}
    (ht : t.searchOk lo hi = true) (h : zeroCheck (contribB bs ++ t.negB a b) = true) (k : ℕ) :
    sumKey k (contribB bs) = if a ≤ k ∧ k < b then t.findB k else 0 := by
  have h0 := sumKey_of_zeroCheck h k
  rw [sumKey_append, KeyTree.sumKey_negB t ht] at h0
  split_ifs at h0 ⊢ <;> omega

/-- Two consecutive key ranges, frame P. -/
theorem contribP_append {bs bs' : List SixBlock} {t : KeyTree} {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) (h : ∀ k, sumKey k (contribP bs) = if a ≤ k ∧ k < b then t.findP k else 0)
    (h' : ∀ k, sumKey k (contribP bs') = if b ≤ k ∧ k < c then t.findP k else 0) (k : ℕ) :
    sumKey k (contribP (bs ++ bs')) = if a ≤ k ∧ k < c then t.findP k else 0 := by
  rw [contribP, List.flatMap_append, sumKey_append]
  rw [contribP] at h h'
  rw [h, h']
  split_ifs <;> omega

/-- Two consecutive key ranges, frame B. -/
theorem contribB_append {bs bs' : List SixBlock} {t : KeyTree} {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) (h : ∀ k, sumKey k (contribB bs) = if a ≤ k ∧ k < b then t.findB k else 0)
    (h' : ∀ k, sumKey k (contribB bs') = if b ≤ k ∧ k < c then t.findB k else 0) (k : ℕ) :
    sumKey k (contribB (bs ++ bs')) = if a ≤ k ∧ k < c then t.findB k else 0 := by
  rw [contribB, List.flatMap_append, sumKey_append]
  rw [contribB] at h h'
  rw [h, h']
  split_ifs <;> omega

/-- The rows by first label. -/
theorem monoLists_all_of_first (p : List ℕ → Bool)
    (h : ∀ a < 14, ((monoLists 5 a).map (a :: ·)).all p = true) : (monoLists 6 0).all p = true := by
  change ((List.range' 0 (14 - 0)).flatMap fun a => (monoLists 5 a).map (a :: ·)).all p = true
  rw [List.all_flatMap, List.all_eq_true]
  intro a ha
  rw [List.mem_range'_1] at ha
  exact h a (by omega)

theorem labelKey_lt (g : Fin 6 → Fin 14) : labelKey g < 70368744177664 := by
  have hw : ∀ l : Fin 14, labelWeight l ≤ 4844450520350 := by decide
  have h : labelKey g ≤ ∑ _i : Fin 6, 4844450520350 :=
    Finset.sum_le_sum fun i _ => hw (g i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- The second-level law on six uses from the checkers: blocks with passing checks, the weighted
tables of both frames read from a search tree in order, and the identity at the nondecreasing
label lists give the Schwarz test of six uses of `D_{47/200}`. -/
theorem schwarzTest_six_of_checks (bs : List SixBlock) (t : KeyTree) (dP dB : ℕ) (hdP : 0 < dP)
    (hdB : 0 < dB) (hblocks : ∀ B ∈ bs, blockOk dP dB B = true)
    (htree : t.searchOk 0 70368744177664 = true)
    (hP : ∀ k < 70368744177664, sumKey k (contribP bs) = t.findP k)
    (hBk : ∀ k < 70368744177664, sumKey k (contribB bs) = t.findB k)
    (hrows : (monoLists 6 0).all (rowOk dP dB t) = true) :
    SchwarzTest (krausPow (depolarizing (47 / 200)) 6) := by
  have hok : ∀ B ∈ bs, colsOk B.cols = true ∧
      (B.entries.map fun e => (e.1, e.2.1)) = upperPairs B.cols.length ∧
      B.entries.all (entryOk B.cols) = true ∧ B.denP * B.mulP = dP ∧ B.denB * B.mulB = dB ∧
      ddOk B.denP B.upP B.lowP B.pivP B.cols.length = true ∧
      ddOk B.denB B.upB B.lowB B.pivB B.cols.length = true := by
    intro B hB
    have h := hblocks B hB
    simp only [blockOk, blockShapeOk, blockDdOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩ := h
    exact ⟨h1, h2, h7, h3, h4, h5, h6⟩
  obtain ⟨K₁, _, ω₁, v₁, hω₁, hw₁⟩ := exists_frame_family bs SixBlock.upP SixBlock.denP
    SixBlock.mulP SixBlock.lowP SixBlock.pivP dP hdP
    (fun B hB => ⟨(hok B hB).1, (hok B hB).2.1, (hok B hB).2.2.1, (hok B hB).2.2.2.1,
      (hok B hB).2.2.2.2.2.1⟩) ((1077383180545806884765625000000000000000000 : ℝ) / 720)
    (by positivity)
  obtain ⟨K₂, _, ω₂, v₂, hω₂, hw₂⟩ := exists_frame_family bs SixBlock.upB SixBlock.denB
    SixBlock.mulB SixBlock.lowB SixBlock.pivB dB hdB
    (fun B hB => ⟨(hok B hB).1, (hok B hB).2.1, (hok B hB).2.2.1, (hok B hB).2.2.2.2.1,
      (hok B hB).2.2.2.2.2.2⟩) ((3814697265625000000 : ℝ) / 720) (by positivity)
  refine schwarzTest_of_monotone ω₁ v₁ ω₂ v₂ hω₁ hω₂ fun f hf h1 h2 => ?_
  have hrow := rowOk_ofFn (dP : ℤ) (dB : ℤ) t f h1 h2
    (List.all_eq_true.mp hrows _ (ofFn_mem_monoLists f hf))
  have hP' : (sumKey (labelKey f) (contribP bs) : ℝ) = t.findP (labelKey f) := by
    rw [hP _ (labelKey_lt f)]
  have hgam : ∑ g : Fin 6 → Fin 14, gramWeight (reynoldsWeight ω₂) (reynoldsVec v₂) g *
      ∏ i, (gammaB (f i) (g i) : ℝ) = (3814697265625000000 : ℝ) / 720 / dB *
        wsum (fun k => (t.findW k : ℝ)) (gammaKeys (List.ofFn fun i => (f i : ℕ))) := by
    rw [wsum_gammaKeys, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hw₂ g]
    have hB' : (sumKey (labelKey g) (bs.flatMap fun B => B.entries.flatMap
        (entryContrib B.upB B.mulB)) : ℝ) = t.findB (labelKey g) := by
      have := hBk _ (labelKey_lt g)
      rw [contribB] at this
      rw [this]
    rw [hB', KeyTree.findW_eq t htree]
    push_cast
    field_simp
  rw [hw₁ f, hgam]
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hrow
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast
  rw [cast_list_sum_map] at hcast
  have hws : wsum (fun k => (t.findW k : ℝ)) (gammaKeys (List.ofFn fun i => (f i : ℕ))) =
      ((gammaKeys (List.ofFn fun i => (f i : ℕ))).map fun p =>
        ((t.findW p.1 * p.2 : ℤ) : ℝ)).sum := by
    simp only [wsum, Int.cast_mul]
  rw [hws]
  have hcontrib : (sumKey (labelKey f) (bs.flatMap fun B => B.entries.flatMap
      (entryContrib B.upP B.mulP)) : ℝ) = t.findP (labelKey f) := hP'
  rw [hcontrib]
  have hdP' : (0 : ℝ) < dP := Nat.cast_pos.mpr hdP
  have hdB' : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  set S := ((gammaKeys (List.ofFn fun i => (f i : ℕ))).map fun p =>
    ((t.findW p.1 * p.2 : ℤ) : ℝ)).sum with hS
  have key : (frameWeight f : ℝ) =
      (1077383180545806884765625000000000000000000 * (stabDigits 14 (labelKey f) : ℝ) *
        (t.findP (labelKey f) : ℝ) * dB + 3814697265625000000 * dP * S) / (720 * dP * dB) := by
    rw [hcast]
    field_simp
  rw [key]
  field_simp

end DepolarizingThreshold
