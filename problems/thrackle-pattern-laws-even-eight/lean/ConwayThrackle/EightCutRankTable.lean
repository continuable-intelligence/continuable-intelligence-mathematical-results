import ConwayThrackle.EightHubCrossChain

set_option autoImplicit false

/-!
# The cut laws of both cycles and the ranks along the edges off the hub, on one table

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` with `2 ≤ x ≤ m - 3` or along a B-edge
`B_s` with `2 ≤ s ≤ n - 3`. The potential law of a cut (`CutLaws`) reads three hub bits of the
cut, the sign bits of the crossing pairs and the order bits of the cut against the two hub edges
along the edges of the other cycle.

* **One sign table.** The sign bits of all cuts are one table `S a b`, the bit of the sign of `A_a`
  against `B_b`: the cut `A_x` reads `1 + S x u`, the cut `B_s` reads `S d s`.
* **One order per edge.** The order bits `[B_s <_{A_d} B_j]` of distinct cuts `B_s` are
  comparisons in one linear order, the order of the B-edges along `A_d`; the rank of `B_b` along
  `A_d` is the number of B-edges before it (`boolCount`, `boolCount_cutRank`).
* **The table of one pattern** (`twoCutLaws_pattern`). Under (K2) and a block table of the two
  cycles every pattern meets the potential laws at every cut of both cycles, the rank shift of
  every edge between adjacent edges off the hub of the other cycle (`rank_shift`, both ways) and
  the order axioms along every edge off the hub.
* **A table on `C_10 ∨ C_10`** (`twoCutLaws_witness`): the place bit `h_0 = 1` at all twelve cuts;
  along every `A_d` no cut `B_s` lies before `B_0` and the rank of `B_0` is odd
  (`twoCutLaws_witness_rank`).

So the sum of the potential laws of the cuts `B_s` at one `A_d` does not meet the parity of the
rank of `B_0` along `A_d` in a contradiction: that rank counts also `B_1`, `B_{n-2}`,
`B_{n-1}`, which are no cuts.

decide sites: the injectivity of `tablePos` on `i < 10` and the fixed table of
`twoCutLaws_witness`, `twoCutLaws_witness_rank`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (prv prv_val bz)

/-- The number, modulo `2`, of the indices `i < k` with `f i`. -/
def boolCount (f : ℕ → Bool) : ℕ → ZMod 2
  | 0 => 0
  | k + 1 => boolCount f k + bz (f k)

/-- `boolCount` is the sum of the bits over `Finset.range k`. -/
theorem boolCount_eq_sum (f : ℕ → Bool) (k : ℕ) :
    boolCount f k = ∑ i ∈ Finset.range k, (if f i = true then (1 : ZMod 2) else 0) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- `boolCount` is the cardinality of the filter over `Fin k`, modulo `2`. -/
theorem boolCount_eq_card (f : ℕ → Bool) (k : ℕ) :
    boolCount f k =
      (((Finset.univ : Finset (Fin k)).filter fun i => f i.val = true).card : ZMod 2) := by
  rw [Finset.natCast_card_filter, boolCount_eq_sum,
    Fin.sum_univ_eq_sum_range (fun i => if f i = true then (1 : ZMod 2) else 0) k]

/-- A strict total order on the indices `i < k`. -/
def StrictOrderOn (k : ℕ) (r : ℕ → ℕ → Bool) : Prop :=
  (∀ a < k, r a a = false) ∧
    (∀ a < k, ∀ b < k, ∀ c < k, r a b = true → r b c = true → r a c = true) ∧
    ∀ a < k, ∀ b < k, a ≠ b → r a b = true ∨ r b a = true

/-- The order of positions, injective on `i < k`, is a strict total order. -/
theorem strictOrderOn_of_pos (k : ℕ) (pos : ℕ → ℕ)
    (hp : ∀ a < k, ∀ b < k, a ≠ b → pos a ≠ pos b) :
    StrictOrderOn k (fun a b => decide (pos a < pos b)) := by
  refine ⟨fun a _ => by simp, fun a _ b _ c _ h1 h2 => ?_, fun a ha b hb hab => ?_⟩
  · simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  · rcases Nat.lt_or_gt_of_ne (hp a ha b hb hab) with h | h
    · left
      simpa using h
    · right
      simpa using h

/-- `CutLaws` reads its bit functions only below `n`. -/
theorem cutLaws_congr {m n : ℕ} {π h₀ h₁ : ZMod 2} {σ c₀ c₁ σ' c₀' c₁' : ℕ → ZMod 2}
    (hσ : ∀ d < n, σ d = σ' d) (h0 : ∀ d < n, c₀ d = c₀' d) (h1 : ∀ d < n, c₁ d = c₁' d)
    (hn : 1 ≤ n) (h : CutLaws m n π h₀ h₁ σ c₀ c₁) : CutLaws m n π h₀ h₁ σ' c₀' c₁' := by
  obtain ⟨hc, hs, hr⟩ := h
  refine ⟨fun d hd hd1 hd2 => ?_, ?_, ?_⟩
  · rw [← hσ d hd, ← hσ 0 (by omega), ← h0 d hd, ← h1 d hd]
    exact hc d hd hd1 hd2
  · rw [← hσ 0 (by omega), ← hσ (n - 1) (by omega)]
    exact hs
  · rw [← hσ 0 (by omega), ← hσ (n - 1) (by omega)]
    exact hr

variable {m n : ℕ}

section Rank

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The rank of `B_a` along `A_x` modulo `2` is the count of the B-edges before it. -/
theorem boolCount_cutRank (P : Pattern (eight hm hn)) (x : ℕ) (hx : x < m) (a : ℕ) (ha : a < n) :
    boolCount (fun i => if h : x < m ∧ i < n ∧ a < n then
        P.lt (.inl ⟨x, h.1⟩) (.inr ⟨i, h.2.1⟩) (.inr ⟨a, h.2.2⟩) else false) n =
      (cutRank P ⟨x, hx⟩ ⟨a, ha⟩ : ZMod 2) := by
  rw [boolCount_eq_card]
  unfold cutRank
  rw [Finset.filter_congr (fun i _ => by rw [dif_pos ⟨hx, i.isLt, ha⟩])]

/-- The rank of `A_a` along `B_s` modulo `2` is the count of the A-edges before it. -/
theorem boolCount_cutRank_swap (P : Pattern (eight hm hn)) (s : ℕ) (hs : s < n) (a : ℕ)
    (ha : a < m) :
    boolCount (fun i => if h : s < n ∧ i < m ∧ a < m then
        P.lt (.inr ⟨s, h.1⟩) (.inl ⟨i, h.2.1⟩) (.inl ⟨a, h.2.2⟩) else false) m =
      (cutRank (swapPat P) ⟨s, hs⟩ ⟨a, ha⟩ : ZMod 2) :=
  boolCount_cutRank (swapPat P) s hs a ha

end Rank

/-- **The laws of both cycles on one table.** `S a b` is the bit of the sign of `A_a` against
`B_b`; `oA d` is the order of the B-edges along `A_d`, `oB s` the order of the A-edges
along `B_s`; `πA, hA₀, hA₁` are the hub bits of the A-cuts, `πB, hB₀, hB₁` those of the
B-cuts. The orders along the edges off the hub are strict total orders; every cut meets its
potential law, its closing law and its hub law; the rank of every edge shifts by the size of the
other cycle plus the change of its sign between adjacent edges off the hub. -/
def TwoCutLaws (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2)
    (oA oB : ℕ → ℕ → ℕ → Bool) : Prop :=
  ((∀ d < m, 1 ≤ d → d + 2 ≤ m → StrictOrderOn n (oA d)) ∧
    ∀ s < n, 1 ≤ s → s + 2 ≤ n → StrictOrderOn m (oB s)) ∧
  (∀ x < m, 2 ≤ x → x + 3 ≤ m →
      CutLaws m n (πA x) (hA₀ x) (hA₁ x) (fun u => 1 + S x u) (fun u => bz (oB u x 0))
        (fun u => bz (oB u x (m - 1)))) ∧
  (∀ s < n, 2 ≤ s → s + 3 ≤ n →
      CutLaws n m (πB s) (hB₀ s) (hB₁ s) (fun d => S d s) (fun d => bz (oA d s 0))
        (fun d => bz (oA d s (n - 1)))) ∧
  (∀ d < m, 1 ≤ d → d + 3 ≤ m → ∀ b < n,
      boolCount (fun i => oA d i b) n + boolCount (fun i => oA (d + 1) i b) n =
        (n : ZMod 2) + S d b + S (d + 1) b) ∧
  ∀ s < n, 1 ≤ s → s + 3 ≤ n → ∀ a < m,
    boolCount (fun i => oB s i a) m + boolCount (fun i => oB (s + 1) i a) m =
      (m : ZMod 2) + S a s + S a (s + 1)

section Pattern

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **The table of one pattern.** Under (K2) and a block table of the two cycles, the sign bits,
the orders along the edges and the hub bits of every cut of the pattern meet `TwoCutLaws`. -/
theorem twoCutLaws_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) :
    TwoCutLaws m n
      (fun a b => if h : a < m ∧ b < n then sgnBit (P.sgn (.inl ⟨a, h.1⟩) (.inr ⟨b, h.2⟩))
        else 0)
      (fun x => if h : x < m then
          bz (P.lt (.inl ⟨x, h⟩) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
            bz (P.lt (.inl ⟨x, h⟩) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)) else 0)
      (fun x => if h : x < m then hubPlace P ⟨0, by omega⟩ ⟨x, h⟩ else 0)
      (fun x => if h : x < m then hubPlace P ⟨m - 1, by omega⟩ ⟨x, h⟩ else 0)
      (fun s => if h : s < n then
          bz (P.lt (.inr ⟨s, h⟩) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩)) +
            bz (P.lt (.inr ⟨s, h⟩) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩)) else 0)
      (fun s => if h : s < n then hubPlace (swapPat P) ⟨0, by omega⟩ ⟨s, h⟩ else 0)
      (fun s => if h : s < n then hubPlace (swapPat P) ⟨n - 1, by omega⟩ ⟨s, h⟩ else 0)
      (fun d b b' => if h : d < m ∧ b < n ∧ b' < n then
          P.lt (.inl ⟨d, h.1⟩) (.inr ⟨b, h.2.1⟩) (.inr ⟨b', h.2.2⟩) else false)
      (fun s a a' => if h : s < n ∧ a < m ∧ a' < m then
          P.lt (.inr ⟨s, h.1⟩) (.inl ⟨a, h.2.1⟩) (.inl ⟨a', h.2.2⟩) else false) := by
  obtain ⟨hS, hT⟩ := hB
  have h2 : (2 : ZMod 2) = 0 := by decide
  have iAB : ∀ (d : Fin m) (b : Fin n), ¬ AtHub d → (eight hm hn).Indep (.inl d) (.inr b) :=
    fun d b hd => (indep_lr _ _).mpr (fun h => hd h.1)
  have iBA : ∀ (s : Fin n) (a : Fin m), ¬ AtHub s → (eight hm hn).Indep (.inr s) (.inl a) :=
    fun s a hs => (indep_rl _ _).mpr (fun h => hs h.2)
  unfold TwoCutLaws
  refine ⟨⟨fun d hd hd1 hd2 => ?_, fun s hs hs1 hs2 => ?_⟩, fun x hx hx2 hx3 => ?_,
    fun s hs hs2 hs3 => ?_, fun d hd hd1 hd3 b hb => ?_, fun s hs hs1 hs3 a ha => ?_⟩
  · have nh : ¬ AtHub (⟨d, hd⟩ : Fin m) := by
      rw [atHub_iff]
      change ¬ (d = 0 ∨ d + 1 = m)
      omega
    refine ⟨fun a ha => ?_, fun a ha b hb c hc h1 h2 => ?_, fun a ha b hb hab => ?_⟩
    · dsimp only
      rw [dif_pos ⟨hd, ha, ha⟩]
      exact P.lt_irrefl _ _
    · dsimp only at h1 h2 ⊢
      rw [dif_pos ⟨hd, ha, hb⟩] at h1
      rw [dif_pos ⟨hd, hb, hc⟩] at h2
      rw [dif_pos ⟨hd, ha, hc⟩]
      exact P.lt_trans _ _ _ _ h1 h2
    · dsimp only
      rw [dif_pos ⟨hd, ha, hb⟩, dif_pos ⟨hd, hb, ha⟩]
      exact P.lt_total _ _ _ (iAB _ _ nh) (iAB _ _ nh) (fun h => hab (by simpa using h))
  · have nh : ¬ AtHub (⟨s, hs⟩ : Fin n) := by
      rw [atHub_iff]
      change ¬ (s = 0 ∨ s + 1 = n)
      omega
    refine ⟨fun a ha => ?_, fun a ha b hb c hc h1 h2 => ?_, fun a ha b hb hab => ?_⟩
    · dsimp only
      rw [dif_pos ⟨hs, ha, ha⟩]
      exact P.lt_irrefl _ _
    · dsimp only at h1 h2 ⊢
      rw [dif_pos ⟨hs, ha, hb⟩] at h1
      rw [dif_pos ⟨hs, hb, hc⟩] at h2
      rw [dif_pos ⟨hs, ha, hc⟩]
      exact P.lt_trans _ _ _ _ h1 h2
    · dsimp only
      rw [dif_pos ⟨hs, ha, hb⟩, dif_pos ⟨hs, hb, ha⟩]
      exact P.lt_total _ _ _ (iBA _ _ nh) (iBA _ _ nh) (fun h => hab (by simpa using h))
  · have L := cutLaws_pattern P hK hT ⟨x, hx⟩ hx2 hx3
    have nh : ¬ AtHub (⟨x, hx⟩ : Fin m) := by
      rw [atHub_iff]
      change ¬ (x = 0 ∨ x + 1 = m)
      omega
    simp only [dif_pos hx]
    refine cutLaws_congr (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (by omega) L
    · rw [dif_pos hu, dif_pos ⟨hx, hu⟩, P.sgn_anti _ _ (iAB ⟨x, hx⟩ ⟨u, hu⟩ nh),
        sgnBit_neg _ (P.sgn_unit _ _ (iAB ⟨x, hx⟩ ⟨u, hu⟩ nh))]
      ring
    · rw [dif_pos hu, dif_pos ⟨hu, hx, (by omega : 0 < m)⟩]
    · rw [dif_pos hu, dif_pos ⟨hu, hx, (by omega : m - 1 < m)⟩]
  · have L := cutLaws_pattern (swapPat P) (condK2_swapPat P hK) (block_swapPat P hS) ⟨s, hs⟩
      hs2 hs3
    simp only [dif_pos hs]
    refine cutLaws_congr (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_) (by omega) L
    · rw [dif_pos hd, dif_pos ⟨hd, hs⟩]
      rfl
    · rw [dif_pos hd, dif_pos ⟨hd, hs, (by omega : 0 < n)⟩]
      rfl
    · rw [dif_pos hd, dif_pos ⟨hd, hs, (by omega : n - 1 < n)⟩]
      rfl
  · have hd' : d + 1 < m := by omega
    have nh1 : ¬ AtHub (⟨d, hd⟩ : Fin m) := by
      rw [atHub_iff]
      change ¬ (d = 0 ∨ d + 1 = m)
      omega
    have nh2 : ¬ AtHub (⟨d + 1, hd'⟩ : Fin m) := by
      rw [atHub_iff]
      change ¬ (d + 1 = 0 ∨ d + 1 + 1 = m)
      omega
    have hq : prv (⟨d + 1, hd'⟩ : Fin m) = ⟨d, hd⟩ := by
      ext
      rw [prv_val]
      simp
    have R := rank_shift (swapPat P) (condK2_swapPat P hK) (block_swapPat P hS) ⟨d + 1, hd'⟩
      (by rw [hq]; exact nh1) nh2 ⟨b, hb⟩
    rw [hq] at R
    have u1 := P.sgn_unit _ _ (iAB ⟨d, hd⟩ ⟨b, hb⟩ nh1)
    have u2 := P.sgn_unit _ _ (iAB ⟨d + 1, hd'⟩ ⟨b, hb⟩ nh2)
    have a1 : (swapPat P).sgn (.inl ⟨b, hb⟩) (.inr ⟨d, hd⟩) =
        -P.sgn (.inl ⟨d, hd⟩) (.inr ⟨b, hb⟩) := P.sgn_anti _ _ (iAB ⟨d, hd⟩ ⟨b, hb⟩ nh1)
    have a2 : (swapPat P).sgn (.inl ⟨b, hb⟩) (.inr ⟨d + 1, hd'⟩) =
        -P.sgn (.inl ⟨d + 1, hd'⟩) (.inr ⟨b, hb⟩) := P.sgn_anti _ _ (iAB ⟨d + 1, hd'⟩ ⟨b, hb⟩ nh2)
    have v1 : (swapPat P).sgn (.inl ⟨b, hb⟩) (.inr ⟨d, hd⟩) = 1 ∨
        (swapPat P).sgn (.inl ⟨b, hb⟩) (.inr ⟨d, hd⟩) = -1 := by
      rw [a1]
      rcases u1 with h | h <;> rw [h] <;> simp
    have v2 : (swapPat P).sgn (.inl ⟨b, hb⟩) (.inr ⟨d + 1, hd'⟩) = 1 ∨
        (swapPat P).sgn (.inl ⟨b, hb⟩) (.inr ⟨d + 1, hd'⟩) = -1 := by
      rw [a2]
      rcases u2 with h | h <;> rw [h] <;> simp
    rw [Nat.cast_add, sgnChange_bits _ _ v1 v2, a1, a2, sgnBit_neg _ u1, sgnBit_neg _ u2] at R
    have e1 : cutRank (swapPat (swapPat P)) ⟨d, hd⟩ ⟨b, hb⟩ = cutRank P ⟨d, hd⟩ ⟨b, hb⟩ := rfl
    have e2 : cutRank (swapPat (swapPat P)) ⟨d + 1, hd'⟩ ⟨b, hb⟩ =
        cutRank P ⟨d + 1, hd'⟩ ⟨b, hb⟩ := rfl
    rw [e1, e2] at R
    dsimp only
    rw [boolCount_cutRank P d hd b hb, boolCount_cutRank P (d + 1) hd' b hb, dif_pos ⟨hd, hb⟩,
      dif_pos ⟨hd', hb⟩]
    linear_combination R + h2
  · have hs' : s + 1 < n := by omega
    have nh1 : ¬ AtHub (⟨s, hs⟩ : Fin n) := by
      rw [atHub_iff]
      change ¬ (s = 0 ∨ s + 1 = n)
      omega
    have nh2 : ¬ AtHub (⟨s + 1, hs'⟩ : Fin n) := by
      rw [atHub_iff]
      change ¬ (s + 1 = 0 ∨ s + 1 + 1 = n)
      omega
    have hq : prv (⟨s + 1, hs'⟩ : Fin n) = ⟨s, hs⟩ := by
      ext
      rw [prv_val]
      simp
    have R := rank_shift P hK hT ⟨s + 1, hs'⟩ (by rw [hq]; exact nh1) nh2 ⟨a, ha⟩
    rw [hq] at R
    have u1 := P.sgn_unit _ _ (iBA ⟨s, hs⟩ ⟨a, ha⟩ nh1)
    have u2 := P.sgn_unit _ _ (iBA ⟨s + 1, hs'⟩ ⟨a, ha⟩ nh2)
    have w1 := P.sgn_unit _ _ ((indep_lr ⟨a, ha⟩ ⟨s, hs⟩).mpr (fun h => nh1 h.2))
    have w2 := P.sgn_unit _ _ ((indep_lr ⟨a, ha⟩ ⟨s + 1, hs'⟩).mpr (fun h => nh2 h.2))
    rw [Nat.cast_add, sgnChange_bits _ _ w1 w2] at R
    dsimp only
    rw [boolCount_cutRank_swap P s hs a ha, boolCount_cutRank_swap P (s + 1) hs' a ha,
      dif_pos ⟨ha, hs⟩, dif_pos ⟨ha, hs'⟩]
    linear_combination R

end Pattern

/-- The position of an index in the order `1, 0, 9, 2, 3, …, 8`. -/
def tablePos (b : ℕ) : ℕ := if b = 1 then 0 else if b = 0 then 1 else if b = 9 then 2 else b + 1

/-- **A table on `C_10 ∨ C_10`** (decide on this one object): the signs `S a b = 1` exactly for
`b = 9`, `1 ≤ a ≤ 8` and for `a = 9`, `1 ≤ b ≤ 8`; `π = 1`, `h₀ = 1`, `h₁ = 0` at every cut; the
order `1, 0, 9, 2, …, 8` along every edge. -/
theorem twoCutLaws_witness :
    TwoCutLaws 10 10
      (fun a b => if (b = 9 ∧ 1 ≤ a ∧ a ≤ 8) ∨ (a = 9 ∧ 1 ≤ b ∧ b ≤ 8) then 1 else 0)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0)
      (fun _ b b' => decide (tablePos b < tablePos b'))
      (fun _ a a' => decide (tablePos a < tablePos a')) := by
  have hO : StrictOrderOn 10 (fun b b' => decide (tablePos b < tablePos b')) :=
    strictOrderOn_of_pos 10 tablePos (by unfold tablePos; decide)
  unfold TwoCutLaws
  refine ⟨⟨fun _ _ _ _ => hO, fun _ _ _ _ => hO⟩, ?_⟩
  unfold CutLaws
  dsimp only
  refine ⟨fun x hx hx2 hx3 => ?_, fun s hs hs2 hs3 => ?_, by decide, by decide⟩
  · interval_cases x <;> first | omega | decide
  · interval_cases s <;> first | omega | decide

/-- **The rank of `B_0` on the table** (decide on this one object): along every `A_d` no cut
`B_s`, `2 ≤ s ≤ 7`, lies before `B_0`, and the rank of `B_0` is odd: it is carried by `B_1`. -/
theorem twoCutLaws_witness_rank :
    (∀ s < 10, 2 ≤ s → s + 3 ≤ 10 → decide (tablePos s < tablePos 0) = false) ∧
      boolCount (fun i => decide (tablePos i < tablePos 0)) 10 = 1 := by
  unfold tablePos
  decide

end ConwayThrackle.Gen.EightHub
