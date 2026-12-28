import ConwayThrackle.EightHubPlace

set_option autoImplicit false

/-!
# The vertex system of the hub edge into the hub

The hub B-edge `B_{n-1}` enters `a₀`: `ε(B_{n-1}, a₀) = +1`, its leg at `a₀` meets an A-edge
`A_k` exactly when `A_x` comes before `A_k` along `B_{n-1}`, and its leg end lies on the left
of the cut exactly when `sgn(B_{n-1}, A_x) = -1`.

**One gap for the block** (`gapA_block`, `gapA_hubPair`). Along an A-edge whose B-crossings form
one block, every B-edge crossing it has the same gap; a B-edge not crossing it has gap `0`. So
the two hub B-edges have one gap along every A-edge.

**The vertex system of `B_{n-1}` is the vertex system of `B₀` read backwards**
(`rowPlaceLast_of_pattern`). On the doubled pentagram, every block pattern with (K2) meets
`RowPlace` for the order read backwards along `B₉`, the negated signs `-sgn(B₉, A_k)` and the
gaps of `B₀`: the factor `ε = +1` and the negated signs cancel, and the leg of `B₉` at `a₀`
runs against the direction of `B₉`.

**The antiparallel partner of the pendant row** (`rowPlaceLast_antiparallel`): `B₉` carrying the
reverse of the order of the pendant row beside `A₉`, the negated signs and the same gaps meets
the vertex system of `B₉`; it is the image of `rowPlace_besideLast` under the reversal.

Every size `m, n ≥ 3` for `gapA_block`, `gapA_hubPair`, `hd_last`, `tl_last`, `epsIn_last`,
`leftBit_last` and `meetsLeg_last`. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

variable {m n : ℕ}

section Gap

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- A B-edge that does not cross `A_k` has gap `0` along it. -/
theorem gapA_zero (P : Pattern (eight hm hn)) (k : Fin m) (t : Fin n)
    (h : ¬ (eight hm hn).Indep (.inl k) (.inr t)) : gapA P k t = 0 := by
  unfold gapA
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact h (P.lt_dom _ _ _ hi).2

/-- **One gap for the block.** Two B-edges crossing an A-edge whose B-crossings form one block
have the same gap along it. -/
theorem gapA_block (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (k : Fin m)
    (s t : Fin n) (hs : (eight hm hn).Indep (.inl k) (.inr s))
    (ht : (eight hm hn).Indep (.inl k) (.inr t)) : gapA P k s = gapA P k t := by
  unfold gapA
  congr 1
  apply Finset.filter_congr
  intro i _
  by_cases hi : (eight hm hn).Indep (.inl k) (.inl i)
  · rw [block_side' P hB ⟨k, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨i, rfl⟩ hs ht hi (by simp) (by simp)]
  · have e1 : P.lt (.inl k) (.inl i) (.inr s) = false := by
      cases h : P.lt (.inl k) (.inl i) (.inr s)
      · rfl
      · exact absurd (P.lt_dom _ _ _ h).1 hi
    have e2 : P.lt (.inl k) (.inl i) (.inr t) = false := by
      cases h : P.lt (.inl k) (.inl i) (.inr t)
      · rfl
      · exact absurd (P.lt_dom _ _ _ h).1 hi
    rw [e1, e2]

/-- **The two hub B-edges have one gap along every A-edge.** -/
theorem gapA_hubPair (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (k : Fin m)
    (s t : Fin n) (hs : AtHub s) (ht : AtHub t) : gapA P k s = gapA P k t := by
  by_cases hk : AtHub k
  · rw [gapA_zero P k s (fun h => (indep_lr _ _).mp h ⟨hk, hs⟩),
      gapA_zero P k t (fun h => (indep_lr _ _).mp h ⟨hk, ht⟩)]
  · exact gapA_block P hB k s t ((indep_lr _ _).mpr (fun h => hk h.1))
      ((indep_lr _ _).mpr (fun h => hk h.1))

end Gap

section Last

theorem hd_last (hm : 3 ≤ m) (hn : 3 ≤ n) (t : Fin n) (ht : (nxt t).val = 0) :
    (eight hm hn).hd (.inr t) = .inl ⟨0, by omega⟩ := by
  change vB _ (nxt t) = _
  simp [vB, ht]

theorem tl_last (hm : 3 ≤ m) (hn : 3 ≤ n) (t : Fin n) (ht : (nxt t).val = 0) :
    (eight hm hn).tl (.inr t) ≠ .inl ⟨0, by omega⟩ := by
  have h0 : t.val ≠ 0 := fun h => nxt_ne_zero_of_zero (by omega) h ht
  change vB _ t ≠ _
  rw [vB_of_ne _ h0]
  simp

theorem epsIn_last (hm : 3 ≤ m) (hn : 3 ≤ n) (t : Fin n) (ht : (nxt t).val = 0) :
    epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) = 1 := by
  unfold epsIn
  rw [if_pos (hd_last hm hn t ht)]

/-- The leg end of the hub B-edge into `a₀` is on the left of a cut off the hub exactly when its
sign against the cut is `-1`. -/
theorem leftBit_last (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : (nxt t).val = 0) :
    leftBit (hubEnd P x t) = if -P.sgn (.inr t) (.inl x) = 1 then 1 else 0 := by
  have i9 : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have d9 : decide ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr t)) =
      false := decide_eq_false (fun h => tl_last hm hn t ht h.symm)
  unfold hubEnd legEnd
  rw [if_pos i9, d9]
  rcases P.sgn_unit _ _ i9 with h | h <;> simp [h, leftBit]

/-- The leg of the hub B-edge into `a₀` meets an A-edge exactly when it comes after the cut along
that B-edge. -/
theorem meetsLeg_last (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : (nxt t).val = 0) (k : Fin m) :
    MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr t) (.inl x) (.inl k) = true := by
  have i9 : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd i9 h
    · exact absurd h.symm (tl_last hm hn t ht)
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨(hd_last hm hn t ht).symm, h⟩)

end Last

section Pentagram

/-- **The vertex system of the hub edge into the hub** on the doubled pentagram: `aft x k` says
that `A_x` comes before `A_k` along `B₉`, `τ k` is `sgn(B₉, A_k)`, `g k` the gap of the
B-block along `A_k`; it is `RowPlace` of the order read backwards and the negated signs. -/
def RowPlaceLast (aft : Fin 10 → Fin 10 → Bool) (τ : Fin 10 → ℤ) (g : Fin 10 → ℕ) : Prop :=
  RowPlace (fun k x => aft x k) (fun k => -τ k) g

/-- **Every block pattern with (K2) and the doubled pentagram on `A` meets the vertex system of
its row of `B₉`, with the gaps of `B₀`.** -/
theorem rowPlaceLast_of_pattern
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = EvenTouch.P10.sgn i j)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    RowPlaceLast (fun x k => P.lt (.inr ⟨9, by norm_num⟩) (.inl x) (.inl k))
      (fun k => P.sgn (.inr ⟨9, by norm_num⟩) (.inl k)) (fun k => gapA P k ⟨0, by norm_num⟩) := by
  have hs' : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = pentaGlue.sgn (.inl i) (.inl j) :=
    fun i j h => hs i j h
  have hl' : ∀ i j k : Fin 10,
      P.lt (.inl i) (.inl j) (.inl k) = pentaGlue.lt (.inl i) (.inl j) (.inl k) :=
    fun i j k => hl i j k
  have h9 : (nxt (⟨9, by norm_num⟩ : Fin 10)).val = 0 := rfl
  have a9 : AtHub (⟨9, by norm_num⟩ : Fin 10) := Or.inr h9
  have a0 : AtHub (⟨0, by norm_num⟩ : Fin 10) := Or.inl rfl
  have gg : ∀ k : Fin 10, gapA P k ⟨9, by norm_num⟩ = gapA P k ⟨0, by norm_num⟩ :=
    fun k => gapA_hubPair P hB k _ _ a9 a0
  have ii : ∀ k : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr ⟨9, by norm_num⟩)
          (.inl k) ↔
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr ⟨0, by norm_num⟩)
          (.inl k) := by
    intro k
    rw [indep_rl, indep_rl]
    unfold CrossI
    exact ⟨fun h h' => h ⟨h'.1, a9⟩, fun h h' => h ⟨h'.1, a0⟩⟩
  intro x hx0 hx1 y hy0 hyx hyx1
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have h := hubPlace_eq (by norm_num) (by norm_num) P pentaGlue hK hB hs' hl' x hx0 hx1 y hy0
    hyx hyx1 ⟨0, by norm_num⟩ (Or.inl rfl) ⟨9, by norm_num⟩ a9
  rw [epsIn_last _ _ _ h9, leftBit_last _ _ P x hxh _ h9, gg x] at h
  have eH : headGap P pentaGlue x (prv y) ⟨9, by norm_num⟩ =
      -landHead (fun k x => P.lt (.inr ⟨9, by norm_num⟩) (.inl x) (.inl k))
        (fun k => -P.sgn (.inr ⟨9, by norm_num⟩) (.inl k))
        (fun k => gapA P k ⟨0, by norm_num⟩) x (prv y) := by
    unfold headGap landHead
    simp only [meetsLeg_last (by norm_num) (by norm_num) P x hxh _ h9, ii, gg]
    split_ifs <;> ring
  have eT : tailGap P pentaGlue x y ⟨9, by norm_num⟩ =
      -landTail (fun k x => P.lt (.inr ⟨9, by norm_num⟩) (.inl x) (.inl k))
        (fun k => -P.sgn (.inr ⟨9, by norm_num⟩) (.inl k))
        (fun k => gapA P k ⟨0, by norm_num⟩) x y := by
    unfold tailGap landTail
    simp only [meetsLeg_last (by norm_num) (by norm_num) P x hxh _ h9, ii, gg]
    split_ifs <;> ring
  rw [eH, eT] at h
  simp only at h ⊢
  linarith

/-- **The antiparallel partner of the pendant row meets the vertex system of `B₉`**: along `B₉`
the reverse of the order of the pendant row beside `A₉`, the negated signs, the same gaps. -/
theorem rowPlaceLast_antiparallel :
    RowPlaceLast (fun x k => decide (besideLastPos k < besideLastPos x))
      (fun k => -besideLastSgn k) besideLastGap := by
  unfold RowPlaceLast
  simp only [neg_neg]
  exact rowPlace_besideLast

end Pentagram

end ConwayThrackle.Gen.EightHub
