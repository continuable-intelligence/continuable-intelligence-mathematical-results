import ConwayThrackle.EightHubPlaceTwo

set_option autoImplicit false

/-!
# Both place terms at a vertex, and the vertex system of one hub row

At a vertex `a_y` off the hub and off the cut `A_x`, `hubSame_eq` writes the potential of a hub
A-edge through the arc indicator of the hub leg end `X = E(B_t, a₀)` and two place terms, one for
`A_{y-1}` (its head is `a_y`) and one for `A_y` (its tail is `a_y`). Each place term carries the
place bit `Π(k, x)`: along `A_k` the B-block comes before `A_x`.

**Place bit through the gap law** (`omg_Pi_gap`). `Π(k, x) = [gapA(k, t) ≤ rankA(k, x)]` for any
B-edge `B_t` crossing `A_k`: the A-edges before the block along `A_k` are an initial segment.

**Both place terms in closed form** (`hubPlace_eq`). For every size `m, n ≥ 3`, on a block pattern
with (K2) the potential is the closed form of `vtxPot_eq_precEnd` plus `ε(B_t, a₀)` times
`headGap + tailGap`: the term of `A_{y-1}` counts when its leg meets the hub leg and it is adjacent
to the cut or its rank of `A_x` is below its gap; the term of `A_y` when it is adjacent or its gap
is at most that rank.

**The vertex system of the row of `B₀`** (`RowPlace`, `rowPlace_of_pattern`). On the doubled
pentagram, at `B₀` (`ε = -1`, the leg meets `A_k` iff `A_k` comes before `A_x` along `B₀`), the
demand of the cut at `a_y`, a closed form in the gap and the side of the cut, equals the sum of the
signs `sgn(B₀, A_k)` landed at `a_y`: every `A_k` before `A_x` lands its sign at exactly one of
`a_k`, `a_{k+1}`, chosen by its gap. Summed over the vertices this is `RowClose`.

**The system has a solution** (`rowPlace_besideLast`): the row of a pendant edge at `a₀` drawn
beside `A_9` and closed by a crossing of `A_8` at `a_9` meets every vertex equation of every cut.
So the vertex system of one hub row does not exclude the doubled pentagram on `C₁₀ ∨ C₁₀`.

Every size `m, n ≥ 3` for `omg_Pi_gap`, `headTerm_gap`, `tailTerm_gap` and `hubPlace_eq`. decide
site (fixed size `10`, one fixed row): `rowPlace_besideLast`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

variable {m n : ℕ}

section Place

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **The place bit through the gap law.** Along `A_j` the B-block comes before `A_x` exactly
when the gap of a B-edge `B_t` crossing `A_j` is at most the rank of `A_x` along `A_j`. -/
theorem omg_Pi_gap (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (j x : Fin m)
    (t : Fin n) (hjx : (eight hm hn).Indep (.inl j) (.inl x))
    (hjt : (eight hm hn).Indep (.inl j) (.inr t)) :
    omg_Pi P j x = decide (gapA P j t ≤ rankA P j x) := by
  rw [← omg_Pi_lt P hB t hjx hjt, lt_flip P hjx hjt (by simp)]
  by_cases h : rankA P j x < gapA P j t
  · rw [(lt_gap_iff P j x t hjx hjt).mpr h]
    exact (decide_eq_false (by omega)).symm
  · have e : P.lt (.inl j) (.inl x) (.inr t) = false := by
      cases hh : P.lt (.inl j) (.inl x) (.inr t)
      · rfl
      · exact absurd ((lt_gap_iff P j x t hjx hjt).mp hh) h
    rw [e]
    exact (decide_eq_true (by omega)).symm

/-- The place term of `A_k` at its head against the leg of `B_t` at `a₀`, cut along `A_x`, with
the place bit read through the gap of `B_t` along `A_k` on the A data of `Q`. -/
def headGap (P Q : Pattern (eight hm hn)) (x k : Fin m) (t : Fin n) : ℤ :=
  if (eight hm hn).Indep (.inr t) (.inl k) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
      (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ rankA Q k x < gapA P k t)
    then P.sgn (.inr t) (.inl k) else 0

/-- The place term of `A_k` at its tail against the leg of `B_t` at `a₀`, cut along `A_x`. -/
def tailGap (P Q : Pattern (eight hm hn)) (x k : Fin m) (t : Fin n) : ℤ :=
  if (eight hm hn).Indep (.inr t) (.inl k) ∧
      MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
      (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ gapA P k t ≤ rankA Q k x)
    then P.sgn (.inr t) (.inl k) else 0

theorem headTerm_gap (P Q : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x k : Fin m) (t : Fin n) :
    (if (eight hm hn).Indep (.inr t) (.inl k) ∧
          MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
          (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = false)
        then P.sgn (.inr t) (.inl k) else 0) = headGap P Q x k t := by
  unfold headGap
  by_cases h1 : (eight hm hn).Indep (.inr t) (.inl k)
  · by_cases h2 : (eight hm hn).Indep (.inl k) (.inl x)
    · have e := omg_Pi_gap P hB k x t h2 (indep_comm.mp h1)
      rw [rankA_transfer P Q hl] at e
      simp only [h1, h2, e, true_and, not_true_eq_false, false_or, decide_eq_false_iff_not,
        not_le]
    · simp only [h1, h2, not_false_eq_true, true_or, and_true, true_and]
  · simp [h1]

theorem tailTerm_gap (P Q : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x k : Fin m) (t : Fin n) :
    (if (eight hm hn).Indep (.inr t) (.inl k) ∧
          MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl k) ∧
          (¬ (eight hm hn).Indep (.inl k) (.inl x) ∨ omg_Pi P k x = true)
        then P.sgn (.inr t) (.inl k) else 0) = tailGap P Q x k t := by
  unfold tailGap
  by_cases h1 : (eight hm hn).Indep (.inr t) (.inl k)
  · by_cases h2 : (eight hm hn).Indep (.inl k) (.inl x)
    · have e := omg_Pi_gap P hB k x t h2 (indep_comm.mp h1)
      rw [rankA_transfer P Q hl] at e
      simp only [h1, h2, e, true_and, not_true_eq_false, false_or, decide_eq_true_eq]
    · simp only [h1, h2, not_false_eq_true, true_or, and_true, true_and]
  · simp [h1]

end Place

/-- **Both place terms at a vertex in closed form.** On a block pattern with (K2), for a cut
`A_x` off the hub, a vertex `a_y` off the hub and off the cut, a hub A-edge `A_j` and a hub
B-edge `B_t`, the potential of `A_j` at `a_y` is the closed form in the gap and the side of
`B_t` along `A_x` plus `ε(B_t, a₀)` times the place terms of `A_{y-1}` and `A_y`, each read
through the gap of `B_t` along its own row. -/
theorem hubPlace_eq (hm : 3 ≤ m) (hn : 3 ≤ n) (P Q : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0) (y : Fin m) (hy0 : y.val ≠ 0)
    (hyx : y ≠ x) (hyx1 : y ≠ nxt x) (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    vtxPot Q (.inl x) (.inl ⟨0, by omega⟩) (.inl y) (.inl (prv y)) (.inl y) (.inl j) =
      precEnd Q x (prv y) (.inl y) (gapA P x t) (leftBit (hubEnd P x t)) -
          precEnd Q x y (.inl y) (gapA P x t) (leftBit (hubEnd P x t)) + vtxDesc Q x y +
        epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          (headGap P Q x (prv y) t + tailGap P Q x y t) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have c := hubSame_eq hm hn P hK hB x hx0 hx1 y hy0 hyx hyx1 j hj t ht
  rw [headTerm_gap P Q hB hl x (prv y) t, tailTerm_gap P Q hB hl x y t,
    vtxPot_transfer P Q hs hl x hxh] at c
  have iX : (eight hm hn).Indep (.inl x) (.inr t) := (indep_lr _ _).mpr (fun h => hxh h.1)
  have hV : Valid (eight hm hn) (.inl x) (hubEnd P x t) := by
    rcases hubEnd_side P x hxh t with h | h <;> rw [h] <;> exact iX
  have hA : ∀ k : Fin m, lab (hubEnd P x t) ≠ .inl k := by
    intro k
    rcases hubEnd_side P x hxh t with h | h <;> rw [h] <;> simp [lab]
  have va := vtxArc_int hm hn P x y hV hA hyx hyx1
  rw [prec_hubEnd_end P Q hs hl x hxh (prv y) (.inl y) t,
    prec_hubEnd_end P Q hs hl x hxh y (.inl y) t, vtxDesc_transfer P Q hs hl x hxh] at va
  unfold vtxArc at va
  unfold hubEnd at va ⊢
  linarith

section Pentagram

/-- The sign of `A_k` landed at its head vertex for the cut `A_x`, on one row of `B₀`: `bef k x`
says that `A_k` comes before `A_x` along `B₀`, `σ k` is `sgn(B₀, A_k)`, `g k` the gap of the
B-block along `A_k`. -/
def landHead (bef : Fin 10 → Fin 10 → Bool) (σ : Fin 10 → ℤ) (g : Fin 10 → ℕ) (x k : Fin 10) :
    ℤ :=
  if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr ⟨0, by norm_num⟩)
        (.inl k) ∧ bef k x = true ∧
      (¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl k) (.inl x) ∨
        rankA pentaGlue k x < g k)
    then σ k else 0

/-- The sign of `A_k` landed at its tail vertex for the cut `A_x`, on one row of `B₀`. -/
def landTail (bef : Fin 10 → Fin 10 → Bool) (σ : Fin 10 → ℤ) (g : Fin 10 → ℕ) (x k : Fin 10) :
    ℤ :=
  if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr ⟨0, by norm_num⟩)
        (.inl k) ∧ bef k x = true ∧
      (¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl k) (.inl x) ∨
        g k ≤ rankA pentaGlue k x)
    then σ k else 0

/-- **The vertex system of one row of `B₀`** on the doubled pentagram: for every cut `A_x` off
the hub and every vertex `a_y` off the hub and off the cut, the demand of the cut at `a_y` (the
closed form in the gap `g x` and the side `[σ x = 1]` minus the potential) is the sum of the
signs landed at `a_y` by `A_{y-1}` and `A_y`. -/
def RowPlace (bef : Fin 10 → Fin 10 → Bool) (σ : Fin 10 → ℤ) (g : Fin 10 → ℕ) : Prop :=
  ∀ x : Fin 10, x.val ≠ 0 → (nxt x).val ≠ 0 → ∀ y : Fin 10, y.val ≠ 0 → y ≠ x → y ≠ nxt x →
    precEnd pentaGlue x (prv y) (.inl y) (g x) (if σ x = 1 then 1 else 0) -
        precEnd pentaGlue x y (.inl y) (g x) (if σ x = 1 then 1 else 0) +
        vtxDesc pentaGlue x y -
        vtxPot pentaGlue (.inl x) (.inl ⟨0, by norm_num⟩) (.inl y) (.inl (prv y)) (.inl y)
          (.inl ⟨0, by norm_num⟩) =
      landHead bef σ g x (prv y) + landTail bef σ g x y

/-- **Every block pattern with (K2) and the doubled pentagram on `A` meets the vertex system of
its row of `B₀`.** -/
theorem rowPlace_of_pattern
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = EvenTouch.P10.sgn i j)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    RowPlace (fun k x => P.lt (.inr ⟨0, by norm_num⟩) (.inl k) (.inl x))
      (fun k => P.sgn (.inr ⟨0, by norm_num⟩) (.inl k)) (fun k => gapA P k ⟨0, by norm_num⟩) := by
  have hs' : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = pentaGlue.sgn (.inl i) (.inl j) :=
    fun i j h => hs i j h
  have hl' : ∀ i j k : Fin 10,
      P.lt (.inl i) (.inl j) (.inl k) = pentaGlue.lt (.inl i) (.inl j) (.inl k) :=
    fun i j k => hl i j k
  intro x hx0 hx1 y hy0 hyx hyx1
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have h := hubPlace_eq (by norm_num) (by norm_num) P pentaGlue hK hB hs' hl' x hx0 hx1 y hy0
    hyx hyx1 ⟨0, by norm_num⟩ (Or.inl rfl) ⟨0, by norm_num⟩ (Or.inl rfl)
  rw [epsIn_hubFirst, leftBit_hubFirst _ _ P x hxh] at h
  have eH : headGap P pentaGlue x (prv y) ⟨0, by norm_num⟩ =
      landHead (fun k x => P.lt (.inr ⟨0, by norm_num⟩) (.inl k) (.inl x))
        (fun k => P.sgn (.inr ⟨0, by norm_num⟩) (.inl k)) (fun k => gapA P k ⟨0, by norm_num⟩)
        x (prv y) := by
    unfold headGap landHead
    simp only [meetsLeg_hubFirst (by norm_num) (by norm_num) P x hxh]
  have eT : tailGap P pentaGlue x y ⟨0, by norm_num⟩ =
      landTail (fun k x => P.lt (.inr ⟨0, by norm_num⟩) (.inl k) (.inl x))
        (fun k => P.sgn (.inr ⟨0, by norm_num⟩) (.inl k)) (fun k => gapA P k ⟨0, by norm_num⟩)
        x y := by
    unfold tailGap landTail
    simp only [meetsLeg_hubFirst (by norm_num) (by norm_num) P x hxh]
  rw [eH, eT] at h
  simp only at h ⊢
  linarith

/-- The places along `B₀` of the pendant row beside `A_9`: `A_5, A_7, A_2, A_6, A_1, A_3, A_4,
A_8` (the reverse of the order along `A_9`, then `A_8`); the hub edges `A_0`, `A_9` do not cross
`B₀`. -/
def besideLastPos : Fin 10 → ℕ := ![8, 4, 2, 5, 6, 0, 3, 1, 7, 9]

/-- The signs `sgn(B₀, A_k)` of the pendant row beside `A_9`: minus the signs of `A_9` against
`A_1, …, A_7`, and `+1` at `A_8`. -/
def besideLastSgn : Fin 10 → ℤ := ![0, 1, -1, -1, 1, 1, 1, -1, 1, 0]

/-- The gaps of the pendant row beside `A_9`: along `A_k` the B-block sits next to `A_9` on the
side of the row, and last along `A_8`. -/
def besideLastGap : Fin 10 → ℕ := ![0, 5, 3, 7, 0, 1, 5, 3, 7, 0]

/-- **The vertex system of one hub row has a solution on the doubled pentagram**: the row of a
pendant edge at `a₀` drawn beside `A_9` and closed by a crossing of `A_8` at `a_9` meets every
vertex equation of every cut (one fixed row, evaluated by `decide`). -/
theorem rowPlace_besideLast :
    RowPlace (fun k x => decide (besideLastPos k < besideLastPos x)) besideLastSgn
      besideLastGap := by
  unfold RowPlace landHead landTail
  decide +kernel

end Pentagram

end ConwayThrackle.Gen.EightHub
