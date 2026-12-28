import ConwayThrackle.EightHubRowClose

set_option autoImplicit false

/-!
# One vertex at a time: on the doubled pentagram the cut A₂ is preceded along B₀

At a vertex `a_y` off the hub and off the cut `A_x`, the potential of a hub A-edge equals
`ε(B_t, a₀)` times the place terms of `A_{y-1}` and `A_y` against the leg of `B_t` at `a₀`, plus
the arc indicator of `X = E(B_t, a₀)` (`hubSame_eq`). When that leg meets neither `A_{y-1}` nor
`A_y`, the place terms vanish and the equation is a law of the A data and of the gap of `B_t`
alone (`vtxPot_eq_precEnd`):
`vtxPot = [E(A_{y-1}, a_y) ≺ X] - [E(A_y, a_y) ≺ X] + vtxDesc`, each comparison the closed form
`precEnd` in the gap `g` and the side `s` (a side end through the gap law, a corner by its block).

On the doubled pentagram the six vertices `a_4, …, a_9` of the cut `A_2` have no common gap and
side (`cutTwo_demand`). So in every block pattern with (K2) and these A data the leg of `B₀` at
`a₀` meets some `A_k` with `3 ≤ k ≤ 8`: an A-edge of larger index comes before `A_2` along `B₀`
(`before_cutTwo`). The ascending row of `rowClose_ascending` has none; it meets the fourteen
closing equations and fails at one vertex.

Every size `m, n ≥ 3` for `precEnd`, `prec_hubEnd_end` and `vtxPot_eq_precEnd`. decide sites (fixed
size `10`, one fixed object): `cutTwo_demand` (the gaps `0, …, 7`, the sides `0, 1`, the vertices
`a_4, …, a_9` on `pentaGlue`) and `card_indep_cutTwo`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

variable {m n : ℕ}

section End

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `[E ≺ X]` for the leg end `E = E(A_k, z)` along `A_x` (a side end or a corner) and the hub leg
end `X` with gap `g` and side `s = [X left]`. -/
def precEnd (Q : Pattern (eight hm hn)) (x k : Fin m) (z : Fin m ⊕ Fin n) (g : ℕ) (s : ℤ) : ℤ :=
  match legEnd Q (.inl x) (.inl k) z with
  | .left _ => if s = 1 then (if rankA Q x k < g then 1 else 0) else 1
  | .right _ => if s = 1 then 0 else (if rankA Q x k < g then 0 else 1)
  | .cornerY _ => 1 - s
  | .cornerX _ => 0

/-- The comparison of any leg end of an A-edge with the hub leg end, read through the gap. -/
theorem prec_hubEnd_end (P Q : Pattern (eight hm hn))
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx : ¬ AtHub x) (k : Fin m) (z : Fin m ⊕ Fin n) (t : Fin n) :
    (if prec P (.inl x) (legEnd P (.inl x) (.inl k) z) (hubEnd P x t) then (1 : ℤ) else 0) =
      precEnd Q x k z (gapA P x t) (leftBit (hubEnd P x t)) := by
  rw [legEnd_transfer P Q hs x k z]
  unfold precEnd
  rcases hE : legEnd Q (.inl x) (.inl k) z with e | e | e | e
  · obtain ⟨rfl, hk⟩ := legEnd_side_inv Q _ _ _ _ (Or.inl hE)
    obtain ⟨b1, b2⟩ := lt_gap_bool P Q hl x hx k hk t
    rcases hubEnd_side P x hx t with hX | hX <;> rw [hX] <;>
      by_cases hr : rankA Q x k < gapA P x t <;> simp [prec, block, leftBit, b1, hr]
  · rcases hubEnd_side P x hx t with hX | hX <;> rw [hX] <;> simp [prec, block, leftBit]
  · obtain ⟨rfl, hk⟩ := legEnd_side_inv Q _ _ _ _ (Or.inr hE)
    obtain ⟨b1, b2⟩ := lt_gap_bool P Q hl x hx k hk t
    rcases hubEnd_side P x hx t with hX | hX <;> rw [hX] <;>
      by_cases hr : rankA Q x k < gapA P x t <;> simp [prec, block, leftBit, b2, hr]
  · rcases hubEnd_side P x hx t with hX | hX <;> rw [hX] <;> simp [prec, block]

end End

/-- **A vertex the hub leg does not reach.** On a block pattern with (K2), if the leg of the hub
B-edge `B_t` at `a₀` meets neither `A_{y-1}` nor `A_y`, the potential of a hub A-edge at `a_y`
is a closed form in the gap and the side of `B_t` along the cut, read on the A data of `Q`. -/
theorem vtxPot_eq_precEnd (hm : 3 ≤ m) (hn : 3 ≤ n) (P Q : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin m, (eight hm hn).Indep (.inl i) (.inl j) →
      P.sgn (.inl i) (.inl j) = Q.sgn (.inl i) (.inl j))
    (hl : ∀ i j k : Fin m, P.lt (.inl i) (.inl j) (.inl k) = Q.lt (.inl i) (.inl j) (.inl k))
    (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0) (y : Fin m) (hy0 : y.val ≠ 0)
    (hyx : y ≠ x) (hyx1 : y ≠ nxt x) (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t)
    (h1 : ¬ MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl (prv y)))
    (h2 : ¬ MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inl y)) :
    vtxPot Q (.inl x) (.inl ⟨0, by omega⟩) (.inl y) (.inl (prv y)) (.inl y) (.inl j) =
      precEnd Q x (prv y) (.inl y) (gapA P x t) (leftBit (hubEnd P x t)) -
        precEnd Q x y (.inl y) (gapA P x t) (leftBit (hubEnd P x t)) + vtxDesc Q x y := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have c := hubSame_eq hm hn P hK hB x hx0 hx1 y hy0 hyx hyx1 j hj t ht
  rw [if_neg (fun h => h1 h.2.1), if_neg (fun h => h2 h.2.1), add_zero, mul_zero, zero_add,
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

/-- The leg of `B₀` at the hub meets an A-edge exactly when it comes before the cut along `B₀`. -/
theorem meetsLeg_hubFirst (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (k : Fin m) :
    MeetsLeg P (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) = true := by
  have i0 : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd i0 h
    · exact h
    · exact absurd h.symm (hd_hubFirst hm hn)
  · intro h
    exact Or.inr (Or.inl ⟨(tl_hubFirst hm hn).symm, h⟩)

section Pentagram

/-- **The demand of the cut `A_2` on the doubled pentagram.** No gap `g` and side `s` make the
potentials at all of `a_4, …, a_9` equal to their closed forms without place terms. -/
theorem cutTwo_demand : ∀ g : Fin 8, ∀ s ∈ ({0, 1} : Finset ℤ), ¬ (∀ y : Fin 10, 4 ≤ y.val →
    vtxPot pentaGlue (.inl ⟨2, by norm_num⟩) (.inl ⟨0, by norm_num⟩) (.inl y) (.inl (prv y))
        (.inl y) (.inl ⟨0, by norm_num⟩) =
      precEnd pentaGlue ⟨2, by norm_num⟩ (prv y) (.inl y) g.val s -
        precEnd pentaGlue ⟨2, by norm_num⟩ y (.inl y) g.val s +
        vtxDesc pentaGlue ⟨2, by norm_num⟩ y) := by
  decide +kernel

theorem card_indep_cutTwo :
    (Finset.univ.filter fun i : Fin 10 =>
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
        (.inl ⟨2, by norm_num⟩) (.inl i)).card = 7 := by
  decide +kernel

/-- **On the doubled pentagram the cut `A_2` is preceded along `B₀` by an A-edge of larger
index.** In every block pattern with (K2) on `C₁₀ ∨ C₁₀` whose A data are those of the doubled
pentagram, some `A_k` with `3 ≤ k ≤ 8` comes before `A_2` along `B₀`. -/
theorem before_cutTwo (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = EvenTouch.P10.sgn i j)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    ∃ k : Fin 10, 3 ≤ k.val ∧ k.val ≤ 8 ∧
      P.lt (.inr ⟨0, by norm_num⟩) (.inl k) (.inl ⟨2, by norm_num⟩) = true := by
  have hs' : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = pentaGlue.sgn (.inl i) (.inl j) :=
    fun i j h => hs i j h
  have hl' : ∀ i j k : Fin 10,
      P.lt (.inl i) (.inl j) (.inl k) = pentaGlue.lt (.inl i) (.inl j) (.inl k) :=
    fun i j k => hl i j k
  by_contra hno
  have hx : ¬ AtHub (⟨2, by norm_num⟩ : Fin 10) := by decide
  have nm : ∀ k : Fin 10, 3 ≤ k.val →
      ¬ MeetsLeg P (.inl ⟨2, by norm_num⟩) (.inr ⟨0, by norm_num⟩) (.inl ⟨0, by norm_num⟩)
        (.inl k) := by
    intro k hk hm
    have h := (meetsLeg_hubFirst (by norm_num) (by norm_num) P _ hx k).mp hm
    by_cases k9 : k.val ≤ 8
    · exact hno ⟨k, hk, k9, h⟩
    · have hk9 : AtHub k := by
        right
        change (k.val + 1) % 10 = 0
        have : k.val = 9 := by omega
        rw [this]
      have d := (P.lt_dom _ _ _ h).1
      exact ((indep_rl _ _).mp d) ⟨hk9, Or.inl rfl⟩
  have eqs : ∀ y : Fin 10, 4 ≤ y.val →
      vtxPot pentaGlue (.inl ⟨2, by norm_num⟩) (.inl ⟨0, by norm_num⟩) (.inl y) (.inl (prv y))
          (.inl y) (.inl ⟨0, by norm_num⟩) =
        precEnd pentaGlue ⟨2, by norm_num⟩ (prv y) (.inl y) (gapA P ⟨2, by norm_num⟩ 0)
            (leftBit (hubEnd P ⟨2, by norm_num⟩ 0)) -
          precEnd pentaGlue ⟨2, by norm_num⟩ y (.inl y) (gapA P ⟨2, by norm_num⟩ 0)
            (leftBit (hubEnd P ⟨2, by norm_num⟩ 0)) +
          vtxDesc pentaGlue ⟨2, by norm_num⟩ y := by
    intro y hy
    have hpy : 3 ≤ (prv y).val := by
      rw [ConwayThrackle.RankParity.prv_val]
      split_ifs <;> omega
    exact vtxPot_eq_precEnd (by norm_num) (by norm_num) P pentaGlue hK hB hs' hl'
      ⟨2, by norm_num⟩ (by decide) (by decide) y (by omega)
      (fun h => by subst h; exact absurd hy (by decide))
      (fun h => by subst h; exact absurd hy (by decide))
      ⟨0, by norm_num⟩ (Or.inl rfl) ⟨0, by norm_num⟩ (Or.inl rfl) (nm _ hpy) (nm _ (by omega))
  have hg : gapA P ⟨2, by norm_num⟩ 0 < 8 := by
    have le : gapA P ⟨2, by norm_num⟩ 0 ≤ 7 := by
      rw [← card_indep_cutTwo]
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (P.lt_dom _ _ _ hi).1
    omega
  have hsd : leftBit (hubEnd P ⟨2, by norm_num⟩ 0) ∈ ({0, 1} : Finset ℤ) := by
    rcases hubEnd_side P ⟨2, by norm_num⟩ hx 0 with h | h <;> rw [h] <;> simp [leftBit]
  exact cutTwo_demand ⟨gapA P ⟨2, by norm_num⟩ 0, hg⟩ _ hsd eqs

end Pentagram

end ConwayThrackle.Gen.EightHub
