import ConwayThrackle.EightCupArc

set_option autoImplicit false

/-!
# The cup bound of a B-cut, the pair `(3, 9)`, and the transposed path order

* **The bound** (`arcTerm_abs_le`, `cupGap_abs_le`). The right side of the cup law is a difference
  of two indicators. So under (K2) with the orders of `P10` on `A`, the gap form satisfies
  `|cupGap g v w| ≤ 1` for the gaps `g` of every cut `B_s` off the hub and every `v ≠ w`; no
  order of the A-edges along the cut and no sign table enter.
* **The pair `(3, 9)`** (`cupGap_three_nine`, `gapEight_of_three_nine`). For `g₉ ≥ 5` the gap
  form at `(3, 9)` is `[g₂ ≤ 6 ∧ g₈ ≤ 1] - [g₂ ≤ 2] - [0 < g₃ ∧ g₈ = 0] - [6 < g₃]`; with the
  bound, `g₂ ≤ 2` and `g₃ ≥ 7` force `g₈ = 1`.
* **`g*` off its free gap is refuted** (`gapStar_three_nine`, `threeNine_arcRank_ne`,
  `gapStar_offFive_false`). With `g₅ = t` free, `cupGap g* 3 9 = -2` for every `t`, while the
  right side of the cup law is `-1`, `0` or `1` for every order of the A-edges and every sign
  table; so no pattern with (K2) and the orders of `P10` on `A` has the gaps of `g*` at every
  A-edge other than `A₅` along `B₁`.
* **The transposed path order** (`swapRank`, `swapRank_meets`, `swapRank_parity`): the path
  order with `A₁`, `A₂` transposed meets the hub data of the zigzag class, separates no same-side
  pair, and its ten cup chords cross an odd number of times.

decide sites: `swapRank_le`, `swapRank_meets`, `swapRank_parity` (the fixed transposed order
and the fixed sign table); the fixed values of `P10` read by the pair `(3, 9)`
(`cupGap_three_nine`); the fixed gap vector `g*` (`gapStar_three_nine`,
`gapStar_offFive_false`).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

variable {m n : ℕ}

/-- The right side of the cup law is `-1`, `0` or `1`. -/
theorem arcTerm_abs_le {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (v w : Fin n) : |arcTerm P x v w| ≤ 1 := by
  unfold arcTerm
  split_ifs <;> norm_num

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- **The cup bound.** On a pattern with (K2) and the orders of `P10` on `A`, the gap form of
every cut `B_s` off the hub is `-1`, `0` or `1` at every pair `v ≠ w`. -/
theorem cupGap_abs_le (P : Pattern G₁₀) (hK : CondK2 P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (s : Fin 10) (hs : ¬ AtHub s) (v w : Fin 10) (hvw : v ≠ w) :
    |cupGap (fun a => gapA P a s) v w| ≤ 1 := by
  obtain ⟨ε, hε1, hε⟩ := cupGap_arc P hK hl
  have b := arcTerm_abs_le (swapPat P) s v w
  rw [← hε s hs v w hvw, abs_mul] at b
  rcases hε1 with rfl | rfl <;> simpa using b

/-- The right side of the cup law read off ranks is `-1`, `0` or `1`. -/
theorem arcRank_abs_le (ρ : Fin 10 → ℕ) (σ : Fin 10 → ℤ) (v w : Fin 10) :
    |arcRank ρ σ v w| ≤ 1 := by
  unfold arcRank
  split_ifs <;> norm_num

/-- **The gap form at the pair `(3, 9)`** for `g₉ ≥ 5` (the fixed values of `P10` at the pairs
`(2, 8)`, `(2, 9)`, `(3, 8)`, `(3, 9)`). -/
theorem cupGap_three_nine (g : Fin 10 → ℕ) (h9 : 5 ≤ g 9) :
    cupGap g 3 9 = (if g 2 ≤ 6 ∧ g 8 ≤ 1 then 1 else 0) - (if g 2 ≤ 2 then 1 else 0) -
      (if 0 < g 3 ∧ g 8 = 0 then 1 else 0) - (if 6 < g 3 then 1 else 0) := by
  have p3 : prv (3 : Fin 10) = 2 := by decide
  have p9 : prv (9 : Fin 10) = 8 := by decide
  have i28 : RankParity.Indep (2 : Fin 10) 8 := by decide
  have i29 : RankParity.Indep (2 : Fin 10) 9 := by decide
  have i38 : RankParity.Indep (3 : Fin 10) 8 := by decide
  have i39 : RankParity.Indep (3 : Fin 10) 9 := by decide
  have r28 : rankTen 2 8 = 6 := by unfold rankTen; decide +kernel
  have r82 : rankTen 8 2 = 1 := by unfold rankTen; decide +kernel
  have r29 : rankTen 2 9 = 2 := by unfold rankTen; decide +kernel
  have r92 : rankTen 9 2 = 4 := by unfold rankTen; decide +kernel
  have r38 : rankTen 3 8 = 0 := by unfold rankTen; decide +kernel
  have r83 : rankTen 8 3 = 0 := by unfold rankTen; decide +kernel
  have r39 : rankTen 3 9 = 6 := by unfold rankTen; decide +kernel
  have r93 : rankTen 9 3 = 1 := by unfold rankTen; decide +kernel
  have s28 : EvenTouch.P10.sgn 2 8 = 1 := by decide +kernel
  have s29 : EvenTouch.P10.sgn 2 9 = -1 := by decide +kernel
  have s38 : EvenTouch.P10.sgn 3 8 = -1 := by decide +kernel
  have s39 : EvenTouch.P10.sgn 3 9 = -1 := by decide +kernel
  unfold cupGap
  rw [p3, p9]
  simp only [i28, i29, i38, i39, true_and, r28, r82, r29, r92, r38, r83, r39, r93, s28, s29, s38,
    s39]
  split_ifs <;> omega

/-- **The law at the pair `(3, 9)`.** On a pattern with (K2) and the orders of `P10` on `A`, along
a cut `B_s` off the hub with `g₉ ≥ 5`: `g₂ ≤ 2` and `g₃ ≥ 7` force `g₈ = 1`. -/
theorem gapEight_of_three_nine (P : Pattern G₁₀) (hK : CondK2 P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (s : Fin 10) (hs : ¬ AtHub s) (h9 : 5 ≤ gapA P 9 s) (h2 : gapA P 2 s ≤ 2)
    (h3 : 7 ≤ gapA P 3 s) : gapA P 8 s = 1 := by
  have b := cupGap_abs_le P hK hl s hs 3 9 (by decide)
  rw [cupGap_three_nine (fun a => gapA P a s) h9, abs_le] at b
  obtain ⟨b1, b2⟩ := b
  split_ifs at b1 b2 <;> omega

/-- **At `g*` with the gap `g₅ = t` free the pair `(3, 9)` meets twice** (the fixed gap vector). -/
theorem gapStar_three_nine (t : ℕ) : cupGap (Function.update gapStar 5 t) 3 9 = -2 := by
  have u2 : Function.update gapStar 5 t 2 = 1 :=
    (Function.update_of_ne (by decide) t gapStar).trans rfl
  have u3 : Function.update gapStar 5 t 3 = 7 :=
    (Function.update_of_ne (by decide) t gapStar).trans rfl
  have u8 : Function.update gapStar 5 t 8 = 4 :=
    (Function.update_of_ne (by decide) t gapStar).trans rfl
  have u9 : Function.update gapStar 5 t 9 = 7 :=
    (Function.update_of_ne (by decide) t gapStar).trans rfl
  rw [cupGap_three_nine _ (by rw [u9]; norm_num), u2, u3, u8]
  norm_num

/-- **No order of the A-edges meets the pair `(3, 9)` at `g*`**: for every ranks `ρ`, every sign
table `σ`, every `ε = ±1` and every free gap `g₅ = t`, the cup law at `(3, 9)` fails. -/
theorem threeNine_arcRank_ne (ρ : Fin 10 → ℕ) (σ : Fin 10 → ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (t : ℕ) : ε * cupGap (Function.update gapStar 5 t) 3 9 ≠ arcRank ρ σ 3 9 := by
  intro e
  have b := arcRank_abs_le ρ σ 3 9
  rw [← e, gapStar_three_nine t] at b
  rcases hε with rfl | rfl <;> norm_num at b

/-- **`g*` off its free gap is refuted**: no pattern with (K2) and the orders of `P10` on `A` has
the gaps of `g*` along `B₁` at every A-edge other than `A₅`, whatever its order along the cut. -/
theorem gapStar_offFive_false (P : Pattern G₁₀) (hK : CondK2 P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hg : ∀ a : Fin 10, a ≠ 5 → gapA P a 1 = gapStar a) : False := by
  have h1 : ¬ AtHub (1 : Fin 10) := by decide
  have e8 := gapEight_of_three_nine P hK hl 1 h1 (by rw [hg 9 (by decide)]; decide)
    (by rw [hg 2 (by decide)]; decide) (by rw [hg 3 (by decide)]; decide)
  rw [hg 8 (by decide)] at e8
  exact absurd e8 (by decide)

/-- The path order with `A₁`, `A₂` transposed along an even B-row: `A₀, A₉, A₂, A₁, A₃, …, A₈`. -/
def swapRank : Fin 10 → ℕ := ![0, 3, 2, 4, 5, 6, 7, 8, 9, 1]

/-- The transposed path order along `B_s`: `swapRank` for even `s`, reversed for odd `s`. -/
def swapRankAt (s a : Fin 10) : ℕ := if s.val % 2 = 0 then swapRank a else 9 - swapRank a

/-- The transposed order has places at most `9` (the fixed order). -/
theorem swapRank_le : ∀ s a : Fin 10, swapRankAt s a ≤ 9 := by
  unfold swapRankAt swapRank
  decide

/-- **The transposed path order meets the hub data and the same-side laws** (one fixed order,
evaluated by `decide`). -/
theorem swapRank_meets : ∀ s : Fin 10, ¬ AtHub s →
    (∀ j x : Fin 10, AtHub j → ¬ AtHub x →
        zigBef s j x = decide (swapRankAt s j < swapRankAt s x) ∧
          zigBef s x j = decide (swapRankAt s x < swapRankAt s j)) ∧
      decide (s.val % 2 = 0) = decide (swapRankAt s 0 < swapRankAt s 9) ∧
      ∀ v w : Fin 10, PairSame v w → rankD (swapRankAt s) v w = 0 := by
  unfold zigBef zigPlace besideLastPos swapRankAt swapRank rankD rankBeta PairSame
  decide +kernel

/-- **The transposed path order meets the parity law**: along it the ten cup chords cross an odd
number of times (the fixed order and the fixed sign table, evaluated by `decide`). -/
theorem swapRank_parity : ∀ s : Fin 10, ¬ AtHub s →
    ((∑ v : Fin 10, ∑ w : Fin 10,
      if v < w then arcRank (swapRankAt s) (cutSgn s) v w else 0 : ℤ) : ZMod 2) = 1 := by
  unfold arcRank cycB lpos swapRankAt swapRank cutSgn zigHubSgn zigSgn
  decide +kernel

/-- A pattern ordered along `B_s` by the transposed path order has `D(s; v, w) = 0` at every
same-side pair. -/
theorem swapOrder_star (P : Pattern G₁₀) (s : Fin 10) (hs : ¬ AtHub s)
    (hρ : ∀ a b : Fin 10,
      P.lt (.inr s) (.inl a) (.inl b) = decide (swapRankAt s a < swapRankAt s b))
    (v w : Fin 10) (h : PairSame v w) : sameD P s v w = 0 := by
  rw [sameD_rank P s _ hρ v w]
  exact (swapRank_meets s hs).2.2 v w h

end ConwayThrackle.Gen.EightHub
