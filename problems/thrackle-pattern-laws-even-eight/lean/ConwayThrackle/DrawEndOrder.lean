import ConwayThrackle.DrawLeg

/-!
# Positions of the leg ends of a thrackled cycle in the cyclic order of Definition 2.4

The position of a leg end after cutting along `r` (Filković, arXiv:2612.01414v1, Definition 2.4, in
the index language of `kpos`): an end on the left side of `r`, labelled by the edge `e`, sits at
`kpos (oparam r e) 1 = oparam r e ∈ (0, 1)`; an end on the right side at `kpos (oparam r e) (-1) = 3
- oparam r e ∈ (2, 3)`; the end at the corner `y` at a point `py` of the gap `(1, 2)` and the end at
the corner `x` at a point `px` of the gap `(3, 4)`. Here `oparam r e` is the parameter of the
crossing with `e` on the traversal of `r` from its tail to its head, the parameter that orders
`I(r)` in `cyclePattern`.

Main results:
* `prec_cyclePattern`: the linear reading `prec` of Definition 2.4 is the order of positions;
* `between_cyclePattern`: `X ∈ (P₁, P₂)` iff `cycInd (pos P₁) (pos P₂) (pos X) = 1`, for any three
  leg ends (no distinctness needed);
* `endPos_legEnd`: the position of the end `E(k, z)` of a leg of an edge `k` independent of `r` is
  `kpos (oparam r k) (legSide r k b_z)`, the position at which `leg_endPos` places the leg (`b_z =
  0` at the tail, `1` at the head).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

variable {n : ℕ} (T : Thrackle (SimpleGraph.cycleGraph n)) (hn : 3 ≤ n)

/-- The position of a leg end (cut along `r`) in the cyclic order `[0, 4)` of Definition 2.4:
left side at `kpos (oparam r e) 1`, right side at `kpos (oparam r e) (-1)`, the corners at the
given points `py` (corner `y`) and `px` (corner `x`) of the gaps. -/
noncomputable def endPos (r : Fin n) (py px : ℝ) : RankParity.LegEnd n → ℝ
  | .left e => kpos (oparam T hn r e) 1
  | .cornerY _ => py
  | .right e => kpos (oparam T hn r e) (-1)
  | .cornerX _ => px

/-- A side end is labelled by an edge independent of `r` (the ends that `legEnd` produces). -/
def SideOK (r : Fin n) : RankParity.LegEnd n → Prop
  | .left e => RankParity.Indep r e
  | .cornerY _ => True
  | .right e => RankParity.Indep r e
  | .cornerX _ => True

theorem sideOK_legEnd (P : RankParity.Pattern n) (r k z : Fin n) :
    SideOK r (RankParity.legEnd P r k z) := by
  unfold RankParity.legEnd
  split_ifs with h1 h2 h3 <;> simp only [SideOK] <;> exact indep_swap h1

/-- The indicator `cycInd` is the Boolean reading of `between` on real positions. -/
theorem cycInd_eq_one_iff (p q x : ℝ) :
    (if decide (p < q) = true then decide (p < x) && decide (x < q)
      else decide (p < x) || decide (x < q)) = true ↔ cycInd p q x = 1 := by
  unfold cycInd
  by_cases hpq : p < q <;> by_cases hpx : p < x <;> by_cases hxq : x < q <;> simp [hpq, hpx, hxq]

/-- **The linear reading of Definition 2.4 is the order of positions.** -/
theorem prec_cyclePattern (hT : NoTriple T) {r : Fin n} {py px : ℝ} (hpy : py ∈ Ioo (1 : ℝ) 2)
    (hpx : px ∈ Ioo (3 : ℝ) 4) {X Y : RankParity.LegEnd n} (hX : SideOK r X)
    (hY : SideOK r Y) :
    RankParity.prec (cyclePattern T hn hT) r X Y =
      decide (endPos T hn r py px X < endPos T hn r py px Y) := by
  obtain ⟨hpy1, hpy2⟩ := hpy
  obtain ⟨hpx1, hpx2⟩ := hpx
  cases X with
  | left e =>
    have he := (oparam_spec T hn (hX : RankParity.Indep r e)).1
    cases Y with
    | left f =>
      have hXe : RankParity.Indep r e := hX
      have hYf : RankParity.Indep r f := hY
      simp [RankParity.prec, endPos, kpos_one, cyclePattern, hXe, hYf]
    | cornerY f =>
      simp [RankParity.prec, RankParity.block, endPos, kpos_one]; linarith [he.2]
    | right f =>
      have hf := (oparam_spec T hn (hY : RankParity.Indep r f)).1
      simp [RankParity.prec, RankParity.block, endPos, kpos_one, kpos_neg_one]
      linarith [he.2, hf.2]
    | cornerX f =>
      simp [RankParity.prec, RankParity.block, endPos, kpos_one]; linarith [he.2]
  | cornerY e =>
    cases Y with
    | left f =>
      have hf := (oparam_spec T hn (hY : RankParity.Indep r f)).1
      simp [RankParity.prec, RankParity.block, endPos, kpos_one]; linarith [hf.2]
    | cornerY f => simp [RankParity.prec, RankParity.block, endPos]
    | right f =>
      have hf := (oparam_spec T hn (hY : RankParity.Indep r f)).1
      simp [RankParity.prec, RankParity.block, endPos, kpos_neg_one]; linarith [hf.2]
    | cornerX f =>
      have hlt : py < px := by linarith
      simp [RankParity.prec, RankParity.block, endPos, hlt]
  | right e =>
    have he := (oparam_spec T hn (hX : RankParity.Indep r e)).1
    cases Y with
    | left f =>
      have hf := (oparam_spec T hn (hY : RankParity.Indep r f)).1
      simp [RankParity.prec, RankParity.block, endPos, kpos_one, kpos_neg_one]
      linarith [he.2, hf.2]
    | cornerY f =>
      simp [RankParity.prec, RankParity.block, endPos, kpos_neg_one]; linarith [he.2]
    | right f =>
      have hXe : RankParity.Indep r e := hX
      have hYf : RankParity.Indep r f := hY
      simp [RankParity.prec, endPos, kpos_neg_one, cyclePattern, hXe, hYf]
    | cornerX f =>
      simp [RankParity.prec, RankParity.block, endPos, kpos_neg_one]; linarith [he.1]
  | cornerX e =>
    cases Y with
    | left f =>
      have hf := (oparam_spec T hn (hY : RankParity.Indep r f)).1
      simp [RankParity.prec, RankParity.block, endPos, kpos_one]; linarith [hf.2]
    | cornerY f =>
      have hlt : ¬ px < py := by linarith
      simp [RankParity.prec, RankParity.block, endPos, hlt]
    | right f =>
      have hf := (oparam_spec T hn (hY : RankParity.Indep r f)).1
      simp [RankParity.prec, RankParity.block, endPos, kpos_neg_one]; linarith [hf.1]
    | cornerX f => simp [RankParity.prec, RankParity.block, endPos]

theorem between_cyclePattern (hT : NoTriple T) {r : Fin n} {py px : ℝ}
    (hpy : py ∈ Ioo (1 : ℝ) 2) (hpx : px ∈ Ioo (3 : ℝ) 4) {X P₁ P₂ : RankParity.LegEnd n}
    (hX : SideOK r X) (hP₁ : SideOK r P₁) (hP₂ : SideOK r P₂) :
    RankParity.between (cyclePattern T hn hT) r X P₁ P₂ = true ↔
      cycInd (endPos T hn r py px P₁) (endPos T hn r py px P₂) (endPos T hn r py px X) = 1 := by
  unfold RankParity.between
  rw [prec_cyclePattern T hn hT hpy hpx hP₁ hP₂, prec_cyclePattern T hn hT hpy hpx hP₁ hX,
    prec_cyclePattern T hn hT hpy hpx hX hP₂]
  exact cycInd_eq_one_iff _ _ _

theorem endPos_legEnd (hT : NoTriple T) {r k z : Fin n} (h : RankParity.Indep k r)
    (py px : ℝ) :
    endPos T hn r py px (RankParity.legEnd (cyclePattern T hn hT) r k z) =
      kpos (oparam T hn r k) (legSide T hn r k (if z = RankParity.tl k then 0 else 1)) := by
  rcases (cyclePattern T hn hT).sgn_unit k r h with hs | hs
  · by_cases hzt : z = RankParity.tl k
    · rw [if_pos hzt, legSide_tail T hn hT h, hs]
      simp [RankParity.legEnd, h, hzt, hs, endPos]
    · rw [if_neg hzt, legSide_head T hn hT h, hs]
      simp [RankParity.legEnd, h, hzt, hs, endPos]
  · by_cases hzt : z = RankParity.tl k
    · rw [if_pos hzt, legSide_tail T hn hT h, hs]
      simp [RankParity.legEnd, h, hzt, hs, endPos]
    · rw [if_neg hzt, legSide_head T hn hT h, hs]
      simp [RankParity.legEnd, h, hzt, hs, endPos]

end ConwayThrackle.Draw
