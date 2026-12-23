import ConwayThrackle.GenPinch
import ConwayThrackle.GenDoubleSanity

set_option autoImplicit false

/-!
**The object.** The even double `D(P)` on `C₁₀ ⊔ C₁₀` with `A_x = e_x^{1}` for even `x`, `e_x^{2}`
for odd `x`, and `B_x` the other copy; it is read on `C₂₀` (`A_x = x`, `B_x = 10 + x`), so that
`Glue.pinch` performs the touch: it identifies the two copies of `v₀` to the hub, deletes the four
crossings of the hub pairs `(A₀, B₀)`, `(A₉, B₉)`, `(A₀, B₉)`, `(A₉, B₀)` from the orders, and puts
`ρ₀ = (A₉, A₀, B₉, B₀)` at the hub. The data of `D(P)` are those of the local model of `GenDouble`
(`dsgn`, `dlt`), written for the even case: for an edge `s` with original index `x` the twin is `oth
s 0` (the other side, index `x`), the copy `e_{x-1}` of the other side is `oth s 9`, the copy
`e_{x+1}` is `oth s 1`; `one s` says that `s` is the copy `·¹`.

* `tsgn`: `+1` / `-1` on the twin, `-1` / `+1` on `oth s 9`, `+1` / `-1` on `oth s 1` for a copy
  `·¹` / `·²` (as `dsgn`); `sgn(e_x, e_y)` of `P` on the other pairs.
* the order along `s` (`key`): the twin, then `oth s 9`, then the middle (the two copies of `e_y`
  adjacent in the order `<_{e_x}` of `P`, the copy `·¹` first iff `sgn(e_x, e_y) = +1`, as `first`),
  then `oth s 1`.
* `fill`: the pairs `(A₉, A₀)` and `(B₉, B₀)` are independent on `C₂₀` but adjacent in the eight;
  they get filler data (block 5), which `pinch` deletes.

**Outcome (one fixed object).** `Y := pinch Q` violates (K1) at the hub (`evenTouch_not_condK1`):
for the cut `r = B₈` the rotation has `B₉, B₀, A₉` in this order at the hub, while the end of `B₀`
is not between the ends of `B₉` and `A₉`. The four hub ends after the cut are `left B₀ ≺ left A₀ ≺
cornerY B₉ ≺ right A₉` (`evenTouch_hub_ends`): along `B₈` the copy `B₀` comes before its twin `A₀`
(the order of the two copies of `e₀` along a far edge, unchanged by the touch), while `ρ₀` needs
`A₀` before `B₀` there.
-/

namespace ConwayThrackle.EvenTouch

open ConwayThrackle.RankParity

/-- The fixed pattern `P = dbl pentagram` on `C₁₀` (the candidate of the lead's POLICY line). -/
def P10 : Pattern 10 := Double.dbl (k := 5) (by norm_num) (by norm_num) pentagram

/-- Side of an edge of `C₁₀ ⊔ C₁₀` read on `C₂₀`: `0` for `A`, `1` for `B`. -/
def side (s : Fin 20) : ℕ := s.val / 10

/-- The original edge `e_x` of the copy `s`. -/
def ix (s : Fin 20) : Fin 10 := ⟨s.val % 10, Nat.mod_lt _ (by norm_num)⟩

/-- `s` is the copy `·¹` (`A_x` with `x` even, `B_x` with `x` odd). -/
def one (s : Fin 20) : Bool := (s.val % 10 + s.val / 10) % 2 == 0

/-- The edge on the other side with original index `(x + d) mod 10`. -/
def oth (s : Fin 20) (d : ℕ) : Fin 20 :=
  ⟨(1 - s.val / 10) * 10 + (s.val % 10 + d) % 10, by omega⟩

/-- The four filler pairs `(A₉, A₀)`, `(B₉, B₀)` (adjacent in the eight, independent on `C₂₀`). -/
def fill (s t : Fin 20) : Bool :=
  (s.val = 9 && t.val = 0) || (s.val = 0 && t.val = 9) || (s.val = 19 && t.val = 10) ||
    (s.val = 10 && t.val = 19)

/-- The sign of the even double (as `Double.dsgn`), with filler on the pairs `fill`. -/
def tsgn (s t : Fin 20) : ℤ :=
  if fill s t then (if s.val < t.val then 1 else -1)
  else if t = oth s 0 then (if one s then 1 else -1)
  else if t = oth s 9 then (if one s then -1 else 1)
  else if t = oth s 1 then (if one s then 1 else -1)
  else P10.sgn (ix s) (ix t)

/-- The rank of `e_y` along `e_x` in `P`. -/
def rk (x y : Fin 10) : ℕ := ((List.finRange 10).filter (fun g => P10.lt x g y)).length

/-- The block of `t` along `s`: twin 0 (4 on `A₉`, `B₉`), `oth s 9` 1, middle 2, `oth s 1` 3,
filler 5. -/
def tblk (s t : Fin 20) : ℕ :=
  if fill s t then 5
  else if t = oth s 0 then (if s.val % 10 = 9 then 4 else 0)
  else if t = oth s 9 then 1
  else if t = oth s 1 then 3
  else 2

/-- Of the two copies of `e_y` along `s`, `t` comes first iff it is the copy `·¹` exactly when
`sgn(e_x, e_y) = +1` (as `Double.first`). -/
def tfirst (s t : Fin 20) : Bool := one t == decide (P10.sgn (ix s) (ix t) = 1)

/-- The position of `t` along `s`. -/
def key (s t : Fin 20) : ℕ :=
  tblk s t * 100 +
    (if tblk s t = 2 then 2 * rk (ix s) (ix t) + (if tfirst s t then 0 else 1) else 0)

/-- The even double `D(P)` read on `C₂₀` (the input of the touch). -/
def Q : Pattern 20 where
  sgn := tsgn
  lt s t u := decide (Indep s t) && decide (Indep s u) && decide (key s t < key s u)
  sgn_unit := by decide
  sgn_anti := by decide
  lt_dom s t u h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  lt_irrefl s t := by simp
  lt_trans s t u v h1 h2 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨⟨h1.1.1, h2.1.2⟩, lt_trans h1.2 h2.2⟩
  lt_total := by decide

def Y : Gen.Pattern (Glue.eight (m := 10) (n := 10) (by norm_num) (by norm_num)) :=
  Glue.pinch (by norm_num) (by norm_num) Q

/-- The four hub ends after the cut along `B₈`, their linear reading, and the hub rotation:
`left B₀ ≺ left A₀ ≺ cornerY B₉ ≺ right A₉` and `rot(h) B₉ B₀ A₉`. -/
theorem evenTouch_hub_ends :
    Gen.legEnd Y (.inr 8) (.inr 0) (.inl 0) = .left (.inr 0) ∧
      Gen.legEnd Y (.inr 8) (.inl 0) (.inl 0) = .left (.inl 0) ∧
      Gen.legEnd Y (.inr 8) (.inr 9) (.inl 0) = .cornerY (.inr 9) ∧
      Gen.legEnd Y (.inr 8) (.inl 9) (.inl 0) = .right (.inl 9) ∧
      Y.lt (.inr 8) (.inr 0) (.inl 0) = true ∧
      Y.rot (.inl 0) (.inr 9) (.inr 0) (.inl 9) = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem evenTouch_not_condK1 : ¬ Gen.CondK1 Y := by
  intro h
  have k := h (.inr 8) (.inl 0) (by decide) (by decide) (.inr 9) (.inr 0) (.inl 9) (by decide)
  revert k
  decide

theorem evenTouch_not_condK : ¬ Gen.CondK Y := fun h => evenTouch_not_condK1 h.1

end ConwayThrackle.EvenTouch
