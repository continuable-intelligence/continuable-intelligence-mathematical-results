import ConwayThrackle.GenMalNo
import ConwayThrackle.EightXFCutFree

set_option autoImplicit false

/-!
  cut `r = A_i` (`1 ≤ i ≤ 4`), `z = b₃`, `w = b₀` (the hub), `e₁ = B₂`, `e₂ = B₃`, `f₁ = B₅`, `f₂ =
  B₀`

has left side `0` (on even edges of `B` the self block comes first, so the head leg of `B₂` and the
tail leg of `B₃` meet no self edge) and right side `1` (along `A_i` the `B`-block is in index order
with `sgn(B_t, A_i) = h(t)`: `E(B₂, b₃)` left, `E(B₃, b₃)` right, `E(B₅, b₀)` right and inside,
`E(B₀, b₀)` left and outside).

* `malNo_selfB_sides`: the two sides, for every `i` off the hub;
* `malNo_selfB_fail`: the (K2) equation of that instance is false at `r = A₁`.

So this instance is not a consequence of the per-vertex family: (b) carries information that the
span of the cross per-vertex family does not.
-/

namespace ConwayThrackle.MalNo

open ConwayThrackle.RankParity (nxt prv)

/-- **Class (b) on `T`, the two sides.** At `r = A_i` (`i` off the hub), `z = b₃`, `w = b₀`,
`e = (B₂, B₃)`, `f = (B₅, B₀)`: the left side of (K2) is `0`, the right side is `1`. -/
theorem malNo_selfB_sides : ∀ i : Fin 6, i ≠ 0 → nxt i ≠ 0 →
    (Gen.term T (cA.a i) (cB.v 3) (cB.v 0) (cB.a 2) (cB.a 5)
        (Gen.epsIn G8 (cB.a 2) (cB.v 3)) (Gen.epsIn G8 (cB.a 5) (cB.v 0))
      + Gen.term T (cA.a i) (cB.v 3) (cB.v 0) (cB.a 2) (cB.a 0)
        (Gen.epsIn G8 (cB.a 2) (cB.v 3)) (Gen.epsOut G8 (cB.a 0) (cB.v 0))
      + Gen.term T (cA.a i) (cB.v 3) (cB.v 0) (cB.a 3) (cB.a 5)
        (Gen.epsOut G8 (cB.a 3) (cB.v 3)) (Gen.epsIn G8 (cB.a 5) (cB.v 0))
      + Gen.term T (cA.a i) (cB.v 3) (cB.v 0) (cB.a 3) (cB.a 0)
        (Gen.epsOut G8 (cB.a 3) (cB.v 3)) (Gen.epsOut G8 (cB.a 0) (cB.v 0)) = 0) ∧
    Gen.k2Rhs T (cA.a i) (cB.v 3) (cB.v 0) (cB.a 2) (cB.a 3) (cB.a 5) (cB.a 0) = 1 := by
  decide

/-- **Class (b) on `T` fails at `r = A₁`**: the (K2) equation of the instance is false, while
every per-vertex instance holds (`malNo_vertex`, `malNo_vertex'`). -/
theorem malNo_selfB_fail :
    ¬ (Gen.term T (cA.a 1) (cB.v 3) (cB.v 0) (cB.a 2) (cB.a 5)
        (Gen.epsIn G8 (cB.a 2) (cB.v 3)) (Gen.epsIn G8 (cB.a 5) (cB.v 0))
      + Gen.term T (cA.a 1) (cB.v 3) (cB.v 0) (cB.a 2) (cB.a 0)
        (Gen.epsIn G8 (cB.a 2) (cB.v 3)) (Gen.epsOut G8 (cB.a 0) (cB.v 0))
      + Gen.term T (cA.a 1) (cB.v 3) (cB.v 0) (cB.a 3) (cB.a 5)
        (Gen.epsOut G8 (cB.a 3) (cB.v 3)) (Gen.epsIn G8 (cB.a 5) (cB.v 0))
      + Gen.term T (cA.a 1) (cB.v 3) (cB.v 0) (cB.a 3) (cB.a 0)
        (Gen.epsOut G8 (cB.a 3) (cB.v 3)) (Gen.epsOut G8 (cB.a 0) (cB.v 0)) =
      Gen.k2Rhs T (cA.a 1) (cB.v 3) (cB.v 0) (cB.a 2) (cB.a 3) (cB.a 5) (cB.a 0)) := by
  obtain ⟨h0, h1⟩ := malNo_selfB_sides 1 (by decide) (by decide)
  rw [h0, h1]
  norm_num

end ConwayThrackle.MalNo
