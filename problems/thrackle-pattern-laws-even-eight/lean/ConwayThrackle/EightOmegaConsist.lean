import ConwayThrackle.EightOmegaFlipChain

set_option autoImplicit false

/-!
# One place bit for every flipping row (the consistency law)

* `omg_consist_bit`: where the term `g^l_i` is not `0`, `Π(κ_i, x)` is the bit "the partial sum
  before `κ_i` is not `0`";
* `omg_consist` (the consistency law): two flipping rows `l, l'` with `g^l_i ≠ 0` and `g^{l'}_i ≠ 0`
  have their partial sums before `κ_i` zero together.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

variable {m n : ℕ}

/-- **The bit read off one chain**: off the neighbour `A_{x-1}`, where `g^l_i ≠ 0`, the place bit of
`κ_i` is "the partial sum before `κ_i` is not `0`". -/
theorem omg_consist_bit (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x)) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i + 3 ≤ m) (hg : omg_g P x l (omg_arc x i) ≠ 0) :
    omg_Pi P (omg_arc x i) x = true ↔
      -∑ j ∈ Finset.range i, omg_g P x l (omg_arc x j) ≠ 0 := by
  have c := omg_flipChain hm hn P hK hB x hx0 hx1 l hl hs i h1 (by omega)
  have hnp : omg_arc x i ≠ prv x := by
    intro h
    apply omg_arc_ne x (i := i + 1) (by omega)
    rw [omg_arc_succ, h, nxt_prv]
  rw [if_neg hnp] at c
  rw [← c]
  cases omg_Pi P (omg_arc x i) x
  · simp
  · simpa using hg

/-- **The consistency law**: one place bit for all flipping rows. Where two flipping rows `l, l'` both
 have a nonzero term at `κ_i`, their partial sums before `κ_i` vanish together. -/
theorem omg_consist (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l l' : Fin n) (hl : l.val ≠ 0) (hl' : l'.val ≠ 0)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x))
    (hs' : P.sgn (.inr (prv l')) (.inl x) ≠ P.sgn (.inr l') (.inl x)) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i + 3 ≤ m) (hg : omg_g P x l (omg_arc x i) ≠ 0)
    (hg' : omg_g P x l' (omg_arc x i) ≠ 0) :
    (-∑ j ∈ Finset.range i, omg_g P x l (omg_arc x j) ≠ 0) ↔
      -∑ j ∈ Finset.range i, omg_g P x l' (omg_arc x j) ≠ 0 :=
  (omg_consist_bit hm hn P hK hB x hx0 hx1 l hl hs i h1 h2 hg).symm.trans
    (omg_consist_bit hm hn P hK hB x hx0 hx1 l' hl' hs' i h1 h2 hg')

end ConwayThrackle.Gen.EightHub
