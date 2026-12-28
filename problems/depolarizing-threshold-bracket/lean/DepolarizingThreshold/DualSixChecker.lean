import DepolarizingThreshold.SecondLevelSixChecker

/-! Checkers of a dual certificate of the second-level program on six uses at the noise `23/100`.

The transfer `gammaB` read column by column (`gammaColumn`, `gammaKeysColumn`), the site weights
of the target at `23/100` (`lowFrameW`), the keys of a search tree with the values of both
frames in search order (`KeyTree.keyValues`), the label list read from the base-7 digits of a key
(`keyLabels`), and three Bool checkers on fixed tables: every key of the tree is the key of its
label list and carries values only on even-even lists (`dualNodeOk`), the value of the target
against frame B (`dualValue`), and the transposed identity at a label list (`dualRowOk`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The support of a column of `gammaB`: the labels `a` with `gammaB a b ≠ 0` and the entries. -/
def gammaColumn : ℕ → List (ℕ × ℤ)
  | 0 => [(0, 8100)]
  | 1 => [(5, -8100)]
  | 2 => [(7, -8100)]
  | 3 => [(3, 2700), (12, -1458), (13, 18225)]
  | 4 => [(4, 8100)]
  | 5 => [(1, -8100)]
  | 6 => [(6, -8100)]
  | 7 => [(2, -8100)]
  | 8 => [(8, 8100)]
  | 9 => [(11, -8100)]
  | 10 => [(10, -8100)]
  | 11 => [(9, -8100)]
  | 12 => [(3, -15000), (12, 4050), (13, 50625)]
  | 13 => [(3, 2000), (12, 540), (13, 1350)]
  | _ => []

/-- The keys and weights of the strings `f` with `∏_i gammaB (f i) (L i) ≠ 0`, summed by key. -/
def gammaKeysColumn : List ℕ → List (ℕ × ℤ)
  | [] => [(0, 1)]
  | b :: L =>
    (gammaColumn b).foldl (fun t e => shiftAdd (labelWeight e.1) e.2 t (gammaKeysColumn L)) []

/-- The site weights of the target at the noise `23/100`, times `10125000`, on natural labels. -/
def lowWOneN : ℕ → ℤ
  | 0 => 5062500 | 1 => 2340000 | 2 => 2340000 | 3 => 1790000 | 4 => 5062500 | 5 => 2340000
  | 6 => -1404000 | 7 => 2340000 | 8 => 2250000 | 9 => -936000 | 10 => -1404000 | 11 => -936000
  | 12 => 685800 | 13 => 1552500 | _ => 0

/-- See `lowWOneN`. -/
def lowWTwoN : ℕ → ℤ
  | 0 => 5062500 | 1 => 2340000 | 2 => 2340000 | 3 => -290000 | 4 => 5062500 | 5 => 2340000
  | 6 => 1404000 | 7 => 2340000 | 8 => 2250000 | 9 => -936000 | 10 => 1404000 | 11 => -936000
  | 12 => 124200 | 13 => 8572500 | _ => 0

/-- See `lowWOneN`. -/
def lowWThreeN : ℕ → ℤ
  | 0 => 5062500 | 1 => 2340000 | 2 => 2340000 | 3 => 1081600 | 4 => 2433600 | 5 => 2340000
  | 6 => -973440 | 7 => 2340000 | 8 => 2250000 | 9 => -936000 | 10 => -973440 | 11 => -936000
  | 12 => 389376 | 13 => 0 | _ => 0

/-- The target of the second-level identity at `23/100` on a label list. -/
def lowFrameW (L : List ℕ) : ℤ :=
  (L.map lowWOneN).prod + (L.map lowWTwoN).prod - 2 * (L.map lowWThreeN).prod

/-- Both parities of a label list are even. -/
def evenList (L : List ℕ) : Bool :=
  (L.map rowParityN).prod == 1 && (L.map colParityN).prod == 1

namespace KeyTree

/-- The keys with the values `vB` and `vP`, in search order. -/
def keyValues : KeyTree → List (ℕ × ℤ × ℤ)
  | leaf => []
  | node l k b _ p r => keyValues l ++ [(k, b, p)] ++ keyValues r

end KeyTree

/-- The nondecreasing label list read from the base-7 digits `0, …, 13` of a key. -/
def keyLabels (k : ℕ) : List ℕ :=
  (List.range 14).flatMap fun l => List.replicate (k / 7 ^ l % 7) l

/-- A key is the key of its label list of length six, and a key with a nonzero value in either
frame has an even-even label list. -/
def dualNodeOk (n : ℕ × ℤ × ℤ) : Bool :=
  ((keyLabels n.1).length == 6) && (listKey (keyLabels n.1) == n.1) &&
    ((n.2.1 == 0 && n.2.2 == 0) || evenList (keyLabels n.1))

/-- The target against the values of frame B of a tree, summed over its keys. -/
def dualValue (t : KeyTree) : ℤ :=
  (t.keyValues.map fun n => n.2.1 * lowFrameW (keyLabels n.1)).sum

theorem KeyTree.all_keyValues_node (q : ℕ × ℤ × ℤ → Bool) (l r : KeyTree) (k : ℕ) (b w p : ℤ) :
    (KeyTree.node l k b w p r).keyValues.all q =
      (l.keyValues.all q && q (k, b, p) && r.keyValues.all q) := by
  simp [KeyTree.keyValues, List.all_append, Bool.and_assoc]

theorem dualValue_node (l r : KeyTree) (k : ℕ) (b w p : ℤ) :
    dualValue (KeyTree.node l k b w p r) =
      dualValue l + b * lowFrameW (keyLabels k) + dualValue r := by
  simp [dualValue, KeyTree.keyValues, List.map_append, List.sum_append, Int.add_assoc]

/-- The transposed identity at an even-even label list `L`, times the common denominators `dY` of
frame B and `dX` of frame P of the tree: `8100 ^ 6` times the value of frame P at the key of `L`
equals the weighted values of frame B carried by the columns of `gammaB`. -/
def dualRowOk (dY dX : ℤ) (t : KeyTree) (L : List ℕ) : Bool :=
  bif evenList L then
    282429536481000000000000 * dY * (stabDigits 14 (listKey L) : ℤ) * t.findP (listKey L) ==
      dX * ((gammaKeysColumn L).map fun p => t.findW p.1 * p.2).sum
  else true

end DepolarizingThreshold
