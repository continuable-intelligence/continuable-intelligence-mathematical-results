import Mathlib.Data.Nat.Factorial.Basic

/-! The checkers of the second-level law on six uses of the channel.

A block of a Gram family is given by its columns, each a list of state strings with integer
coefficients, and for each of the two frames by the upper rows of an integer matrix, a denominator,
a lower factor with pivots, and a multiplier to the common denominator. The tables of a pair of
columns list, by the key of the label string, the products of the coefficients of the pairs of
strings (`pairTables`). The key of a label string is the sum of the key weights of its labels: the
base-7 digits `0..13` count the labels and the digits `14` and `15` count the labels of spin 1
and spin 2.
The weighted tables of all blocks are compared with the values of a search tree of keys by a merge
sort and a zero check of the runs of equal keys (`zeroCheck`), and the identity of the second-level
law is checked at the nondecreasing label lists (`rowOk`). Every checker returns a `Bool` and is
evaluated by the kernel on fixed tables.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- A column of a block: state strings (lists of states) with integer coefficients. -/
abbrev SixColumn := List (List ℕ × ℤ)

/-- The key weights of the label of a row state and a column state and of the transposed label:
`7 ^ l + 7 ^ 14 [l of spin 1] + 7 ^ 15 [l of spin 2]`; `none` when the two spins differ. -/
def pairWeights : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, 0 => some (1, 1)
  | 0, 1 => some (7, 49)
  | 1, 0 => some (49, 7)
  | 1, 1 => some (343, 343)
  | 2, 2 => some (678223075250, 678223075250)
  | 2, 3 => some (678223089656, 678223896392)
  | 2, 4 => some (678223190498, 678505548098)
  | 3, 2 => some (678223896392, 678223089656)
  | 3, 3 => some (678228837650, 678228837650)
  | 3, 4 => some (678263426456, 680200399592)
  | 4, 2 => some (678505548098, 678223190498)
  | 4, 3 => some (680200399592, 678263426456)
  | 4, 4 => some (692064360050, 692064360050)
  | 5, 5 => some (4844450520350, 4844450520350)
  | _, _ => none

/-- The keys of the label string with rows `s` and columns `t` and of its transposition. -/
def pairKeys : List ℕ → List ℕ → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | a :: s, b :: t =>
    match pairWeights a b, pairKeys s t with
    | some w, some k => some (w.1 + k.1, w.2 + k.2)
    | _, _ => none
  | _, _ => none

/-- Adds `x` at the key `k` of a table. -/
def insertKey (k : ℕ) (x : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(k, x)]
  | (k', y) :: t => bif Nat.beq k k' then (k', y + x) :: t else (k', y) :: insertKey k x t

/-- Adds `x` times a table to a table. -/
def mergeAdd (x : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | t, [] => t
  | t, (k, y) :: s => mergeAdd x (insertKey k (x * y) t) s

/-- The tables of one row string against a column, in both orientations. -/
def innerTables (a : List ℕ) :
    List (ℕ × ℤ) × List (ℕ × ℤ) → SixColumn → List (ℕ × ℤ) × List (ℕ × ℤ)
  | t, [] => t
  | t, (b, y) :: l =>
    match pairKeys a b with
    | some k => innerTables a (insertKey k.1 y t.1, insertKey k.2 y t.2) l
    | none => innerTables a t l

/-- The tables of a pair of columns, in both orientations. -/
def pairTables (v : SixColumn) :
    List (ℕ × ℤ) × List (ℕ × ℤ) → SixColumn → List (ℕ × ℤ) × List (ℕ × ℤ)
  | t, [] => t
  | t, (a, x) :: l =>
    let s := innerTables a ([], []) v
    pairTables v (mergeAdd x t.1 s.1, mergeAdd x t.2 s.2) l

/-- An entry of a block: two column indices `i ≤ j` and the two tables of the pair. -/
abbrev SixEntry := ℕ × ℕ × List (ℕ × ℤ) × List (ℕ × ℤ)

/-- The tables of an entry are those of its pair of columns. -/
def entryOk (cols : List SixColumn) (e : SixEntry) : Bool :=
  let t := pairTables (cols.getD e.2.1 []) ([], []) (cols.getD e.1 [])
  decide (t.1 = e.2.2.1) && decide (t.2 = e.2.2.2)

/-- A block: columns, and for each frame the upper rows of the integer coefficient matrix, its
denominator, the rows of the lower factor and the pivots; the entries of the column pairs. -/
structure SixBlock where
  cols : List SixColumn
  upP : List (List ℤ)
  denP : ℕ
  mulP : ℕ
  lowP : List (List ℤ)
  pivP : List ℕ
  upB : List (List ℤ)
  denB : ℕ
  mulB : ℕ
  lowB : List (List ℤ)
  pivB : List ℕ
  entries : List SixEntry

/-- The symmetric matrix of upper rows. -/
def upAt (up : List (List ℤ)) (i j : ℕ) : ℤ :=
  if i ≤ j then (up.getD i []).getD (j - i) 0 else (up.getD j []).getD (i - j) 0

/-- The lower factor. -/
def lowAt (low : List (List ℤ)) (i k : ℕ) : ℤ := (low.getD i []).getD k 0

/-- `2 ^ 240`. -/
def ddScale : ℤ :=
  1766847064778384329583297500742918515827483896875618958121606201292619776

/-- The remainder `2 ^ 240 a - den L D Lᵀ` of a block. -/
def ddEntry (den : ℕ) (up low : List (List ℤ)) (piv : List ℕ) (r i j : ℕ) : ℤ :=
  ddScale * upAt up i j -
    (den : ℤ) * ((List.range r).map fun k => (piv.getD k 0 : ℤ) * lowAt low i k * lowAt low j k).sum

/-- The remainder is diagonally dominant. -/
def ddOk (den : ℕ) (up low : List (List ℤ)) (piv : List ℕ) (r : ℕ) : Bool :=
  (List.range r).all fun i =>
    decide (((((List.range r).map fun j =>
      if j = i then 0 else (ddEntry den up low piv r i j).natAbs).sum : ℕ) : ℤ) ≤
        ddEntry den up low piv r i i)

/-- The product of the factorials of the first `n` digits in base 7. -/
def stabDigits : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => (k % 7).factorial * stabDigits n (k / 7)

/-- The split of a list into its entries at even and at odd positions. -/
def splitAlt {α : Type} : List α → List α × List α
  | [] => ([], [])
  | a :: l => (a :: (splitAlt l).2, (splitAlt l).1)

/-- A table times an integer. -/
def scaleTable (c : ℤ) (t : List (ℕ × ℤ)) : List (ℕ × ℤ) := t.map fun e => (e.1, c * e.2)

/-- The weighted tables of an entry, times the common denominator of the frame: the pair
`(i, j)` and, for `i < j`, the pair `(j, i)`. -/
def entryContrib (up : List (List ℤ)) (mul : ℕ) (e : SixEntry) : List (ℕ × ℤ) :=
  scaleTable (upAt up e.1 e.2.1 * mul) e.2.2.1 ++
    bif Nat.blt e.1 e.2.1 then scaleTable (upAt up e.2.1 e.1 * mul) e.2.2.2 else []

/-- The weighted tables of a list of blocks, frame P. -/
def contribP (bs : List SixBlock) : List (ℕ × ℤ) :=
  bs.flatMap fun B => B.entries.flatMap (entryContrib B.upP B.mulP)

/-- The weighted tables of a list of blocks, frame B. -/
def contribB (bs : List SixBlock) : List (ℕ × ℤ) :=
  bs.flatMap fun B => B.entries.flatMap (entryContrib B.upB B.mulB)

/-- A search tree of keys with the values of the two frames: `vB`, `stab * vB`, `vP`. -/
inductive KeyTree where
  | leaf : KeyTree
  | node : KeyTree → ℕ → ℤ → ℤ → ℤ → KeyTree → KeyTree

namespace KeyTree

/-- The weighted value `stab * vB` at a key. -/
def findW (k : ℕ) : KeyTree → ℤ
  | leaf => 0
  | node l k' _ w _ r => bif Nat.blt k k' then findW k l else bif Nat.blt k' k then findW k r else w

/-- The value `vB` at a key. -/
def findB (k : ℕ) : KeyTree → ℤ
  | leaf => 0
  | node l k' b _ _ r => bif Nat.blt k k' then findB k l else bif Nat.blt k' k then findB k r else b

/-- The value `vP` at a key. -/
def findP (k : ℕ) : KeyTree → ℤ
  | leaf => 0
  | node l k' _ _ p r => bif Nat.blt k k' then findP k l else bif Nat.blt k' k then findP k r else p

/-- The negated values of frame P at the keys of `[lo, hi)`. -/
def negP (lo hi : ℕ) : KeyTree → List (ℕ × ℤ)
  | leaf => []
  | node l k _ _ p r =>
    negP lo hi l ++ (bif Nat.ble lo k && Nat.blt k hi then [(k, -p)] else []) ++ negP lo hi r

/-- The negated values of frame B at the keys of `[lo, hi)`. -/
def negB (lo hi : ℕ) : KeyTree → List (ℕ × ℤ)
  | leaf => []
  | node l k b _ _ r =>
    negB lo hi l ++ (bif Nat.ble lo k && Nat.blt k hi then [(k, -b)] else []) ++ negB lo hi r

/-- The keys lie in `[lo, hi)` in search order, and the weighted values are `stab * vB`. -/
def searchOk : ℕ → ℕ → KeyTree → Bool
  | _, _, leaf => true
  | lo, hi, node l k b w _ r =>
    Nat.ble lo k && Nat.blt k hi && (w == (stabDigits 14 k : ℤ) * b) && searchOk lo k l &&
      searchOk (k + 1) hi r

end KeyTree

/-- The merge of two key lists (`n` steps). -/
def mergeKeys : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, l, l' => l ++ l'
  | _ + 1, [], l' => l'
  | _ + 1, a :: l, [] => a :: l
  | n + 1, a :: l, b :: l' =>
    bif Nat.ble a.1 b.1 then a :: mergeKeys n l (b :: l') else b :: mergeKeys n (a :: l) l'

/-- The merge sort of a key list (`n` rounds). -/
def sortKeys : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, l => l
  | n + 1, l =>
    match l with
    | [] => []
    | [a] => [a]
    | _ => mergeKeys 1000000 (sortKeys n (splitAlt l).1) (sortKeys n (splitAlt l).2)
  termination_by structural n => n

/-- Every run of equal consecutive keys has sum zero. -/
def zeroRuns : ℕ → ℤ → List (ℕ × ℤ) → Bool
  | _, s, [] => s == 0
  | c, s, e :: l =>
    bif Nat.beq e.1 c then zeroRuns c (s + e.2) l else (s == 0) && zeroRuns e.1 e.2 l

/-- The sums by key of a list vanish (after sorting). -/
def zeroCheck (l : List (ℕ × ℤ)) : Bool := zeroRuns 0 0 (sortKeys 20 l)

/-- The key weight of a label. -/
def labelWeight : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 49
  | 3 => 343
  | 4 => 678223075250
  | 5 => 678223089656
  | 6 => 678223190498
  | 7 => 678223896392
  | 8 => 678228837650
  | 9 => 678263426456
  | 10 => 678505548098
  | 11 => 680200399592
  | 12 => 692064360050
  | 13 => 4844450520350
  | _ => 0

/-- The key of a label list. -/
def listKey (L : List ℕ) : ℕ := (L.map labelWeight).sum

/-- The weights `wOneP`, `wTwoP`, `wThreeP` on natural labels. -/
def wOneN : ℕ → ℤ
  | 0 => 5062500 | 1 => 2317500 | 2 => 2317500 | 3 => 1780000 | 4 => 5062500 | 5 => 2317500
  | 6 => -1390500 | 7 => 2317500 | 8 => 2250000 | 9 => -927000 | 10 => -1390500 | 11 => -927000
  | 12 => 683100 | 13 => 1586250 | _ => 0

/-- See `wOneN`. -/
def wTwoN : ℕ → ℤ
  | 0 => 5062500 | 1 => 2317500 | 2 => 2317500 | 3 => -280000 | 4 => 5062500 | 5 => 2317500
  | 6 => 1390500 | 7 => 2317500 | 8 => 2250000 | 9 => -927000 | 10 => 1390500 | 11 => -927000
  | 12 => 126900 | 13 => 8538750 | _ => 0

/-- See `wOneN`. -/
def wThreeN : ℕ → ℤ
  | 0 => 5062500 | 1 => 2317500 | 2 => 2317500 | 3 => 1060900 | 4 => 2387025 | 5 => 2317500
  | 6 => -954810 | 7 => 2317500 | 8 => 2250000 | 9 => -927000 | 10 => -954810 | 11 => -927000
  | 12 => 381924 | 13 => 0 | _ => 0

/-- The parity of the row state of a label. -/
def rowParityN : ℕ → ℤ
  | 0 => -1 | 1 => -1 | 4 => -1 | 5 => -1 | 6 => -1 | _ => 1

/-- The parity of the column state of a label. -/
def colParityN : ℕ → ℤ
  | 0 => -1 | 2 => -1 | 4 => -1 | 7 => -1 | 10 => -1 | _ => 1

/-- The support of a row of `gammaB`. -/
def gammaRow : ℕ → List (ℕ × ℤ)
  | 0 => [(0, 8100)]
  | 1 => [(5, -8100)]
  | 2 => [(7, -8100)]
  | 3 => [(3, 2700), (12, -15000), (13, 2000)]
  | 4 => [(4, 8100)]
  | 5 => [(1, -8100)]
  | 6 => [(6, -8100)]
  | 7 => [(2, -8100)]
  | 8 => [(8, 8100)]
  | 9 => [(11, -8100)]
  | 10 => [(10, -8100)]
  | 11 => [(9, -8100)]
  | 12 => [(3, -1458), (12, 4050), (13, 540)]
  | 13 => [(3, 18225), (12, 50625), (13, 1350)]
  | _ => []

/-- Adds a table shifted by a key weight and scaled into a table. -/
def shiftAdd (w : ℕ) (x : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | t, [] => t
  | t, (k, y) :: s => shiftAdd w x (insertKey (w + k) (x * y) t) s

/-- The keys and weights of the strings `g` with `∏_i gammaB (L i) (g i) ≠ 0`, summed by key. -/
def gammaKeys : List ℕ → List (ℕ × ℤ)
  | [] => [(0, 1)]
  | a :: L =>
    (gammaRow a).foldl (fun t e => shiftAdd (labelWeight e.1) e.2 t (gammaKeys L)) []

/-- The site weight of a label list. -/
def frameW (L : List ℕ) : ℤ :=
  (L.map wOneN).prod + (L.map wTwoN).prod - 2 * (L.map wThreeN).prod

/-- The identity of the second-level law at a label list, times the common denominators `dP`
and `dB` of the two frames: the scaled weight of frame P read from the tree at the key of the list,
plus the scaled weights of frame B carried by `gammaB`, is `720` times the site weight. The lists of
odd
parity are not checked. -/
def rowOk (dP dB : ℤ) (t : KeyTree) (L : List ℕ) : Bool :=
  bif (L.map rowParityN).prod == 1 && (L.map colParityN).prod == 1 then
    1077383180545806884765625000000000000000000 * (stabDigits 14 (listKey L) : ℤ) *
          t.findP (listKey L) * dB +
        3814697265625000000 * dP * ((gammaKeys L).map fun p => t.findW p.1 * p.2).sum ==
      720 * frameW L * dP * dB
  else true

/-- The nondecreasing label lists of length `n` with entries in `[lo, 14)`. -/
def monoLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, lo => (List.range' lo (14 - lo)).flatMap fun a => (monoLists n a).map (a :: ·)

/-- The pairs `(i, j)` with `i ≤ j < r`, column by column. -/
def upperPairs (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun j => (List.range (j + 1)).map fun i => (i, j)

/-- Every state string of every column has length `6`. -/
def colsOk (cols : List SixColumn) : Bool :=
  cols.all fun c => c.all fun e => e.1.length == 6

/-- The shape of a block: strings of length `6`, one entry for each pair `i ≤ j` of columns in
order, and the denominators times the multipliers equal to the common denominators. -/
def blockShapeOk (dP dB : ℕ) (B : SixBlock) : Bool :=
  colsOk B.cols && (B.entries.map fun e => (e.1, e.2.1)) == upperPairs B.cols.length &&
    B.denP * B.mulP == dP && B.denB * B.mulB == dB

/-- The remainders of both frames of a block are diagonally dominant. -/
def blockDdOk (B : SixBlock) : Bool :=
  ddOk B.denP B.upP B.lowP B.pivP B.cols.length && ddOk B.denB B.upB B.lowB B.pivB B.cols.length

/-- All checks of a block. -/
def blockOk (dP dB : ℕ) (B : SixBlock) : Bool :=
  blockShapeOk dP dB B && blockDdOk B && B.entries.all (entryOk B.cols)

/-- The checks of a block from its shape and remainders and from its entries. -/
theorem blockOk_of_parts {dP dB : ℕ} {B : SixBlock}
    (h₁ : (blockShapeOk dP dB B && blockDdOk B) = true)
    (h₂ : B.entries.all (entryOk B.cols) = true) : blockOk dP dB B = true := by
  simp only [blockOk, h₁, h₂, Bool.and_self]

end DepolarizingThreshold
