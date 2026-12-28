import DepolarizingThreshold.SecondLevelSixChecker

/-! The checkers of the second-level law on `m` uses, with keys in a base `b`.

The key weight of a label `l` in base `b` is `b ^ l + b ^ 14 [l of spin 1] + b ^ 15 [l of spin 2]`;
for `m < b` uses the base-`b` digits `0..13` of the key of a label string count its labels. The
checkers below take the key weights as a function `w` on the labels (a table, equal to the key
weights in base `b` on the fourteen labels) and the base `b` of the digits read by the number of
permutations fixing a string. The checkers of the six uses that do not read keys (adding at a key,
the merge sort and the zero check of runs, the remainder check, the weighted tables of the blocks,
the search tree and its readings) are used as they are. The identity at a label list of length `m`
carries the scales `10125000 ^ m` and `1250 ^ m` of the two frames and the number `m!` of the
permutations of the sites, read from the length of the list.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The indicator of the labels of spin 1. -/
def spinOneN : ℕ → ℕ
  | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | _ => 0

/-- The indicator of the label of spin 2. -/
def spinTwoN : ℕ → ℕ
  | 13 => 1
  | _ => 0

/-- The key weight of a label in base `b`. -/
def baseWeight (b l : ℕ) : ℕ := b ^ l + b ^ 14 * spinOneN l + b ^ 15 * spinTwoN l

/-- The product of the factorials of the first `n` digits in base `b`. -/
def baseStab (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => (k % b).factorial * baseStab b n (k / b)

/-- The label with a row state and a column state; `none` when the two spins differ. -/
def stateLabel : ℕ → ℕ → Option ℕ
  | 0, 0 => some 0
  | 0, 1 => some 1
  | 1, 0 => some 2
  | 1, 1 => some 3
  | 2, 2 => some 4
  | 2, 3 => some 5
  | 2, 4 => some 6
  | 3, 2 => some 7
  | 3, 3 => some 8
  | 3, 4 => some 9
  | 4, 2 => some 10
  | 4, 3 => some 11
  | 4, 4 => some 12
  | 5, 5 => some 13
  | _, _ => none

/-- The transposed label: rows and columns exchanged. -/
def labelSwapN : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 5 => 7
  | 6 => 10
  | 7 => 5
  | 9 => 11
  | 10 => 6
  | 11 => 9
  | l => l

/-- The key weights of the label of a row state and a column state and of the transposed label;
`none` when the two spins differ. -/
def pairWeightsW (w : ℕ → ℕ) (r c : ℕ) : Option (ℕ × ℕ) :=
  (stateLabel r c).map fun l => (w l, w (labelSwapN l))

/-- The keys of the label string with rows `s` and columns `t` and of its transposition. -/
def pairKeysW (w : ℕ → ℕ) : List ℕ → List ℕ → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | a :: s, c :: t =>
    match pairWeightsW w a c, pairKeysW w s t with
    | some x, some k => some (x.1 + k.1, x.2 + k.2)
    | _, _ => none
  | _, _ => none

/-- The tables of one row string against a column, in both orientations. -/
def innerTablesW (w : ℕ → ℕ) (a : List ℕ) :
    List (ℕ × ℤ) × List (ℕ × ℤ) → SixColumn → List (ℕ × ℤ) × List (ℕ × ℤ)
  | t, [] => t
  | t, (c, y) :: l =>
    match pairKeysW w a c with
    | some k => innerTablesW w a (insertKey k.1 y t.1, insertKey k.2 y t.2) l
    | none => innerTablesW w a t l

/-- The tables of a pair of columns, in both orientations. -/
def pairTablesW (w : ℕ → ℕ) (v : SixColumn) :
    List (ℕ × ℤ) × List (ℕ × ℤ) → SixColumn → List (ℕ × ℤ) × List (ℕ × ℤ)
  | t, [] => t
  | t, (a, x) :: l =>
    let s := innerTablesW w a ([], []) v
    pairTablesW w v (mergeAdd x t.1 s.1, mergeAdd x t.2 s.2) l

/-- The tables of an entry are those of its pair of columns. -/
def entryOkW (w : ℕ → ℕ) (cols : List SixColumn) (e : SixEntry) : Bool :=
  let t := pairTablesW w (cols.getD e.2.1 []) ([], []) (cols.getD e.1 [])
  decide (t.1 = e.2.2.1) && decide (t.2 = e.2.2.2)

namespace KeyTree

/-- The keys lie in `[lo, hi)` in search order, and the weighted values are the number of
permutations fixing a string of the key, read from the digits in base `b`, times the value of
frame B. -/
def searchOkB (b : ℕ) : ℕ → ℕ → KeyTree → Bool
  | _, _, leaf => true
  | lo, hi, node l k v x _ r =>
    Nat.ble lo k && Nat.blt k hi && (x == (baseStab b 14 k : ℤ) * v) && searchOkB b lo k l &&
      searchOkB b (k + 1) hi r

end KeyTree

/-- The keys and weights of the strings `g` with `∏_i gammaB (L i) (g i) ≠ 0`, summed by key. -/
def gammaKeysW (w : ℕ → ℕ) : List ℕ → List (ℕ × ℤ)
  | [] => [(0, 1)]
  | a :: L => (gammaRow a).foldl (fun t e => shiftAdd (w e.1) e.2 t (gammaKeysW w L)) []

/-- The key of a label list. -/
def listKeyW (w : ℕ → ℕ) (L : List ℕ) : ℕ := (L.map w).sum

/-- The identity of the second-level law at a label list of length `m`, times the common
denominators `dP` and `dB` of the two frames: `10125000 ^ m` times the number of permutations fixing
the list times the value of frame P read from the tree at its key, plus `1250 ^ m` times the
weighted values of frame B carried by `gammaB`, is `m!` times the site weight. The lists of odd
parity are not checked. -/
def rowOkW (w : ℕ → ℕ) (b : ℕ) (dP dB : ℤ) (t : KeyTree) (L : List ℕ) : Bool :=
  bif (L.map rowParityN).prod == 1 && (L.map colParityN).prod == 1 then
    ((10125000 ^ L.length : ℕ) : ℤ) * (baseStab b 14 (listKeyW w L) : ℤ) *
          t.findP (listKeyW w L) * dB +
        ((1250 ^ L.length : ℕ) : ℤ) * dP *
          ((gammaKeysW w L).map fun p => t.findW p.1 * p.2).sum ==
      (L.length.factorial : ℤ) * frameW L * dP * dB
  else true

/-- Every state string of every column has length `m`. -/
def colsOkM (m : ℕ) (cols : List SixColumn) : Bool :=
  cols.all fun c => c.all fun e => e.1.length == m

/-- The shape of a block: strings of length `m`, one entry for each pair `i ≤ j` of columns in
order, and the denominators times the multipliers equal to the common denominators. -/
def blockShapeOkM (m dP dB : ℕ) (B : SixBlock) : Bool :=
  colsOkM m B.cols && (B.entries.map fun e => (e.1, e.2.1)) == upperPairs B.cols.length &&
    B.denP * B.mulP == dP && B.denB * B.mulB == dB

/-- All checks of a block. -/
def blockOkW (w : ℕ → ℕ) (m dP dB : ℕ) (B : SixBlock) : Bool :=
  blockShapeOkM m dP dB B && blockDdOk B && B.entries.all (entryOkW w B.cols)

/-- The checks of a block from its shape and remainders and from its entries. -/
theorem blockOkW_of_parts {w : ℕ → ℕ} {m dP dB : ℕ} {B : SixBlock}
    (h₁ : (blockShapeOkM m dP dB B && blockDdOk B) = true)
    (h₂ : B.entries.all (entryOkW w B.cols) = true) : blockOkW w m dP dB B = true := by
  simp only [blockOkW, h₁, h₂, Bool.and_self]

/-- The entries of a table with keys in `[a, c)`. -/
def rangeFilter (a c : ℕ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.filter fun e => Nat.ble a e.1 && Nat.blt e.1 c

/-- Every key of a table lies in `[a, c)`. -/
def rangeOk (a c : ℕ) (l : List (ℕ × ℤ)) : Bool :=
  l.all fun e => Nat.ble a e.1 && Nat.blt e.1 c

end DepolarizingThreshold
