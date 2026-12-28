import Mathlib.Data.Int.Basic

/-! The list form of block polynomials at integer points.

Gram tables are lists of rows (`tableOfRows`, zero outside the rows), families of blocks are lists
of shapes `(j, r, q)` and lists of blocks of rows (`shapeSinglets`, `shapeNodes`,
`shapeProjectors`, `tablesOfRows`), and `blockPolyList` evaluates the block polynomial at an
integer point by recursion on the lists, with the running node index of `indexSum`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The sum of f k x over a list with the running index k. -/
def indexSum {α : Type*} (f : ℕ → α → ℤ) : ℕ → List α → ℤ
  | _, [] => 0
  | k, x :: xs => f k x + indexSum f (k + 1) xs

/-- The Gram table of a list of rows, zero outside the rows. -/
def tableOfRows {n : ℕ} (rows : List (List ℤ)) : Fin n → Fin n → ℤ :=
  fun a a' => (rows.getD a []).getD a' 0

/-- The node sum of a block of rows at the integer point (y₀, y₁, y₂, y₃). -/
def nodeSumInt (y0 y1 y2 y3 : ℤ) (r : ℕ) (rows : List (List ℤ)) : ℤ :=
  indexSum (fun a row => indexSum (fun a' z => z *
    (y0 + (a' : ℤ) * y1 + (a : ℤ) * y2 + (a : ℤ) * (a' : ℤ) * y3) ^ r) 0 row) 0 rows

/-- The block polynomial at an integer point from a list of block shapes (j, r, q) and a list
of blocks of rows. -/
def blockPolyList (y0 y1 y2 y3 y4 : ℤ) : List (ℕ × ℕ × ℕ) → List (List (List ℤ)) → ℤ
  | (j, r, q) :: sh, rows :: rs => (2 * (y0 * y3 - y1 * y2)) ^ j * (9 * y4) ^ q *
      nodeSumInt y0 y1 y2 y3 r rows + blockPolyList y0 y1 y2 y3 y4 sh rs
  | _, _ => 0

/-- The number of singlets of each block of a list of shapes. -/
def shapeSinglets {B : ℕ} (sh : List (ℕ × ℕ × ℕ)) : Fin B → ℕ := fun b => (sh.getD b (0, 0, 0)).1

/-- The node rank of each block of a list of shapes. -/
def shapeNodes {B : ℕ} (sh : List (ℕ × ℕ × ℕ)) : Fin B → ℕ := fun b => (sh.getD b (0, 0, 0)).2.1

/-- The number of projector sites of each block of a list of shapes. -/
def shapeProjectors {B : ℕ} (sh : List (ℕ × ℕ × ℕ)) : Fin B → ℕ :=
  fun b => (sh.getD b (0, 0, 0)).2.2

/-- The Gram tables of a list of blocks of rows. -/
def tablesOfRows {B n : ℕ} (rs : List (List (List ℤ))) : Fin B → Fin n → Fin n → ℤ :=
  fun b => tableOfRows (rs.getD b [])

end DepolarizingThreshold
