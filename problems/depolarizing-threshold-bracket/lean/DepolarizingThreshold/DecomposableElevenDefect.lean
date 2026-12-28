import DepolarizingThreshold.DecomposableElevenData
import DepolarizingThreshold.BlockPolyListForm

/-! The scaled defect of the eleven-site identity at `p = 10/41` at integer points.

`elevenDefectList y` is `elevenScale` times the target at `y` scaled by `5043 ^ 11` (the first two
site vectors scaled by `123`, the third by `1681`) minus `5043 ^ 11` times the two block
polynomials, the second at the image of `y` under `gammaNine`, in the list form. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The scaled defect of the eleven-site identity at an integer point, in list form. -/
def elevenDefectList (y0 y1 y2 y3 y4 : ℤ) : ℤ :=
  (elevenScale : ℤ) * (41 ^ 11 * (867 * y0 - 60 * y1 - 60 * y2 + 120 * y3 + 20 * y4) ^ 11 +
    41 ^ 11 * (-129 * y0 + 438 * y1 + 438 * y2 - 129 * y3 + 103 * y4) ^ 11 -
    2 * 3 ^ 11 * (6889 * y0 + 1660 * y1 + 1660 * y2 + 400 * y3) ^ 11) -
  5043 ^ 11 * (blockPolyList y0 y1 y2 y3 y4 elevenShape elevenFirstRows +
    blockPolyList (-3 * y0 + 6 * y1 + 6 * y2 - 3 * y3 + y4) (9 * y2) (9 * y1) (9 * y3)
      (72 * y0 - 36 * y1 - 36 * y2 + 18 * y3 + 3 * y4) elevenShape elevenSecondRows)

end DepolarizingThreshold
