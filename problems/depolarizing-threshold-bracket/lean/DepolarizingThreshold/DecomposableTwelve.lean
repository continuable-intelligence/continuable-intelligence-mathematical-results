import DepolarizingThreshold.BlockPolyLattice
import DepolarizingThreshold.DecomposableNoise
import DepolarizingThreshold.DecomposableTwelveFactorFirstC
import DepolarizingThreshold.DecomposableTwelveFactorSecondC
import DepolarizingThreshold.DecomposableTwelveSlices

/-! The decomposable class on twelve sites at `p = 10/41`.

The two families of block vectors of `DecomposableTwelveData` with the exact `L D Lᵀ` tables of
`DecomposableTwelveFactorFirstA`, `…FirstB`, `…FirstC`, `…SecondA`, `…SecondB` and `…SecondC`
satisfy the generating identity: its defect at the points `(v, 1)` of the simplex of sum at most
`12` is `twelveDefectList v / 5043 ^ 12` (`generatingDefect_twelve`), which vanishes there
(`twelveDefect_simplex`), and the lattice law `generating_of_simplex` carries it to every real
point. Then `decomposableWith_of_blocks` gives `DecomposableAt (10 / 41) 12`
(`decomposableAt_twelve`), and with the contraction and the monotonicity in the noise level every
`DecomposableAt p m` with `10 / 41 ≤ p ≤ 3 / 4` and `m ≤ 12` (`decomposableAt_of_twelve_le`).
Tactic marks: `decide +kernel` on the fixed shape and row lists (their lengths, the shape sum,
the positive scale). -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelveShape_length_first : twelveShape.length = twelveFirstRows.length := by decide +kernel

theorem twelveShape_length_second : twelveShape.length = twelveSecondRows.length := by
  decide +kernel

theorem twelveFirstRows_length : twelveFirstRows.length ≤ 49 := by decide +kernel

theorem twelveSecondRows_length : twelveSecondRows.length ≤ 49 := by decide +kernel

theorem twelveShape_sum : ∀ b : Fin 49,
    2 * shapeSinglets twelveShape b + shapeNodes twelveShape b + shapeProjectors twelveShape b =
      12 := by
  decide +kernel

theorem twelveScale_pos : 0 < twelveScale := by decide +kernel

theorem twelveRows_first :
    ∀ rows ∈ twelveFirstRows, rows.length ≤ 13 ∧ ∀ row ∈ rows, row.length ≤ 13 := by
  decide +kernel

theorem twelveRows_second :
    ∀ rows ∈ twelveSecondRows, rows.length ≤ 13 ∧ ∀ row ∈ rows, row.length ≤ 13 := by
  decide +kernel

theorem generatingDefect_twelve (v : Fin 4 → ℕ) :
    generatingDefect 12 (shapeSinglets twelveShape) (shapeNodes twelveShape)
      (shapeProjectors twelveShape) twelveGramFirst twelveGramSecond (twelveScale : ℝ)
      (siteVecOne (1 - 4 * (10 / 41) / 3)) (siteVecTwo (1 - 4 * (10 / 41) / 3))
      (siteVecThree (1 - 4 * (10 / 41) / 3)) (chartPoint fun i => (v i : ℝ)) =
      (twelveDefectList (v 0) (v 1) (v 2) (v 3) 1 : ℝ) / 5043 ^ 12 := by
  have hpt : (chartPoint fun i => (v i : ℝ)) =
      fun c => (((![(v 0 : ℤ), v 1, v 2, v 3, 1] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [chartPoint]
  have himg : (fun d => ∑ c, (gammaNine d c : ℝ) * chartPoint (fun i => (v i : ℝ)) c) =
      fun d => (((![-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1, 9 * (v 2 : ℤ),
        9 * (v 1 : ℤ), 9 * (v 3 : ℤ), 72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1] :
          Fin 5 → ℤ) d : ℤ) : ℝ) := by
    funext d
    fin_cases d <;> simp [gammaNine, chartPoint, Fin.sum_univ_five] <;> ring
  have hP : blockPoly twelveGramFirst (shapeSinglets twelveShape) (shapeNodes twelveShape)
      (shapeProjectors twelveShape) (chartPoint fun i => (v i : ℝ)) =
      (blockPolyList (v 0) (v 1) (v 2) (v 3) 1 twelveShape twelveFirstRows : ℝ) := by
    rw [hpt, blockPoly_intCast]
    unfold twelveGramFirst
    rw [blockPolyInt_eq_list twelveShape twelveFirstRows twelveShape_length_first
      twelveFirstRows_length twelveRows_first]
    rfl
  have hQ : blockPoly twelveGramSecond (shapeSinglets twelveShape) (shapeNodes twelveShape)
      (shapeProjectors twelveShape)
      (fun d => ∑ c, (gammaNine d c : ℝ) * chartPoint (fun i => (v i : ℝ)) c) =
      (blockPolyList (-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1) (9 * (v 2 : ℤ))
        (9 * (v 1 : ℤ)) (9 * (v 3 : ℤ)) (72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1)
        twelveShape twelveSecondRows : ℝ) := by
    rw [himg, blockPoly_intCast]
    unfold twelveGramSecond
    rw [blockPolyInt_eq_list twelveShape twelveSecondRows twelveShape_length_second
      twelveSecondRows_length twelveRows_second]
    rfl
  have e1 : ∑ c, siteVecOne (1 - 4 * (10 / 41) / 3) c * chartPoint (fun i => (v i : ℝ)) c =
      ((867 * (v 0 : ℤ) - 60 * v 1 - 60 * v 2 + 120 * v 3 + 20 * 1 : ℤ) : ℝ) / 123 := by
    simp [siteVecOne, chartPoint, Fin.sum_univ_five]
    ring
  have e2 : ∑ c, siteVecTwo (1 - 4 * (10 / 41) / 3) c * chartPoint (fun i => (v i : ℝ)) c =
      ((-129 * (v 0 : ℤ) + 438 * v 1 + 438 * v 2 - 129 * v 3 + 103 * 1 : ℤ) : ℝ) / 123 := by
    simp [siteVecTwo, chartPoint, Fin.sum_univ_five]
    ring
  have e3 : ∑ c, siteVecThree (1 - 4 * (10 / 41) / 3) c * chartPoint (fun i => (v i : ℝ)) c =
      ((6889 * (v 0 : ℤ) + 1660 * v 1 + 1660 * v 2 + 400 * v 3 : ℤ) : ℝ) / 1681 := by
    simp [siteVecThree, chartPoint, Fin.sum_univ_five]
    ring
  rw [generatingDefect_real, e1, e2, e3, hP, hQ]
  unfold twelveDefectList
  set A : ℤ := 867 * (v 0 : ℤ) - 60 * v 1 - 60 * v 2 + 120 * v 3 + 20 * 1 with hA
  set A' : ℤ := -129 * (v 0 : ℤ) + 438 * v 1 + 438 * v 2 - 129 * v 3 + 103 * 1 with hA'
  set C : ℤ := 6889 * (v 0 : ℤ) + 1660 * v 1 + 1660 * v 2 + 400 * v 3 with hC
  set P : ℤ := blockPolyList (v 0) (v 1) (v 2) (v 3) 1 twelveShape twelveFirstRows with hP'
  set Q : ℤ := blockPolyList (-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1) (9 * (v 2 : ℤ))
    (9 * (v 1 : ℤ)) (9 * (v 3 : ℤ)) (72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1)
    twelveShape twelveSecondRows with hQ'
  clear_value A A' C P Q
  push_cast
  ring

/-- The decomposable class on twelve sites contains the depolarizing level `p = 10/41`. -/
theorem decomposableAt_twelve : DecomposableAt (10 / 41) 12 := by
  have hgen := generating_of_simplex 12 (shapeSinglets twelveShape) (shapeNodes twelveShape)
    (shapeProjectors twelveShape) twelveShape_sum twelveGramFirst twelveGramSecond
    (twelveScale : ℝ) (siteVecOne (1 - 4 * (10 / 41) / 3)) (siteVecTwo (1 - 4 * (10 / 41) / 3))
    (siteVecThree (1 - 4 * (10 / 41) / 3)) fun v hv => by
      rw [generatingDefect_twelve, twelveDefect_simplex v hv]
      simp
  exact decomposableWith_of_blocks (shapeSinglets twelveShape) (shapeNodes twelveShape)
    (shapeProjectors twelveShape) twelveShape_sum twelveFirstPivot twelveSecondPivot
    twelveFirstLower twelveSecondLower twelveGramFirst twelveGramSecond twelveScale
    twelveScale_pos (fun b => (twelveFirst_ldl b).1) (fun b => (twelveSecond_ldl b).1)
    (fun b => (twelveFirst_ldl b).2) (fun b => (twelveSecond_ldl b).2) hgen

/-- Every depolarizing level `10 / 41 ≤ p ≤ 3 / 4` is in the decomposable class on at most twelve
sites. -/
theorem decomposableAt_of_twelve_le {p : ℝ} {m : ℕ} (hp : 10 / 41 ≤ p) (hp' : p ≤ 3 / 4)
    (hm : m ≤ 12) : DecomposableAt p m :=
  decomposableAt_mono hp hp' (decomposableAt_of_le hm decomposableAt_twelve)

end DepolarizingThreshold
