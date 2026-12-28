import DepolarizingThreshold.BlockPolyLattice
import DepolarizingThreshold.DecomposableNoise
import DepolarizingThreshold.DecomposableElevenFactorFirstB
import DepolarizingThreshold.DecomposableElevenFactorSecondB
import DepolarizingThreshold.DecomposableElevenSimplexA
import DepolarizingThreshold.DecomposableElevenSimplexB
import DepolarizingThreshold.DecomposableElevenSimplexC
import DepolarizingThreshold.DecomposableElevenSimplexD
import DepolarizingThreshold.DecomposableElevenSimplexE
import DepolarizingThreshold.DecomposableElevenSimplexF
import DepolarizingThreshold.DecomposableElevenSimplexG
import DepolarizingThreshold.DecomposableElevenSimplexH
import DepolarizingThreshold.DecomposableElevenSimplexI
import DepolarizingThreshold.DecomposableElevenSimplexJ
import DepolarizingThreshold.DecomposableElevenSimplexK
import DepolarizingThreshold.DecomposableElevenSimplexL
import DepolarizingThreshold.DecomposableElevenSimplexM
import DepolarizingThreshold.DecomposableElevenSimplexN
import DepolarizingThreshold.DecomposableElevenSimplexO
import DepolarizingThreshold.DecomposableElevenSimplexP

/-! The decomposable class on eleven sites at `p = 10/41`.

The two families of block vectors of `DecomposableElevenData` with the exact `L D Lᵀ` tables of
`DecomposableElevenFactorFirstA`, `…FirstB`, `…SecondA` and `…SecondB` satisfy the generating
identity: its defect at the points `(v, 1)` of the simplex of sum at most `11` is
`elevenDefectList v / 5043 ^ 11` (`generatingDefect_eleven`), which vanishes there
(`elevenDefect_simplex`), and the lattice law `generating_of_simplex` carries it to every real
point. Then `decomposableWith_of_blocks` gives `DecomposableAt (10 / 41) 11`
(`decomposableAt_eleven`), and with the contraction and the monotonicity in the noise level every
`DecomposableAt p m` with `10 / 41 ≤ p ≤ 3 / 4` and `m ≤ 11` (`decomposableAt_of_eleven_le`).
Tactic marks: `decide +kernel` on the fixed shape and row lists (their lengths, the shape sum,
the positive scale). -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenDefect_simplex (v : Fin 4 → ℕ) (hv : ∑ i, v i ≤ 11) :
    elevenDefectList (v 0) (v 1) (v 2) (v 3) 1 = 0 := by
  have key : ∀ a b c d : ℕ, a + b + c + d ≤ 11 → elevenDefectList a b c d 1 = 0 := by
    intro a b c d h
    have ha : a ≤ 11 := by omega
    interval_cases a
    · have hb : b ≤ 11 := by omega
      interval_cases b
      · exact elevenSlice_0_0 c d (by omega)
      · exact elevenSlice_0_1 c d (by omega)
      · exact elevenSlice_0_2 c d (by omega)
      · exact elevenSlice_0_3 c d (by omega)
      · exact elevenSlice_0_4 c d (by omega)
      · exact elevenSlice_0_5 c d (by omega)
      · exact elevenSlice_0_6 c d (by omega)
      · exact elevenSlice_0_7 c d (by omega)
      · exact elevenSlice_0_8 c d (by omega)
      · exact elevenSlice_0_9 c d (by omega)
      · exact elevenSlice_0_10 c d (by omega)
      · exact elevenSlice_0_11 c d (by omega)
    · have hb : b ≤ 10 := by omega
      interval_cases b
      · exact elevenSlice_1_0 c d (by omega)
      · exact elevenSlice_1_1 c d (by omega)
      · exact elevenSlice_1_2 c d (by omega)
      · exact elevenSlice_1_3 c d (by omega)
      · exact elevenSlice_1_4 c d (by omega)
      · exact elevenSlice_1_5 c d (by omega)
      · exact elevenSlice_1_6 c d (by omega)
      · exact elevenSlice_1_7 c d (by omega)
      · exact elevenSlice_1_8 c d (by omega)
      · exact elevenSlice_1_9 c d (by omega)
      · exact elevenSlice_1_10 c d (by omega)
    · have hb : b ≤ 9 := by omega
      interval_cases b
      · exact elevenSlice_2_0 c d (by omega)
      · exact elevenSlice_2_1 c d (by omega)
      · exact elevenSlice_2_2 c d (by omega)
      · exact elevenSlice_2_3 c d (by omega)
      · exact elevenSlice_2_4 c d (by omega)
      · exact elevenSlice_2_5 c d (by omega)
      · exact elevenSlice_2_6 c d (by omega)
      · exact elevenSlice_2_7 c d (by omega)
      · exact elevenSlice_2_8 c d (by omega)
      · exact elevenSlice_2_9 c d (by omega)
    · have hb : b ≤ 8 := by omega
      interval_cases b
      · exact elevenSlice_3_0 c d (by omega)
      · exact elevenSlice_3_1 c d (by omega)
      · exact elevenSlice_3_2 c d (by omega)
      · exact elevenSlice_3_3 c d (by omega)
      · exact elevenSlice_3_4 c d (by omega)
      · exact elevenSlice_3_5 c d (by omega)
      · exact elevenSlice_3_6 c d (by omega)
      · exact elevenSlice_3_7 c d (by omega)
      · exact elevenSlice_3_8 c d (by omega)
    · have hb : b ≤ 7 := by omega
      interval_cases b
      · exact elevenSlice_4_0 c d (by omega)
      · exact elevenSlice_4_1 c d (by omega)
      · exact elevenSlice_4_2 c d (by omega)
      · exact elevenSlice_4_3 c d (by omega)
      · exact elevenSlice_4_4 c d (by omega)
      · exact elevenSlice_4_5 c d (by omega)
      · exact elevenSlice_4_6 c d (by omega)
      · exact elevenSlice_4_7 c d (by omega)
    · have hb : b ≤ 6 := by omega
      interval_cases b
      · exact elevenSlice_5_0 c d (by omega)
      · exact elevenSlice_5_1 c d (by omega)
      · exact elevenSlice_5_2 c d (by omega)
      · exact elevenSlice_5_3 c d (by omega)
      · exact elevenSlice_5_4 c d (by omega)
      · exact elevenSlice_5_5 c d (by omega)
      · exact elevenSlice_5_6 c d (by omega)
    · have hb : b ≤ 5 := by omega
      interval_cases b
      · exact elevenSlice_6_0 c d (by omega)
      · exact elevenSlice_6_1 c d (by omega)
      · exact elevenSlice_6_2 c d (by omega)
      · exact elevenSlice_6_3 c d (by omega)
      · exact elevenSlice_6_4 c d (by omega)
      · exact elevenSlice_6_5 c d (by omega)
    · have hb : b ≤ 4 := by omega
      interval_cases b
      · exact elevenSlice_7_0 c d (by omega)
      · exact elevenSlice_7_1 c d (by omega)
      · exact elevenSlice_7_2 c d (by omega)
      · exact elevenSlice_7_3 c d (by omega)
      · exact elevenSlice_7_4 c d (by omega)
    · have hb : b ≤ 3 := by omega
      interval_cases b
      · exact elevenSlice_8_0 c d (by omega)
      · exact elevenSlice_8_1 c d (by omega)
      · exact elevenSlice_8_2 c d (by omega)
      · exact elevenSlice_8_3 c d (by omega)
    · have hb : b ≤ 2 := by omega
      interval_cases b
      · exact elevenSlice_9_0 c d (by omega)
      · exact elevenSlice_9_1 c d (by omega)
      · exact elevenSlice_9_2 c d (by omega)
    · have hb : b ≤ 1 := by omega
      interval_cases b
      · exact elevenSlice_10_0 c d (by omega)
      · exact elevenSlice_10_1 c d (by omega)
    · have hb : b ≤ 0 := by omega
      interval_cases b
      · exact elevenSlice_11_0 c d (by omega)
  rw [Fin.sum_univ_four] at hv
  exact key (v 0) (v 1) (v 2) (v 3) hv

theorem elevenShape_length_first : elevenShape.length = elevenFirstRows.length := by decide +kernel

theorem elevenShape_length_second : elevenShape.length = elevenSecondRows.length := by
  decide +kernel

theorem elevenFirstRows_length : elevenFirstRows.length ≤ 42 := by decide +kernel

theorem elevenSecondRows_length : elevenSecondRows.length ≤ 42 := by decide +kernel

theorem elevenShape_sum : ∀ b : Fin 42,
    2 * shapeSinglets elevenShape b + shapeNodes elevenShape b + shapeProjectors elevenShape b =
      11 := by
  decide +kernel

theorem elevenScale_pos : 0 < elevenScale := by decide +kernel

theorem elevenRows_first :
    ∀ rows ∈ elevenFirstRows, rows.length ≤ 12 ∧ ∀ row ∈ rows, row.length ≤ 12 := by
  decide +kernel

theorem elevenRows_second :
    ∀ rows ∈ elevenSecondRows, rows.length ≤ 12 ∧ ∀ row ∈ rows, row.length ≤ 12 := by
  decide +kernel

theorem generatingDefect_eleven (v : Fin 4 → ℕ) :
    generatingDefect 11 (shapeSinglets elevenShape) (shapeNodes elevenShape)
      (shapeProjectors elevenShape) elevenGramFirst elevenGramSecond (elevenScale : ℝ)
      (siteVecOne (1 - 4 * (10 / 41) / 3)) (siteVecTwo (1 - 4 * (10 / 41) / 3))
      (siteVecThree (1 - 4 * (10 / 41) / 3)) (chartPoint fun i => (v i : ℝ)) =
      (elevenDefectList (v 0) (v 1) (v 2) (v 3) 1 : ℝ) / 5043 ^ 11 := by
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
  have hP : blockPoly elevenGramFirst (shapeSinglets elevenShape) (shapeNodes elevenShape)
      (shapeProjectors elevenShape) (chartPoint fun i => (v i : ℝ)) =
      (blockPolyList (v 0) (v 1) (v 2) (v 3) 1 elevenShape elevenFirstRows : ℝ) := by
    rw [hpt, blockPoly_intCast]
    unfold elevenGramFirst
    rw [blockPolyInt_eq_list elevenShape elevenFirstRows elevenShape_length_first
      elevenFirstRows_length elevenRows_first]
    rfl
  have hQ : blockPoly elevenGramSecond (shapeSinglets elevenShape) (shapeNodes elevenShape)
      (shapeProjectors elevenShape)
      (fun d => ∑ c, (gammaNine d c : ℝ) * chartPoint (fun i => (v i : ℝ)) c) =
      (blockPolyList (-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1) (9 * (v 2 : ℤ))
        (9 * (v 1 : ℤ)) (9 * (v 3 : ℤ)) (72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1)
        elevenShape elevenSecondRows : ℝ) := by
    rw [himg, blockPoly_intCast]
    unfold elevenGramSecond
    rw [blockPolyInt_eq_list elevenShape elevenSecondRows elevenShape_length_second
      elevenSecondRows_length elevenRows_second]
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
  unfold elevenDefectList
  set A : ℤ := 867 * (v 0 : ℤ) - 60 * v 1 - 60 * v 2 + 120 * v 3 + 20 * 1 with hA
  set A' : ℤ := -129 * (v 0 : ℤ) + 438 * v 1 + 438 * v 2 - 129 * v 3 + 103 * 1 with hA'
  set C : ℤ := 6889 * (v 0 : ℤ) + 1660 * v 1 + 1660 * v 2 + 400 * v 3 with hC
  set P : ℤ := blockPolyList (v 0) (v 1) (v 2) (v 3) 1 elevenShape elevenFirstRows with hP'
  set Q : ℤ := blockPolyList (-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1) (9 * (v 2 : ℤ))
    (9 * (v 1 : ℤ)) (9 * (v 3 : ℤ)) (72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1)
    elevenShape elevenSecondRows with hQ'
  clear_value A A' C P Q
  push_cast
  ring

/-- The decomposable class on eleven sites contains the depolarizing level `p = 10/41`. -/
theorem decomposableAt_eleven : DecomposableAt (10 / 41) 11 := by
  have hgen := generating_of_simplex 11 (shapeSinglets elevenShape) (shapeNodes elevenShape)
    (shapeProjectors elevenShape) elevenShape_sum elevenGramFirst elevenGramSecond
    (elevenScale : ℝ) (siteVecOne (1 - 4 * (10 / 41) / 3)) (siteVecTwo (1 - 4 * (10 / 41) / 3))
    (siteVecThree (1 - 4 * (10 / 41) / 3)) fun v hv => by
      rw [generatingDefect_eleven, elevenDefect_simplex v hv]
      simp
  exact decomposableWith_of_blocks (shapeSinglets elevenShape) (shapeNodes elevenShape)
    (shapeProjectors elevenShape) elevenShape_sum elevenFirstPivot elevenSecondPivot
    elevenFirstLower elevenSecondLower elevenGramFirst elevenGramSecond elevenScale
    elevenScale_pos (fun b => (elevenFirst_ldl b).1) (fun b => (elevenSecond_ldl b).1)
    (fun b => (elevenFirst_ldl b).2) (fun b => (elevenSecond_ldl b).2) hgen

/-- Every depolarizing level `10 / 41 ≤ p ≤ 3 / 4` is in the decomposable class on at most eleven
sites. -/
theorem decomposableAt_of_eleven_le {p : ℝ} {m : ℕ} (hp : 10 / 41 ≤ p) (hp' : p ≤ 3 / 4)
    (hm : m ≤ 11) : DecomposableAt p m :=
  decomposableAt_mono hp hp' (decomposableAt_of_le hm decomposableAt_eleven)

end DepolarizingThreshold
