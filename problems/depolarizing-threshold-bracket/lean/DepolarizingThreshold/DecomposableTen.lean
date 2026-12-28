import DepolarizingThreshold.BlockPolyLattice
import DepolarizingThreshold.DecomposableNoise
import DepolarizingThreshold.DecomposableTenFactorFirst
import DepolarizingThreshold.DecomposableTenFactorSecond
import DepolarizingThreshold.DecomposableTenSimplexA
import DepolarizingThreshold.DecomposableTenSimplexB
import DepolarizingThreshold.DecomposableTenSimplexC
import DepolarizingThreshold.DecomposableTenSimplexD
import DepolarizingThreshold.DecomposableTenSimplexE
import DepolarizingThreshold.DecomposableTenSimplexF
import DepolarizingThreshold.DecomposableTenSimplexG
import DepolarizingThreshold.DecomposableTenSimplexH

/-! The decomposable class on ten sites at `p = 10/41`.

The two families of block vectors of `DecomposableTenData` with the exact `L D Lᵀ` tables of
`DecomposableTenFactorFirst` and `DecomposableTenFactorSecond` satisfy the generating identity:
its defect at the points `(v, 1)` of the simplex of sum at most `10` is
`tenDefectList v / 5043 ^ 10` (`generatingDefect_ten`), which vanishes there
(`tenDefect_simplex`), and the lattice law `generating_of_simplex` carries it to every real
point. Then `decomposableWith_of_blocks` gives `DecomposableAt (10 / 41) 10`
(`decomposableAt_ten`), and with the contraction and the monotonicity in the noise level every
`DecomposableAt p m` with `10 / 41 ≤ p ≤ 3 / 4` and `m ≤ 10` (`decomposableAt_of_ten_le`).
Tactic marks: `decide +kernel` on the fixed shape and row lists (their lengths, the shape sum,
the positive scale). -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem tenDefect_simplex (v : Fin 4 → ℕ) (hv : ∑ i, v i ≤ 10) :
    tenDefectList (v 0) (v 1) (v 2) (v 3) 1 = 0 := by
  have key : ∀ a b c d : ℕ, a + b + c + d ≤ 10 → tenDefectList a b c d 1 = 0 := by
    intro a b c d h
    have ha : a ≤ 10 := by omega
    interval_cases a
    · have hb : b ≤ 10 := by omega
      interval_cases b
      · exact tenSlice_0_0 c d (by omega)
      · exact tenSlice_0_1 c d (by omega)
      · exact tenSlice_0_2 c d (by omega)
      · exact tenSlice_0_3 c d (by omega)
      · exact tenSlice_0_4 c d (by omega)
      · exact tenSlice_0_5 c d (by omega)
      · exact tenSlice_0_6 c d (by omega)
      · exact tenSlice_0_7 c d (by omega)
      · exact tenSlice_0_8 c d (by omega)
      · exact tenSlice_0_9 c d (by omega)
      · exact tenSlice_0_10 c d (by omega)
    · have hb : b ≤ 9 := by omega
      interval_cases b
      · exact tenSlice_1_0 c d (by omega)
      · exact tenSlice_1_1 c d (by omega)
      · exact tenSlice_1_2 c d (by omega)
      · exact tenSlice_1_3 c d (by omega)
      · exact tenSlice_1_4 c d (by omega)
      · exact tenSlice_1_5 c d (by omega)
      · exact tenSlice_1_6 c d (by omega)
      · exact tenSlice_1_7 c d (by omega)
      · exact tenSlice_1_8 c d (by omega)
      · exact tenSlice_1_9 c d (by omega)
    · have hb : b ≤ 8 := by omega
      interval_cases b
      · exact tenSlice_2_0 c d (by omega)
      · exact tenSlice_2_1 c d (by omega)
      · exact tenSlice_2_2 c d (by omega)
      · exact tenSlice_2_3 c d (by omega)
      · exact tenSlice_2_4 c d (by omega)
      · exact tenSlice_2_5 c d (by omega)
      · exact tenSlice_2_6 c d (by omega)
      · exact tenSlice_2_7 c d (by omega)
      · exact tenSlice_2_8 c d (by omega)
    · have hb : b ≤ 7 := by omega
      interval_cases b
      · exact tenSlice_3_0 c d (by omega)
      · exact tenSlice_3_1 c d (by omega)
      · exact tenSlice_3_2 c d (by omega)
      · exact tenSlice_3_3 c d (by omega)
      · exact tenSlice_3_4 c d (by omega)
      · exact tenSlice_3_5 c d (by omega)
      · exact tenSlice_3_6 c d (by omega)
      · exact tenSlice_3_7 c d (by omega)
    · have hb : b ≤ 6 := by omega
      interval_cases b
      · exact tenSlice_4_0 c d (by omega)
      · exact tenSlice_4_1 c d (by omega)
      · exact tenSlice_4_2 c d (by omega)
      · exact tenSlice_4_3 c d (by omega)
      · exact tenSlice_4_4 c d (by omega)
      · exact tenSlice_4_5 c d (by omega)
      · exact tenSlice_4_6 c d (by omega)
    · have hb : b ≤ 5 := by omega
      interval_cases b
      · exact tenSlice_5_0 c d (by omega)
      · exact tenSlice_5_1 c d (by omega)
      · exact tenSlice_5_2 c d (by omega)
      · exact tenSlice_5_3 c d (by omega)
      · exact tenSlice_5_4 c d (by omega)
      · exact tenSlice_5_5 c d (by omega)
    · have hb : b ≤ 4 := by omega
      interval_cases b
      · exact tenSlice_6_0 c d (by omega)
      · exact tenSlice_6_1 c d (by omega)
      · exact tenSlice_6_2 c d (by omega)
      · exact tenSlice_6_3 c d (by omega)
      · exact tenSlice_6_4 c d (by omega)
    · have hb : b ≤ 3 := by omega
      interval_cases b
      · exact tenSlice_7_0 c d (by omega)
      · exact tenSlice_7_1 c d (by omega)
      · exact tenSlice_7_2 c d (by omega)
      · exact tenSlice_7_3 c d (by omega)
    · have hb : b ≤ 2 := by omega
      interval_cases b
      · exact tenSlice_8_0 c d (by omega)
      · exact tenSlice_8_1 c d (by omega)
      · exact tenSlice_8_2 c d (by omega)
    · have hb : b ≤ 1 := by omega
      interval_cases b
      · exact tenSlice_9_0 c d (by omega)
      · exact tenSlice_9_1 c d (by omega)
    · have hb : b ≤ 0 := by omega
      interval_cases b
      · exact tenSlice_10_0 c d (by omega)
  rw [Fin.sum_univ_four] at hv
  exact key (v 0) (v 1) (v 2) (v 3) hv

theorem tenShape_sum : ∀ b : Fin 36,
    2 * shapeSinglets tenShape b + shapeNodes tenShape b + shapeProjectors tenShape b = 10 := by
  decide +kernel

theorem tenScale_pos : 0 < tenScale := by decide +kernel

theorem tenRows_first :
    ∀ rows ∈ tenFirstRows, rows.length ≤ 11 ∧ ∀ row ∈ rows, row.length ≤ 11 := by
  decide +kernel

theorem tenRows_second :
    ∀ rows ∈ tenSecondRows, rows.length ≤ 11 ∧ ∀ row ∈ rows, row.length ≤ 11 := by
  decide +kernel

theorem tenShape_length_first : tenShape.length = tenFirstRows.length := by decide +kernel

theorem tenShape_length_second : tenShape.length = tenSecondRows.length := by decide +kernel

theorem tenFirstRows_length : tenFirstRows.length ≤ 36 := by decide +kernel

theorem tenSecondRows_length : tenSecondRows.length ≤ 36 := by decide +kernel

theorem generatingDefect_ten (v : Fin 4 → ℕ) :
    generatingDefect 10 (shapeSinglets tenShape) (shapeNodes tenShape) (shapeProjectors tenShape)
      tenGramFirst tenGramSecond (tenScale : ℝ) (siteVecOne (1 - 4 * (10 / 41) / 3))
      (siteVecTwo (1 - 4 * (10 / 41) / 3)) (siteVecThree (1 - 4 * (10 / 41) / 3))
      (chartPoint fun i => (v i : ℝ)) =
      (tenDefectList (v 0) (v 1) (v 2) (v 3) 1 : ℝ) / 5043 ^ 10 := by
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
  have hP : blockPoly tenGramFirst (shapeSinglets tenShape) (shapeNodes tenShape)
      (shapeProjectors tenShape) (chartPoint fun i => (v i : ℝ)) =
      (blockPolyList (v 0) (v 1) (v 2) (v 3) 1 tenShape tenFirstRows : ℝ) := by
    rw [hpt, blockPoly_intCast]
    unfold tenGramFirst
    rw [blockPolyInt_eq_list tenShape tenFirstRows tenShape_length_first tenFirstRows_length
      tenRows_first]
    rfl
  have hQ : blockPoly tenGramSecond (shapeSinglets tenShape) (shapeNodes tenShape)
      (shapeProjectors tenShape)
      (fun d => ∑ c, (gammaNine d c : ℝ) * chartPoint (fun i => (v i : ℝ)) c) =
      (blockPolyList (-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1) (9 * (v 2 : ℤ))
        (9 * (v 1 : ℤ)) (9 * (v 3 : ℤ)) (72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1)
        tenShape tenSecondRows : ℝ) := by
    rw [himg, blockPoly_intCast]
    unfold tenGramSecond
    rw [blockPolyInt_eq_list tenShape tenSecondRows tenShape_length_second tenSecondRows_length
      tenRows_second]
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
  unfold tenDefectList
  set A : ℤ := 867 * (v 0 : ℤ) - 60 * v 1 - 60 * v 2 + 120 * v 3 + 20 * 1 with hA
  set A' : ℤ := -129 * (v 0 : ℤ) + 438 * v 1 + 438 * v 2 - 129 * v 3 + 103 * 1 with hA'
  set C : ℤ := 6889 * (v 0 : ℤ) + 1660 * v 1 + 1660 * v 2 + 400 * v 3 with hC
  set P : ℤ := blockPolyList (v 0) (v 1) (v 2) (v 3) 1 tenShape tenFirstRows with hP'
  set Q : ℤ := blockPolyList (-3 * (v 0 : ℤ) + 6 * v 1 + 6 * v 2 - 3 * v 3 + 1) (9 * (v 2 : ℤ))
    (9 * (v 1 : ℤ)) (9 * (v 3 : ℤ)) (72 * (v 0 : ℤ) - 36 * v 1 - 36 * v 2 + 18 * v 3 + 3 * 1)
    tenShape tenSecondRows with hQ'
  clear_value A A' C P Q
  push_cast
  ring

/-- The decomposable class on ten sites contains the depolarizing level `p = 10/41`. -/
theorem decomposableAt_ten : DecomposableAt (10 / 41) 10 := by
  have hgen := generating_of_simplex 10 (shapeSinglets tenShape) (shapeNodes tenShape)
    (shapeProjectors tenShape) tenShape_sum tenGramFirst tenGramSecond (tenScale : ℝ)
    (siteVecOne (1 - 4 * (10 / 41) / 3)) (siteVecTwo (1 - 4 * (10 / 41) / 3))
    (siteVecThree (1 - 4 * (10 / 41) / 3)) fun v hv => by
      rw [generatingDefect_ten, tenDefect_simplex v hv]
      simp
  exact decomposableWith_of_blocks (shapeSinglets tenShape) (shapeNodes tenShape)
    (shapeProjectors tenShape) tenShape_sum tenFirstPivot tenSecondPivot tenFirstLower
    tenSecondLower tenGramFirst tenGramSecond tenScale tenScale_pos (fun b => (tenFirst_ldl b).1)
    (fun b => (tenSecond_ldl b).1) (fun b => (tenFirst_ldl b).2) (fun b => (tenSecond_ldl b).2)
    hgen

/-- Every depolarizing level `10 / 41 ≤ p ≤ 3 / 4` is in the decomposable class on at most ten
sites. -/
theorem decomposableAt_of_ten_le {p : ℝ} {m : ℕ} (hp : 10 / 41 ≤ p) (hp' : p ≤ 3 / 4)
    (hm : m ≤ 10) : DecomposableAt p m :=
  decomposableAt_mono hp hp' (decomposableAt_of_le hm decomposableAt_ten)

end DepolarizingThreshold
