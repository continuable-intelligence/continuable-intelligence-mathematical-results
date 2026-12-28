import DepolarizingThreshold.LevelTwoSiteCovariance

/-! The frame law of the second level through the binary icosahedral group.

The binary icosahedral group `2I` (order `120`) is written as unit quaternions with coordinates
in `(1/2) ℤ[φ]`, `φ = (1 + √5)/2`: the table `icoQ` holds twice the coordinates, in the order of
the words in the generators `s = i` (`icoQ 1`) and `t = (φ + φ⁻¹ i + j)/2` (`icoQ 2`), and
`icoMat g` is the `2 × 2` unitary of `g`. On one site the second-level action of `W` is
`secondAct W W = W ⊗ W ⊗ conj W ⊗ W` (`icoAct`).

* The average `icoTwirl X = (1/120) Σ_g A_gᴴ X A_g` is a projection onto the commutant
  `icoCommutant` of the two generators (`icoTwirl_isProj`): its range is invariant under right
  multiplication by `s` and `t` (two permutation tables of the group), and every element is a word
  in `s` and `t` (a table of parents).
* Its trace is the character law `(1/120) Σ_g |tr A_g|² = (1/120) Σ_g χ(g)^8 = 14` (`χ` the trace
  of `icoMat g`; one fixed sum), so the commutant has dimension `14` (`finrank_icoCommutant`).
* The fourteen labels `basisP` commute with both generators (fixed tables over `ℤ[φ][i]`) and are
  linearly independent (one fixed pivot inverse), so their span is the commutant
  (`labelSpan_eq`).
* The average over `(2I)^m` of the site conjugations factors over the sites and lands in the span
  of the label strings (`average_mem_labelSpan`); with the covariance of the depolarizing
  product (`levelTwoCert_depolarizing_conj`) this gives the frame law: a second-level certificate
  of `krausPow (depolarizing p) m` gives one with `P` in the span of the label strings of frame P
  and `Q` in the span of the label strings of frame B (`levelTwoSOS_depolarizing_frame`).

Tactic marks: `decide +kernel` on fixed tables only (the group table and its permutation and
parent tables, the character sum, the two action tables, the label commutations, one per label,
and the pivot inverse); `fin_cases` on the entries of `2 × 2` matrices and on the fourteen labels.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section GoldenField

/-- The golden ratio `φ = (1 + √5)/2` in `ℂ`. -/
noncomputable def goldC : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

theorem goldC_sq : goldC ^ 2 = goldC + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : ((1 + Real.sqrt 5) / 2 : ℝ) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
    linear_combination h5 / 4
  unfold goldC
  rw [← Complex.ofReal_pow, hr, Complex.ofReal_add, Complex.ofReal_one]

theorem star_goldC : star goldC = goldC := Complex.conj_ofReal _

/-- The value `x₁ + x₂ φ` of a pair of integers. -/
noncomputable def zv (x : ℤ × ℤ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * goldC

/-- The product of `ℤ[φ]` on pairs of integers. -/
def gmul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

theorem zv_add (x y : ℤ × ℤ) : zv (x + y) = zv x + zv y := by
  simp only [zv, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem zv_sub (x y : ℤ × ℤ) : zv (x - y) = zv x - zv y := by
  simp only [zv, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

theorem zv_neg (x : ℤ × ℤ) : zv (-x) = -zv x := by
  simp only [zv, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

theorem zv_gmul (x y : ℤ × ℤ) : zv (gmul x y) = zv x * zv y := by
  simp only [zv, gmul, Int.cast_add, Int.cast_mul]
  linear_combination (-(x.2 : ℂ) * (y.2 : ℂ)) * goldC_sq

theorem star_zv (x : ℤ × ℤ) : star (zv x) = zv x := by
  simp only [zv, star_add, star_mul', star_intCast, star_goldC]

/-- `zv` as an additive map. -/
noncomputable def zvHom : ℤ × ℤ →+ ℂ where
  toFun := zv
  map_zero' := by simp [zv]
  map_add' := zv_add

/-- The eighth power in `ℤ[φ]`. -/
def gpow8 (x : ℤ × ℤ) : ℤ × ℤ :=
  gmul (gmul (gmul x x) (gmul x x)) (gmul (gmul x x) (gmul x x))

theorem zv_gpow8 (x : ℤ × ℤ) : zv (gpow8 x) = zv x ^ 8 := by
  simp only [gpow8, zv_gmul]
  ring

end GoldenField

section GoldenGauss

/-- The value `a + b i` of a pair `(a, b)` of elements of `ℤ[φ]`. -/
noncomputable def evC (z : (ℤ × ℤ) × (ℤ × ℤ)) : ℂ := zv z.1 + zv z.2 * Complex.I

/-- The product of `ℤ[φ][i]`. -/
def gaussMul (z w : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (gmul z.1 w.1 - gmul z.2 w.2, gmul z.1 w.2 + gmul z.2 w.1)

/-- The conjugation of `ℤ[φ][i]`. -/
def gaussConj (z : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := (z.1, -z.2)

theorem evC_gaussMul (z w : (ℤ × ℤ) × (ℤ × ℤ)) : evC (gaussMul z w) = evC z * evC w := by
  simp only [evC, gaussMul, zv_sub, zv_add, zv_gmul]
  linear_combination (-(zv z.2) * zv w.2) * Complex.I_sq

theorem star_evC (z : (ℤ × ℤ) × (ℤ × ℤ)) : star (evC z) = zv z.1 - zv z.2 * Complex.I := by
  simp only [evC, star_add, star_mul', star_zv]
  rw [Complex.star_def, Complex.conj_I]
  ring

theorem evC_gaussConj (z : (ℤ × ℤ) × (ℤ × ℤ)) : evC (gaussConj z) = star (evC z) := by
  rw [star_evC]
  simp only [evC, gaussConj, zv_neg]
  ring

/-- `evC` as an additive map. -/
noncomputable def evHom : (ℤ × ℤ) × (ℤ × ℤ) →+ ℂ where
  toFun := evC
  map_zero' := by simp [evC, zv]
  map_add' := fun z w => by
    simp only [evC, Prod.fst_add, Prod.snd_add, zv_add]
    ring

theorem evC_sum_zsmul {ι : Type*} [Fintype ι] (n : ι → ℤ) (z : ι → (ℤ × ℤ) × (ℤ × ℤ)) :
    evC (∑ k, n k • z k) = ∑ k, (n k : ℂ) * evC (z k) := by
  change evHom (∑ k, n k • z k) = ∑ k, (n k : ℂ) * evHom (z k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

theorem evC_two_smul (z : (ℤ × ℤ) × (ℤ × ℤ)) : evC (2 • z) = 2 * evC z := by
  change evHom (2 • z) = 2 * evHom z
  rw [map_nsmul, nsmul_eq_mul]
  norm_num

end GoldenGauss

section Quaternion

/-- The entries `[[a + b i, c + d i], [-c + d i, a - b i]]` of the quaternion
`a + b i + c j + d k` with coordinates in `ℤ[φ]`. -/
def quatZ (q : Fin 4 → ℤ × ℤ) (a b : Fin 2) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ![![(q 0, q 1), (q 2, q 3)], ![(-q 2, q 3), (q 0, -q 1)]] a b

/-- The quaternion product with coordinates in `ℤ[φ]`. -/
def qmul (p q : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  ![gmul (p 0) (q 0) - gmul (p 1) (q 1) - gmul (p 2) (q 2) - gmul (p 3) (q 3),
    gmul (p 0) (q 1) + gmul (p 1) (q 0) + gmul (p 2) (q 3) - gmul (p 3) (q 2),
    gmul (p 0) (q 2) - gmul (p 1) (q 3) + gmul (p 2) (q 0) + gmul (p 3) (q 1),
    gmul (p 0) (q 3) + gmul (p 1) (q 2) - gmul (p 2) (q 1) + gmul (p 3) (q 0)]

/-- The matrix of a product is the product of the matrices. -/
theorem quatZ_mul (p q : Fin 4 → ℤ × ℤ) (a b : Fin 2) :
    ∑ c, evC (quatZ p a c) * evC (quatZ q c b) = evC (quatZ (qmul p q) a b) := by
  fin_cases a <;> fin_cases b <;>
    simp [quatZ, qmul, Fin.sum_univ_two, evC, zv_add, zv_sub, zv_neg, zv_gmul]
  · linear_combination (zv (p 1) * zv (q 1) + zv (p 3) * zv (q 3)) * Complex.I_sq
  · linear_combination (zv (p 1) * zv (q 3) - zv (p 3) * zv (q 1)) * Complex.I_sq
  · linear_combination (zv (p 3) * zv (q 1) - zv (p 1) * zv (q 3)) * Complex.I_sq
  · linear_combination (zv (p 1) * zv (q 1) + zv (p 3) * zv (q 3)) * Complex.I_sq

/-- The Gram identity of a quaternion matrix with real coordinates. -/
theorem quatZ_star_mul (q : Fin 4 → ℤ × ℤ) (a b : Fin 2) :
    ∑ c, star (evC (quatZ q c a)) * evC (quatZ q c b) =
      if a = b then zv (gmul (q 0) (q 0) + gmul (q 1) (q 1) + gmul (q 2) (q 2) +
        gmul (q 3) (q 3)) else 0 := by
  simp only [star_evC]
  fin_cases a <;> fin_cases b <;>
    simp [quatZ, Fin.sum_univ_two, evC, zv_add, zv_neg, zv_gmul]
  · linear_combination (-(zv (q 1) ^ 2 + zv (q 3) ^ 2)) * Complex.I_sq
  · ring
  · ring
  · linear_combination (-(zv (q 1) ^ 2 + zv (q 3) ^ 2)) * Complex.I_sq

theorem quatZ_two_smul (q : Fin 4 → ℤ × ℤ) (a b : Fin 2) :
    quatZ (2 • q) a b = 2 • quatZ q a b := by
  fin_cases a <;> fin_cases b <;> simp [quatZ, smul_neg]

end Quaternion

section IcosahedralGroup

/-- The binary icosahedral group: twice the quaternion coordinates (in `ℤ[φ]`, a pair `(x, y)`
standing for `x + y φ`) of its `120` elements, in the order of the words in the generators
`icoQ 1 = 2 i` and `icoQ 2 = φ + φ⁻¹ i + j`. -/
def icoQ : Fin 120 → Fin 4 → ℤ × ℤ :=
  ![![(2, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0), (0, 0)],
    ![(0, 1), (-1, 1), (1, 0), (0, 0)], ![(-2, 0), (0, 0), (0, 0), (0, 0)],
    ![(1, -1), (0, 1), (0, 0), (1, 0)], ![(1, -1), (0, 1), (0, 0), (-1, 0)],
    ![(-1, 1), (1, 0), (0, 1), (0, 0)], ![(0, 0), (-2, 0), (0, 0), (0, 0)],
    ![(0, -1), (1, -1), (-1, 0), (0, 0)], ![(0, -1), (1, -1), (1, 0), (0, 0)],
    ![(-1, 0), (-1, 1), (0, 0), (0, 1)], ![(-1, 0), (0, 1), (1, -1), (0, 0)],
    ![(-1, 0), (-1, 1), (0, 0), (0, -1)], ![(1, -1), (1, 0), (0, 1), (0, 0)],
    ![(-1, 1), (0, -1), (0, 0), (-1, 0)], ![(-1, 1), (0, -1), (0, 0), (1, 0)],
    ![(1, -1), (-1, 0), (0, -1), (0, 0)], ![(0, -1), (-1, 0), (0, 0), (1, -1)],
    ![(1, -1), (-1, 0), (0, 1), (0, 0)], ![(-1, 0), (1, -1), (0, 0), (0, 1)],
    ![(0, -1), (-1, 0), (0, 0), (-1, 1)], ![(-1, 0), (1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (1, 0), (-1, 0), (-1, 0)], ![(-1, 0), (1, -1), (0, 0), (0, -1)],
    ![(0, -1), (-1, 1), (1, 0), (0, 0)], ![(0, 1), (-1, 1), (-1, 0), (0, 0)],
    ![(1, 0), (1, -1), (0, 0), (0, -1)], ![(1, 0), (0, -1), (-1, 1), (0, 0)],
    ![(1, 0), (1, -1), (0, 0), (0, 1)], ![(-1, 1), (-1, 0), (0, -1), (0, 0)],
    ![(1, 0), (0, -1), (1, -1), (0, 0)], ![(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (1, 0), (-1, 0)], ![(-1, 1), (-1, 0), (0, 1), (0, 0)],
    ![(1, -1), (0, -1), (0, 0), (1, 0)], ![(-1, 0), (0, -1), (1, -1), (0, 0)],
    ![(-1, 0), (-1, 0), (1, 0), (1, 0)], ![(1, -1), (0, 0), (-1, 0), (0, 1)],
    ![(-1, 0), (-1, 0), (-1, 0), (1, 0)], ![(1, -1), (1, 0), (0, -1), (0, 0)],
    ![(1, -1), (0, 0), (-1, 0), (0, -1)], ![(1, -1), (0, -1), (0, 0), (-1, 0)],
    ![(0, 1), (1, 0), (0, 0), (-1, 1)], ![(-1, 1), (1, 0), (0, -1), (0, 0)],
    ![(1, 0), (-1, 1), (0, 0), (0, -1)], ![(0, 1), (1, 0), (0, 0), (1, -1)],
    ![(1, 0), (-1, 0), (1, 0), (-1, 0)], ![(1, 0), (-1, 0), (1, 0), (1, 0)],
    ![(1, 0), (-1, 1), (0, 0), (0, 1)], ![(0, 1), (1, -1), (-1, 0), (0, 0)],
    ![(0, 1), (-1, 0), (0, 0), (1, -1)], ![(1, 0), (-1, 0), (-1, 0), (1, 0)],
    ![(0, 0), (1, -1), (0, -1), (-1, 0)], ![(1, 0), (-1, 0), (-1, 0), (-1, 0)],
    ![(0, 0), (1, -1), (0, 1), (-1, 0)], ![(0, 1), (1, -1), (1, 0), (0, 0)],
    ![(0, 1), (-1, 0), (0, 0), (-1, 1)], ![(0, 0), (0, -1), (-1, 0), (1, -1)],
    ![(-1, 0), (0, -1), (-1, 1), (0, 0)], ![(0, 0), (1, -1), (0, 1), (1, 0)],
    ![(0, 0), (-1, 0), (1, -1), (0, 1)], ![(0, 0), (0, -1), (-1, 0), (-1, 1)],
    ![(0, 0), (-1, 1), (0, -1), (1, 0)], ![(0, 0), (1, -1), (0, -1), (1, 0)],
    ![(0, 0), (-1, 1), (0, -1), (-1, 0)], ![(0, 0), (-1, 0), (1, -1), (0, -1)],
    ![(-1, 0), (0, 1), (-1, 1), (0, 0)], ![(1, 0), (1, 0), (1, 0), (1, 0)],
    ![(1, 0), (1, 0), (-1, 0), (1, 0)], ![(-1, 1), (0, 1), (0, 0), (-1, 0)],
    ![(1, 0), (0, 1), (-1, 1), (0, 0)], ![(1, 0), (1, 0), (-1, 0), (-1, 0)],
    ![(-1, 1), (0, 0), (1, 0), (0, -1)], ![(1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(-1, 1), (0, 0), (1, 0), (0, 1)], ![(-1, 1), (0, 1), (0, 0), (1, 0)],
    ![(1, 0), (0, 1), (1, -1), (0, 0)], ![(0, 1), (0, 0), (-1, 1), (-1, 0)],
    ![(-1, 1), (0, 0), (-1, 0), (0, 1)], ![(1, 0), (0, 0), (0, -1), (1, -1)],
    ![(0, 1), (0, 0), (1, -1), (-1, 0)], ![(-1, 1), (0, 0), (-1, 0), (0, -1)],
    ![(1, -1), (0, 0), (1, 0), (0, -1)], ![(1, 0), (0, 0), (0, 1), (1, -1)],
    ![(0, 1), (0, 0), (1, -1), (1, 0)], ![(1, 0), (0, 0), (0, 1), (-1, 1)],
    ![(0, 1), (0, 0), (-1, 1), (1, 0)], ![(1, -1), (0, 0), (1, 0), (0, 1)],
    ![(1, 0), (0, 0), (0, -1), (-1, 1)], ![(0, -1), (1, 0), (0, 0), (-1, 1)],
    ![(-1, 0), (1, 0), (1, 0), (-1, 0)], ![(0, 0), (-1, 1), (0, 1), (1, 0)],
    ![(-1, 0), (1, 0), (1, 0), (1, 0)], ![(0, -1), (-1, 1), (-1, 0), (0, 0)],
    ![(0, -1), (1, 0), (0, 0), (1, -1)], ![(0, 0), (0, 1), (1, 0), (-1, 1)],
    ![(0, 0), (1, 0), (-1, 1), (0, -1)], ![(0, 0), (0, 1), (1, 0), (1, -1)],
    ![(0, 0), (-1, 1), (0, 1), (-1, 0)], ![(0, 0), (1, 0), (-1, 1), (0, 1)],
    ![(0, 0), (0, 1), (-1, 0), (1, -1)], ![(0, 0), (1, 0), (1, -1), (0, 1)],
    ![(0, 0), (0, 1), (-1, 0), (-1, 1)], ![(0, 0), (1, 0), (1, -1), (0, -1)],
    ![(0, 0), (0, 0), (2, 0), (0, 0)], ![(0, -1), (0, 0), (1, -1), (1, 0)],
    ![(-1, 0), (0, 0), (0, 1), (-1, 1)], ![(0, -1), (0, 0), (-1, 1), (1, 0)],
    ![(-1, 0), (0, 0), (0, -1), (-1, 1)], ![(0, -1), (0, 0), (-1, 1), (-1, 0)],
    ![(-1, 0), (0, 0), (0, -1), (1, -1)], ![(0, -1), (0, 0), (1, -1), (-1, 0)],
    ![(-1, 0), (0, 0), (0, 1), (1, -1)], ![(0, 0), (0, 0), (0, 0), (2, 0)],
    ![(0, 0), (0, 0), (0, 0), (-2, 0)], ![(0, 0), (0, -1), (1, 0), (-1, 1)],
    ![(0, 0), (-1, 0), (-1, 1), (0, -1)], ![(0, 0), (0, -1), (1, 0), (1, -1)],
    ![(0, 0), (-1, 0), (-1, 1), (0, 1)], ![(0, 0), (0, 0), (-2, 0), (0, 0)]]

/-- Right multiplication by `s = icoQ 1 / 2` (fixed table). -/
def rightS : Fin 120 → Fin 120 :=
  ![1, 3, 5, 7, 9, 8, 12, 0, 15, 14, 18, 20, 16, 23, 25, 2, 28, 30, 26, 33, 27, 36, 38, 29, 41, 4,
    43, 45, 6, 48, 42, 51, 53, 44, 55, 56, 46, 59, 47, 19, 63, 49, 66, 10, 39, 11, 71, 73, 13, 75,
    76, 67, 78, 68, 81, 69, 70, 84, 50, 72, 85, 86, 87, 74, 37, 88, 17, 90, 92, 93, 94, 21, 64,
    22, 98, 24, 89, 100, 91, 101, 102, 62, 52, 103, 95, 96, 97, 54, 99, 58, 31, 82, 32, 34, 35,
    109, 110, 111, 40, 112, 105, 106, 107, 108, 114, 115, 116, 117, 118, 57, 60, 61, 65, 104, 119,
    77, 79, 80, 83, 113]

/-- The inverse permutation of `rightS` (fixed table). -/
def rightSInv : Fin 120 → Fin 120 :=
  ![7, 0, 15, 1, 25, 2, 28, 3, 5, 4, 43, 45, 6, 48, 9, 8, 12, 66, 10, 39, 11, 71, 73, 13, 75, 14,
    18, 20, 16, 23, 17, 90, 92, 19, 93, 94, 21, 64, 22, 44, 98, 24, 30, 26, 33, 27, 36, 38, 29,
    41, 58, 31, 82, 32, 87, 34, 35, 109, 89, 37, 110, 111, 81, 40, 72, 112, 42, 51, 53, 55, 56,
    46, 59, 47, 63, 49, 50, 115, 52, 116, 117, 54, 91, 118, 57, 60, 61, 62, 65, 76, 67, 78, 68,
    69, 70, 84, 85, 86, 74, 88, 77, 79, 80, 83, 113, 100, 101, 102, 103, 95, 96, 97, 99, 119, 104,
    105, 106, 107, 108, 114]

/-- Right multiplication by `t = icoQ 2 / 2` (fixed table). -/
def rightT : Fin 120 → Fin 120 :=
  ![2, 4, 6, 8, 10, 11, 13, 14, 16, 17, 19, 21, 22, 24, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40, 3,
    42, 44, 46, 47, 49, 50, 52, 23, 54, 7, 57, 58, 60, 61, 62, 64, 65, 67, 68, 69, 70, 72, 33, 74,
    0, 77, 56, 79, 80, 82, 83, 55, 53, 41, 18, 15, 30, 78, 51, 43, 81, 89, 91, 48, 1, 95, 76, 96,
    97, 59, 99, 75, 73, 28, 25, 45, 71, 12, 98, 86, 104, 85, 36, 84, 105, 94, 106, 107, 108, 93,
    92, 5, 66, 90, 87, 102, 113, 101, 100, 112, 38, 9, 20, 63, 111, 119, 110, 109, 118, 103, 117,
    114, 116, 115, 88]

/-- The inverse permutation of `rightT` (fixed table). -/
def rightTInv : Fin 120 → Fin 120 :=
  ![49, 69, 0, 24, 1, 96, 2, 34, 3, 106, 4, 5, 82, 6, 7, 60, 8, 9, 59, 10, 107, 11, 12, 32, 13,
    79, 14, 15, 78, 16, 61, 17, 18, 47, 19, 20, 87, 21, 105, 22, 23, 58, 25, 64, 26, 80, 27, 28,
    68, 29, 30, 63, 31, 57, 33, 56, 51, 35, 36, 74, 37, 38, 39, 108, 40, 41, 97, 42, 43, 44, 45,
    81, 46, 77, 48, 76, 71, 50, 62, 52, 53, 65, 54, 55, 88, 86, 84, 99, 119, 66, 98, 67, 95, 94,
    90, 70, 72, 73, 83, 75, 103, 102, 100, 114, 85, 89, 91, 92, 93, 112, 111, 109, 104, 101, 116,
    118, 117, 115, 113, 110]

/-- The parent of an element in the tree of words (fixed table). -/
def icoParent : Fin 120 → Fin 120 :=
  ![0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15,
    16, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 24, 25, 26, 26, 27, 27, 28, 29, 29, 30,
    31, 31, 32, 33, 34, 35, 35, 36, 37, 37, 38, 39, 40, 40, 41, 42, 42, 43, 44, 45, 46, 46, 47,
    48, 49, 50, 50, 52, 52, 53, 54, 54, 55, 57, 60, 61, 62, 65, 66, 67, 67, 68, 69, 70, 70, 72,
    73, 74, 75, 77, 79, 80, 83, 85, 89, 91, 92, 93, 95, 96, 97, 99, 101, 104, 105, 106, 107, 108,
    110]

/-- The last letter (`1` for `s`, `2` for `t`) of the word of an element (fixed table). -/
def icoLastLetter : Fin 120 → Fin 120 :=
  ![1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1,
    2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2,
    2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1,
    1, 1, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2]

/-- The table of right multiplication by `s` (fixed table, `decide +kernel`). -/
theorem icoQ_rightS : ∀ i : Fin 120, qmul (icoQ i) (icoQ 1) = 2 • icoQ (rightS i) := by
  decide +kernel

/-- The table of right multiplication by `t` (fixed table, `decide +kernel`). -/
theorem icoQ_rightT : ∀ i : Fin 120, qmul (icoQ i) (icoQ 2) = 2 • icoQ (rightT i) := by
  decide +kernel

/-- The inverse tables (fixed tables, `decide +kernel`). -/
theorem right_inverse_tables : ∀ i : Fin 120, rightSInv (rightS i) = i ∧ rightS (rightSInv i) = i ∧
    rightTInv (rightT i) = i ∧ rightT (rightTInv i) = i := by
  decide +kernel

/-- Every element other than the unit is its parent times a generator (fixed table,
`decide +kernel`). -/
theorem icoQ_tree : ∀ i : Fin 120, i ≠ 0 → (icoParent i).val < i.val ∧
    (icoLastLetter i = 1 ∨ icoLastLetter i = 2) ∧
    qmul (icoQ (icoParent i)) (icoQ (icoLastLetter i)) = 2 • icoQ i := by
  decide +kernel

/-- Every element has norm one (fixed table, `decide +kernel`). -/
theorem icoQ_norm : ∀ i : Fin 120, gmul (icoQ i 0) (icoQ i 0) + gmul (icoQ i 1) (icoQ i 1) +
    gmul (icoQ i 2) (icoQ i 2) + gmul (icoQ i 3) (icoQ i 3) = (4, 0) := by
  decide +kernel

/-- The character sum `Σ_g (2 Re g)^8 = 1680 = 14 · 120` (fixed table, `decide +kernel`). -/
theorem icoQ_char : ∑ i : Fin 120, gpow8 (icoQ i 0) = (1680, 0) := by
  decide +kernel

/-- Right multiplication by `s` as a permutation. -/
def rightSEquiv : Fin 120 ≃ Fin 120 where
  toFun := rightS
  invFun := rightSInv
  left_inv := fun i => (right_inverse_tables i).1
  right_inv := fun i => (right_inverse_tables i).2.1

/-- Right multiplication by `t` as a permutation. -/
def rightTEquiv : Fin 120 ≃ Fin 120 where
  toFun := rightT
  invFun := rightTInv
  left_inv := fun i => (right_inverse_tables i).2.2.1
  right_inv := fun i => (right_inverse_tables i).2.2.2

/-- The unitary of a group element. -/
noncomputable def icoMat (i : Fin 120) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun a b => (2 : ℂ)⁻¹ * evC (quatZ (icoQ i) a b)

theorem icoMat_mul_of {i j k : Fin 120} (h : qmul (icoQ i) (icoQ j) = 2 • icoQ k) :
    icoMat i * icoMat j = icoMat k := by
  ext a b
  have e := quatZ_mul (icoQ i) (icoQ j) a b
  rw [h, quatZ_two_smul, evC_two_smul] at e
  simp only [icoMat, mul_apply, of_apply]
  calc ∑ c, (2 : ℂ)⁻¹ * evC (quatZ (icoQ i) a c) * ((2 : ℂ)⁻¹ * evC (quatZ (icoQ j) c b)) =
        (4 : ℂ)⁻¹ * ∑ c, evC (quatZ (icoQ i) a c) * evC (quatZ (icoQ j) c b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = (2 : ℂ)⁻¹ * evC (quatZ (icoQ k) a b) := by
        rw [e]
        ring

theorem icoMat_unitary (i : Fin 120) : (icoMat i)ᴴ * icoMat i = 1 := by
  ext a b
  have e := quatZ_star_mul (icoQ i) a b
  rw [icoQ_norm i] at e
  simp only [icoMat, mul_apply, conjTranspose_apply, of_apply, star_mul', star_inv₀, star_ofNat]
  calc ∑ c, (2 : ℂ)⁻¹ * star (evC (quatZ (icoQ i) c a)) * ((2 : ℂ)⁻¹ * evC (quatZ (icoQ i) c b)) =
        (4 : ℂ)⁻¹ * ∑ c, star (evC (quatZ (icoQ i) c a)) * evC (quatZ (icoQ i) c b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
        rw [e, one_apply]
        split_ifs <;> simp [zv]

theorem icoQ_zero : icoQ 0 = ![(2, 0), (0, 0), (0, 0), (0, 0)] := rfl

theorem icoMat_zero : icoMat 0 = 1 := by
  ext a b
  simp only [icoMat, of_apply, icoQ_zero]
  fin_cases a <;> fin_cases b <;> simp [quatZ, evC, zv]

theorem trace_icoMat (i : Fin 120) : trace (icoMat i) = zv (icoQ i 0) := by
  simp only [Matrix.trace, Matrix.diag, icoMat, of_apply, Fin.sum_univ_two, quatZ]
  simp [evC, zv_neg]
  ring

end IcosahedralGroup

section SiteAction

theorem secondAct_conjTranspose {α β : Type*} (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    (secondAct U V)ᴴ = secondAct Uᴴ Vᴴ := by
  ext s t
  simp only [secondAct, conjTranspose_apply, of_apply, star_mul', star_star]

theorem secondAct_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    secondAct (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext ⟨a, a', y, y'⟩ ⟨b, b', u, u'⟩
  simp only [secondAct, of_apply, one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> by_cases h3 : y = u <;>
    by_cases h4 : y' = u' <;> simp [h1, h2, h3, h4]

theorem secondAct_unitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {U : Matrix α α ℂ} {V : Matrix β β ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (secondAct U V)ᴴ * secondAct U V = 1 := by
  rw [secondAct_conjTranspose, ← secondAct_mul, hU, hV, secondAct_one]

theorem trace_secondAct (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (secondAct U V) = trace U * trace U * star (trace V) * trace V := by
  simp only [Matrix.trace, Matrix.diag, secondAct, of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, star_add]
  ring

/-- The second-level action `g ⊗ g ⊗ conj g ⊗ g` of a group element on the sixteen site points. -/
noncomputable def icoAct (i : Fin 120) : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ :=
  secondAct (icoMat i) (icoMat i)

theorem icoAct_unitary (i : Fin 120) : (icoAct i)ᴴ * icoAct i = 1 :=
  secondAct_unitary (icoMat_unitary i) (icoMat_unitary i)

theorem icoAct_mul_of {i j k : Fin 120} (h : qmul (icoQ i) (icoQ j) = 2 • icoQ k) :
    icoAct i * icoAct j = icoAct k := by
  rw [icoAct, icoAct, ← secondAct_mul, icoMat_mul_of h]
  rfl

theorem icoAct_zero : icoAct 0 = 1 := by
  rw [icoAct, icoMat_zero, secondAct_one]

theorem trace_icoAct (i : Fin 120) : star (trace (icoAct i)) * trace (icoAct i) =
    zv (icoQ i 0) ^ 8 := by
  rw [icoAct, trace_secondAct, trace_icoMat]
  simp only [star_mul', star_zv]
  ring

theorem conj_eq_of_commute {n : Type*} [Fintype n] [DecidableEq n] {A Y : Matrix n n ℂ}
    (hA : Aᴴ * A = 1) (h : Y * A = A * Y) : Aᴴ * Y * A = Y := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hA, Matrix.one_mul]

theorem commute_of_conj_eq {n : Type*} [Fintype n] [DecidableEq n] {A Y : Matrix n n ℂ}
    (hA : Aᴴ * A = 1) (h : Aᴴ * Y * A = Y) : Y * A = A * Y := by
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  calc Y * A = A * Aᴴ * Y * A := by rw [hA', Matrix.one_mul]
    _ = A * (Aᴴ * Y * A) := by simp only [Matrix.mul_assoc]
    _ = A * Y := by rw [h]

end SiteAction

section Commutant

/-- The commutant of the site actions of the two generators `s` and `t`. -/
noncomputable def icoCommutant :
    Submodule ℂ (Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ) where
  carrier := {Y | Y * icoAct 1 = icoAct 1 * Y ∧ Y * icoAct 2 = icoAct 2 * Y}
  add_mem' := by
    rintro Y Z ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [Matrix.add_mul, Matrix.mul_add, h1, h3],
      by rw [Matrix.add_mul, Matrix.mul_add, h2, h4]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c Y ⟨h1, h2⟩
    exact ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, h1],
      by rw [Matrix.smul_mul, Matrix.mul_smul, h2]⟩

/-- The average over the binary icosahedral group of the site conjugations. -/
noncomputable def icoTwirl : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ →ₗ[ℂ]
    Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ :=
  ∑ i : Fin 120, (120 : ℂ)⁻¹ •
    ((LinearMap.mulLeft ℂ (icoAct i)ᴴ).comp (LinearMap.mulRight ℂ (icoAct i)))

theorem icoTwirl_apply (X : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ) :
    icoTwirl X = ∑ i : Fin 120, (120 : ℂ)⁻¹ • ((icoAct i)ᴴ * X * icoAct i) := by
  simp only [icoTwirl, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_assoc]

theorem icoTwirl_conj (j : Fin 120) (e : Fin 120 ≃ Fin 120)
    (he : ∀ i, qmul (icoQ i) (icoQ j) = 2 • icoQ (e i))
    (X : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ) :
    (icoAct j)ᴴ * icoTwirl X * icoAct j = icoTwirl X := by
  rw [icoTwirl_apply, Matrix.mul_sum, Matrix.sum_mul]
  have h : ∀ i, (icoAct j)ᴴ * ((120 : ℂ)⁻¹ • ((icoAct i)ᴴ * X * icoAct i)) * icoAct j =
      (120 : ℂ)⁻¹ • ((icoAct (e i))ᴴ * X * icoAct (e i)) := by
    intro i
    rw [← icoAct_mul_of (he i), conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  simp only [h]
  exact Equiv.sum_comp e (fun i => (120 : ℂ)⁻¹ • ((icoAct i)ᴴ * X * icoAct i))

theorem icoTwirl_mem (X : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ) :
    icoTwirl X ∈ icoCommutant :=
  ⟨commute_of_conj_eq (icoAct_unitary 1) (icoTwirl_conj 1 rightSEquiv icoQ_rightS X),
    commute_of_conj_eq (icoAct_unitary 2) (icoTwirl_conj 2 rightTEquiv icoQ_rightT X)⟩

theorem icoAct_fixed {Y : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ}
    (hY : Y ∈ icoCommutant) (i : Fin 120) : (icoAct i)ᴴ * Y * icoAct i = Y := by
  have key : ∀ n : ℕ, ∀ i : Fin 120, i.val = n → (icoAct i)ᴴ * Y * icoAct i = Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_cases h0 : i = 0
      · subst h0
        rw [icoAct_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      · obtain ⟨hlt, hstep, hmul⟩ := icoQ_tree i h0
        have hp := ih (icoParent i).val (hi ▸ hlt) (icoParent i) rfl
        have hg : Y * icoAct (icoLastLetter i) = icoAct (icoLastLetter i) * Y := by
          rcases hstep with h | h <;> rw [h]
          exacts [hY.1, hY.2]
        rw [← icoAct_mul_of hmul, conjTranspose_mul]
        calc (icoAct (icoLastLetter i))ᴴ * (icoAct (icoParent i))ᴴ * Y *
              (icoAct (icoParent i) * icoAct (icoLastLetter i)) =
            (icoAct (icoLastLetter i))ᴴ * ((icoAct (icoParent i))ᴴ * Y * icoAct (icoParent i)) *
              icoAct (icoLastLetter i) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hp]; exact conj_eq_of_commute (icoAct_unitary _) hg
  exact key i.val i rfl

theorem icoTwirl_fixed {Y : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ}
    (hY : Y ∈ icoCommutant) : icoTwirl Y = Y := by
  rw [icoTwirl_apply]
  simp only [icoAct_fixed hY, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- The group average is a projection onto the commutant of the two generators. -/
theorem icoTwirl_isProj : LinearMap.IsProj icoCommutant icoTwirl :=
  ⟨icoTwirl_mem, fun _ hY => icoTwirl_fixed hY⟩

/-- The trace of a conjugation `X ↦ Aᴴ X A` is `|tr A|²`. -/
theorem trace_conjMap {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    LinearMap.trace ℂ (Matrix n n ℂ) ((LinearMap.mulLeft ℂ Aᴴ).comp (LinearMap.mulRight ℂ A)) =
      star (trace A) * trace A := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ n n)]
  simp only [trace, diag, stdBasis, LinearMap.toMatrix_apply, Module.Basis.map_repr,
    Module.Basis.map_apply, Module.Basis.coe_reindex, Function.comp_apply,
    Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, Pi.basisFun_apply, coe_ofLinearEquiv,
    LinearMap.coe_comp, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    LinearEquiv.trans_apply, coe_ofLinearEquiv_symm, Module.Basis.repr_reindex,
    Finsupp.mapDomain_equiv_apply, Pi.basis_repr, Pi.basisFun_repr, of_symm_apply, mul_apply,
    conjTranspose_apply, RCLike.star_def, of_apply, Pi.single_apply, ite_apply, Pi.zero_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const_zero, mul_ite, mul_zero, Fintype.sum_prod_type, star_sum,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The trace of the group average: the character law `(1/120) Σ_g χ(g)^8 = 14`. -/
theorem trace_icoTwirl : LinearMap.trace ℂ _ icoTwirl = 14 := by
  rw [icoTwirl, map_sum]
  simp only [map_smul, trace_conjMap, trace_icoAct, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hs : ∑ i : Fin 120, zv (icoQ i 0) ^ 8 = 1680 := by
    simp only [← zv_gpow8]
    change ∑ i : Fin 120, zvHom (gpow8 (icoQ i 0)) = 1680
    rw [← map_sum, icoQ_char]
    simp [zvHom, zv]
  rw [hs]
  norm_num

/-- The commutant of the two generators has dimension `14`. -/
theorem finrank_icoCommutant : Module.finrank ℂ icoCommutant = 14 := by
  have h := icoTwirl_isProj.trace
  rw [trace_icoTwirl] at h
  exact_mod_cast h.symm

end Commutant

section Labels

/-- The site point of an index of the tables, inverse to `pointIndex`. -/
def pointInv (k : Fin 16) : Fin 2 × SitePoint :=
  (⟨k.val / 4 % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨k.val / 8 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨k.val / 2 % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩)

/-- `pointInv` inverts `pointIndex` (sixteen points, `decide`). -/
theorem pointInv_index : ∀ σ : Fin 2 × SitePoint, pointInv (pointIndex σ) = σ := by
  decide

/-- `pointIndex` inverts `pointInv` (sixteen indices, `decide`). -/
theorem pointIndex_inv : ∀ k : Fin 16, pointIndex (pointInv k) = k := by
  decide

/-- The site points and the indices of the tables. -/
def pointEquiv : (Fin 2 × SitePoint) ≃ Fin 16 where
  toFun := pointIndex
  invFun := pointInv
  left_inv := pointInv_index
  right_inv := pointIndex_inv

/-- The label `l` as a complex matrix on the site points. -/
noncomputable def labelSite (l : Fin 14) : Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ :=
  of fun σ τ => (basisAt l σ τ : ℂ)

/-- The entries of `16 (g ⊗ g ⊗ conj g ⊗ g)` in `ℤ[φ][i]` for the quaternion `g = q / 2`. -/
def siteZ (q : Fin 4 → ℤ × ℤ) (σ τ : Fin 2 × SitePoint) : (ℤ × ℤ) × (ℤ × ℤ) :=
  gaussMul (gaussMul (gaussMul (quatZ q σ.1 τ.1) (quatZ q σ.2.1 τ.2.1))
      (gaussConj (quatZ q σ.2.2.1 τ.2.2.1)))
    (quatZ q σ.2.2.2 τ.2.2.2)

theorem icoAct_apply (i : Fin 120) (σ τ : Fin 2 × SitePoint) :
    icoAct i σ τ = (16 : ℂ)⁻¹ * evC (siteZ (icoQ i) σ τ) := by
  simp only [icoAct, secondAct, icoMat, of_apply, siteZ, evC_gaussMul, evC_gaussConj, star_mul',
    star_inv₀, star_ofNat]
  ring

/-- The action table of `s` in the index of `pointIndex` (fixed table). -/
def tabS : Fin 16 → Fin 16 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![![((-16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((-16, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((16, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((-16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((-16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((16, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((-16, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((-16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((-16, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((16, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((16, 0), (0, 0)),
      ((0, 0), (0, 0))],
    ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)),
      ((-16, 0), (0, 0))]]

/-- The action table of `t` in the index of `pointIndex` (fixed table). -/
def tabT : Fin 16 → Fin 16 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![![((-3, 6), (6, 0)), ((0, 3), (-3, 3)), ((4, -1), (3, 1)), ((-1, 2), (2, 0)),
      ((0, 3), (-3, 3)), ((3, 0), (0, 0)), ((-1, 2), (2, 0)), ((0, 1), (-1, 1)),
      ((0, 3), (-3, 3)), ((3, 0), (0, 0)), ((-1, 2), (2, 0)), ((0, 1), (-1, 1)), ((3, 0), (0, 0)),
      ((0, 1), (1, -1)), ((0, 1), (-1, 1)), ((1, 0), (0, 0))],
    ![((0, -3), (3, -3)), ((9, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, 3), (-3, 3)),
      ((-3, 0), (0, 0)), ((0, 3), (3, -3)), ((0, -1), (1, -1)), ((3, 0), (0, 0)),
      ((-3, 0), (0, 0)), ((0, 3), (3, -3)), ((0, -1), (1, -1)), ((3, 0), (0, 0)),
      ((0, -1), (-1, 1)), ((-1, 2), (-2, 0)), ((-1, 0), (0, 0)), ((0, 1), (1, -1))],
    ![((-4, 1), (-3, -1)), ((1, -2), (-2, 0)), ((1, 0), (-4, 8)), ((4, -1), (3, 1)),
      ((1, -2), (-2, 0)), ((0, -1), (1, -1)), ((4, -1), (3, 1)), ((-1, 2), (2, 0)),
      ((1, -2), (-2, 0)), ((0, -1), (1, -1)), ((4, -1), (3, 1)), ((-1, 2), (2, 0)),
      ((0, -1), (1, -1)), ((-1, 0), (0, 0)), ((-1, 2), (2, 0)), ((0, 1), (-1, 1))],
    ![((-1, 2), (2, 0)), ((0, -3), (3, -3)), ((-4, 1), (-3, -1)), ((-3, 6), (6, 0)),
      ((0, 1), (-1, 1)), ((-3, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, 3), (-3, 3)),
      ((0, 1), (-1, 1)), ((-3, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, 3), (-3, 3)),
      ((1, 0), (0, 0)), ((0, -1), (-1, 1)), ((0, -1), (1, -1)), ((3, 0), (0, 0))],
    ![((0, -3), (3, -3)), ((-3, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, -1), (1, -1)),
      ((9, 0), (0, 0)), ((0, 3), (3, -3)), ((0, 3), (-3, 3)), ((3, 0), (0, 0)), ((-3, 0), (0, 0)),
      ((0, -1), (-1, 1)), ((0, -1), (1, -1)), ((-1, 0), (0, 0)), ((0, 3), (3, -3)),
      ((-1, 2), (-2, 0)), ((3, 0), (0, 0)), ((0, 1), (1, -1))],
    ![((3, 0), (0, 0)), ((0, -3), (-3, 3)), ((0, 1), (-1, 1)), ((-3, 0), (0, 0)),
      ((0, -3), (-3, 3)), ((-3, 6), (-6, 0)), ((-3, 0), (0, 0)), ((0, 3), (3, -3)),
      ((0, 1), (1, -1)), ((1, -2), (2, 0)), ((1, 0), (0, 0)), ((0, -1), (-1, 1)),
      ((1, -2), (2, 0)), ((4, -1), (-3, -1)), ((0, -1), (-1, 1)), ((-1, 2), (-2, 0))],
    ![((-1, 2), (2, 0)), ((0, 1), (-1, 1)), ((-4, 1), (-3, -1)), ((1, -2), (-2, 0)),
      ((0, -3), (3, -3)), ((-3, 0), (0, 0)), ((-3, 6), (6, 0)), ((0, 3), (-3, 3)),
      ((0, 1), (-1, 1)), ((1, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, -1), (1, -1)),
      ((-3, 0), (0, 0)), ((0, -1), (-1, 1)), ((0, 3), (-3, 3)), ((3, 0), (0, 0))],
    ![((0, -1), (1, -1)), ((3, 0), (0, 0)), ((-1, 2), (2, 0)), ((0, -3), (3, -3)),
      ((3, 0), (0, 0)), ((0, -3), (-3, 3)), ((0, -3), (3, -3)), ((9, 0), (0, 0)),
      ((-1, 0), (0, 0)), ((0, 1), (1, -1)), ((0, 1), (-1, 1)), ((-3, 0), (0, 0)),
      ((0, 1), (1, -1)), ((1, -2), (2, 0)), ((-3, 0), (0, 0)), ((0, 3), (3, -3))],
    ![((0, -3), (3, -3)), ((-3, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, -1), (1, -1)),
      ((-3, 0), (0, 0)), ((0, -1), (-1, 1)), ((0, -1), (1, -1)), ((-1, 0), (0, 0)),
      ((9, 0), (0, 0)), ((0, 3), (3, -3)), ((0, 3), (-3, 3)), ((3, 0), (0, 0)), ((0, 3), (3, -3)),
      ((-1, 2), (-2, 0)), ((3, 0), (0, 0)), ((0, 1), (1, -1))],
    ![((3, 0), (0, 0)), ((0, -3), (-3, 3)), ((0, 1), (-1, 1)), ((-3, 0), (0, 0)),
      ((0, 1), (1, -1)), ((1, -2), (2, 0)), ((1, 0), (0, 0)), ((0, -1), (-1, 1)),
      ((0, -3), (-3, 3)), ((-3, 6), (-6, 0)), ((-3, 0), (0, 0)), ((0, 3), (3, -3)),
      ((1, -2), (2, 0)), ((4, -1), (-3, -1)), ((0, -1), (-1, 1)), ((-1, 2), (-2, 0))],
    ![((-1, 2), (2, 0)), ((0, 1), (-1, 1)), ((-4, 1), (-3, -1)), ((1, -2), (-2, 0)),
      ((0, 1), (-1, 1)), ((1, 0), (0, 0)), ((1, -2), (-2, 0)), ((0, -1), (1, -1)),
      ((0, -3), (3, -3)), ((-3, 0), (0, 0)), ((-3, 6), (6, 0)), ((0, 3), (-3, 3)),
      ((-3, 0), (0, 0)), ((0, -1), (-1, 1)), ((0, 3), (-3, 3)), ((3, 0), (0, 0))],
    ![((0, -1), (1, -1)), ((3, 0), (0, 0)), ((-1, 2), (2, 0)), ((0, -3), (3, -3)),
      ((-1, 0), (0, 0)), ((0, 1), (1, -1)), ((0, 1), (-1, 1)), ((-3, 0), (0, 0)),
      ((3, 0), (0, 0)), ((0, -3), (-3, 3)), ((0, -3), (3, -3)), ((9, 0), (0, 0)),
      ((0, 1), (1, -1)), ((1, -2), (2, 0)), ((-3, 0), (0, 0)), ((0, 3), (3, -3))],
    ![((3, 0), (0, 0)), ((0, 1), (1, -1)), ((0, 1), (-1, 1)), ((1, 0), (0, 0)),
      ((0, -3), (-3, 3)), ((1, -2), (2, 0)), ((-3, 0), (0, 0)), ((0, -1), (-1, 1)),
      ((0, -3), (-3, 3)), ((1, -2), (2, 0)), ((-3, 0), (0, 0)), ((0, -1), (-1, 1)),
      ((-3, 6), (-6, 0)), ((4, -1), (-3, -1)), ((0, 3), (3, -3)), ((-1, 2), (-2, 0))],
    ![((0, -1), (-1, 1)), ((-1, 2), (-2, 0)), ((-1, 0), (0, 0)), ((0, 1), (1, -1)),
      ((-1, 2), (-2, 0)), ((-4, 1), (3, 1)), ((0, 1), (1, -1)), ((1, -2), (2, 0)),
      ((-1, 2), (-2, 0)), ((-4, 1), (3, 1)), ((0, 1), (1, -1)), ((1, -2), (2, 0)),
      ((-4, 1), (3, 1)), ((1, 0), (4, -8)), ((1, -2), (2, 0)), ((4, -1), (-3, -1))],
    ![((0, -1), (1, -1)), ((-1, 0), (0, 0)), ((-1, 2), (2, 0)), ((0, 1), (-1, 1)),
      ((3, 0), (0, 0)), ((0, 1), (1, -1)), ((0, -3), (3, -3)), ((-3, 0), (0, 0)),
      ((3, 0), (0, 0)), ((0, 1), (1, -1)), ((0, -3), (3, -3)), ((-3, 0), (0, 0)),
      ((0, -3), (-3, 3)), ((1, -2), (2, 0)), ((9, 0), (0, 0)), ((0, 3), (3, -3))],
    ![((1, 0), (0, 0)), ((0, -1), (-1, 1)), ((0, -1), (1, -1)), ((3, 0), (0, 0)),
      ((0, -1), (-1, 1)), ((-1, 2), (-2, 0)), ((3, 0), (0, 0)), ((0, -3), (-3, 3)),
      ((0, -1), (-1, 1)), ((-1, 2), (-2, 0)), ((3, 0), (0, 0)), ((0, -3), (-3, 3)),
      ((-1, 2), (-2, 0)), ((-4, 1), (3, 1)), ((0, -3), (-3, 3)), ((-3, 6), (-6, 0))]]

/-- `tabS` is the action of `s` (fixed table, `decide +kernel`). -/
theorem tabS_eq : ∀ σ τ : Fin 2 × SitePoint,
    tabS (pointIndex σ) (pointIndex τ) = siteZ (icoQ 1) σ τ := by
  decide +kernel

/-- `tabT` is the action of `t` (fixed table, `decide +kernel`). -/
theorem tabT_eq : ∀ σ τ : Fin 2 × SitePoint,
    tabT (pointIndex σ) (pointIndex τ) = siteZ (icoQ 2) σ τ := by
  decide +kernel

theorem labelSite_comm (l : Fin 14) {i : Fin 120} {tab : Fin 16 → Fin 16 → (ℤ × ℤ) × (ℤ × ℤ)}
    (htab : ∀ σ τ, tab (pointIndex σ) (pointIndex τ) = siteZ (icoQ i) σ τ)
    (hc : ∀ r c : Fin 16, ∑ k, basisP l r k • tab k c = ∑ k, basisP l k c • tab r k) :
    labelSite l * icoAct i = icoAct i * labelSite l := by
  ext σ τ
  rw [mul_apply, mul_apply]
  have hL : ∀ κ, labelSite l σ κ * icoAct i κ τ = (16 : ℂ)⁻¹ *
      ((basisP l (pointIndex σ) (pointIndex κ) : ℂ) * evC (tab (pointIndex κ) (pointIndex τ))) := by
    intro κ
    rw [labelSite, of_apply, basisAt, icoAct_apply, ← htab]
    ring
  have hR : ∀ κ, icoAct i σ κ * labelSite l κ τ = (16 : ℂ)⁻¹ *
      ((basisP l (pointIndex κ) (pointIndex τ) : ℂ) * evC (tab (pointIndex σ) (pointIndex κ))) := by
    intro κ
    rw [labelSite, of_apply, basisAt, icoAct_apply, ← htab]
    ring
  simp only [hL, hR, ← Finset.mul_sum]
  congr 1
  have h1 := congrArg evC (hc (pointIndex σ) (pointIndex τ))
  rw [evC_sum_zsmul, evC_sum_zsmul] at h1
  calc ∑ κ, (basisP l (pointIndex σ) (pointIndex κ) : ℂ) * evC (tab (pointIndex κ) (pointIndex τ))
        = ∑ k, (basisP l (pointIndex σ) k : ℂ) * evC (tab k (pointIndex τ)) :=
          Equiv.sum_comp pointEquiv
            (fun k => (basisP l (pointIndex σ) k : ℂ) * evC (tab k (pointIndex τ)))
      _ = ∑ k, (basisP l k (pointIndex τ) : ℂ) * evC (tab (pointIndex σ) k) := h1
      _ = ∑ κ, (basisP l (pointIndex κ) (pointIndex τ) : ℂ) *
            evC (tab (pointIndex σ) (pointIndex κ)) :=
          (Equiv.sum_comp pointEquiv
            (fun k => (basisP l k (pointIndex τ) : ℂ) * evC (tab (pointIndex σ) k))).symm

/-- Label 0 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_0 : ∀ r c : Fin 16,
    (∑ k, basisP 0 r k • tabS k c = ∑ k, basisP 0 k c • tabS r k) ∧
      (∑ k, basisP 0 r k • tabT k c = ∑ k, basisP 0 k c • tabT r k) := by
  decide +kernel

/-- Label 1 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_1 : ∀ r c : Fin 16,
    (∑ k, basisP 1 r k • tabS k c = ∑ k, basisP 1 k c • tabS r k) ∧
      (∑ k, basisP 1 r k • tabT k c = ∑ k, basisP 1 k c • tabT r k) := by
  decide +kernel

/-- Label 2 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_2 : ∀ r c : Fin 16,
    (∑ k, basisP 2 r k • tabS k c = ∑ k, basisP 2 k c • tabS r k) ∧
      (∑ k, basisP 2 r k • tabT k c = ∑ k, basisP 2 k c • tabT r k) := by
  decide +kernel

/-- Label 3 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_3 : ∀ r c : Fin 16,
    (∑ k, basisP 3 r k • tabS k c = ∑ k, basisP 3 k c • tabS r k) ∧
      (∑ k, basisP 3 r k • tabT k c = ∑ k, basisP 3 k c • tabT r k) := by
  decide +kernel

/-- Label 4 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_4 : ∀ r c : Fin 16,
    (∑ k, basisP 4 r k • tabS k c = ∑ k, basisP 4 k c • tabS r k) ∧
      (∑ k, basisP 4 r k • tabT k c = ∑ k, basisP 4 k c • tabT r k) := by
  decide +kernel

/-- Label 5 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_5 : ∀ r c : Fin 16,
    (∑ k, basisP 5 r k • tabS k c = ∑ k, basisP 5 k c • tabS r k) ∧
      (∑ k, basisP 5 r k • tabT k c = ∑ k, basisP 5 k c • tabT r k) := by
  decide +kernel

/-- Label 6 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_6 : ∀ r c : Fin 16,
    (∑ k, basisP 6 r k • tabS k c = ∑ k, basisP 6 k c • tabS r k) ∧
      (∑ k, basisP 6 r k • tabT k c = ∑ k, basisP 6 k c • tabT r k) := by
  decide +kernel

/-- Label 7 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_7 : ∀ r c : Fin 16,
    (∑ k, basisP 7 r k • tabS k c = ∑ k, basisP 7 k c • tabS r k) ∧
      (∑ k, basisP 7 r k • tabT k c = ∑ k, basisP 7 k c • tabT r k) := by
  decide +kernel

/-- Label 8 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_8 : ∀ r c : Fin 16,
    (∑ k, basisP 8 r k • tabS k c = ∑ k, basisP 8 k c • tabS r k) ∧
      (∑ k, basisP 8 r k • tabT k c = ∑ k, basisP 8 k c • tabT r k) := by
  decide +kernel

/-- Label 9 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_9 : ∀ r c : Fin 16,
    (∑ k, basisP 9 r k • tabS k c = ∑ k, basisP 9 k c • tabS r k) ∧
      (∑ k, basisP 9 r k • tabT k c = ∑ k, basisP 9 k c • tabT r k) := by
  decide +kernel

/-- Label 10 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_10 : ∀ r c : Fin 16,
    (∑ k, basisP 10 r k • tabS k c = ∑ k, basisP 10 k c • tabS r k) ∧
      (∑ k, basisP 10 r k • tabT k c = ∑ k, basisP 10 k c • tabT r k) := by
  decide +kernel

/-- Label 11 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_11 : ∀ r c : Fin 16,
    (∑ k, basisP 11 r k • tabS k c = ∑ k, basisP 11 k c • tabS r k) ∧
      (∑ k, basisP 11 r k • tabT k c = ∑ k, basisP 11 k c • tabT r k) := by
  decide +kernel

/-- Label 12 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_12 : ∀ r c : Fin 16,
    (∑ k, basisP 12 r k • tabS k c = ∑ k, basisP 12 k c • tabS r k) ∧
      (∑ k, basisP 12 r k • tabT k c = ∑ k, basisP 12 k c • tabT r k) := by
  decide +kernel

/-- Label 13 commutes with the action tables of both generators (fixed tables,
`decide +kernel`). -/
theorem basisP_comm_13 : ∀ r c : Fin 16,
    (∑ k, basisP 13 r k • tabS k c = ∑ k, basisP 13 k c • tabS r k) ∧
      (∑ k, basisP 13 r k • tabT k c = ∑ k, basisP 13 k c • tabT r k) := by
  decide +kernel


theorem basisP_comm (l : Fin 14) : ∀ r c : Fin 16,
    (∑ k, basisP l r k • tabS k c = ∑ k, basisP l k c • tabS r k) ∧
      (∑ k, basisP l r k • tabT k c = ∑ k, basisP l k c • tabT r k) := by
  fin_cases l
  exacts [basisP_comm_0, basisP_comm_1, basisP_comm_2, basisP_comm_3, basisP_comm_4, basisP_comm_5,
    basisP_comm_6, basisP_comm_7, basisP_comm_8, basisP_comm_9, basisP_comm_10, basisP_comm_11,
    basisP_comm_12, basisP_comm_13]

theorem labelSite_mem (l : Fin 14) : labelSite l ∈ icoCommutant :=
  ⟨labelSite_comm l tabS_eq fun r c => (basisP_comm l r c).1,
    labelSite_comm l tabT_eq fun r c => (basisP_comm l r c).2⟩

/-- Pivot rows of the labels (fixed table). -/
def pivotRow : Fin 14 → Fin 16 := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4]

/-- Pivot columns of the labels (fixed table). -/
def pivotCol : Fin 14 → Fin 16 := ![0, 3, 6, 10, 1, 4, 7, 8, 11, 1, 4, 7, 8, 11]

/-- An integer left inverse of the pivot minor of the labels, times `64800` (fixed table). -/
def pivotInv : Fin 14 → Fin 14 → ℤ :=
  ![![0, 0, 0, 0, 0, 675, 675, -675, -675, 0, 1350, 1350, -1350, -1350],
    ![-900, 900, 900, 900, 0, 450, -450, 450, -450, 0, 900, -900, 900, -900],
    ![0, 0, 0, 0, 0, -450, -450, 450, 450, 0, 0, 0, 0, 0],
    ![200, -200, -200, -200, 0, -300, 300, -300, 300, 0, 0, 0, 0, 0],
    ![0, 0, 1350, -1350, 0, 675, -675, -675, 675, 0, 1350, -1350, -1350, 1350],
    ![-900, -900, 0, 0, 0, 450, 450, 450, 450, 0, 900, 900, 900, 900],
    ![1080, -1080, -540, -540, -540, -270, 270, -270, 270, -1080, -540, 540, -540, 540],
    ![0, 0, -900, 900, 0, -450, 450, 450, -450, 0, 0, 0, 0, 0],
    ![600, 600, 0, 0, 0, -300, -300, -300, -300, 0, 0, 0, 0, 0],
    ![-360, 360, 0, 0, 360, 180, -180, 180, -180, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -270, 270, 270, -270, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -180, -180, -180, -180, 0, 0, 0, 0, 0],
    ![-108, 108, 108, 108, 216, 108, -108, 108, -108, 0, 0, 0, 0, 0],
    ![1350, -1350, -1350, -1350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The pivot minor is inverted by `pivotInv / 64800` (fixed table, `decide +kernel`). -/
theorem pivot_inverse : ∀ i k : Fin 14,
    ∑ j, pivotInv i j * basisP k (pivotRow j) (pivotCol j) = if i = k then 64800 else 0 := by
  decide +kernel

theorem labelSite_linearIndependent : LinearIndependent ℂ labelSite := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : ∀ j : Fin 14, ∑ k, g k * (basisP k (pivotRow j) (pivotCol j) : ℂ) = 0 := by
    intro j
    have := congrFun (congrFun hg (pointInv (pivotRow j))) (pointInv (pivotCol j))
    simpa only [Matrix.sum_apply, Matrix.smul_apply, labelSite, of_apply, basisAt,
      pointIndex_inv, smul_eq_mul, Matrix.zero_apply] using this
  have e : ∀ k : Fin 14, (((if i = k then 64800 else 0 : ℤ)) : ℂ) =
      ∑ j, (pivotInv i j : ℂ) * (basisP k (pivotRow j) (pivotCol j) : ℂ) := by
    intro k
    exact_mod_cast (pivot_inverse i k).symm
  have h2 : ∑ k, g k * (((if i = k then 64800 else 0 : ℤ)) : ℂ) = 0 := by
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc ∑ k, g k * ((pivotInv i j : ℂ) * (basisP k (pivotRow j) (pivotCol j) : ℂ)) =
          (pivotInv i j : ℂ) * ∑ k, g k * (basisP k (pivotRow j) (pivotCol j) : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h1 j, mul_zero]
  have h3 : ∑ k, g k * (((if i = k then 64800 else 0 : ℤ)) : ℂ) = g i * 64800 := by
    simp
  rw [h3] at h2
  exact (mul_eq_zero.mp h2).resolve_right (by norm_num)

/-- The span of the fourteen labels is the commutant of the two generators. -/
theorem labelSpan_eq : Submodule.span ℂ (Set.range labelSite) = icoCommutant := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact labelSite_mem l
  · rw [finrank_span_eq_card labelSite_linearIndependent, Fintype.card_fin, finrank_icoCommutant]

theorem conjTranspose_mul_single_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (μ ν σ τ : n) :
    (Aᴴ * Matrix.single μ ν (1 : ℂ) * A) σ τ = star (A μ σ) * A ν τ := by
  have h1 : ∀ x, (Aᴴ * Matrix.single μ ν (1 : ℂ)) σ x = if x = ν then star (A μ σ) else 0 := by
    intro x
    rw [mul_apply, Finset.sum_eq_single μ]
    · by_cases hx : x = ν
      · simp [hx, conjTranspose_apply]
      · simp [hx, Ne.symm hx]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [mul_apply]
  simp [h1]

/-- The group average of a matrix unit is a combination of the fourteen labels. -/
theorem icoAverage_labels (μ ν : Fin 2 × SitePoint) : ∃ c : Fin 14 → ℂ, ∀ σ τ,
    (120 : ℂ)⁻¹ * ∑ i : Fin 120, star (icoAct i μ σ) * icoAct i ν τ =
      ∑ l, c l * (basisAt l σ τ : ℂ) := by
  have hm : icoTwirl (single μ ν 1) ∈ Submodule.span ℂ (Set.range labelSite) := by
    rw [labelSpan_eq]
    exact icoTwirl_mem _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  refine ⟨c, fun σ τ => ?_⟩
  have e := congrFun (congrFun hc σ) τ
  rw [icoTwirl_apply] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_mul_single_mul_apply, labelSite, of_apply] at e
  rw [Finset.mul_sum, e]

end Labels

section Sites

variable {m : ℕ}

/-- The second-level index on `m` sites. -/
abbrev SecondIndex (m : ℕ) :=
  (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)

/-- The site point at site `k` of a second-level index (frame P). -/
def framePoint (s : SecondIndex m) (k : Fin m) : Fin 2 × SitePoint :=
  (s.1 k, s.2.1 k, s.2.2.1 k, s.2.2.2 k)

/-- The site point of frame B: the row and column indices of `L` exchanged. -/
def framePointB (s : SecondIndex m) (k : Fin m) : Fin 2 × SitePoint :=
  (s.1 k, s.2.1 k, s.2.2.2 k, s.2.2.1 k)

/-- The label string `f` read through the site points `pt`. -/
noncomputable def labelString {Ω : Type*} (pt : Ω → Fin m → Fin 2 × SitePoint)
    (f : Fin m → Fin 14) : Matrix Ω Ω ℂ :=
  of fun s t => ∏ k, (basisAt (f k) (pt s k) (pt t k) : ℂ)

/-- Frame P of the second level on `m` sites: the span of the label strings. -/
noncomputable def frameP (m : ℕ) : Submodule ℂ (Matrix (SecondIndex m) (SecondIndex m) ℂ) :=
  Submodule.span ℂ (Set.range (labelString (framePoint (m := m))))

/-- Frame B of the second level on `m` sites: the span of the label strings of frame B. -/
noncomputable def frameB (m : ℕ) : Submodule ℂ (Matrix (SecondIndex m) (SecondIndex m) ℂ) :=
  Submodule.span ℂ (Set.range (labelString (framePointB (m := m))))

theorem secondAct_sitePow (W : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (s t : SecondIndex m) :
    secondAct (sitePow W) (sitePow W) s t =
      ∏ k, secondAct (W k) (W k) (framePoint s k) (framePoint t k) := by
  simp only [secondAct, sitePow, of_apply, framePoint, star_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

theorem secondActB_sitePow (W : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (s t : SecondIndex m) :
    secondActB (sitePow W) (sitePow W) s t =
      ∏ k, secondAct (W k) (W k) (framePointB s k) (framePointB t k) := by
  simp only [secondActB, secondAct, sitePow, of_apply, framePointB, star_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by ring

theorem sum_rev_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (G : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ b, ∑ a, G a b c := by
  calc ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ a, ∑ c, G a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, G a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, G a b c := Finset.sum_comm

/-- The entries of the average over `ι^m` of the conjugations by the site products. -/
theorem siteAverage_entry {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (A : ι → Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ) (w : ℂ)
    (pt : Ω → Fin m → Fin 2 × SitePoint) (P : Matrix Ω Ω ℂ) (s t : Ω) :
    (∑ f : Fin m → ι, w ^ m • ((of fun s t => ∏ k, A (f k) (pt s k) (pt t k))ᴴ * P *
        of fun s t => ∏ k, A (f k) (pt s k) (pt t k))) s t =
      ∑ u, ∑ v, P u v * ∏ k, (w * ∑ g, star (A g (pt u k) (pt s k)) * A g (pt v k) (pt t k)) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, conjTranspose_apply,
    of_apply, star_prod]
  have e1 : ∀ f : Fin m → ι, w ^ m * ∑ v, (∑ u, (∏ k, star (A (f k) (pt u k) (pt s k))) * P u v) *
      ∏ k, A (f k) (pt v k) (pt t k) =
      ∑ v, ∑ u, P u v * ∏ k, (w * (star (A (f k) (pt u k) (pt s k)) *
        A (f k) (pt v k) (pt t k))) := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [Finset.sum_congr rfl fun f _ => e1 f, sum_rev_three]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  exact (Fintype.prod_sum fun k g =>
    w * (star (A g (pt u k) (pt s k)) * A g (pt v k) (pt t k))).symm

/-- If the site average of every matrix unit is a combination of the labels, the average over
`ι^m` of the conjugations by the site products lies in the span of the label strings. -/
theorem average_mem_labelSpan {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (A : ι → Matrix (Fin 2 × SitePoint) (Fin 2 × SitePoint) ℂ) (w : ℂ)
    (hA : ∀ μ ν, ∃ c : Fin 14 → ℂ, ∀ σ τ,
      w * ∑ g, star (A g μ σ) * A g ν τ = ∑ l, c l * (basisAt l σ τ : ℂ))
    (pt : Ω → Fin m → Fin 2 × SitePoint) (P : Matrix Ω Ω ℂ) :
    (∑ f : Fin m → ι, w ^ m • ((of fun s t => ∏ k, A (f k) (pt s k) (pt t k))ᴴ * P *
        of fun s t => ∏ k, A (f k) (pt s k) (pt t k))) ∈
      Submodule.span ℂ (Set.range (labelString pt)) := by
  choose c hc using hA
  have key : (∑ f : Fin m → ι, w ^ m • ((of fun s t => ∏ k, A (f k) (pt s k) (pt t k))ᴴ * P *
        of fun s t => ∏ k, A (f k) (pt s k) (pt t k))) =
      ∑ h : Fin m → Fin 14, (∑ v, ∑ u, P u v * ∏ k, c (pt u k) (pt v k) (h k)) •
        labelString pt h := by
    ext s t
    rw [siteAverage_entry]
    simp only [hc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, labelString, of_apply]
    have e2 : ∀ u v, P u v * ∏ k, ∑ l, c (pt u k) (pt v k) l * (basisAt l (pt s k) (pt t k) : ℂ) =
        ∑ h : Fin m → Fin 14, P u v * (∏ k, c (pt u k) (pt v k) (h k)) *
          ∏ k, (basisAt (h k) (pt s k) (pt t k) : ℂ) := by
      intro u v
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp only [e2]
    rw [sum_rev_three]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
  rw [key]
  exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

/-- The frame law of the second level for the depolarizing product: a second-level certificate
of `m` uses of `D_p` gives a certificate with `P` in frame P and `Q` in frame B, the spans of the
label strings (average over `(2I)^m`). -/
theorem levelTwoSOS_depolarizing_frame {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ)
    (h : LevelTwoSOS (krausPow (depolarizing p) m)) :
    ∃ P Q, LevelTwoCert (krausPow (depolarizing p) m) P Q ∧ P ∈ frameP m ∧ Q ∈ frameB m := by
  obtain ⟨P, Q, hc⟩ := (levelTwoSOS_iff_cert _).mp h
  have hw : ∑ _f : Fin m → Fin 120, ((120 : ℝ) ^ m)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hcert := levelTwoCert_sum (fun _ : Fin m → Fin 120 => ((120 : ℝ) ^ m)⁻¹)
    (fun _ => by positivity) hw
    (fun f => levelTwoCert_depolarizing_conj h0 h1 (W := fun k => icoMat (f k))
      (fun k => icoMat_unitary (f k)) hc)
  have hwc : ((((120 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) = ((120 : ℂ)⁻¹) ^ m := by
    push_cast
    rw [inv_pow]
  refine ⟨_, _, hcert, ?_, ?_⟩
  · have e : ∀ f : Fin m → Fin 120, secondAct (sitePow fun k => icoMat (f k))
        (sitePow fun k => icoMat (f k)) =
        of fun s t => ∏ k, icoAct (f k) (framePoint s k) (framePoint t k) := fun f => by
      ext s t
      rw [secondAct_sitePow]
      rfl
    simp only [e, hwc]
    exact average_mem_labelSpan icoAct (120 : ℂ)⁻¹ icoAverage_labels framePoint P
  · have e : ∀ f : Fin m → Fin 120, secondActB (sitePow fun k => icoMat (f k))
        (sitePow fun k => icoMat (f k)) =
        of fun s t => ∏ k, icoAct (f k) (framePointB s k) (framePointB t k) := fun f => by
      ext s t
      rw [secondActB_sitePow]
      rfl
    simp only [e, hwc]
    exact average_mem_labelSpan icoAct (120 : ℂ)⁻¹ icoAverage_labels framePointB Q

end Sites

end DepolarizingThreshold
