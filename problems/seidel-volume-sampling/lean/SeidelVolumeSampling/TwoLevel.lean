import SeidelVolumeSampling.Family

/-!
# The bound `R_{4,2} ≥ 6/(3 + √5)`: spectra with two double values
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

/-- The proposed worst value of the largest reciprocal error on the orbit. -/
noncomputable def level (q : ℝ) : ℝ :=
  (q + 1) / 4 * (3 - √((5 * q + 2) / (q + 2)))

def coefficientA (q s : ℝ) : ℝ := q * (q + 1 - s)
def coefficientB (q s : ℝ) : ℝ := q * (1 - s)
def coefficientC (q s : ℝ) : ℝ := (q + 2) * s - (q + 1)

noncomputable def balancedSquare (q : ℝ) : ℝ :=
  coefficientC q (level q) / q ^ 2

noncomputable def unmatchedSquare (q : ℝ) : ℝ :=
  coefficientC q (level q) / coefficientA q (level q)

theorem level_lt_half {q : ℝ} (hq : 0 < q) :
    level q < (q + 1) / 2 := by
  have hr : 1 < (5 * q + 2) / (q + 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hroot : 1 < √((5 * q + 2) / (q + 2)) := by
    simpa using Real.sqrt_lt_sqrt (show 0 ≤ (1 : ℝ) by norm_num) hr
  unfold level
  nlinarith

theorem level_equation {q : ℝ} (hq : 0 < q) :
    coefficientC q (level q) * (4 * (q + 1 - level q) + q) =
      q ^ 2 * (q + 1 - level q) := by
  have hr := Real.sq_sqrt (show 0 ≤ (5 * q + 2) / (q + 2) by positivity)
  have hdenom : q + 2 ≠ 0 := by positivity
  have hroot : √((5 * q + 2) / (q + 2)) ^ 2 * (q + 2) = 5 * q + 2 :=
    (eq_div_iff hdenom).mp hr
  unfold coefficientC level
  linear_combination -(q + 1) ^ 2 / 4 * hroot

theorem coefficients_at_level {q : ℝ} (hq : 0 < q) :
    0 < coefficientA q (level q) ∧
      0 < coefficientA q (level q) + coefficientB q (level q) ∧
      0 < coefficientC q (level q) := by
  have hs := level_lt_half hq
  have ha : 0 < q + 1 - level q := by linarith
  refine ⟨mul_pos hq ha, ?_, ?_⟩
  · unfold coefficientA coefficientB
    nlinarith
  · have h := level_equation hq
    exact pos_of_mul_pos_left (h ▸ mul_pos (sq_pos_of_pos hq) ha) (by positivity)

theorem level_pos {q : ℝ} (hq : 0 < q) : 0 < level q := by
  have hc := (coefficients_at_level hq).2.2
  have h : 0 < (q + 2) * level q := by
    unfold coefficientC at hc
    linarith
  exact pos_of_mul_pos_right h (by positivity)

theorem attaining_squares {q : ℝ} (hq : 0 < q) :
    0 < balancedSquare q ∧ 0 < unmatchedSquare q ∧
      4 * balancedSquare q + unmatchedSquare q = 1 := by
  obtain ⟨ha, _, hc⟩ := coefficients_at_level hq
  have heq := level_equation hq
  have hdiff : 0 < q + 1 - level q := by linarith [level_lt_half hq]
  unfold balancedSquare unmatchedSquare coefficientA
  refine ⟨div_pos hc (by positivity), div_pos hc ha, ?_⟩
  field_simp [hq.ne', hdiff.ne']
  linear_combination heq

/-- The ordered six Plücker coordinates of a real two-plane in dimension four. -/
structure Coordinates where
  p01 : ℝ
  p02 : ℝ
  p03 : ℝ
  p12 : ℝ
  p13 : ℝ
  p23 : ℝ

def Coordinates.normSq (p : Coordinates) : ℝ :=
  p.p01 ^ 2 + p.p02 ^ 2 + p.p03 ^ 2 + p.p12 ^ 2 + p.p13 ^ 2 + p.p23 ^ 2

def Coordinates.IsUnitSimple (p : Coordinates) : Prop :=
  p.normSq = 1 ∧ p.p01 * p.p23 + p.p03 * p.p12 = p.p02 * p.p13

/-- The reciprocal trace of the inverse principal block, written in complementary coordinates. -/
noncomputable def reciprocalError (q u v : ℝ) : ℝ :=
  (1 + q + q * (q + 1) * u - q * v) / (2 + q + q * u - q * v)

theorem reciprocalError_pos {q u v : ℝ} (hq : 0 < q)
    (hu : 0 ≤ u) (hv : v ≤ 1) : 0 < reciprocalError q u v := by
  have hu' : 0 ≤ q * (q + 1) * u := by positivity
  have hv' : 0 ≤ q * (1 - v) := mul_nonneg hq.le (sub_nonneg.mpr hv)
  unfold reciprocalError
  exact div_pos (by linarith) (by nlinarith)

theorem reciprocalError_le_iff {q s u v : ℝ} (hq : 0 < q)
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    reciprocalError q u v ≤ s ↔
      coefficientA q s * u - coefficientB q s * v ≤ coefficientC q s := by
  have hv' : 0 ≤ q * (1 - v) := mul_nonneg hq.le (sub_nonneg.mpr hv)
  unfold reciprocalError coefficientA coefficientB coefficientC
  rw [div_le_iff₀ (by nlinarith : 0 < 2 + q + q * u - q * v)]
  constructor <;> intro h <;> linarith [show
    (1 + q + q * (q + 1) * u - q * v) - s * (2 + q + q * u - q * v) =
      q * (q + 1 - s) * u - q * (1 - s) * v - ((q + 2) * s - (q + 1)) by ring]

theorem reciprocalError_lt_iff {q s u v : ℝ} (hq : 0 < q)
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    reciprocalError q u v < s ↔
      coefficientA q s * u - coefficientB q s * v < coefficientC q s := by
  have hv' : 0 ≤ q * (1 - v) := mul_nonneg hq.le (sub_nonneg.mpr hv)
  unfold reciprocalError coefficientA coefficientB coefficientC
  rw [div_lt_iff₀ (by nlinarith : 0 < 2 + q + q * u - q * v)]
  constructor <;> intro h <;> linarith [show
    (1 + q + q * (q + 1) * u - q * v) - s * (2 + q + q * u - q * v) =
      q * (q + 1 - s) * u - q * (1 - s) * v - ((q + 2) * s - (q + 1)) by ring]

noncomputable def largestReciprocal (q : ℝ) (p : Coordinates) : ℝ :=
  max (max (reciprocalError q (p.p01 ^ 2) (p.p23 ^ 2))
           (reciprocalError q (p.p23 ^ 2) (p.p01 ^ 2)))
      (max (max (reciprocalError q (p.p02 ^ 2) (p.p13 ^ 2))
                (reciprocalError q (p.p13 ^ 2) (p.p02 ^ 2)))
           (max (reciprocalError q (p.p03 ^ 2) (p.p12 ^ 2))
                (reciprocalError q (p.p12 ^ 2) (p.p03 ^ 2))))

theorem abs_sum_eq_two_max {x y z : ℝ} (h : x + y = z) :
    |x| + |y| + |z| = 2 * max (max |x| |y|) |z| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 z with hz | hz
  all_goals
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, hz]
    simp only [max_def]
    split_ifs with _ _ <;> linarith

theorem pair_strict_chord {q a b : ℝ} (hq : 0 < q)
    (hab : coefficientA q (level q) * a ^ 2 -
      coefficientB q (level q) * b ^ 2 < coefficientC q (level q))
    (hba : coefficientA q (level q) * b ^ 2 -
      coefficientB q (level q) * a ^ 2 < coefficientC q (level q)) :
    |a * b| ≤ balancedSquare q ∧
      coefficientA q (level q) * (a ^ 2 + b ^ 2) <
        coefficientC q (level q) +
          (coefficientA q (level q) + coefficientB q (level q)) * |a * b| := by
  let A := coefficientA q (level q)
  let B := coefficientB q (level q)
  let C := coefficientC q (level q)
  change A * a ^ 2 - B * b ^ 2 < C at hab
  change A * b ^ 2 - B * a ^ 2 < C at hba
  have habs : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hd : A - B = q ^ 2 := by
    dsimp [A, B, coefficientA, coefficientB]
    ring
  refine ⟨?_, ?_⟩
  · unfold balancedSquare
    rw [le_div_iff₀ (by positivity)]
    change |a * b| * q ^ 2 ≤ C
    rw [← hd]
    have hm := mul_le_mul_of_nonneg_left habs (show 0 ≤ A - B by rw [hd]; positivity)
    linarith [show (A - B) * (a ^ 2 + b ^ 2) =
      (A * a ^ 2 - B * b ^ 2) + (A * b ^ 2 - B * a ^ 2) by ring]
  · obtain ⟨_, hp, _⟩ := coefficients_at_level hq
    change 0 < A + B at hp
    change A * (a ^ 2 + b ^ 2) < C + (A + B) * |a * b|
    rw [abs_mul]
    rcases le_total |a| |b| with h | h
    · have ht : a ^ 2 ≤ |a| * |b| := by
        rw [← sq_abs a, pow_two]
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left ht hp.le]
    · have ht : b ^ 2 ≤ |a| * |b| := by
        rw [← sq_abs b, pow_two]
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

theorem level_le_largestReciprocal {q : ℝ} (hq : 0 < q)
    {p : Coordinates} (hp : p.IsUnitSimple) :
    level q ≤ largestReciprocal q p := by
  obtain ⟨hs, hrel⟩ := hp
  unfold Coordinates.normSq at hs
  by_contra! h
  simp only [largestReciprocal, max_lt_iff] at h
  have h01 : p.p01 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p02), sq_nonneg (p.p03), sq_nonneg (p.p12),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h02 : p.p02 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p03), sq_nonneg (p.p12),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h03 : p.p03 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p12),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h12 : p.p12 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p03),
      sq_nonneg (p.p13), sq_nonneg (p.p23)]
  have h13 : p.p13 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p03),
      sq_nonneg (p.p12), sq_nonneg (p.p23)]
  have h23 : p.p23 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.p01), sq_nonneg (p.p02), sq_nonneg (p.p03),
      sq_nonneg (p.p12), sq_nonneg (p.p13)]
  obtain ⟨h1, c1⟩ := pair_strict_chord hq
    ((reciprocalError_lt_iff hq (sq_nonneg _) h23).mp h.1.1)
    ((reciprocalError_lt_iff hq (sq_nonneg _) h01).mp h.1.2)
  obtain ⟨h2, c2⟩ := pair_strict_chord hq
    ((reciprocalError_lt_iff hq (sq_nonneg _) h13).mp h.2.1.1)
    ((reciprocalError_lt_iff hq (sq_nonneg _) h02).mp h.2.1.2)
  obtain ⟨h3, c3⟩ := pair_strict_chord hq
    ((reciprocalError_lt_iff hq (sq_nonneg _) h12).mp h.2.2.1)
    ((reciprocalError_lt_iff hq (sq_nonneg _) h03).mp h.2.2.2)
  let A := coefficientA q (level q)
  let B := coefficientB q (level q)
  let C := coefficientC q (level q)
  let M := balancedSquare q
  let H := unmatchedSquare q
  have ht : |p.p01 * p.p23| + |p.p02 * p.p13| + |p.p03 * p.p12| ≤ 2 * M := by
    have hmax : max (max |p.p01 * p.p23| |p.p03 * p.p12|) |p.p02 * p.p13| ≤ M :=
      max_le (max_le h1 h3) h2
    have hr := abs_sum_eq_two_max hrel
    linarith
  obtain ⟨ha, hab, _⟩ := coefficients_at_level hq
  change 0 < A at ha
  change 0 < A + B at hab
  have hsum := mul_le_mul_of_nonneg_left ht hab.le
  have hAm : A * H = C := by
    change A * (C / A) = C
    field_simp [ha.ne']
  have hABm : (A - B) * M = C := by
    have hd : A - B = q ^ 2 := by dsimp [A, B, coefficientA, coefficientB]; ring
    rw [hd]
    dsimp [M, C, balancedSquare]
    field_simp
  have hunit : A * (4 * M + H) = A := by
    rw [(attaining_squares hq).2.2, mul_one]
  change A * (p.p01 ^ 2 + p.p23 ^ 2) < C + (A + B) * |p.p01 * p.p23| at c1
  change A * (p.p02 ^ 2 + p.p13 ^ 2) < C + (A + B) * |p.p02 * p.p13| at c2
  change A * (p.p03 ^ 2 + p.p12 ^ 2) < C + (A + B) * |p.p03 * p.p12| at c3
  have hscaled := congrArg (A * ·) hs
  nlinarith only [hsum, hAm, hABm, hunit, c1, c2, c3, hscaled]

section Rows

variable {V : Matrix (Fin 4) (Fin 4) ℝ}

/-- The `2 × 2` minor of the first two rows. -/
def plucker (V : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℝ := V 0 i * V 1 j - V 0 j * V 1 i

/-- The six minors of the first two rows. -/
def coordinates (V : Matrix (Fin 4) (Fin 4) ℝ) : Coordinates :=
  ⟨plucker V 0 1, plucker V 0 2, plucker V 0 3, plucker V 1 2, plucker V 1 3, plucker V 2 3⟩

theorem row_relations (hV : V ∈ orthogonalGroup (Fin 4) ℝ) :
    V 0 0 ^ 2 + V 0 1 ^ 2 + V 0 2 ^ 2 + V 0 3 ^ 2 = 1 ∧
    V 1 0 ^ 2 + V 1 1 ^ 2 + V 1 2 ^ 2 + V 1 3 ^ 2 = 1 ∧
    V 0 0 * V 1 0 + V 0 1 * V 1 1 + V 0 2 * V 1 2 + V 0 3 * V 1 3 = 0 := by
  have h0 := row_dotProduct hV 0 0
  have h1 := row_dotProduct hV 1 1
  have h2 := row_dotProduct hV 0 1
  rw [one_apply_eq, dotProduct, Fin.sum_univ_four] at h0 h1
  rw [one_apply_ne (by decide), dotProduct, Fin.sum_univ_four] at h2
  exact ⟨by linarith, by linarith, h2⟩

theorem coordinates_isUnitSimple (hV : V ∈ orthogonalGroup (Fin 4) ℝ) :
    (coordinates V).IsUnitSimple := by
  obtain ⟨h0, h1, h2⟩ := row_relations hV
  constructor
  · have hg : (coordinates V).normSq =
        (V 0 0 ^ 2 + V 0 1 ^ 2 + V 0 2 ^ 2 + V 0 3 ^ 2) *
          (V 1 0 ^ 2 + V 1 1 ^ 2 + V 1 2 ^ 2 + V 1 3 ^ 2) -
        (V 0 0 * V 1 0 + V 0 1 * V 1 1 + V 0 2 * V 1 2 + V 0 3 * V 1 3) ^ 2 := by
      simp only [Coordinates.normSq, coordinates, plucker]
      ring
    rw [hg, h0, h1, h2]
    norm_num
  · simp only [coordinates, plucker]
    ring

theorem conj_two_level (hV : V ∈ orthogonalGroup (Fin 4) ℝ) (q : ℝ) (i j : Fin 4) :
    conj V ![1 + q, 1 + q, 1, 1] i j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + q * (V 0 i * V 0 j + V 1 i * V 1 j) := by
  have h := congrFun (congrFun (transpose_mul_of_mem hV) i) j
  rw [Matrix.mul_apply, Fin.sum_univ_four] at h
  simp only [transpose_apply] at h
  rw [conj_apply, Fin.sum_univ_four, ← h]
  simp
  ring

/-- Trace and determinant of a principal `2 × 2` block, in four real columns. -/
theorem two_columns {x0 x1 x2 x3 y0 y1 y2 y3 : ℝ} (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 1)
    (hxy : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = 0) :
    x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 = 1 + (x0 * y1 - x1 * y0) ^ 2 - (x2 * y3 - x3 * y2) ^ 2 := by
  have e1 : x2 ^ 2 + x3 ^ 2 = 1 - (x0 ^ 2 + x1 ^ 2) := by linarith
  have e2 : y2 ^ 2 + y3 ^ 2 = 1 - (y0 ^ 2 + y1 ^ 2) := by linarith
  have e3 : x2 * y2 + x3 * y3 = -(x0 * y0 + x1 * y1) := by linarith
  have e4 : (x2 * y3 - x3 * y2) ^ 2 =
      (x2 ^ 2 + x3 ^ 2) * (y2 ^ 2 + y3 ^ 2) - (x2 * y2 + x3 * y3) ^ 2 := by ring
  rw [e4, e1, e2, e3]
  ring

/-- The error of two columns in terms of complementary minors. -/
theorem error_two_level (hV : V ∈ orthogonalGroup (Fin 4) ℝ) {q : ℝ} (hq : 0 < q) {i j : Fin 4}
    (hij : i ≠ j) {u v : ℝ} (hu : plucker V i j ^ 2 = u)
    (ht : V 0 i ^ 2 + V 1 i ^ 2 + V 0 j ^ 2 + V 1 j ^ 2 = 1 + u - v)
    (hr : 0 < level q) (hl : level q ≤ reciprocalError q u v) :
    bestError 2 (conj V (recip (1 + q) (1 + q) 1 1)) ≤ (level q)⁻¹ := by
  have hq1 : 0 < 1 + q := by linarith
  have hK := posDef_conj hV (recip_pos hq1 hq1 one_pos one_pos)
  have hc : ({i, j}ᶜ : Finset (Fin 4)).card = 2 := by
    rw [card_compl, card_pair hij, Fintype.card_fin]
  refine ((isLeast_bestError (by norm_num) _).2 ⟨_, hc, rfl⟩).trans ?_
  have h1 := error_compl_pair hK hij
  have h2 := det_block_pos hK.inv {i, j}
  rw [det_block_pair _ hij] at h2
  have hsum : conj V ![1 + q, 1 + q, 1, 1] i i + conj V ![1 + q, 1 + q, 1, 1] j j =
      2 + q + q * u - q * v := by
    rw [conj_two_level hV, conj_two_level hV, one_apply_eq, one_apply_eq]
    linear_combination q * ht
  have hdet : conj V ![1 + q, 1 + q, 1, 1] i i * conj V ![1 + q, 1 + q, 1, 1] j j -
      conj V ![1 + q, 1 + q, 1, 1] i j * conj V ![1 + q, 1 + q, 1, 1] j i =
      1 + q + q * (q + 1) * u - q * v := by
    rw [conj_two_level hV, conj_two_level hV, conj_two_level hV, conj_two_level hV, one_apply_eq,
      one_apply_eq, one_apply_ne hij, one_apply_ne hij.symm]
    unfold plucker at hu
    linear_combination q * ht + q ^ 2 * hu
  rw [conj_recip_inv hV hq1 hq1 one_pos one_pos, hsum, hdet] at h1
  rw [conj_recip_inv hV hq1 hq1 one_pos one_pos, hdet] at h2
  rw [le_inv_comm₀ ?_ hr]
  · refine hl.trans (le_of_eq ?_)
    rw [reciprocalError, ← h1, div_mul_cancel_left₀ h2.ne']
  · have hp : 0 < conj V ![1 + q, 1 + q, 1, 1] i i + conj V ![1 + q, 1 + q, 1, 1] j j := by
      rw [← conj_recip_inv hV hq1 hq1 one_pos one_pos]
      exact add_pos hK.inv.diag_pos hK.inv.diag_pos
    rw [hsum, ← h1] at hp
    exact pos_of_mul_pos_right hp h2.le

theorem x_two_level {q : ℝ} (hq : 0 < q) : x 2 (recip (1 + q) (1 + q) 1 1) ≤ (level q)⁻¹ := by
  refine csSup_le (bestErrors_nonempty _ _) ?_
  rintro r ⟨V, hV, rfl⟩
  have hl := level_le_largestReciprocal hq (coordinates_isUnitSimple hV)
  have hr := level_pos hq
  obtain ⟨h0, h1, h2⟩ := row_relations hV
  rw [largestReciprocal, le_max_iff, le_max_iff, le_max_iff, le_max_iff, le_max_iff] at hl
  rcases hl with (h | h) | (h | h) | (h | h)
  · refine error_two_level hV hq (i := 0) (j := 1) (by decide) rfl ?_ hr h
    exact two_columns h0 h1 h2
  · refine error_two_level hV hq (i := 2) (j := 3) (by decide) rfl ?_ hr h
    exact two_columns (x2 := V 0 0) (x3 := V 0 1) (y2 := V 1 0) (y3 := V 1 1)
      (by linarith) (by linarith) (by linarith)
  · refine error_two_level hV hq (i := 0) (j := 2) (by decide) rfl ?_ hr h
    exact two_columns (x2 := V 0 1) (x3 := V 0 3) (y2 := V 1 1) (y3 := V 1 3)
      (by linarith) (by linarith) (by linarith)
  · refine error_two_level hV hq (i := 1) (j := 3) (by decide) rfl ?_ hr h
    exact two_columns (x2 := V 0 0) (x3 := V 0 2) (y2 := V 1 0) (y3 := V 1 2)
      (by linarith) (by linarith) (by linarith)
  · refine error_two_level hV hq (i := 0) (j := 3) (by decide) rfl ?_ hr h
    exact two_columns (x2 := V 0 1) (x3 := V 0 2) (y2 := V 1 1) (y3 := V 1 2)
      (by linarith) (by linarith) (by linarith)
  · refine error_two_level hV hq (i := 1) (j := 2) (by decide) rfl ?_ hr h
    exact two_columns (x2 := V 0 0) (x3 := V 0 3) (y2 := V 1 0) (y3 := V 1 3)
      (by linarith) (by linarith) (by linarith)

end Rows

/-- `level q` is at least `(q + 1) (3 - √5) / 4`. -/
theorem le_level {q : ℝ} (hq : 0 < q) : (q + 1) / 2 * kap ≤ level q := by
  have h : √((5 * q + 2) / (q + 2)) ≤ √5 := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold level kap
  nlinarith

/-- The ratio at the two-level spectrum. -/
theorem ratio_two_level {q : ℝ} (hq : 0 < q) : 3 * kap * (1 - 3 / q) ≤
    y 2 (recip (1 + q) (1 + q) 1 1) / x 2 (recip (1 + q) (1 + q) 1 1) := by
  have hq1 : 0 < 1 + q := by linarith
  have hk : 0 < kap := lt_of_lt_of_le (by norm_num) kap_lower
  have hxp := x_pos (k := 2) (by norm_num) (recip_pos hq1 hq1 one_pos one_pos)
  have hx := x_two_level hq
  have hl := le_level hq
  have hy := y_recip hq1 hq1 (one_pos (α := ℝ)) one_pos
  have hs1 : s1 (1 + q) (1 + q) 1 1 = 2 * (q + 2) := by unfold s1; ring
  have hs2 : s2 (1 + q) (1 + q) 1 1 = q ^ 2 + 6 * q + 6 := by unfold s2; ring
  rw [hs1, hs2] at hy
  have hyp : 0 < y 2 (recip (1 + q) (1 + q) 1 1) := by rw [hy]; positivity
  have h1 : y 2 (recip (1 + q) (1 + q) 1 1) * level q ≤
      y 2 (recip (1 + q) (1 + q) 1 1) / x 2 (recip (1 + q) (1 + q) 1 1) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hyp.le
    exact (le_inv_comm₀ hxp (level_pos hq)).mp hx
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl hyp.le).trans h1)
  rw [hy]
  have e1 : 3 * (2 * (q + 2)) / (q ^ 2 + 6 * q + 6) * ((q + 1) / 2 * kap) =
      3 * kap * ((q + 2) * (q + 1) / (q ^ 2 + 6 * q + 6)) := by
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e2 : (1 - 3 / q) * (q ^ 2 + 6 * q + 6) = q ^ 2 + 3 * q - 12 - 18 / q := by
    field_simp
    ring
  have : 0 < 18 / q := by positivity
  rw [e2]
  linarith

theorem three_kap : 6 / (3 + √5) = 3 * kap := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp : (3 : ℝ) + √5 ≠ 0 := by positivity
  unfold kap
  rw [div_eq_iff hp]
  linear_combination (3 / 2) * h5

/-- `R_{4,2} = 6 / (3 + √5)`. -/
theorem main_R42 : StatementR42 := by
  unfold StatementR42
  rw [three_kap]
  have hk : 0 < kap := lt_of_lt_of_le (by norm_num) kap_lower
  constructor
  · rintro r ⟨lam, h, rfl⟩
    rw [div_le_iff₀ (x_pos (by norm_num) h)]
    exact y_le lam h
  · intro M hM
    by_contra! hlt
    have hd : 0 < 3 * kap - M := by linarith
    have hq : 0 < 18 * kap / (3 * kap - M) := by positivity
    have hq1 : 0 < 1 + 18 * kap / (3 * kap - M) := by linarith
    have h1 := (ratio_two_level hq).trans
      (hM ⟨_, recip_pos hq1 hq1 one_pos one_pos, rfl⟩)
    have e1 : 3 * kap * (1 - 3 / (18 * kap / (3 * kap - M))) = 3 * kap - (3 * kap - M) / 2 := by
      field_simp
      ring
    rw [e1] at h1
    linarith

end SeidelVolumeSampling
