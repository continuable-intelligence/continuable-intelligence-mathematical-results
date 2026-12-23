import ZarembaSeven.Residues

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The general form of the Raney layer: the continuant matrix of a word is a
word in `R = [[1, 1], [0, 1]]`, `L = [[1, 0], [1, 1]]` followed by a power of `J = [[0, 1], [1, 0]]`
(`mat_lr`), and every nonnegative integer matrix of nonzero determinant is a word in `L`, `R`
followed by a row-balanced matrix (`raney_factor`); a row-balanced matrix of determinant `D > 0`
has `a < q`, `b < s` and `q + s ≤ D + 1` (`balanced_bound`), so for each `D` the states are
finitely many. A matrix `M` of determinant `D` acting on a word thus reads the word letter by
letter through finitely many states (Raney's transducer); no table is listed: each transition is
an instance of `raney_factor`. -/

/-- The matrix `R`. -/
def matR : Mat := ⟨1, 1, 0, 1⟩

/-- The matrix `L`. -/
def matL : Mat := ⟨1, 0, 1, 1⟩

/-- The matrix `J`. -/
def matJ : Mat := ⟨0, 1, 1, 0⟩

/-- The identity. -/
def matI : Mat := ⟨1, 0, 0, 1⟩

/-- The product of a word in `R` (`true`) and `L` (`false`). -/
def lrMat : List Bool → Mat
  | [] => matI
  | x :: l => mul (if x then matR else matL) (lrMat l)

/-- `J ^ n`. -/
def jPow (n : ℕ) : Mat := if n % 2 = 0 then matI else matJ

/-- The `R`/`L` word of a continued fraction word: `R ^ k₁ L ^ k₂ R ^ k₃ ...` (starting with `R`
for `b = true`, with `L` for `b = false`). -/
def lrWord : Bool → List ℕ → List Bool
  | _, [] => []
  | b, k :: l => List.replicate k b ++ lrWord (!b) l

theorem mul_matI (X : Mat) : mul X matI = X := by
  ext <;> simp [mul, matI]

theorem matI_mul (X : Mat) : mul matI X = X := by
  ext <;> simp [mul, matI]

theorem lrMat_append (u v : List Bool) : lrMat (u ++ v) = mul (lrMat u) (lrMat v) := by
  induction u with
  | nil => simp [lrMat, matI_mul]
  | cons x l ih => simp only [List.cons_append, lrMat, ih, Mat.mul_assoc]

theorem lrMat_replicate_true (k : ℕ) : lrMat (List.replicate k true) = ⟨1, k, 0, 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, lrMat, ih]
    ext <;> simp [mul, matR]

theorem lrMat_replicate_false (k : ℕ) : lrMat (List.replicate k false) = ⟨1, 0, k, 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, lrMat, ih]
    ext <;> simp [mul, matL]
    ring

theorem jPow_succ (n : ℕ) : jPow (n + 1) = mul (jPow n) matJ := by
  unfold jPow
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h, if_neg (show ¬ (n + 1) % 2 = 0 by omega), matI_mul]
  · rw [if_neg (show ¬ n % 2 = 0 by omega), if_pos (show (n + 1) % 2 = 0 by omega)]
    ext <;> simp [mul, matJ, matI]

/-- The continuant matrix of a word read as a path in `R` and `L`: `mat w = R ^ k₁ L ^ k₂ ...
J ^ |w|`, and `J (mat w) J = L ^ k₁ R ^ k₂ ... J ^ |w|`. -/
theorem mat_lr (w : List ℕ) :
    mat w = mul (lrMat (lrWord true w)) (jPow w.length) ∧
      mul matJ (mul (mat w) matJ) = mul (lrMat (lrWord false w)) (jPow w.length) := by
  induction w with
  | nil =>
    refine ⟨?_, ?_⟩ <;> ext <;> rfl
  | cons k l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [lrWord, Bool.not_true, Bool.not_false, lrMat_append, List.length_cons, jPow_succ]
    constructor
    · rw [Mat.mul_assoc, ← Mat.mul_assoc (lrMat (lrWord false l)), ← h2, lrMat_replicate_true]
      ext <;> simp [mat, mul, matJ] <;> ring
    · rw [lrMat_replicate_false, Mat.mul_assoc, ← Mat.mul_assoc (lrMat (lrWord true l)), ← h1]
      ext <;> simp [mat, mul, matJ]

/-- Nonnegative entries. -/
def NonNeg (M : Mat) : Prop := 0 ≤ M.q ∧ 0 ≤ M.b ∧ 0 ≤ M.a ∧ 0 ≤ M.s

/-- Row-balanced (Raney): the rows cross, so neither `L` nor `R` divides the matrix on the left
inside the nonnegative matrices. -/
def Balanced (M : Mat) : Prop := (M.a < M.q ∧ M.b < M.s) ∨ (M.q < M.a ∧ M.s < M.b)

/-- Raney's factorization: a nonnegative integer matrix of nonzero determinant is a word in `L`,
`R` followed by a nonnegative row-balanced matrix of the same determinant. -/
theorem raney_factor : ∀ (n : ℕ) (M : Mat), NonNeg M → det M ≠ 0 →
    M.q + M.b + M.a + M.s ≤ n →
    ∃ W B, M = mul (lrMat W) B ∧ NonNeg B ∧ Balanced B ∧ det B = det M := by
  intro n
  induction n with
  | zero =>
    intro M ⟨h1, h2, h3, h4⟩ hd hn
    exfalso
    apply hd
    have : M.q = 0 := by omega
    have : M.a = 0 := by omega
    simp only [det]
    simp_all
  | succ n ih =>
    intro M hM hd hn
    obtain ⟨h1, h2, h3, h4⟩ := hM
    by_cases hB : Balanced M
    · exact ⟨[], M, (matI_mul M).symm, ⟨h1, h2, h3, h4⟩, hB, rfl⟩
    · simp only [Balanced, not_or, not_and_or, not_lt] at hB
      obtain ⟨hB1, hB2⟩ := hB
      by_cases hL : M.q ≤ M.a ∧ M.b ≤ M.s
      · -- `M = L M'`
        set M' : Mat := ⟨M.q, M.b, M.a - M.q, M.s - M.b⟩ with hM'
        have hqb : 0 < M.q + M.b := by
          by_contra h0
          apply hd
          have : M.q = 0 := by omega
          have : M.b = 0 := by omega
          simp only [det]
          simp_all
        obtain ⟨W, B, e, hBn, hBb, hBd⟩ := ih M'
          ⟨h1, h2, by change 0 ≤ M.a - M.q; omega, by change 0 ≤ M.s - M.b; omega⟩
          (by simp only [det, hM'] at hd ⊢; intro h; apply hd; linarith) (by simp only [hM']; omega)
        refine ⟨false :: W, B, ?_, hBn, hBb, ?_⟩
        · rw [lrMat, if_neg (by simp), Mat.mul_assoc, ← e]
          ext <;> simp [mul, matL, hM']
        · rw [hBd]; simp only [det, hM']; ring
      · -- `M = R M'`
        have hR : M.a ≤ M.q ∧ M.s ≤ M.b := by omega
        set M' : Mat := ⟨M.q - M.a, M.b - M.s, M.a, M.s⟩ with hM'
        have has : 0 < M.a + M.s := by
          by_contra h0
          apply hd
          have : M.a = 0 := by omega
          have : M.s = 0 := by omega
          simp only [det]
          simp_all
        obtain ⟨W, B, e, hBn, hBb, hBd⟩ := ih M'
          ⟨by change 0 ≤ M.q - M.a; omega, by change 0 ≤ M.b - M.s; omega, h3, h4⟩
          (by simp only [det, hM'] at hd ⊢; intro h; apply hd; linarith) (by simp only [hM']; omega)
        refine ⟨true :: W, B, ?_, hBn, hBb, ?_⟩
        · rw [lrMat, if_pos rfl, Mat.mul_assoc, ← e]
          ext <;> simp [mul, matR, hM']
        · rw [hBd]; simp only [det, hM']; ring

/-- A row-balanced nonnegative matrix of determinant `D > 0` has `a < q`, `b < s` and
`q + s ≤ D + 1`: finitely many states for each `D`. -/
theorem balanced_bound (B : Mat) (hB : NonNeg B) (hb : Balanced B) (D : ℤ) (hD : 0 < D)
    (hdet : det B = D) : B.a < B.q ∧ B.b < B.s ∧ B.q + B.s ≤ D + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  simp only [det] at hdet
  rcases hb with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨ha, hb, ?_⟩
    nlinarith
  · exfalso
    nlinarith

theorem det_mul (X Y : Mat) : det (mul X Y) = det X * det Y := by
  simp only [det, mul]
  ring

theorem nonNeg_mul (X Y : Mat) (hX : NonNeg X) (hY : NonNeg Y) : NonNeg (mul X Y) := by
  obtain ⟨x1, x2, x3, x4⟩ := hX
  obtain ⟨y1, y2, y3, y4⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mul] <;> positivity

theorem lrMat_props (W : List Bool) : NonNeg (lrMat W) ∧ det (lrMat W) = 1 := by
  induction W with
  | nil => exact ⟨⟨by simp [lrMat, matI], by simp [lrMat, matI], by simp [lrMat, matI],
      by simp [lrMat, matI]⟩, by simp [lrMat, matI, det]⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih
    have hx : NonNeg (if x then matR else matL) ∧ det (if x then matR else matL) = 1 := by
      cases x
      · exact ⟨⟨by simp [matL], by simp [matL], by simp [matL], by simp [matL]⟩,
          by simp [matL, det]⟩
      · exact ⟨⟨by simp [matR], by simp [matR], by simp [matR], by simp [matR]⟩,
          by simp [matR, det]⟩
    refine ⟨nonNeg_mul _ _ hx.1 h1, ?_⟩
    rw [lrMat, det_mul, hx.2, h2, one_mul]

/-- Raney's transducer read on a continued fraction word: a nonnegative matrix `M` of nonzero
determinant times the continuant matrix of a word is a word in `L`, `R`, a row-balanced state of
determinant `det M`, and the power `J ^ |w|`. -/
theorem raney_image (M : Mat) (hM : NonNeg M) (hd : det M ≠ 0) (w : List ℕ) :
    ∃ W B, mul M (mat w) = mul (mul (lrMat W) B) (jPow w.length) ∧ NonNeg B ∧ Balanced B ∧
      det B = det M := by
  obtain ⟨h1, h2⟩ := lrMat_props (lrWord true w)
  have hP : NonNeg (mul M (lrMat (lrWord true w))) := nonNeg_mul _ _ hM h1
  have hPd : det (mul M (lrMat (lrWord true w))) = det M := by rw [det_mul, h2, mul_one]
  set P := mul M (lrMat (lrWord true w)) with hPdef
  obtain ⟨W, B, e, hB1, hB2, hB3⟩ := raney_factor (P.q + P.b + P.a + P.s).toNat P hP
    (by rw [hPd]; exact hd) (Int.self_le_toNat _)
  refine ⟨W, B, ?_, hB1, hB2, by rw [hB3, hPd]⟩
  rw [(mat_lr w).1, ← Mat.mul_assoc, ← hPdef, e]

end ZarembaSeven
