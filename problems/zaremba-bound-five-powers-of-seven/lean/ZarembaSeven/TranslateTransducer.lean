import ZarembaSeven.Raney
import ZarembaSeven.Glue
import ZarembaSeven.FoldTranslate

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The translate of a continued fraction by a fixed nonnegative fraction as a finite transducer
over its letters.

A word `X` is read through its path `lrWord true X` in `R` and `L` (`mat_lr`). The matrix
`shiftMat n m = [[n, 0], [m, n]]` sends the column `(den, num)` of a word to
`(n den, m den + n num)`, the value `num / den` to `num / den + m / n`. A nonnegative state of
determinant `n ^ 2` that reads a path `U` writes a path `O` and stops in a nonnegative
row-balanced state (`run_exists`); the written path and the state are unique (`run_unique`), runs
compose (`run_append`), and every state lies in the finite set of row-balanced matrices of
determinant `n ^ 2`, with `a < q`, `b < s` and `q + s ≤ n ^ 2 + 1` (`run_state_bound`). When
`shiftMat n m` sends the column of `X` to `lam` times the column of a word `Y` of the same
parity, every prefix of the path of `X` is written into a prefix of the path of `Y` followed by
one run of one symbol (`translate_run`): the letters of `Y` are produced from the letters of `X`
by a finite transducer. For a translate pair of the odd fold rows, `b_r = s b_p ± 7 ^ a`, the
transducer of `1 / s` reads the reversed lower word and writes the reversed upper word or its twin
(`translate_pair_run`).

Decide sites: none. -/

/-- The matrix of the translate by `m / n` on the column `(den, num)` of a word. -/
def shiftMat (n m : ℤ) : Mat := ⟨n, 0, m, n⟩

theorem lrMat_nil : lrMat [] = matI := rfl

theorem lrMat_true (l : List Bool) : lrMat (true :: l) = mul matR (lrMat l) := rfl

theorem lrMat_false (l : List Bool) : lrMat (false :: l) = mul matL (lrMat l) := rfl

theorem lrMat_q_pos (W : List Bool) : 1 ≤ (lrMat W).q := by
  induction W with
  | nil => simp [lrMat, matI]
  | cons c l ih =>
    obtain ⟨⟨_, _, h3, _⟩, _⟩ := lrMat_props l
    cases c
    · rw [lrMat_false]
      simp only [mul, matL]
      linarith
    · rw [lrMat_true]
      simp only [mul, matR]
      linarith

theorem matR_cancel {X Y : Mat} (h : mul matR X = mul matR Y) : X = Y := by
  have h1 := congrArg Mat.q h
  have h2 := congrArg Mat.b h
  have h3 := congrArg Mat.a h
  have h4 := congrArg Mat.s h
  simp only [mul, matR] at h1 h2 h3 h4
  ext <;> linarith

theorem matL_cancel {X Y : Mat} (h : mul matL X = mul matL Y) : X = Y := by
  have h1 := congrArg Mat.q h
  have h2 := congrArg Mat.b h
  have h3 := congrArg Mat.a h
  have h4 := congrArg Mat.s h
  simp only [mul, matL] at h1 h2 h3 h4
  ext <;> linarith

/-- `L X = R Y` with `X`, `Y` nonnegative forces `det X = 0`. -/
theorem cross_det_zero {X Y : Mat} (hX : NonNeg X) (hY : NonNeg Y)
    (h : mul matL X = mul matR Y) : det X = 0 := by
  obtain ⟨x1, x2, x3, x4⟩ := hX
  obtain ⟨y1, y2, y3, y4⟩ := hY
  have h1 := congrArg Mat.q h
  have h2 := congrArg Mat.b h
  have h3 := congrArg Mat.a h
  have h4 := congrArg Mat.s h
  simp only [mul, matL, matR] at h1 h2 h3 h4
  have ha : X.a = 0 := by linarith
  have hs : X.s = 0 := by linarith
  simp [det, ha, hs]

theorem not_balanced_R (M : Mat) (hM : NonNeg M) : ¬ Balanced (mul matR M) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  simp only [Balanced, mul, matR]
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith

theorem not_balanced_L (M : Mat) (hM : NonNeg M) : ¬ Balanced (mul matL M) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  simp only [Balanced, mul, matL]
  rintro (⟨h, -⟩ | ⟨-, h⟩) <;> linarith

theorem det_lrMat_mul (W : List Bool) (B : Mat) : det (mul (lrMat W) B) = det B := by
  rw [det_mul, (lrMat_props W).2, one_mul]

/-- Uniqueness of the factorization: a word in `R`, `L` times a nonnegative row-balanced matrix
of nonzero determinant determines both factors. -/
theorem lr_unique : ∀ (O1 O2 : List Bool) (B1 B2 : Mat), NonNeg B1 → Balanced B1 → NonNeg B2 →
    Balanced B2 → det B1 ≠ 0 → mul (lrMat O1) B1 = mul (lrMat O2) B2 → O1 = O2 ∧ B1 = B2 := by
  intro O1
  induction O1 with
  | nil =>
    intro O2 B1 B2 _ hb1 hB2 _ _ h
    cases O2 with
    | nil =>
      rw [lrMat_nil, matI_mul, matI_mul] at h
      exact ⟨rfl, h⟩
    | cons c O2 =>
      exfalso
      have hM := nonNeg_mul _ _ (lrMat_props O2).1 hB2
      rw [lrMat_nil, matI_mul] at h
      cases c
      · rw [lrMat_false, Mat.mul_assoc] at h
        rw [h] at hb1
        exact not_balanced_L _ hM hb1
      · rw [lrMat_true, Mat.mul_assoc] at h
        rw [h] at hb1
        exact not_balanced_R _ hM hb1
  | cons c O1 ih =>
    intro O2 B1 B2 hB1 hb1 hB2 hb2 hd h
    have hM1 := nonNeg_mul _ _ (lrMat_props O1).1 hB1
    have hdd : det B1 = det B2 := by
      have e := congrArg det h
      rwa [det_lrMat_mul, det_lrMat_mul] at e
    have hd1 : det (mul (lrMat O1) B1) ≠ 0 := by rw [det_lrMat_mul]; exact hd
    cases O2 with
    | nil =>
      exfalso
      rw [lrMat_nil, matI_mul] at h
      cases c
      · rw [lrMat_false, Mat.mul_assoc] at h
        rw [← h] at hb2
        exact not_balanced_L _ hM1 hb2
      · rw [lrMat_true, Mat.mul_assoc] at h
        rw [← h] at hb2
        exact not_balanced_R _ hM1 hb2
    | cons d O2 =>
      have hM2 := nonNeg_mul _ _ (lrMat_props O2).1 hB2
      have hd2 : det (mul (lrMat O2) B2) ≠ 0 := by rw [det_lrMat_mul, ← hdd]; exact hd
      cases c <;> cases d
      · rw [lrMat_false, lrMat_false, Mat.mul_assoc, Mat.mul_assoc] at h
        obtain ⟨e1, e2⟩ := ih O2 B1 B2 hB1 hb1 hB2 hb2 hd (matL_cancel h)
        exact ⟨by rw [e1], e2⟩
      · exfalso
        rw [lrMat_false, lrMat_true, Mat.mul_assoc, Mat.mul_assoc] at h
        exact hd1 (cross_det_zero hM1 hM2 h)
      · exfalso
        rw [lrMat_true, lrMat_false, Mat.mul_assoc, Mat.mul_assoc] at h
        exact hd2 (cross_det_zero hM2 hM1 h.symm)
      · rw [lrMat_true, lrMat_true, Mat.mul_assoc, Mat.mul_assoc] at h
        obtain ⟨e1, e2⟩ := ih O2 B1 B2 hB1 hb1 hB2 hb2 hd (matR_cancel h)
        exact ⟨by rw [e1], e2⟩

/-- The prefix law: if a word in `R`, `L` times a nonnegative row-balanced matrix of positive
determinant equals a word `W` times a matrix `K` with first column `(K.q, 0)`, `K.q > 0`,
then the first word is a prefix of `W` or `W` followed by a run of `R`. -/
theorem lr_prefix : ∀ (O W : List Bool) (B K : Mat), NonNeg B → Balanced B → 0 < det B →
    0 < K.q → K.a = 0 → mul (lrMat O) B = mul (lrMat W) K →
    (∃ Z, W = O ++ Z ∧ B = mul (lrMat Z) K) ∨
      (∃ j, O = W ++ List.replicate j true ∧ K = mul (lrMat (List.replicate j true)) B) := by
  intro O
  induction O with
  | nil =>
    intro W B K _ _ _ _ _ h
    refine Or.inl ⟨W, rfl, ?_⟩
    rw [← h, lrMat_nil, matI_mul]
  | cons c O ih =>
    intro W B K hB hb hd hKq hKa h
    obtain ⟨hL0, -⟩ := lrMat_props O
    have hM := nonNeg_mul _ _ hL0 hB
    have hBq : 0 < B.q := by
      have h1 := (balanced_bound B hB hb (det B) hd rfl).1
      linarith [hB.2.2.1]
    have hq1 : 0 < (mul (lrMat O) B).q := by
      have h1 := lrMat_q_pos O
      have h2 := hL0.2.1
      have h3 := hB.2.2.1
      simp only [mul]
      nlinarith
    cases W with
    | nil =>
      rw [lrMat_nil, matI_mul] at h
      cases c
      · exfalso
        rw [lrMat_false, Mat.mul_assoc] at h
        have h1 := congrArg Mat.q h
        have h3 := congrArg Mat.a h
        simp only [mul, matL] at h1 h3
        have := hM.2.2.1
        simp only [mul] at hq1 this
        nlinarith
      · rw [lrMat_true, Mat.mul_assoc] at h
        generalize hM1 : mul (lrMat O) B = M1 at h hM hq1
        have h1 := congrArg Mat.q h
        have h2 := congrArg Mat.b h
        have h3 := congrArg Mat.a h
        have h4 := congrArg Mat.s h
        simp only [mul, matR] at h1 h2 h3 h4
        have eM : M1 = mul (lrMat []) ⟨K.q, K.b - K.s, 0, K.s⟩ := by
          rw [lrMat_nil, matI_mul]
          ext
          · change M1.q = K.q
            linarith
          · change M1.b = K.b - K.s
            linarith
          · change M1.a = 0
            linarith
          · change M1.s = K.s
            linarith
        rcases ih [] B ⟨K.q, K.b - K.s, 0, K.s⟩ hB hb hd hKq rfl (hM1.trans eM) with
          ⟨Z, hZ, hBZ⟩ | ⟨j, hj, hKj⟩
        · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hZ.symm
          refine Or.inr ⟨1, rfl, ?_⟩
          rw [← h, ← hM1, hBZ]
          ext <;> simp [lrMat, mul, matR, matI]
        · refine Or.inr ⟨j + 1, ?_, ?_⟩
          · rw [hj]
            simp [List.replicate_succ]
          · rw [← h, List.replicate_succ, lrMat_true, Mat.mul_assoc, ← hKj, eM, lrMat_nil,
              matI_mul]
    | cons d W =>
      cases c <;> cases d
      · rw [lrMat_false, lrMat_false, Mat.mul_assoc, Mat.mul_assoc] at h
        rcases ih W B K hB hb hd hKq hKa (matL_cancel h) with ⟨Z, hZ, hBZ⟩ | ⟨j, hj, hKj⟩
        · exact Or.inl ⟨Z, by rw [hZ]; rfl, hBZ⟩
        · exact Or.inr ⟨j, by rw [hj]; rfl, hKj⟩
      · exfalso
        rw [lrMat_false, lrMat_true, Mat.mul_assoc, Mat.mul_assoc] at h
        have h1 := congrArg Mat.q h
        have h3 := congrArg Mat.a h
        simp only [mul, matL, matR] at h1 h3
        have hW := lrMat_q_pos W
        have hW2 := (lrMat_props W).1.2.1
        have hMa := hM.2.2.1
        simp only [mul] at hMa
        rw [hKa] at h1 h3
        nlinarith
      · exfalso
        rw [lrMat_true, lrMat_false, Mat.mul_assoc, Mat.mul_assoc] at h
        have h1 := congrArg Mat.q h
        have h3 := congrArg Mat.a h
        simp only [mul, matL, matR] at h1 h3
        have hW3 := (lrMat_props W).1.2.2.1
        simp only [mul] at hq1
        rw [hKa] at h1 h3
        nlinarith
      · rw [lrMat_true, lrMat_true, Mat.mul_assoc, Mat.mul_assoc] at h
        rcases ih W B K hB hb hd hKq hKa (matR_cancel h) with ⟨Z, hZ, hBZ⟩ | ⟨j, hj, hKj⟩
        · exact Or.inl ⟨Z, by rw [hZ]; rfl, hBZ⟩
        · exact Or.inr ⟨j, by rw [hj]; rfl, hKj⟩

/-- A run of the transducer from the state `B`: the path `U` is read, the path `O` is written,
and the run stops in the nonnegative row-balanced state `B'`. -/
def Run (B : Mat) (U O : List Bool) (B' : Mat) : Prop :=
  mul B (lrMat U) = mul (lrMat O) B' ∧ NonNeg B' ∧ Balanced B'

theorem run_exists (B : Mat) (hB : NonNeg B) (hd : det B ≠ 0) (U : List Bool) :
    ∃ O B', Run B U O B' ∧ det B' = det B := by
  obtain ⟨h1, h2⟩ := lrMat_props U
  have hP := nonNeg_mul _ _ hB h1
  have hPd : det (mul B (lrMat U)) = det B := by rw [det_mul, h2, mul_one]
  set P := mul B (lrMat U) with hPdef
  obtain ⟨O, B', e, hn, hb, hdd⟩ := raney_factor (P.q + P.b + P.a + P.s).toNat P hP
    (by rw [hPd]; exact hd) (Int.self_le_toNat _)
  exact ⟨O, B', ⟨e, hn, hb⟩, by rw [hdd, hPd]⟩

theorem run_unique {B B1 B2 : Mat} {U O1 O2 : List Bool} (hd : det B ≠ 0)
    (h1 : Run B U O1 B1) (h2 : Run B U O2 B2) : O1 = O2 ∧ B1 = B2 := by
  have hd1 : det B1 ≠ 0 := by
    have e := congrArg det h1.1
    rw [det_mul, (lrMat_props U).2, mul_one, det_lrMat_mul] at e
    rw [← e]
    exact hd
  exact lr_unique O1 O2 B1 B2 h1.2.1 h1.2.2 h2.2.1 h2.2.2 hd1 (h1.1.symm.trans h2.1)

theorem run_append {B B1 B2 : Mat} {U V O1 O2 : List Bool} (h1 : Run B U O1 B1)
    (h2 : Run B1 V O2 B2) : Run B (U ++ V) (O1 ++ O2) B2 := by
  refine ⟨?_, h2.2⟩
  calc mul B (lrMat (U ++ V)) = mul (mul B (lrMat U)) (lrMat V) := by
        rw [lrMat_append, Mat.mul_assoc]
    _ = mul (lrMat O1) (mul B1 (lrMat V)) := by rw [h1.1, Mat.mul_assoc]
    _ = mul (lrMat O1) (mul (lrMat O2) B2) := by rw [h2.1]
    _ = mul (lrMat (O1 ++ O2)) B2 := by rw [lrMat_append, Mat.mul_assoc]

/-- The states of a run from a state of determinant `D > 0` lie in the finite set of
row-balanced matrices of determinant `D`. -/
theorem run_state_bound {B B' : Mat} {U O : List Bool} (D : ℤ) (hD : 0 < D) (hdet : det B = D)
    (h : Run B U O B') : det B' = D ∧ B'.a < B'.q ∧ B'.b < B'.s ∧ B'.q + B'.s ≤ D + 1 := by
  have e : det B' = D := by
    have e0 := congrArg det h.1
    rw [det_mul, (lrMat_props U).2, mul_one, det_lrMat_mul, hdet] at e0
    exact e0.symm
  exact ⟨e, balanced_bound B' h.2.1 h.2.2 D hD e⟩

theorem conjJ_eq (B : Mat) : mul matJ (mul B matJ) = ⟨B.s, B.a, B.b, B.q⟩ := by
  ext <;> simp [mul, matJ]

theorem conjJ_mul (X Y : Mat) :
    mul matJ (mul (mul X Y) matJ) = mul (mul matJ (mul X matJ)) (mul matJ (mul Y matJ)) := by
  rw [conjJ_eq, conjJ_eq, conjJ_eq]
  ext <;> simp only [mul] <;> ring

theorem conjJ_conjJ (K : Mat) : mul matJ (mul (mul matJ (mul K matJ)) matJ) = K := by
  rw [conjJ_eq, conjJ_eq]

theorem conjJ_props (B : Mat) (hB : NonNeg B) (hb : Balanced B) :
    NonNeg (mul matJ (mul B matJ)) ∧ Balanced (mul matJ (mul B matJ)) ∧
      det (mul matJ (mul B matJ)) = det B := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  rw [conjJ_eq]
  refine ⟨⟨h4, h3, h2, h1⟩, ?_, ?_⟩
  · rcases hb with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inl ⟨y, x⟩
    · exact Or.inr ⟨y, x⟩
  · simp only [det]
    ring

/-- Conjugation by `J` exchanges `R` and `L` in a path. -/
theorem lrMat_swap (W : List Bool) : mul matJ (mul (lrMat W) matJ) = lrMat (W.map not) := by
  induction W with
  | nil =>
    rw [List.map_nil, lrMat_nil, conjJ_eq]
    rfl
  | cons c l ih =>
    cases c
    · rw [List.map_cons, Bool.not_false, lrMat_false, lrMat_true, ← ih, conjJ_eq, conjJ_eq]
      ext <;> simp only [mul, matL, matR] <;> ring
    · rw [List.map_cons, Bool.not_true, lrMat_true, lrMat_false, ← ih, conjJ_eq, conjJ_eq]
      ext <;> simp only [mul, matL, matR] <;> ring

theorem map_not_not (W : List Bool) : (W.map not).map not = W := by
  induction W with
  | nil => rfl
  | cons c l ih => simp [ih]

theorem jPow_mul_self (k : ℕ) : mul (jPow k) (jPow k) = matI := by
  unfold jPow
  split_ifs <;> ext <;> simp [mul, matI, matJ]

theorem jPow_cases (k : ℕ) : jPow k = matI ∨ jPow k = matJ := by
  unfold jPow
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem jPow_eq_of_det {X Y : List ℕ} (h : det (mat X) = det (mat Y)) :
    jPow X.length = jPow Y.length := by
  rw [det_mat, det_mat] at h
  unfold jPow
  rcases Nat.even_or_odd X.length with hx | hx <;> rcases Nat.even_or_odd Y.length with hy | hy
  · rw [if_pos (Nat.even_iff.1 hx), if_pos (Nat.even_iff.1 hy)]
  · rw [hx.neg_one_pow, hy.neg_one_pow] at h
    norm_num at h
  · rw [hx.neg_one_pow, hy.neg_one_pow] at h
    norm_num at h
  · have ex := Nat.odd_iff.1 hx
    have ey := Nat.odd_iff.1 hy
    rw [if_neg (by omega), if_neg (by omega)]

/-- The column law: if `P` has the first column `lam` times the first column of a matrix `Y` of
determinant `± 1`, then `P = Y K` with the first column of `K` equal to `(lam, 0)`. -/
theorem translate_state (P Y : Mat) (lam : ℤ) (hY : det Y = 1 ∨ det Y = -1)
    (hq : P.q = lam * Y.q) (ha : P.a = lam * Y.a) :
    ∃ K : Mat, P = mul Y K ∧ K.q = lam ∧ K.a = 0 := by
  have hd2 : det Y * det Y = 1 := by rcases hY with h | h <;> rw [h] <;> norm_num
  refine ⟨⟨lam, det Y * (Y.s * P.b - Y.b * P.s), 0, det Y * (Y.q * P.s - Y.a * P.b)⟩, ?_, rfl,
    rfl⟩
  simp only [det] at hd2 ⊢
  ext
  · simp only [mul]
    linear_combination hq
  · simp only [mul]
    linear_combination (-P.b) * hd2
  · simp only [mul]
    linear_combination ha
  · simp only [mul]
    linear_combination (-P.s) * hd2

theorem shiftMat_props (n m : ℤ) (hn : 1 ≤ n) (hm : 0 ≤ m) :
    NonNeg (shiftMat n m) ∧ det (shiftMat n m) = n ^ 2 := by
  refine ⟨⟨?_, ?_, hm, ?_⟩, ?_⟩
  · change (0 : ℤ) ≤ n
    linarith
  · change (0 : ℤ) ≤ 0
    exact le_rfl
  · change (0 : ℤ) ≤ n
    linarith
  · change n * n - m * 0 = n ^ 2
    ring

/-- The transducer of the translate by `m / n`: if `shiftMat n m` sends the column of `X` to
`lam > 0` times the column of `Y` and `X`, `Y` have the same parity, then reading any prefix
`U` of the path of `X` stops in a state of the finite set of row-balanced matrices of
determinant `n ^ 2` and writes a prefix of the path of `Y` followed by a run of one symbol. -/
theorem translate_run (n m lam : ℤ) (hn : 1 ≤ n) (hm : 0 ≤ m) (hlam : 0 < lam) (X Y : List ℕ)
    (hq : n * (mat X).q = lam * (mat Y).q)
    (ha : m * (mat X).q + n * (mat X).a = lam * (mat Y).a)
    (hdet : det (mat X) = det (mat Y)) (U V : List Bool) (hUV : lrWord true X = U ++ V) :
    ∃ O B, Run (shiftMat n m) U O B ∧ det B = n ^ 2 ∧ B.a < B.q ∧ B.b < B.s ∧
      B.q + B.s ≤ n ^ 2 + 1 ∧
      ∃ (c : Bool) (j : ℕ) (Z : List Bool), lrWord true Y ++ List.replicate j c = O ++ Z := by
  obtain ⟨hN, hNd⟩ := shiftMat_props n m hn hm
  have hpos : (0 : ℤ) < n ^ 2 := by positivity
  obtain ⟨O1, B1, h1, hd1⟩ := run_exists _ hN (by rw [hNd]; exact hpos.ne') U
  rw [hNd] at hd1
  obtain ⟨O2, B2, h2, hd2⟩ := run_exists B1 h1.2.1 (by rw [hd1]; exact hpos.ne') V
  rw [hd1] at hd2
  have h12 := run_append h1 h2
  rw [← hUV] at h12
  obtain ⟨hb1, hb2, hb3, hb4⟩ := run_state_bound (n ^ 2) hpos hNd h1
  refine ⟨O1, B1, h1, hb1, hb2, hb3, hb4, ?_⟩
  obtain ⟨K, hK, hKq, hKa⟩ := translate_state (mul (shiftMat n m) (mat X)) (mat Y) lam
    (by rw [det_mat]; exact neg_one_pow_eq_or ℤ _) (by simp only [mul, shiftMat]; linarith)
    (by simp only [mul, shiftMat]; linarith)
  have hX := (mat_lr X).1
  have hY := (mat_lr Y).1
  have hJ := jPow_eq_of_det hdet
  have hGG := jPow_mul_self X.length
  have key : mul (shiftMat n m) (lrMat (lrWord true X)) =
      mul (lrMat (lrWord true Y)) (mul (jPow X.length) (mul K (jPow X.length))) := by
    have e : mul (shiftMat n m) (mul (lrMat (lrWord true X)) (jPow X.length)) =
        mul (mul (lrMat (lrWord true Y)) (jPow X.length)) K := by
      rw [← hX, hK, hY, ← hJ]
    calc mul (shiftMat n m) (lrMat (lrWord true X))
        = mul (mul (shiftMat n m) (mul (lrMat (lrWord true X)) (jPow X.length)))
            (jPow X.length) := by
          rw [Mat.mul_assoc, Mat.mul_assoc, hGG, mul_matI]
      _ = mul (lrMat (lrWord true Y)) (mul (jPow X.length) (mul K (jPow X.length))) := by
          rw [e, Mat.mul_assoc, Mat.mul_assoc]
  have eq : mul (lrMat (O1 ++ O2)) B2 =
      mul (lrMat (lrWord true Y)) (mul (jPow X.length) (mul K (jPow X.length))) :=
    h12.1.symm.trans key
  have hd2' : 0 < det B2 := by rw [hd2]; exact hpos
  rcases jPow_cases X.length with hG | hG
  · rw [hG, matI_mul, mul_matI] at eq
    rcases lr_prefix _ _ B2 K h12.2.1 h12.2.2 hd2' (by rw [hKq]; exact hlam) hKa eq with
      ⟨Z, hZ, -⟩ | ⟨j, hj, -⟩
    · exact ⟨true, 0, O2 ++ Z, by rw [hZ]; simp⟩
    · exact ⟨true, j, O2, by rw [← hj]⟩
  · rw [hG] at eq
    have eq2 : mul matJ (mul (mul (lrMat (O1 ++ O2)) B2) matJ) =
        mul matJ (mul (mul (lrMat (lrWord true Y)) (mul matJ (mul K matJ))) matJ) := by
      rw [eq]
    rw [conjJ_mul, conjJ_mul, lrMat_swap, lrMat_swap, conjJ_conjJ] at eq2
    obtain ⟨c1, c2, c3⟩ := conjJ_props B2 h12.2.1 h12.2.2
    rcases lr_prefix _ _ _ K c1 c2 (by rw [c3]; exact hd2') (by rw [hKq]; exact hlam) hKa eq2 with
      ⟨Z, hZ, -⟩ | ⟨j, hj, -⟩
    · have e := congrArg (List.map not) hZ
      rw [map_not_not, List.map_append, map_not_not] at e
      exact ⟨false, 0, O2 ++ Z.map not, by rw [e]; simp⟩
    · have e := congrArg (List.map not) hj
      rw [map_not_not, List.map_append, map_not_not, List.map_replicate] at e
      exact ⟨false, j, O2, e.symm⟩

end ZarembaSeven
