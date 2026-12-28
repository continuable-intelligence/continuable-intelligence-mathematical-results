import ZarembaSeven.LoopResidues

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Residues of the loops modulo every power of seven.

`redMat n` reduces an integer `2 × 2` matrix modulo `n`. Let `S` be a submonoid of integer
matrices of determinant one whose residues modulo seven contain every matrix of
`SL2 (ZMod 7)`. Then for every `k` its residues modulo `7 ^ k` contain every matrix of
determinant one (`sl2_cover_pow`, `sl2_cover_zmod`). The law: the layer `Layer S k` of the
matrices `X` such that `1 + 7 ^ k X` is a residue of `S` modulo `7 ^ (k + 1)` is closed under
sums and integer multiples (`layer_add`, `layer_zsmul`); at `k = 1` it contains the nilpotents
`[[0, 1], [0, 0]]`, `[[0, 0], [1, 0]]` and `[[1, -1], [1, -1]]` through the seventh power of a
lift of a unipotent residue (`unipotent_pow_seven`: `E E = 7 F` gives
`(1 + E) ^ 7 = 1 + 7 E + 49 Z`), hence every matrix whose trace is divisible by seven
(`layer_one_trace`); the seventh power carries the layer `k` into the layer `k + 1`
(`layer_pow_seven`: `(1 + 7 ^ (i + 1) X) ^ 7 = 1 + 7 ^ (i + 2) X + 7 ^ (i + 3) Y`); and through
the adjugate a matrix of determinant one modulo `7 ^ (k + 1)` is a residue modulo `7 ^ k` times
an element of the layer (`cover_succ`). For the loops of the translate automaton at the
configurations of `loop_residues_two`, `loop_residues_three` and `loop_residues_four`, every
matrix of determinant one over `ZMod (7 ^ k)` is the residue of the matrix of a loop with letters
`1..5` (`loop_residues_pow_two`, `loop_residues_pow_three`, `loop_residues_pow_four`).

No decide site. -/

/-- The entrywise reduction of an integer `2 × 2` matrix modulo `n`. -/
def redMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod n) :=
  (Int.castRingHom (ZMod n)).mapMatrix

theorem redMat_apply (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    redMat n A i j = (A i j : ZMod n) := rfl

theorem redMat_det (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (redMat n A).det = (A.det : ZMod n) :=
  (RingHom.map_det (Int.castRingHom (ZMod n)) A).symm

theorem redMat_eq_iff (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    redMat n A = redMat n B ↔ ∃ D : Matrix (Fin 2) (Fin 2) ℤ, A = B + (n : ℤ) • D := by
  constructor
  · intro h
    have hd : ∀ i j, (n : ℤ) ∣ A i j - B i j := fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) n).mp (congrFun (congrFun h i) j).symm
    refine ⟨Matrix.of fun i j => (A i j - B i j) / n, ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Int.mul_ediv_cancel' (hd i j)]
    ring
  · rintro ⟨D, rfl⟩
    ext i j
    simp only [redMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

theorem redMat_seven_pow (k : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    redMat (7 ^ k) A = redMat (7 ^ k) B ↔
      ∃ D : Matrix (Fin 2) (Fin 2) ℤ, A = B + (7 : ℤ) ^ k • D := by
  rw [redMat_eq_iff, Nat.cast_pow, Nat.cast_ofNat]

theorem intCast_mul_mat (c : ℤ) (Z : Matrix (Fin 2) (Fin 2) ℤ) :
    (c : Matrix (Fin 2) (Fin 2) ℤ) * Z = c • Z := by
  rw [zsmul_eq_mul]

theorem seven_pow_mul (m : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) :
    (7 : Matrix (Fin 2) (Fin 2) ℤ) ^ m * Z = (7 : ℤ) ^ m • Z := by
  rw [← intCast_mul_mat, Int.cast_pow, Int.cast_ofNat]

theorem seven_mul (Z : Matrix (Fin 2) (Fin 2) ℤ) :
    (7 : Matrix (Fin 2) (Fin 2) ℤ) * Z = (7 : ℤ) • Z := by
  simpa only [pow_one] using seven_pow_mul 1 Z

/-- The seventh power of `1 + E` when `E E` is divisible by seven. -/
theorem unipotent_pow_seven (E F : Matrix (Fin 2) (Fin 2) ℤ) (h : E * E = (7 : ℤ) • F) :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, (1 + E) ^ 7 = 1 + (7 : ℤ) • E + (49 : ℤ) • Z := by
  have hp : ((1 + Polynomial.X) ^ 7 : Polynomial ℤ) = 1 + 7 * Polynomial.X +
      7 * (Polynomial.X * Polynomial.X) * (3 + 5 * Polynomial.X + 5 * Polynomial.X ^ 2 +
        3 * Polynomial.X ^ 3 + Polynomial.X ^ 4) +
      Polynomial.X * Polynomial.X * (Polynomial.X * Polynomial.X) *
        (Polynomial.X * Polynomial.X) * Polynomial.X := by ring
  have h7 := congrArg (Polynomial.aeval E) hp
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at h7
  rw [h] at h7
  set Q : Matrix (Fin 2) (Fin 2) ℤ := 3 + 5 * E + 5 * E ^ 2 + 3 * E ^ 3 + E ^ 4
  refine ⟨F * Q + (7 : ℤ) • (F * F * F * E), ?_⟩
  rw [h7]
  simp only [seven_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

/-- The seventh power carries `1 + 7 ^ (i + 1) X` to `1 + 7 ^ (i + 2) X` modulo `7 ^ (i + 3)`. -/
theorem layer_pow_seven (X : Matrix (Fin 2) (Fin 2) ℤ) (i : ℕ) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, (1 + (7 : ℤ) ^ (i + 1) • X) ^ 7 =
      1 + (7 : ℤ) ^ (i + 2) • X + (7 : ℤ) ^ (i + 3) • Y := by
  have hpuv : ((7 : ℕ) : Polynomial ℤ) * 7 ^ (i + 1) * 7 ∣ ((7 : Polynomial ℤ) ^ (i + 1)) ^ 7 :=
    ⟨7 ^ (6 * i + 4), by push_cast; ring⟩
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_eq (R := Polynomial ℤ)
    (u := (7 : Polynomial ℤ) ^ (i + 1)) (v := 7) Nat.prime_seven
    (dvd_pow_self (7 : Polynomial ℤ) (by omega : i + 1 ≠ 0)) hpuv Polynomial.X
  refine ⟨Polynomial.aeval X y, ?_⟩
  have h := congrArg (Polynomial.aeval X) hy
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
    Nat.cast_ofNat] at h
  simp only [seven_mul, seven_pow_mul, smul_mul_assoc] at h
  rw [h]
  module

/-- The layer `k` of a submonoid `S`: the matrices `X` such that `1 + 7 ^ k X` is the residue of
an element of `S` modulo `7 ^ (k + 1)`. -/
def Layer (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (k : ℕ) (X : Matrix (Fin 2) (Fin 2) ℤ) :
    Prop :=
  ∃ t ∈ S, redMat (7 ^ (k + 1)) t = redMat (7 ^ (k + 1)) (1 + (7 : ℤ) ^ k • X)

theorem layer_zero (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (k : ℕ) : Layer S k 0 :=
  ⟨1, S.one_mem, by rw [smul_zero, add_zero]⟩

theorem layer_add {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)} {i : ℕ}
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : Layer S (i + 1) A) (hB : Layer S (i + 1) B) :
    Layer S (i + 1) (A + B) := by
  obtain ⟨t1, h1, e1⟩ := hA
  obtain ⟨t2, h2, e2⟩ := hB
  refine ⟨t1 * t2, S.mul_mem h1 h2, ?_⟩
  rw [map_mul, e1, e2, ← map_mul]
  refine (redMat_seven_pow _ _ _).mpr ⟨(7 : ℤ) ^ i • (A * B), ?_⟩
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

theorem layer_add_seven {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)} {k : ℕ}
    {X : Matrix (Fin 2) (Fin 2) ℤ} (Y : Matrix (Fin 2) (Fin 2) ℤ) (hX : Layer S k X) :
    Layer S k (X + (7 : ℤ) • Y) := by
  obtain ⟨t, ht, e⟩ := hX
  refine ⟨t, ht, e.trans ((redMat_seven_pow _ _ _).mpr ⟨-Y, ?_⟩)⟩
  module

theorem layer_natCast_smul {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)} {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : Layer S (i + 1) X) (n : ℕ) :
    Layer S (i + 1) ((n : ℤ) • X) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_smul] using layer_zero S (i + 1)
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact layer_add ih hX

theorem layer_zsmul {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)} {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : Layer S (i + 1) X) (z : ℤ) :
    Layer S (i + 1) (z • X) := by
  have h := layer_add_seven ((z / 7) • X) (layer_natCast_smul hX (z % 7).toNat)
  have e : ((z % 7).toNat : ℤ) • X + (7 : ℤ) • ((z / 7) • X) = z • X := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num)), smul_smul, ← add_smul,
      Int.emod_add_mul_ediv]
  rwa [e] at h

/-- The seventh power carries the layer `k` into the layer `k + 1`, for `k ≥ 1`. -/
theorem layer_succ {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)} {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : Layer S (i + 1) X) : Layer S (i + 1 + 1) X := by
  obtain ⟨t, ht, e⟩ := hX
  obtain ⟨D, hD⟩ := (redMat_seven_pow _ _ _).mp e
  obtain ⟨Y, hY⟩ := layer_pow_seven (X + (7 : ℤ) • D) i
  refine ⟨t ^ 7, S.pow_mem ht 7, (redMat_seven_pow _ _ _).mpr ⟨D + Y, ?_⟩⟩
  have ht' : t = 1 + (7 : ℤ) ^ (i + 1) • (X + (7 : ℤ) • D) := by
    rw [hD]
    module
  rw [ht', hY]
  module

/-- A lift `1 + E` in `S` of the residue `1 + e` with `e e = 0` puts `e` in the layer `1`. -/
theorem layer_one_of_sq {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)}
    (h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 → ∃ t ∈ S, redMat 7 t = M)
    (e : Matrix (Fin 2) (Fin 2) ℤ) (he : e * e = 0) (hdet : (1 + e).det = 1) : Layer S 1 e := by
  obtain ⟨t, ht, et⟩ := h1 (redMat 7 (1 + e)) (by rw [redMat_det, hdet, Int.cast_one])
  obtain ⟨D, hD⟩ := (redMat_eq_iff 7 t (1 + e)).mp et
  obtain ⟨Z, hZ⟩ := unipotent_pow_seven (e + (7 : ℤ) • D) (e * D + D * e + (7 : ℤ) • (D * D))
    (by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, he]
      module)
  refine ⟨t ^ 7, S.pow_mem ht 7, (redMat_seven_pow (1 + 1) _ _).mpr ⟨D + Z, ?_⟩⟩
  have ht' : t = 1 + (e + (7 : ℤ) • D) := by
    rw [hD, Nat.cast_ofNat]
    module
  rw [ht', hZ]
  module

/-- The layer `1` contains every matrix whose trace is divisible by seven. -/
theorem layer_one_trace {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)}
    (h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 → ∃ t ∈ S, redMat 7 t = M)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (hX : (7 : ℤ) ∣ X 0 0 + X 1 1) : Layer S 1 X := by
  obtain ⟨m, hm⟩ := hX
  have e1 : Layer S 1 !![0, 1; 0, 0] := layer_one_of_sq h1 _
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])
  have e2 : Layer S 1 !![0, 0; 1, 0] := layer_one_of_sq h1 _
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])
  have e3 : Layer S 1 !![1, -1; 1, -1] := layer_one_of_sq h1 _
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])
  have key : X = X 0 0 • !![1, -1; 1, -1] + (X 0 1 + X 0 0) • !![0, 1; 0, 0] +
      (X 1 0 - X 0 0) • !![0, 0; 1, 0] + (7 : ℤ) • !![0, 0; 0, m] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linarith
  rw [key]
  exact layer_add_seven _
    (layer_add (layer_add (layer_zsmul e3 _) (layer_zsmul e1 _)) (layer_zsmul e2 _))

/-- Every layer `k ≥ 1` contains every matrix whose trace is divisible by seven. -/
theorem layer_trace {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)}
    (h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 → ∃ t ∈ S, redMat 7 t = M)
    (i : ℕ) (X : Matrix (Fin 2) (Fin 2) ℤ) (hX : (7 : ℤ) ∣ X 0 0 + X 1 1) :
    Layer S (i + 1) X := by
  induction i with
  | zero => exact layer_one_trace h1 X hX
  | succ i ih => exact layer_succ ih

theorem det_one_add_smul (c : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) :
    (1 + c • X).det = 1 + c * (X 0 0 + X 1 1) + c ^ 2 * X.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- The residues of `S` modulo `7 ^ k` contain every matrix of determinant one modulo
`7 ^ k`. -/
def Covers (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (k : ℕ) : Prop :=
  ∀ M : Matrix (Fin 2) (Fin 2) ℤ, (7 : ℤ) ^ k ∣ M.det - 1 →
    ∃ t ∈ S, redMat (7 ^ k) t = redMat (7 ^ k) M

/-- The step from `7 ^ k` to `7 ^ (k + 1)`, `k ≥ 1`: the adjugate of a residue modulo `7 ^ k`
moves the matrix into the layer `k`. -/
theorem cover_succ {S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)} (hdet : ∀ t ∈ S, t.det = 1)
    (h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 → ∃ t ∈ S, redMat 7 t = M)
    (i : ℕ) (hc : Covers S (i + 1)) : Covers S (i + 1 + 1) := by
  intro M hM
  obtain ⟨t, ht, et⟩ := hc M (dvd_trans (pow_dvd_pow 7 (Nat.le_succ _)) hM)
  obtain ⟨D, hD⟩ := (redMat_seven_pow _ _ _).mp et.symm
  have hadj : t.adjugate * t = 1 := by rw [Matrix.adjugate_mul, hdet t ht, one_smul]
  have hadj' : t * t.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet t ht, one_smul]
  have hN : t.adjugate * M = 1 + (7 : ℤ) ^ (i + 1) • (t.adjugate * D) := by
    rw [hD, mul_add, hadj, mul_smul_comm]
  have hdetN : (t.adjugate * M).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_adjugate, hdet t ht, one_pow, one_mul]
  have htr : (7 : ℤ) ∣ (t.adjugate * D) 0 0 + (t.adjugate * D) 1 1 := by
    rw [hN, det_one_add_smul] at hdetN
    have h2 : (7 : ℤ) ^ (i + 1) * 7 ∣
        (7 : ℤ) ^ (i + 1) * ((t.adjugate * D) 0 0 + (t.adjugate * D) 1 1) := by
      have e : (7 : ℤ) ^ (i + 1) * ((t.adjugate * D) 0 0 + (t.adjugate * D) 1 1) =
          (M.det - 1) - (7 : ℤ) ^ (i + 1) * 7 * ((7 : ℤ) ^ i * (t.adjugate * D).det) := by
        rw [← hdetN]
        ring
      rw [e]
      rw [pow_succ] at hM
      exact dvd_sub hM (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).mp h2
  obtain ⟨u, hu, eu⟩ := layer_trace h1 i _ htr
  refine ⟨t * u, S.mul_mem ht hu, ?_⟩
  rw [map_mul, eu, ← hN, ← map_mul, ← _root_.mul_assoc, hadj', one_mul]

/-- The residues of `S` cover the determinant-one matrices modulo every power of seven. -/
theorem sl2_cover_pow (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (hdet : ∀ t ∈ S, t.det = 1)
    (h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 → ∃ t ∈ S, redMat 7 t = M)
    (k : ℕ) : Covers S k := by
  induction k with
  | zero =>
    intro M _
    refine ⟨1, S.one_mem, (redMat_eq_iff _ _ _).mpr ⟨1 - M, ?_⟩⟩
    rw [pow_zero, Nat.cast_one, one_smul, add_sub_cancel]
  | succ k ih =>
    cases k with
    | zero =>
      intro M hM
      rw [zero_add, pow_one] at hM ⊢
      have h0 : ((M.det - 1 : ℤ) : ZMod 7) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by exact_mod_cast hM)
      have hM' : (redMat 7 M).det = 1 := by
        rw [redMat_det]
        rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at h0
        exact h0
      exact h1 _ hM'
    | succ i => exact cover_succ hdet h1 i ih

/-- The same cover stated over `ZMod (7 ^ k)`. -/
theorem sl2_cover_zmod (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (hdet : ∀ t ∈ S, t.det = 1)
    (h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 → ∃ t ∈ S, redMat 7 t = M)
    (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k))) (hM : M.det = 1) :
    ∃ t ∈ S, redMat (7 ^ k) t = M := by
  set Mz : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (ZMod.cast (M i j) : ℤ) with hMz
  have hred : redMat (7 ^ k) Mz = M := by
    ext i j
    rw [redMat_apply, hMz, Matrix.of_apply, ZMod.intCast_zmod_cast]
  have h0 : ((Mz.det - 1 : ℤ) : ZMod (7 ^ k)) = 0 := by
    rw [Int.cast_sub, ← redMat_det, hred, hM, Int.cast_one, sub_self]
  have hdz : (7 : ℤ) ^ k ∣ Mz.det - 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact_mod_cast this
  obtain ⟨t, ht, et⟩ := sl2_cover_pow S hdet h1 k Mz hdz
  exact ⟨t, ht, et.trans hred⟩

/-- The integer matrix of a `Mat`. -/
def toInt (M : Mat) : Matrix (Fin 2) (Fin 2) ℤ := !![M.q, M.b; M.a, M.s]

theorem toInt_mul (X Y : Mat) : toInt (mul X Y) = toInt X * toInt Y := by
  simp [toInt, Mat.mul]

theorem toInt_mat_nil : toInt (mat []) = 1 := by
  simp [toInt, mat, Matrix.one_fin_two]

theorem toZMod_eq_redMat (n : ℕ) (M : Mat) : toZMod n M = redMat n (toInt M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det_toInt (M : Mat) : (toInt M).det = Mat.det M := by
  simp only [toInt, Matrix.det_fin_two_of, Mat.det]
  ring

/-- The integer matrices of the loops with letters `1..5` at one configuration. -/
def loopSubmonoid (B : Mat) (π : Bool) (r : ℕ) (hB : NonNeg B) (hb : Balanced B) :
    Submonoid (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | ∃ g, Letters g ∧ Loop B π r g ∧ toInt (mat g) = A}
  one_mem' := ⟨[], by simp [Letters], loop_nil π r hB hb, toInt_mat_nil⟩
  mul_mem' := by
    rintro _ _ ⟨g1, l1, h1, rfl⟩ ⟨g2, l2, h2, rfl⟩
    refine ⟨g1 ++ g2, fun x hx => (List.mem_append.mp hx).elim (l1 x) (l2 x),
      loop_append h1 h2, ?_⟩
    rw [mat_append, toInt_mul]

theorem loopSubmonoid_det {B : Mat} {π : Bool} {r : ℕ} {hB : NonNeg B} {hb : Balanced B} :
    ∀ t ∈ loopSubmonoid B π r hB hb, t.det = 1 := by
  rintro _ ⟨g, -, hg, rfl⟩
  rw [det_toInt, det_mat, hg.1.neg_one_pow]

/-- If the loops at a configuration reach every matrix of `SL2 (ZMod 7)`, they reach every matrix
of determinant one over `ZMod (7 ^ k)`, for every `k`. -/
theorem loop_lift (B : Mat) (π : Bool) (r : ℕ) (hB : NonNeg B) (hb : Balanced B)
    (h7 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 →
      ∃ g, Letters g ∧ Loop B π r g ∧ toZMod 7 (mat g) = M)
    (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k))) (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop B π r g ∧ toZMod (7 ^ k) (mat g) = M := by
  have h1 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 7), M.det = 1 →
      ∃ t ∈ loopSubmonoid B π r hB hb, redMat 7 t = M := by
    intro M hM
    obtain ⟨g, hl, hg, e⟩ := h7 M hM
    exact ⟨toInt (mat g), ⟨g, hl, hg, rfl⟩, by rw [← toZMod_eq_redMat, e]⟩
  obtain ⟨t, ⟨g, hl, hg, rfl⟩, e⟩ := sl2_cover_zmod _ loopSubmonoid_det h1 k M hM
  exact ⟨g, hl, hg, by rw [toZMod_eq_redMat, e]⟩

/-- Lifting at `s = 2`: every matrix of determinant one over `ZMod (7 ^ k)` is the residue of a
loop at `C*` of the translate automaton of `1 / 2`. -/
theorem loop_residues_pow_two (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k)))
    (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop loopState_two false 1 g ∧ toZMod (7 ^ k) (mat g) = M := by
  obtain ⟨O, hr, -⟩ := loop_upper_two.2.1.2
  exact loop_lift _ _ _ hr.2.1 hr.2.2 loop_residues_two k M hM

/-- Lifting at `s = 3`. -/
theorem loop_residues_pow_three (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k)))
    (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop loopState_three false 2 g ∧ toZMod (7 ^ k) (mat g) = M := by
  obtain ⟨O, hr, -⟩ := loop_upper_three.2.1.2
  exact loop_lift _ _ _ hr.2.1 hr.2.2 loop_residues_three k M hM

/-- Lifting at `s = 4`. -/
theorem loop_residues_pow_four (k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ k)))
    (hM : M.det = 1) :
    ∃ g, Letters g ∧ Loop loopState_four true 1 g ∧ toZMod (7 ^ k) (mat g) = M := by
  obtain ⟨O, hr, -⟩ := loop_upper_four.2.1.2
  exact loop_lift _ _ _ hr.2.1 hr.2.2 loop_residues_four k M hM

end ZarembaSeven
