import ZarembaSeven.CongruenceEscape

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups

/-! The graded pieces of a subgroup of SL(2, ℤ / 7 ^ (a + 1)) along the congruence kernels.

An element x of the congruence kernel of level j is x = 1 + 7 ^ j X for a matrix X over
ℤ / 7 ^ (a + 1) (mem_congruenceKernel_iff). For j < a + 1 the residue of X modulo 7 does not
depend on X, and it is the digit of level j of x (levelDigit, levelDigit_eq_of_sub_one_eq). For
j ≥ 1 the digit is additive on the kernel of level j (levelDigit_mul), vanishes exactly on the
kernel of level j + 1 (levelDigit_eq_zero_iff), is traceless (trace_levelDigit), turns conjugation
into conjugation modulo 7 (levelDigit_conj), carries seventh powers one level up
(levelDigit_pow_seven) and commutators to brackets (levelDigit_commutator).

The graded piece of level j of a subgroup H is the set of digits of level j of the elements of H
in the kernel of level j (gradedPiece). It is an additive subgroup of the 2 × 2 matrices over
ℤ / 7, so it has 7 ^ d elements for its dimension d over ℤ / 7 (card_gradedPiece_eq_pow_finrank);
it is traceless, invariant under conjugation by H modulo 7 (conj_mem_gradedPiece), grows with the
level (gradedPiece_subset_succ) and is closed under brackets of levels i, j into level i + j
(commutator_mem_gradedPiece). Its size is the size of the layer (H ∩ K_j) / (H ∩ K_(j+1))
(card_inf_congruenceKernel_eq), the layers multiply to the size of H ∩ K_1
(card_inf_congruenceKernel_one_eq_prod), and the index of H times the product of the sizes of its
graded pieces is at most 7 ^ (3 a + 4) (index_mul_prod_card_gradedPiece_le). -/

section CongruenceGradedPieces

/-- Reduction from ℤ / 7 ^ (a + 1) to ℤ / 7. -/
def residueSeven (a : ℕ) : ZMod (7 ^ (a + 1)) →+* ZMod 7 :=
  ZMod.castHom (dvd_pow_self 7 (Nat.succ_ne_zero a)) (ZMod 7)

theorem residueSeven_apply (a : ℕ) (z : ZMod (7 ^ (a + 1))) :
    residueSeven a z = (z.val : ZMod 7) := by
  rw [residueSeven, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem residueSeven_seven_pow (a j : ℕ) (hj : 1 ≤ j) :
    residueSeven a ((7 : ZMod (7 ^ (a + 1))) ^ j) = 0 := by
  rw [map_pow, map_ofNat, show (7 : ZMod 7) = 0 by decide]
  exact zero_pow (by omega)

theorem mapMatrix_residueSeven_pow_smul (a j : ℕ) (hj : 1 ≤ j)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) :
    (residueSeven a).mapMatrix ((7 : ZMod (7 ^ (a + 1))) ^ j • M) = 0 := by
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    residueSeven_seven_pow a j hj, zero_mul, Matrix.zero_apply]

/-- A residue whose value is divisible by 7 ^ j is 7 ^ j times the quotient of its value. -/
theorem eq_pow_mul_of_dvd_val (a j : ℕ) (z : ZMod (7 ^ (a + 1))) (h : 7 ^ j ∣ z.val) :
    z = (7 : ZMod (7 ^ (a + 1))) ^ j * ((z.val / 7 ^ j : ℕ) : ZMod (7 ^ (a + 1))) := by
  have h1 : ((7 ^ j * (z.val / 7 ^ j) : ℕ) : ZMod (7 ^ (a + 1))) = z := by
    rw [Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]
  calc z = ((7 ^ j * (z.val / 7 ^ j) : ℕ) : ZMod (7 ^ (a + 1))) := h1.symm
    _ = (7 : ZMod (7 ^ (a + 1))) ^ j * ((z.val / 7 ^ j : ℕ) : ZMod (7 ^ (a + 1))) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem dvd_val_of_eq_pow_mul (a j : ℕ) (hj : j ≤ a + 1) (z w : ZMod (7 ^ (a + 1)))
    (h : z = (7 : ZMod (7 ^ (a + 1))) ^ j * w) : 7 ^ j ∣ z.val := by
  have h1 : ZMod.castHom (pow_dvd_pow 7 hj) (ZMod (7 ^ j)) z = 0 := by
    rw [h, map_mul, map_pow, map_ofNat,
      show (7 : ZMod (7 ^ j)) ^ j = 0 by exact_mod_cast ZMod.natCast_self (7 ^ j), zero_mul]
  rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h1

/-- For j < a + 1, a residue killed by 7 ^ j is divisible by 7. -/
theorem residueSeven_eq_zero_of_pow_mul_eq_zero (a j : ℕ) (hj : j < a + 1)
    (z : ZMod (7 ^ (a + 1))) (h : (7 : ZMod (7 ^ (a + 1))) ^ j * z = 0) : residueSeven a z = 0 := by
  rw [residueSeven_apply, ZMod.natCast_eq_zero_iff]
  have h1 : ((7 ^ j * z.val : ℕ) : ZMod (7 ^ (a + 1))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : 7 ^ j * 7 ∣ 7 ^ j * z.val := by
    rw [← pow_succ]
    exact (pow_dvd_pow 7 (by omega)).trans h1
  exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h2

/-- The congruence kernel of level m is the set of x with x - 1 = 7 ^ m X. -/
theorem mem_congruenceKernel_iff (a m : ℕ) (hm : m ≤ a + 1) (x : SL(2, ZMod (7 ^ (a + 1)))) :
    x ∈ congruenceKernel a m hm ↔ ∃ X : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))),
      (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 = (7 : ZMod (7 ^ (a + 1))) ^ m • X := by
  rw [congruenceKernel, MonoidHom.mem_ker]
  constructor
  · intro hx
    refine ⟨Matrix.of fun i k =>
      (((((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1) i k).val / 7 ^ m : ℕ) :
        ZMod (7 ^ (a + 1))), ?_⟩
    ext i k
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    apply eq_pow_mul_of_dvd_val
    have hik := congrArg
      (fun A : SL(2, ZMod (7 ^ m)) => (A : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) i k) hx
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.SpecialLinearGroup.coe_one] at hik
    have h0 : ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))
        (((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1) i k) = 0 := by
      rw [Matrix.sub_apply, map_sub, hik]
      rcases eq_or_ne i k with rfl | hne
      · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one, sub_self]
      · simp [Matrix.one_apply_ne hne]
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
  · rintro ⟨X, hX⟩
    apply Subtype.ext
    ext i k
    have hik := congrArg (fun A => A i k) hX
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hik
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.SpecialLinearGroup.coe_one]
    rw [eq_add_of_sub_eq hik, map_add, map_mul, map_pow, map_ofNat,
      show (7 : ZMod (7 ^ m)) ^ m = 0 by exact_mod_cast ZMod.natCast_self (7 ^ m), zero_mul,
      zero_add]
    rcases eq_or_ne i k with rfl | hne
    · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · simp [Matrix.one_apply_ne hne]

/-- The digit of level j of x: the residue modulo 7 of (x - 1) / 7 ^ j, read from the values of
the entries. -/
def levelDigit (a j : ℕ) (x : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i k =>
    (((((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1) i k).val / 7 ^ j : ℕ) : ZMod 7)

/-- For j < a + 1 and any X with x - 1 = 7 ^ j X, the digit of level j of x is X modulo 7. -/
theorem levelDigit_eq_of_sub_one_eq (a j : ℕ) (hj : j < a + 1) (x : SL(2, ZMod (7 ^ (a + 1))))
    (X : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))
    (hX : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1
      = (7 : ZMod (7 ^ (a + 1))) ^ j • X) :
    levelDigit a j x = (residueSeven a).mapMatrix X := by
  ext i k
  have hik := congrArg (fun A => A i k) hX
  simp only [Matrix.smul_apply, smul_eq_mul] at hik
  have hd := dvd_val_of_eq_pow_mul a j hj.le _ _ hik
  have he := eq_pow_mul_of_dvd_val a j _ hd
  rw [levelDigit, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  have h0 : (7 : ZMod (7 ^ (a + 1))) ^ j *
      ((((((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1) i k).val / 7 ^ j : ℕ) :
        ZMod (7 ^ (a + 1))) - X i k) = 0 := by
    rw [mul_sub, ← he, hik, sub_self]
  have h1 := residueSeven_eq_zero_of_pow_mul_eq_zero a j hj _ h0
  rw [map_sub, sub_eq_zero, map_natCast] at h1
  exact h1

theorem levelDigit_one (a j : ℕ) : levelDigit a j 1 = 0 := by
  ext i k
  simp [levelDigit]


theorem levelDigit_mul (a j : ℕ) (hj : 1 ≤ j) (hja : j < a + 1) (x y : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a j hja.le) (hy : y ∈ congruenceKernel a j hja.le) :
    levelDigit a j (x * y) = levelDigit a j x + levelDigit a j y := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a j hja.le x).mp hx
  obtain ⟨Y, hY⟩ := (mem_congruenceKernel_iff a j hja.le y).mp hy
  rw [levelDigit_eq_of_sub_one_eq a j hja x X hX, levelDigit_eq_of_sub_one_eq a j hja y Y hY,
    levelDigit_eq_of_sub_one_eq a j hja (x * y)
      (X + Y + (7 : ZMod (7 ^ (a + 1))) ^ j • (X * Y)) ?_]
  · rw [map_add, map_add, mapMatrix_residueSeven_pow_smul a j hj, add_zero]
  · rw [Matrix.SpecialLinearGroup.coe_mul, eq_add_of_sub_eq hX, eq_add_of_sub_eq hY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
    abel

theorem levelDigit_eq_zero_iff (a j : ℕ) (hja : j + 1 ≤ a + 1) (x : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a j (by omega)) :
    levelDigit a j x = 0 ↔ x ∈ congruenceKernel a (j + 1) hja := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a j (by omega) x).mp hx
  rw [mem_congruenceKernel_iff]
  constructor
  · intro h0
    rw [levelDigit_eq_of_sub_one_eq a j (by omega) x X hX] at h0
    refine ⟨Matrix.of fun i k => (((X i k).val / 7 ^ 1 : ℕ) : ZMod (7 ^ (a + 1))), ?_⟩
    rw [hX, pow_succ (7 : ZMod (7 ^ (a + 1))) j, mul_smul]
    congr 1
    ext i k
    have hik := congrArg (fun A => A i k) h0
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, residueSeven_apply,
      ZMod.natCast_eq_zero_iff] at hik
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have he := eq_pow_mul_of_dvd_val a 1 (X i k) (by rw [pow_one]; exact hik)
    rw [pow_one] at he
    rw [pow_one]
    exact he
  · rintro ⟨Y, hY⟩
    rw [levelDigit_eq_of_sub_one_eq a j (by omega) x ((7 : ZMod (7 ^ (a + 1))) ^ 1 • Y)
        (by rw [hY, smul_smul, ← pow_add]),
      mapMatrix_residueSeven_pow_smul a 1 le_rfl]

theorem trace_levelDigit (a j : ℕ) (hj : 1 ≤ j) (hja : j < a + 1) (x : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a j hja.le) : (levelDigit a j x).trace = 0 := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a j hja.le x).mp hx
  rw [levelDigit_eq_of_sub_one_eq a j hja x X hX, Matrix.trace_fin_two]
  have hd := Matrix.SpecialLinearGroup.det_coe x
  rw [Matrix.det_fin_two] at hd
  have e : ∀ i k, (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) i k =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) i k +
        (7 : ZMod (7 ^ (a + 1))) ^ j * X i k := by
    intro i k
    have hik := congrArg (fun A => A i k) hX
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hik
    rw [← hik]
    ring
  rw [e 0 0, e 0 1, e 1 0, e 1 1] at hd
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at hd
  have h0 : (7 : ZMod (7 ^ (a + 1))) ^ j * (X 0 0 + X 1 1 +
      (7 : ZMod (7 ^ (a + 1))) ^ j * (X 0 0 * X 1 1 - X 0 1 * X 1 0)) = 0 := by
    linear_combination hd
  have h1 := residueSeven_eq_zero_of_pow_mul_eq_zero a j hja _ h0
  rw [map_add, map_add, map_mul, residueSeven_seven_pow a j hj, zero_mul, add_zero] at h1
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using h1

theorem levelDigit_conj (a j : ℕ) (hja : j < a + 1) (h x : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a j hja.le) :
    levelDigit a j (h * x * h⁻¹) =
      (Matrix.SpecialLinearGroup.map (residueSeven a) h : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
        levelDigit a j x *
          (Matrix.SpecialLinearGroup.map (residueSeven a) h⁻¹ :
            Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a j hja.le x).mp hx
  have hhh : (h : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) *
      ((h⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [levelDigit_eq_of_sub_one_eq a j hja x X hX,
    levelDigit_eq_of_sub_one_eq a j hja (h * x * h⁻¹)
      ((h : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) * X *
        ((h⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))) ?_]
  · simp only [map_mul, Matrix.SpecialLinearGroup.map_apply_coe]
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      eq_add_of_sub_eq hX, mul_add, add_mul, mul_one, hhh, Matrix.mul_smul, Matrix.smul_mul]
    abel

theorem smul_eq_seven_pow_mul (a k : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) :
    (7 : ZMod (7 ^ (a + 1))) ^ k • M =
      (7 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) ^ k * M := by
  rw [Algebra.smul_def, map_pow, map_ofNat]

/-- The seventh power of 1 + 7 ^ (i + 1) X is 1 + 7 ^ (i + 2) (X + 7 W). -/
theorem pow_seven_sub_one_eq (a i : ℕ) (x : SL(2, ZMod (7 ^ (a + 1))))
    (X : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))
    (hX : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 =
      (7 : ZMod (7 ^ (a + 1))) ^ (i + 1) • X) :
    ∃ W : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))),
      ((x ^ 7 : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 =
        (7 : ZMod (7 ^ (a + 1))) ^ (i + 1 + 1) • (X + (7 : ZMod (7 ^ (a + 1))) ^ 1 • W) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℤ, ((1 : Polynomial ℤ) + 7 ^ (i + 1) * Polynomial.X) ^ 7 =
      1 + 7 ^ (i + 1 + 1) * (Polynomial.X + 7 * P) :=
    ⟨7 ^ i * Polynomial.X ^ 2 * (3 + 5 * (7 ^ (i + 1) * Polynomial.X) +
      5 * (7 ^ (i + 1) * Polynomial.X) ^ 2 + 3 * (7 ^ (i + 1) * Polynomial.X) ^ 3 +
        (7 ^ (i + 1) * Polynomial.X) ^ 4) + 7 ^ (6 * i + 4) * Polynomial.X ^ 7, by ring⟩
  have hmat := congrArg (Polynomial.aeval X) hP
  simp only [map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at hmat
  refine ⟨Polynomial.aeval X P, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_pow, eq_add_of_sub_eq hX, smul_eq_seven_pow_mul a (i + 1) X,
    smul_eq_seven_pow_mul a 1, smul_eq_seven_pow_mul a (i + 1 + 1), pow_one,
    add_comm _ (1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))), hmat, add_sub_cancel_left]

theorem pow_seven_mem_congruenceKernel (a j : ℕ) (hj : 1 ≤ j) (hja : j + 1 ≤ a + 1)
    (x : SL(2, ZMod (7 ^ (a + 1)))) (hx : x ∈ congruenceKernel a j (by omega)) :
    x ^ 7 ∈ congruenceKernel a (j + 1) hja := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a (i + 1) (by omega) x).mp hx
  obtain ⟨W, hW⟩ := pow_seven_sub_one_eq a i x X hX
  exact (mem_congruenceKernel_iff a (i + 1 + 1) hja _).mpr ⟨_, hW⟩

theorem levelDigit_pow_seven (a j : ℕ) (hj : 1 ≤ j) (hja : j + 1 < a + 1)
    (x : SL(2, ZMod (7 ^ (a + 1)))) (hx : x ∈ congruenceKernel a j (by omega)) :
    levelDigit a (j + 1) (x ^ 7) = levelDigit a j x := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a (i + 1) (by omega) x).mp hx
  obtain ⟨W, hW⟩ := pow_seven_sub_one_eq a i x X hX
  rw [levelDigit_eq_of_sub_one_eq a (i + 1 + 1) hja (x ^ 7) _ hW,
    levelDigit_eq_of_sub_one_eq a (i + 1) (by omega) x X hX, map_add,
    mapMatrix_residueSeven_pow_smul a 1 le_rfl, add_zero]

/-- The commutator of 1 + 7 ^ i X and 1 + 7 ^ j Y is 1 + 7 ^ (i + j) Z with Z = XY - YX
modulo 7. -/
theorem exists_commutator_sub_one (a i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hija : i + j < a + 1)
    (x y : SL(2, ZMod (7 ^ (a + 1)))) (X Y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))
    (hX : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 = (7 : ZMod (7 ^ (a + 1))) ^ i • X)
    (hY : (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1
      = (7 : ZMod (7 ^ (a + 1))) ^ j • Y) :
    ∃ Z : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))),
      ((x * y * x⁻¹ * y⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) :
          Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 =
        (7 : ZMod (7 ^ (a + 1))) ^ (i + j) • Z ∧
      (residueSeven a).mapMatrix Z =
        (residueSeven a).mapMatrix X * (residueSeven a).mapMatrix Y -
          (residueSeven a).mapMatrix Y * (residueSeven a).mapMatrix X := by
  have hxk : x ∈ congruenceKernel a i (by omega) :=
    (mem_congruenceKernel_iff a i (by omega) x).mpr ⟨X, hX⟩
  have hyk : y ∈ congruenceKernel a j (by omega) :=
    (mem_congruenceKernel_iff a j (by omega) y).mpr ⟨Y, hY⟩
  obtain ⟨X', hX'⟩ := (mem_congruenceKernel_iff a i (by omega) x⁻¹).mp (inv_mem hxk)
  obtain ⟨Y', hY'⟩ := (mem_congruenceKernel_iff a j (by omega) y⁻¹).mp (inv_mem hyk)
  have hxx : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) *
      ((x⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hyy : (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) *
      ((y⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have e1 : ((x * y * x⁻¹ * y⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 =
      ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) * (y : Matrix (Fin 2) (Fin 2) _) -
        (y : Matrix (Fin 2) (Fin 2) _) * (x : Matrix (Fin 2) (Fin 2) _)) *
        (((x⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) *
          ((y⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))) := by
    have hyx : (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) * (x : Matrix (Fin 2) (Fin 2) _) *
        (((x⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) *
          ((y⁻¹ : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))))) =
            1 := by
      rw [mul_assoc, ← mul_assoc (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))), hxx, one_mul,
        hyy]
    rw [sub_mul, hyx]
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
  have e2 : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) * (y : Matrix (Fin 2) (Fin 2) _) -
      (y : Matrix (Fin 2) (Fin 2) _) * (x : Matrix (Fin 2) (Fin 2) _) =
        (7 : ZMod (7 ^ (a + 1))) ^ (i + j) • (X * Y - Y * X) := by
    rw [eq_add_of_sub_eq hX, eq_add_of_sub_eq hY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_sub, pow_add]
    rw [mul_comm ((7 : ZMod (7 ^ (a + 1))) ^ j) ((7 : ZMod (7 ^ (a + 1))) ^ i)]
    abel
  refine ⟨(X * Y - Y * X) * (((7 : ZMod (7 ^ (a + 1))) ^ i • X' + 1) *
      ((7 : ZMod (7 ^ (a + 1))) ^ j • Y' + 1)), ?_, ?_⟩
  · rw [e1, e2, eq_add_of_sub_eq hX', eq_add_of_sub_eq hY', Matrix.smul_mul]
  · simp only [map_mul, map_sub, map_add, map_one, mapMatrix_residueSeven_pow_smul a i hi,
      mapMatrix_residueSeven_pow_smul a j hj, zero_add, mul_one]

theorem levelDigit_commutator (a i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hija : i + j < a + 1)
    (x y : SL(2, ZMod (7 ^ (a + 1)))) (hx : x ∈ congruenceKernel a i (by omega))
    (hy : y ∈ congruenceKernel a j (by omega)) :
    levelDigit a (i + j) (x * y * x⁻¹ * y⁻¹) =
      levelDigit a i x * levelDigit a j y - levelDigit a j y * levelDigit a i x := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a i (by omega) x).mp hx
  obtain ⟨Y, hY⟩ := (mem_congruenceKernel_iff a j (by omega) y).mp hy
  obtain ⟨Z, hZ, hZr⟩ := exists_commutator_sub_one a i j hi hj hija x y X Y hX hY
  rw [levelDigit_eq_of_sub_one_eq a (i + j) hija _ Z hZ, hZr,
    levelDigit_eq_of_sub_one_eq a i (by omega) x X hX,
    levelDigit_eq_of_sub_one_eq a j (by omega) y Y hY]

/-- The graded piece of level j of H: the digits of level j of the elements of H that lie in the
congruence kernel of level j. -/
def gradedPiece (a j : ℕ) (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    Set (Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
  {X | ∃ x ∈ H, (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))),
    (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) - 1 = (7 : ZMod (7 ^ (a + 1))) ^ j • Y) ∧
      levelDigit a j x = X}

theorem mem_gradedPiece_iff (a j : ℕ) (hja : j ≤ a + 1) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (X : Matrix (Fin 2) (Fin 2) (ZMod 7)) :
    X ∈ gradedPiece a j H ↔ ∃ x ∈ H, x ∈ congruenceKernel a j hja ∧ levelDigit a j x = X := by
  simp only [gradedPiece, Set.mem_ofPred_eq, mem_congruenceKernel_iff a j hja]

/-- The graded piece of level j, 1 ≤ j ≤ a, as an additive subgroup. -/
def gradedAddSubgroup (a j : ℕ) (hj : 1 ≤ j) (hja : j < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 7)) where
  carrier := gradedPiece a j H
  zero_mem' := (mem_gradedPiece_iff a j hja.le H 0).mpr
    ⟨1, H.one_mem, Subgroup.one_mem _, levelDigit_one a j⟩
  add_mem' := by
    intro X Y hX hY
    obtain ⟨x, hxH, hxK, rfl⟩ := (mem_gradedPiece_iff a j hja.le H X).mp hX
    obtain ⟨y, hyH, hyK, rfl⟩ := (mem_gradedPiece_iff a j hja.le H Y).mp hY
    exact (mem_gradedPiece_iff a j hja.le H _).mpr ⟨x * y, H.mul_mem hxH hyH,
      Subgroup.mul_mem _ hxK hyK, levelDigit_mul a j hj hja x y hxK hyK⟩
  neg_mem' := by
    intro X hX
    obtain ⟨x, hxH, hxK, rfl⟩ := (mem_gradedPiece_iff a j hja.le H X).mp hX
    refine (mem_gradedPiece_iff a j hja.le H _).mpr ⟨x⁻¹, H.inv_mem hxH, Subgroup.inv_mem _ hxK, ?_⟩
    have h := levelDigit_mul a j hj hja x x⁻¹ hxK (Subgroup.inv_mem _ hxK)
    rw [mul_inv_cancel, levelDigit_one] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h.symm

theorem coe_gradedAddSubgroup (a j : ℕ) (hj : 1 ≤ j) (hja : j < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    (gradedAddSubgroup a j hj hja H : Set (Matrix (Fin 2) (Fin 2) (ZMod 7))) = gradedPiece a j H :=
  rfl

/-- The graded piece of level j has 7 ^ d elements, d its dimension over ℤ / 7. -/
theorem card_gradedPiece_eq_pow_finrank (a j : ℕ) (hj : 1 ≤ j) (hja : j < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    Nat.card (gradedPiece a j H) = 7 ^ Module.finrank (ZMod 7)
      (AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a j hj hja H)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := Module.natCard_eq_pow_finrank (K := ZMod 7)
    (V := AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a j hj hja H))
  rw [Nat.card_zmod] at h
  exact (show Nat.card (gradedPiece a j H) =
    Nat.card (AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a j hj hja H)) from rfl).trans h

theorem trace_eq_zero_of_mem_gradedPiece (a j : ℕ) (hj : 1 ≤ j) (hja : j < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) (X : Matrix (Fin 2) (Fin 2) (ZMod 7))
    (hX : X ∈ gradedPiece a j H) : X.trace = 0 := by
  obtain ⟨x, -, hxK, rfl⟩ := (mem_gradedPiece_iff a j hja.le H X).mp hX
  exact trace_levelDigit a j hj hja x hxK

theorem conj_mem_gradedPiece (a j : ℕ) (hja : j < a + 1) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (h : SL(2, ZMod (7 ^ (a + 1)))) (hh : h ∈ H) (X : Matrix (Fin 2) (Fin 2) (ZMod 7))
    (hX : X ∈ gradedPiece a j H) :
    (Matrix.SpecialLinearGroup.map (residueSeven a) h : Matrix (Fin 2) (Fin 2) (ZMod 7)) * X *
        (Matrix.SpecialLinearGroup.map (residueSeven a) h⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈
      gradedPiece a j H := by
  obtain ⟨x, hxH, hxK, rfl⟩ := (mem_gradedPiece_iff a j hja.le H X).mp hX
  refine (mem_gradedPiece_iff a j hja.le H _).mpr
    ⟨h * x * h⁻¹, H.mul_mem (H.mul_mem hh hxH) (H.inv_mem hh), ?_, levelDigit_conj a j hja h x hxK⟩
  exact (MonoidHom.normal_ker _).conj_mem x hxK h

theorem gradedPiece_subset_succ (a j : ℕ) (hj : 1 ≤ j) (hja : j + 1 < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) : gradedPiece a j H ⊆ gradedPiece a (j + 1) H := by
  intro X hX
  obtain ⟨x, hxH, hxK, rfl⟩ := (mem_gradedPiece_iff a j (by omega) H X).mp hX
  exact (mem_gradedPiece_iff a (j + 1) hja.le H _).mpr ⟨x ^ 7, H.pow_mem hxH 7,
    pow_seven_mem_congruenceKernel a j hj hja.le x hxK, levelDigit_pow_seven a j hj hja x hxK⟩

theorem commutator_mem_gradedPiece (a i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hija : i + j < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) (X Y : Matrix (Fin 2) (Fin 2) (ZMod 7))
    (hX : X ∈ gradedPiece a i H) (hY : Y ∈ gradedPiece a j H) :
    X * Y - Y * X ∈ gradedPiece a (i + j) H := by
  obtain ⟨x, hxH, hxK, rfl⟩ := (mem_gradedPiece_iff a i (by omega) H X).mp hX
  obtain ⟨y, hyH, hyK, rfl⟩ := (mem_gradedPiece_iff a j (by omega) H Y).mp hY
  obtain ⟨X₀, hX₀⟩ := (mem_congruenceKernel_iff a i (by omega) x).mp hxK
  obtain ⟨Y₀, hY₀⟩ := (mem_congruenceKernel_iff a j (by omega) y).mp hyK
  obtain ⟨Z, hZ, -⟩ := exists_commutator_sub_one a i j hi hj hija x y X₀ Y₀ hX₀ hY₀
  exact (mem_gradedPiece_iff a (i + j) hija.le H _).mpr ⟨x * y * x⁻¹ * y⁻¹,
    H.mul_mem (H.mul_mem (H.mul_mem hxH hyH) (H.inv_mem hxH)) (H.inv_mem hyH),
    (mem_congruenceKernel_iff a (i + j) hija.le _).mpr ⟨Z, hZ⟩,
    levelDigit_commutator a i j hi hj hija x y hxK hyK⟩

theorem congruenceKernel_succ_le (a j : ℕ) (hja : j + 1 ≤ a + 1) :
    congruenceKernel a (j + 1) hja ≤ congruenceKernel a j (by omega) := by
  intro x hx
  obtain ⟨Y, hY⟩ := (mem_congruenceKernel_iff a (j + 1) hja x).mp hx
  exact (mem_congruenceKernel_iff a j (by omega) x).mpr
    ⟨(7 : ZMod (7 ^ (a + 1))) • Y, by rw [hY, pow_succ (7 : ZMod (7 ^ (a + 1))) j, mul_smul]⟩

/-- The layer law: |H ∩ K_j| = |gradedPiece a j H| · |H ∩ K_(j+1)| for 1 ≤ j ≤ a. -/
theorem card_inf_congruenceKernel_eq (a j : ℕ) (hj : 1 ≤ j) (hja : j + 1 ≤ a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    Nat.card (H ⊓ congruenceKernel a j (by omega) : Subgroup SL(2, ZMod (7 ^ (a + 1)))) =
      Nat.card (gradedPiece a j H) *
        Nat.card (H ⊓ congruenceKernel a (j + 1) hja : Subgroup SL(2, ZMod (7 ^ (a + 1)))) := by
  have hTS : H ⊓ congruenceKernel a (j + 1) hja ≤ H ⊓ congruenceKernel a j (by omega) :=
    inf_le_inf_left H (congruenceKernel_succ_le a j hja)
  let φ : (H ⊓ congruenceKernel a j (by omega) : Subgroup SL(2, ZMod (7 ^ (a + 1)))) →*
      Multiplicative (Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
    { toFun := fun s => Multiplicative.ofAdd (levelDigit a j s)
      map_one' := by
        change Multiplicative.ofAdd (levelDigit a j 1) = 1
        rw [levelDigit_one, ofAdd_zero]
      map_mul' := fun s t => by
        change Multiplicative.ofAdd (levelDigit a j ((s : SL(2, ZMod (7 ^ (a + 1)))) * t)) = _
        rw [levelDigit_mul a j hj (by omega) s t (Subgroup.mem_inf.mp s.2).2
          (Subgroup.mem_inf.mp t.2).2, ofAdd_add] }
  have hker : φ.ker = (H ⊓ congruenceKernel a (j + 1) hja).subgroupOf
      (H ⊓ congruenceKernel a j (by omega)) := by
    ext s
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    change Multiplicative.ofAdd (levelDigit a j s) = 1 ↔ _
    rw [ofAdd_eq_one, levelDigit_eq_zero_iff a j hja s (Subgroup.mem_inf.mp s.2).2]
    exact ⟨fun h => ⟨(Subgroup.mem_inf.mp s.2).1, h⟩, fun h => h.2⟩
  have hrange : (φ.range : Set (Multiplicative (Matrix (Fin 2) (Fin 2) (ZMod 7)))) =
      Multiplicative.ofAdd '' gradedPiece a j H := by
    ext z
    simp only [MonoidHom.coe_range, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨levelDigit a j s, (mem_gradedPiece_iff a j (by omega) H _).mpr
        ⟨s, (Subgroup.mem_inf.mp s.2).1, (Subgroup.mem_inf.mp s.2).2, rfl⟩, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨x, hxH, hxK, rfl⟩ := (mem_gradedPiece_iff a j (by omega) H X).mp hX
      exact ⟨⟨x, Subgroup.mem_inf.mpr ⟨hxH, hxK⟩⟩, rfl⟩
  have hcr : Nat.card φ.range = Nat.card (gradedPiece a j H) := by
    rw [← Nat.card_image_of_injective Multiplicative.ofAdd.injective (gradedPiece a j H), ← hrange]
    rfl
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hcr, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTS).toEquiv]

/-- The layers multiply: |H ∩ K_1| is the product of the sizes of the graded pieces of levels
1, ..., a. -/
theorem card_inf_congruenceKernel_one_eq_prod (a : ℕ) (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    Nat.card (H ⊓ congruenceKernel a 1 (by omega) : Subgroup SL(2, ZMod (7 ^ (a + 1)))) =
      ∏ j ∈ Finset.Ico 1 (a + 1), Nat.card (gradedPiece a j H) := by
  have step : ∀ k (hk : k ≤ a),
      Nat.card (H ⊓ congruenceKernel a 1 (by omega) : Subgroup SL(2, ZMod (7 ^ (a + 1)))) =
        (∏ j ∈ Finset.Ico 1 (k + 1), Nat.card (gradedPiece a j H)) *
          Nat.card (H ⊓ congruenceKernel a (k + 1) (by omega) :
            Subgroup SL(2, ZMod (7 ^ (a + 1)))) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega), Finset.prod_Ico_succ_top (show 1 ≤ k + 1 by omega), mul_assoc,
        card_inf_congruenceKernel_eq a (k + 1) (by omega) (by omega) H]
  have hbot : H ⊓ congruenceKernel a (a + 1) le_rfl = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨Y, hY⟩ := (mem_congruenceKernel_iff a (a + 1) le_rfl x).mp (Subgroup.mem_inf.mp hx).2
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    rw [show (7 : ZMod (7 ^ (a + 1))) ^ (a + 1) = 0 by
      exact_mod_cast ZMod.natCast_self (7 ^ (a + 1)), zero_smul, sub_eq_zero] at hY
    rw [hY, Matrix.SpecialLinearGroup.coe_one]
  rw [step a le_rfl, hbot, Subgroup.card_bot, mul_one]

theorem card_le_of_trace_eq_zero (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 7)))
    (hS : ∀ X ∈ S, X.trace = 0) : Nat.card S ≤ 7 ^ 3 := by
  have hinj : Function.Injective (fun X : S => ((X : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0,
      (X : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1, (X : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0)) := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h00, h01, h10⟩ := h
    have tX := hS X hX
    have tY := hS Y hY
    rw [Matrix.trace_fin_two] at tX tY
    have h11 : X 1 1 = Y 1 1 := by linear_combination tX - tY - h00
    apply Subtype.ext
    change X = Y
    rw [Matrix.eta_fin_two X, Matrix.eta_fin_two Y, h00, h01, h10, h11]
  calc Nat.card S ≤ Nat.card (ZMod 7 × ZMod 7 × ZMod 7) := Nat.card_le_card_of_injective _ hinj
    _ = 7 ^ 3 := by simp only [Nat.card_prod, Nat.card_zmod]; norm_num

/-- The index law: [G : H] · ∏_(j = 1..a) |gradedPiece a j H| ≤ 7 ^ (3 a + 4). -/
theorem index_mul_prod_card_gradedPiece_le (a : ℕ) (H : Subgroup SL(2, ZMod (7 ^ (a + 1)))) :
    H.index * ∏ j ∈ Finset.Ico 1 (a + 1), Nat.card (gradedPiece a j H) ≤ 7 ^ (3 * a + 4) := by
  have h1 : H.index ≤ (H ⊓ congruenceKernel a 1 (by omega)).index :=
    Subgroup.index_antitone inf_le_left
  have h2 := Subgroup.index_mul_card (H ⊓ congruenceKernel a 1 (by omega))
  have h3 := Subgroup.index_mul_card (congruenceKernel a 1 (by omega))
  have h4 : Nat.card (congruenceKernel a 1 (by omega)) ≤ 7 ^ (3 * a) := by
    have h := card_inf_congruenceKernel_one_eq_prod a ⊤
    rw [top_inf_eq] at h
    rw [h]
    calc ∏ j ∈ Finset.Ico 1 (a + 1), Nat.card (gradedPiece a j ⊤)
        ≤ (7 ^ 3) ^ (Finset.Ico 1 (a + 1)).card :=
          Finset.prod_le_pow_card _ _ _ fun j hj => card_le_of_trace_eq_zero _ fun X hX =>
            trace_eq_zero_of_mem_gradedPiece a j (Finset.mem_Ico.mp hj).1
              (Finset.mem_Ico.mp hj).2 ⊤ X hX
      _ = 7 ^ (3 * a) := by rw [Nat.card_Ico, Nat.add_sub_cancel, ← pow_mul]
  have h5 := congruenceKernel_one_index_le a
  rw [card_inf_congruenceKernel_one_eq_prod] at h2
  calc H.index * ∏ j ∈ Finset.Ico 1 (a + 1), Nat.card (gradedPiece a j H)
      ≤ (H ⊓ congruenceKernel a 1 (by omega)).index *
          ∏ j ∈ Finset.Ico 1 (a + 1), Nat.card (gradedPiece a j H) := Nat.mul_le_mul_right _ h1
    _ = (congruenceKernel a 1 (by omega)).index *
          Nat.card (congruenceKernel a 1 (by omega)) := by rw [h2, h3]
    _ ≤ 7 ^ 4 * 7 ^ (3 * a) := Nat.mul_le_mul h5 h4
    _ = 7 ^ (3 * a + 4) := by ring

end CongruenceGradedPieces

end ZarembaSeven
