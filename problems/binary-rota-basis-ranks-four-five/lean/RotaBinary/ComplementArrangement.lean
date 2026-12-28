import RotaBinary.ComplementFrame

/-!
# The complement frame has independent column normals in odd rank

For `N = n + 1` even, the complement frame (rows `0`, `1` the standard basis, the other rows the
complement basis `w_t = J - e_t`) has a cyclic arrangement whose column normals are independent: the
conclusion of `R2' n` holds at this frame for every odd `n ≥ 3`.

Row `i` is shifted by `complementShift i` (`h = N / 2` for row `0`, `1` for row `1`, the other
nonzero indices for the complement rows); column `c` holds `e_(c+h)`, `e_(c+1)` and the complement
vectors off `{c, c + h, c + 1}`. The normal matrix is `g = J + S_0 + S_h + S_1` with `S_t` the
shift by `t`.

* `shiftMatrix_mul`: `S_a S_b = S_(a+b)`; `onesMatrix_mul_shiftMatrix`,
  `shiftMatrix_mul_onesMatrix`, `onesMatrix_mul_self`: `J S_t = S_t J = J`, `J J = N J = 0`.
* **`complementNormal_mul_self`**: `g g = S_2`; squaring is additive in characteristic two and
  `2 h = 0`, so the three shifts square to `S_0 + S_0 + S_2`. Hence `det g ≠ 0`.
* `complementFrame_entry`: `complementFrame i t k = [2 ≤ i] + [k = t]`;
  `complementFrame_column_indep`: every column is independent.
* **`complementFrame_columnNormal`**: the column normals of the arrangement are independent;
  `complementFrame_snoc_grid`: every last basis completes the frame to a grid.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The shift matrix: `shiftMatrix t c k = 1` exactly when `k = c + t`. -/
def shiftMatrix {N : ℕ} [NeZero N] (t : Fin N) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun c k => if k = c + t then 1 else 0

theorem shiftMatrix_mul {N : ℕ} [NeZero N] (s t : Fin N) :
    shiftMatrix s * shiftMatrix t = shiftMatrix (s + t) := by
  ext c d
  rw [Matrix.mul_apply, Finset.sum_eq_single (c + s) (fun k _ hk => by simp [shiftMatrix, hk])
    (by simp)]
  simp [shiftMatrix, add_assoc]

theorem shiftMatrix_zero {N : ℕ} [NeZero N] : shiftMatrix (0 : Fin N) = 1 := by
  ext c d
  simp [shiftMatrix, Matrix.one_apply, eq_comm]

theorem det_shiftMatrix_ne_zero {N : ℕ} [NeZero N] (t : Fin N) : (shiftMatrix t).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (shiftMatrix_mul t (-t))
  rw [add_neg_cancel, shiftMatrix_zero, det_one, det_mul, h, zero_mul] at h1
  exact zero_ne_one h1

/-- The all-ones matrix `J`. -/
def onesMatrix {N : ℕ} : Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun _ _ => 1

theorem onesMatrix_mul_shiftMatrix {N : ℕ} [NeZero N] (t : Fin N) :
    onesMatrix * shiftMatrix t = onesMatrix := by
  ext c d
  have e : ∀ k : Fin N, (d = k + t) ↔ (k = d - t) := fun k => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp [onesMatrix, shiftMatrix, Matrix.mul_apply, e]

theorem shiftMatrix_mul_onesMatrix {N : ℕ} [NeZero N] (t : Fin N) :
    shiftMatrix t * onesMatrix = onesMatrix := by
  ext c d
  simp [onesMatrix, shiftMatrix, Matrix.mul_apply]

theorem onesMatrix_mul_self {N : ℕ} (hN : Even N) :
    (onesMatrix : Matrix (Fin N) (Fin N) (ZMod 2)) * onesMatrix = 0 := by
  ext c d
  simp [onesMatrix, Matrix.mul_apply, hN.natCast_zmod_two]

theorem matrix_add_self {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) : M + M = 0 := by
  ext c d
  rw [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- The half index `h = (n + 1) / 2`. -/
def halfIndex (n : ℕ) : Fin (n + 1) :=
  ⟨(n + 1) / 2, by omega⟩

theorem halfIndex_add_self {n : ℕ} (hN : Even (n + 1)) : halfIndex n + halfIndex n = 0 := by
  obtain ⟨r, hr⟩ := hN
  apply Fin.ext
  rw [Fin.val_add, Fin.val_zero]
  have e : (halfIndex n : ℕ) + (halfIndex n : ℕ) = n + 1 := by
    simp only [halfIndex]
    omega
  rw [e, Nat.mod_self]

theorem fin_val_one {n : ℕ} (hn : 1 ≤ n) : ((1 : Fin (n + 1)) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

theorem add_eq_self_iff {N : ℕ} [NeZero N] (c x : Fin N) : c + x = c ↔ x = 0 :=
  ⟨fun h => by simpa using congrArg (fun y => -c + y) h, fun h => by rw [h, add_zero]⟩

/-- The shift of row `i`: `h` for row `0`, `i` for `1 ≤ i < h`, `i + 1` for `h ≤ i`. -/
def complementShift {n : ℕ} (i : Fin n) : Fin (n + 1) :=
  if (i : ℕ) = 0 then halfIndex n else if (i : ℕ) < (n + 1) / 2 then i.castSucc else i.succ

theorem complementShift_val {n : ℕ} (i : Fin n) :
    (complementShift i : ℕ) =
      if (i : ℕ) = 0 then (n + 1) / 2 else if (i : ℕ) < (n + 1) / 2 then (i : ℕ) else i + 1 := by
  unfold complementShift
  split_ifs <;> simp [halfIndex]

theorem complementShift_injective {n : ℕ} : Function.Injective (complementShift (n := n)) := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [complementShift_val, complementShift_val] at h'
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  split_ifs at h' <;> omega

theorem complementShift_ne_zero {n : ℕ} (i : Fin n) : complementShift i ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [complementShift_val, Fin.val_zero] at h'
  have := i.isLt
  split_ifs at h' <;> omega

theorem complementShift_of_lt_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : (i : ℕ) < 2) :
    complementShift i = halfIndex n ∨ complementShift i = 1 := by
  by_cases h0 : (i : ℕ) = 0
  · left
    unfold complementShift
    rw [if_pos h0]
  · right
    apply Fin.ext
    rw [complementShift_val, if_neg h0, if_pos (by omega), fin_val_one (by omega)]
    omega

theorem complementShift_of_two_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 2 ≤ (i : ℕ)) :
    complementShift i ≠ halfIndex n ∧ complementShift i ≠ 1 := by
  have hv := complementShift_val i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Fin.val h
    rw [hv] at h'
    simp only [halfIndex] at h'
    split_ifs at h' <;> omega
  · have h' := congrArg Fin.val h
    rw [hv, fin_val_one (by omega)] at h'
    split_ifs at h' <;> omega

theorem halfIndex_ne_zero {n : ℕ} (hn : 1 ≤ n) : halfIndex n ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  simp only [halfIndex, Fin.val_zero] at h'
  omega

theorem halfIndex_ne_one {n : ℕ} (hn : 3 ≤ n) : halfIndex n ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  rw [fin_val_one (by omega)] at h'
  simp only [halfIndex] at h'
  omega

theorem one_ne_zero_fin {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (n + 1)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  rw [fin_val_one hn, Fin.val_zero] at h'
  exact one_ne_zero h'

/-- The normal matrix `g = J + S_0 + S_h + S_1`. -/
def complementNormal (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  onesMatrix + (shiftMatrix 0 + shiftMatrix (halfIndex n) + shiftMatrix 1)

/-- **`g g = S_2`.** -/
theorem complementNormal_mul_self {n : ℕ} (hN : Even (n + 1)) :
    complementNormal n * complementNormal n = shiftMatrix (1 + 1) := by
  have hh := halfIndex_add_self hN
  have hZ : (shiftMatrix 0 + shiftMatrix (halfIndex n) + shiftMatrix (1 : Fin (n + 1))) *
      (shiftMatrix 0 + shiftMatrix (halfIndex n) + shiftMatrix 1) = shiftMatrix (1 + 1) := by
    simp only [add_mul, mul_add, shiftMatrix_mul, zero_add, add_zero, hh,
      add_comm (1 : Fin (n + 1)) (halfIndex n)]
    calc _ = (shiftMatrix 0 + shiftMatrix 0) + (shiftMatrix (halfIndex n) +
          shiftMatrix (halfIndex n)) + (shiftMatrix 1 + shiftMatrix 1) +
          (shiftMatrix (halfIndex n + 1) + shiftMatrix (halfIndex n + 1)) +
          shiftMatrix (1 + 1) := by abel
      _ = shiftMatrix (1 + 1) := by simp only [matrix_add_self, zero_add]
  have hJZ : onesMatrix * (shiftMatrix 0 + shiftMatrix (halfIndex n) + shiftMatrix 1) =
      (onesMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) := by
    rw [mul_add, mul_add, onesMatrix_mul_shiftMatrix, onesMatrix_mul_shiftMatrix,
      onesMatrix_mul_shiftMatrix, matrix_add_self, zero_add]
  have hZJ : (shiftMatrix 0 + shiftMatrix (halfIndex n) + shiftMatrix 1) * onesMatrix =
      (onesMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) := by
    rw [add_mul, add_mul, shiftMatrix_mul_onesMatrix, shiftMatrix_mul_onesMatrix,
      shiftMatrix_mul_onesMatrix, matrix_add_self, zero_add]
  unfold complementNormal
  generalize (shiftMatrix 0 + shiftMatrix (halfIndex n) + shiftMatrix (1 : Fin (n + 1))) = Z
    at hZ hJZ hZJ ⊢
  rw [add_mul, mul_add, mul_add, onesMatrix_mul_self hN, hJZ, hZJ, hZ, zero_add, ← add_assoc,
    matrix_add_self, zero_add]

theorem det_complementNormal_ne_zero {n : ℕ} (hN : Even (n + 1)) :
    (complementNormal n).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (complementNormal_mul_self hN)
  rw [det_mul, h, zero_mul] at h1
  exact det_shiftMatrix_ne_zero _ h1.symm

theorem complementNormal_apply {n : ℕ} (c k : Fin (n + 1)) :
    complementNormal n c k = 1 + ((if k = c + 0 then 1 else 0) +
      (if k = c + halfIndex n then 1 else 0) + (if k = c + 1 then 1 else 0)) := by
  simp only [complementNormal, onesMatrix, shiftMatrix, Matrix.add_apply, Matrix.of_apply]

theorem complementNormal_row_sum {n : ℕ} (hN : Even (n + 1)) (c : Fin (n + 1)) :
    ∑ k, complementNormal n c k = 1 := by
  simp only [complementNormal_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one,
    hN.natCast_zmod_two, zero_add]
  rw [CharTwo.add_self_eq_zero, zero_add]

/-- An entry of the complement frame: `[2 ≤ i] + [k = t]`. -/
theorem complementFrame_entry {m N : ℕ} (i : Fin m) (t k : Fin N) :
    complementFrame i t k = (if 2 ≤ (i : ℕ) then 1 else 0) + (if k = t then 1 else 0) := by
  by_cases h : (i : ℕ) < 2
  · rw [complementFrame_of_lt h, if_neg (by omega), zero_add]
    simp [Pi.single_apply]
  · rw [complementFrame_of_le (by omega), if_pos (by omega), complementBasis_apply]
    by_cases hk : k = t
    · rw [if_pos hk, if_pos hk, CharTwo.add_self_eq_zero]
    · rw [if_neg hk, if_neg hk, add_zero]

/-- Every column of the cyclic arrangement of the complement frame is independent. -/
theorem complementFrame_column_indep {n : ℕ} (c : Fin (n + 1)) :
    LinearIndependent (ZMod 2) fun i : Fin n => complementFrame i (c + complementShift i) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hk : ∀ k, (∑ i, a i * (if 2 ≤ (i : ℕ) then 1 else 0)) +
      ∑ i, a i * (if k = c + complementShift i then 1 else 0) = 0 := by
    intro k
    have h := congrFun ha k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complementFrame_entry, mul_add,
      Finset.sum_add_distrib, Pi.zero_apply] using h
  have h0 : ∑ i, a i * (if c = c + complementShift i then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [if_neg fun h => complementShift_ne_zero i ((add_eq_self_iff c _).1 h.symm), mul_zero]
  have hj : ∑ i, a i * (if c + complementShift j = c + complementShift i then (1 : ZMod 2)
      else 0) = a j := by
    simp only [add_right_inj, complementShift_injective.eq_iff, mul_ite, mul_one, mul_zero]
    simp
  have hμ := hk c
  rw [h0, add_zero] at hμ
  have hl := hk (c + complementShift j)
  rw [hj, hμ, zero_add] at hl
  exact hl

/-- **The column normals of the cyclic arrangement of the complement frame are independent**
for every odd `n ≥ 3`. -/
theorem complementFrame_columnNormal {n : ℕ} (hn : 3 ≤ n) (hN : Even (n + 1)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal complementFrame σ) := by
  refine ⟨fun i => Equiv.addRight (complementShift i),
    (linearIndependent_columnNormal_iff_coord _ _).2
      ⟨fun c => ?_, complementNormal n, det_complementNormal_ne_zero hN, fun i c => ?_⟩⟩
  · simpa only [Equiv.coe_addRight] using complementFrame_column_indep c
  · simp only [Equiv.coe_addRight]
    by_cases hi : (i : ℕ) < 2
    · rw [complementFrame_of_lt hi]
      have hv : (complementNormal n *ᵥ Pi.single (c + complementShift i) 1) c =
          complementNormal n c (c + complementShift i) := by
        simp
      rw [hv, complementNormal_apply]
      rcases complementShift_of_lt_two hn i hi with hs | hs
      · rw [hs, if_neg fun h => halfIndex_ne_zero (by omega) ((add_right_inj c).1 h),
          if_pos rfl, if_neg fun h => halfIndex_ne_one hn ((add_right_inj c).1 h), zero_add,
          add_zero, CharTwo.add_self_eq_zero]
      · rw [hs, if_neg fun h => one_ne_zero_fin (by omega) ((add_right_inj c).1 h),
          if_neg fun h => halfIndex_ne_one hn ((add_right_inj c).1 h).symm, if_pos rfl,
          zero_add, zero_add, CharTwo.add_self_eq_zero]
    · rw [complementFrame_of_le (by omega)]
      obtain ⟨hsh, hs1⟩ := complementShift_of_two_le hn i (by omega)
      have hw : complementBasis (c + complementShift i) =
          (fun _ => (1 : ZMod 2)) + Pi.single (c + complementShift i) 1 := by
        funext k
        rw [complementBasis_apply, Pi.add_apply, Pi.single_apply]
        split_ifs
        · exact (CharTwo.add_self_eq_zero 1).symm
        · rw [add_zero]
      have hv : (complementNormal n *ᵥ complementBasis (c + complementShift i)) c =
          (∑ k, complementNormal n c k) + complementNormal n c (c + complementShift i) := by
        rw [hw, Matrix.mulVec_add]
        simp [Matrix.mulVec, dotProduct]
      rw [hv, complementNormal_row_sum hN, complementNormal_apply,
        if_neg fun h => complementShift_ne_zero i ((add_right_inj c).1 h),
        if_neg fun h => hsh ((add_right_inj c).1 h), if_neg fun h => hs1 ((add_right_inj c).1 h),
        add_zero, add_zero, add_zero, CharTwo.add_self_eq_zero]

/-- Every basis of `𝔽₂ⁿ⁺¹` as a last row completes the complement frame to a grid whose columns
are bases (`exists_matching_of_normals`). -/
theorem complementFrame_snoc_grid {n : ℕ} (hn : 3 ≤ n) (hN : Even (n + 1))
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b) :
    ∃ (σ : Fin n → Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin (n + 1))), ∀ c,
      LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2)
        (fun i => complementFrame i (σ i c)) (b (τ c))) := by
  obtain ⟨σ, hσ⟩ := complementFrame_columnNormal hn hN
  obtain ⟨τ, hτ⟩ := exists_matching_of_normals complementFrame σ hσ b hb
  exact ⟨σ, τ, hτ⟩

end RotaBinary
