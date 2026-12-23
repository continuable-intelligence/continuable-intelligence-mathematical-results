import MubTenMaximum.ChirpBasis
import MubTenMaximum.TurynTriple

set_option autoImplicit false

/-!
# Relation (a) holds on the MU triple `(1, F_10, chirpBasis)` of `ℂ^10`

On the MU triple `(1, F_10, chirpBasis)` of `three_mem` the balanced signs
`e₀ = (1, 1, 1, 1, 1, -1, -1, -1, -1, -1)` and `e₁ = e₂ = ((-1)^x)` give three pairwise
anticommuting involutions: `signInv 1 e₀ = diag e₀`, `signInv F_10 e₁ = S` (the shift by 5,
`fourier_mul_signs`), `signInv chirpBasis e₁ = D S Dᴴ` with `D = diag(e^{πi k²/10})`, and
`D_{j+5} conj D_j = ±i` (`ee_shift_sq`). So relation (a) on an MU triple is satisfiable at
`d = 10`: no obstruction of this form holds for every MU triple (a fourth basis is needed only
against triples such as those of `TurynTriple`). A check, not used in any proof.

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix

/-- The shift by 5 on `ℂ^10`: `S e_k = e_{k - 5}`, i.e. `S j k = 1` iff `k = j + 5`. -/
def shiftFive : Matrix (Fin 10) (Fin 10) ℂ := of fun j k => if k = j + 5 then 1 else 0

theorem shiftFive_mul_diagonal (d : Fin 10 → ℂ) :
    shiftFive * diagonal d = diagonal (fun j => d (j + 5)) * shiftFive := by
  ext j k
  simp only [shiftFive, mul_diagonal, diagonal_mul, of_apply]
  split_ifs with h
  · rw [h]; ring
  · ring

theorem diagonal_mul_shiftFive (d : Fin 10 → ℂ) :
    diagonal d * shiftFive = shiftFive * diagonal (fun j => d (j + 5)) := by
  ext j k
  simp only [shiftFive, mul_diagonal, diagonal_mul, of_apply]
  split_ifs with h
  · rw [h, add_assoc, show (5 : Fin 10) + 5 = 0 from rfl, add_zero]; ring
  · ring

theorem shiftFive_mul_apply (M : Matrix (Fin 10) (Fin 10) ℂ) (j x : Fin 10) :
    (shiftFive * M) j x = M (j + 5) x := by
  rw [mul_apply, Finset.sum_eq_single (j + 5)]
  · simp only [shiftFive, of_apply, ↓reduceIte, one_mul]
  · intro b _ hb
    simp only [shiftFive, of_apply, if_neg hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem shiftFive_mul_self : shiftFive * shiftFive = 1 := by
  ext j k
  rw [shiftFive_mul_apply]
  simp only [shiftFive, of_apply, one_apply]
  rw [add_assoc, show (5 : Fin 10) + 5 = 0 from rfl, add_zero]
  by_cases h : j = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- `ζ₁₀^5 = -1`. -/
theorem zeta_ten_pow_five : zeta 10 ^ 5 = -1 := by
  have h := (zeta_prim (by norm_num)).pow_of_dvd (by norm_num) (by norm_num : 5 ∣ 10)
  exact h.eq_neg_one_of_two_right

theorem zeta_ten_pow_mod (n : ℕ) : zeta 10 ^ n = zeta 10 ^ (n % 10) := by
  conv_lhs => rw [← Nat.mod_add_div n 10, pow_add, pow_mul, (zeta_prim (by norm_num)).pow_eq_one,
    one_pow, mul_one]

/-- `F_10 diag((-1)^x) = S F_10`. -/
theorem fourier_shift_apply (j x : Fin 10) :
    fourier 10 (j + 5) x = fourier 10 j x * (-1 : ℂ) ^ x.val := by
  rw [fourier_eq, fourier_eq, Fin.val_add, show ((5 : Fin 10) : ℕ) = 5 from rfl, pow_mul,
    ← zeta_ten_pow_mod, pow_add, zeta_ten_pow_five, mul_pow, ← pow_mul]
  ring

/-- `F_10 diag((-1)^x) = S F_10`. -/
theorem fourier_mul_signs :
    fourier 10 * diagonal (fun x : Fin 10 => (-1 : ℂ) ^ x.val) = shiftFive * fourier 10 := by
  ext j x
  rw [mul_diagonal, shiftFive_mul_apply, fourier_shift_apply]

theorem signInv_fourier_signs :
    signInv (fourier 10) (fun x : Fin 10 => (-1 : ℂ) ^ x.val) = shiftFive := by
  rw [signInv, fourier_mul_signs, Matrix.mul_assoc, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff).1 (fourier_mem_unitaryGroup (by norm_num)), Matrix.mul_one]

/-- `ee(2 t) = -1` for `t = ((j + 5) mod 10)² - j²`. -/
theorem ee_shift_sq (j : Fin 10) :
    ee ((((j + 5 : Fin 10).val : ℤ) ^ 2 - (j.val : ℤ) ^ 2) +
      (((j + 5 : Fin 10).val : ℤ) ^ 2 - (j.val : ℤ) ^ 2)) = -1 := by
  have h10 : ee 10 = -1 := by
    rw [ee, show (Real.pi * ((10 : ℤ) : ℝ) / 10 : ℝ) = Real.pi by push_cast; ring,
      Complex.exp_pi_mul_I]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (((j + 5 : Fin 10).val : ℤ) ^ 2 - (j.val : ℤ) ^ 2) +
      (((j + 5 : Fin 10).val : ℤ) ^ 2 - (j.val : ℤ) ^ 2) = 10 + 20 * m := by
    fin_cases j
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨-3, rfl⟩, ⟨-4, rfl⟩, ⟨-5, rfl⟩,
      ⟨-6, rfl⟩, ⟨-7, rfl⟩]
  rw [hm, ee_periodic, h10]

/-- The chirp phases: `D_{j+5} conj D_j = -(D_j conj D_{j+5})`. -/
theorem chirp_phase_anti (j : Fin 10) :
    ee (((j + 5 : Fin 10).val : ℤ) ^ 2) * star (ee ((j.val : ℤ) ^ 2)) =
      -(ee ((j.val : ℤ) ^ 2) * star (ee (((j + 5 : Fin 10).val : ℤ) ^ 2))) := by
  set t : ℤ := ((j + 5 : Fin 10).val : ℤ) ^ 2 - (j.val : ℤ) ^ 2
  have e1 : ee (((j + 5 : Fin 10).val : ℤ) ^ 2) * star (ee ((j.val : ℤ) ^ 2)) = ee t := by
    rw [star_ee, ← ee_add]; rfl
  have e2 : ee ((j.val : ℤ) ^ 2) * star (ee (((j + 5 : Fin 10).val : ℤ) ^ 2)) = ee (-t) := by
    rw [star_ee, ← ee_add]; congr 1; ring
  have hsq : ee t * ee t = -1 := by rw [← ee_add]; exact ee_shift_sq j
  have hinv : ee t * ee (-t) = 1 := by rw [← ee_add, add_neg_cancel, ee_zero]
  rw [e1, e2]
  calc ee t = ee t * ee t * ee (-t) * -1 * -1 := by
        rw [mul_assoc (ee t), hinv]; ring
    _ = -ee (-t) := by rw [hsq]; ring

/-- The chirp diagonal. -/
noncomputable def chirpDiag : Matrix (Fin 10) (Fin 10) ℂ :=
  diagonal (fun k : Fin 10 => ee ((k.val : ℤ) ^ 2))

theorem shiftFive_anticomm_chirp :
    shiftFive * (chirpDiag * shiftFive * chirpDiagᴴ) =
      -(chirpDiag * shiftFive * chirpDiagᴴ * shiftFive) := by
  simp only [chirpDiag, diagonal_conjTranspose]
  set D := diagonal (fun k : Fin 10 => ee ((k.val : ℤ) ^ 2))
  have l1 : shiftFive * (D * shiftFive * diagonal (star fun k : Fin 10 => ee ((k.val : ℤ) ^ 2))) =
      diagonal (fun j : Fin 10 => ee (((j + 5 : Fin 10).val : ℤ) ^ 2)) *
        diagonal (star fun k : Fin 10 => ee ((k.val : ℤ) ^ 2)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, shiftFive_mul_diagonal,
      Matrix.mul_assoc _ shiftFive shiftFive, shiftFive_mul_self, Matrix.mul_one]
  have l2 : D * shiftFive * diagonal (star fun k : Fin 10 => ee ((k.val : ℤ) ^ 2)) * shiftFive =
      D * diagonal (fun j : Fin 10 => star (ee (((j + 5 : Fin 10).val : ℤ) ^ 2))) := by
    rw [Matrix.mul_assoc (D * shiftFive),
      diagonal_mul_shiftFive (star fun k : Fin 10 => ee ((k.val : ℤ) ^ 2)), ← Matrix.mul_assoc,
      Matrix.mul_assoc D shiftFive shiftFive, shiftFive_mul_self, Matrix.mul_one]
    rfl
  rw [l1, l2, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_neg]
  congr 1
  funext j
  exact chirp_phase_anti j

/-- The balanced sign vector with antiperiod 5. -/
def signsHalf : Fin 10 → ℂ := fun j => if j.val < 5 then 1 else -1

theorem signsHalf_shift (j : Fin 10) : signsHalf (j + 5) = -signsHalf j := by
  fin_cases j <;> simp [signsHalf]

theorem diagonal_anticomm_shiftFive :
    diagonal signsHalf * shiftFive = -(shiftFive * diagonal signsHalf) := by
  rw [shiftFive_mul_diagonal, ← Matrix.neg_mul, diagonal_neg]
  congr 2
  funext j
  rw [signsHalf_shift, neg_neg]

/-- A check, not used in any proof: relation (a) holds with balanced
signs on the MU triple `(1, F_10, chirpBasis)`. -/
theorem aRel_chirp_witness :
    ∃ e : Fin 3 → Fin 10 → ℂ, (∀ x, BalancedSigns (e x)) ∧
      ARel ![signInv 1 (e 0), signInv (fourier 10) (e 1), signInv chirpBasis (e 2)] := by
  set s : Fin 10 → ℂ := fun x => (-1 : ℂ) ^ x.val
  have hs : BalancedSigns s := by
    refine ⟨fun a => ?_, ?_⟩
    · rcases neg_one_pow_eq_or ℂ a.val with h | h <;> simp [s, h]
    · simp [s, Fin.sum_univ_succ]
      norm_num
  have hh : BalancedSigns signsHalf := by
    refine ⟨fun a => ?_, ?_⟩
    · unfold signsHalf; split_ifs <;> simp
    · simp [signsHalf, Fin.sum_univ_succ]
  have h0 : signInv 1 signsHalf = diagonal signsHalf := by
    rw [signInv, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  have h2 : signInv chirpBasis s = chirpDiag * shiftFive * chirpDiagᴴ := by
    rw [show chirpBasis = chirpDiag * fourier 10 from rfl, signInv_mul_left, signInv_fourier_signs]
  have r01 : diagonal signsHalf * shiftFive = -(shiftFive * diagonal signsHalf) :=
    diagonal_anticomm_shiftFive
  have r02 : diagonal signsHalf * (chirpDiag * shiftFive * chirpDiagᴴ) =
      -(chirpDiag * shiftFive * chirpDiagᴴ * diagonal signsHalf) := by
    have hc : diagonal signsHalf * chirpDiag = chirpDiag * diagonal signsHalf := by
      rw [chirpDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext j; ring
    have hc' : diagonal signsHalf * chirpDiagᴴ = chirpDiagᴴ * diagonal signsHalf := by
      rw [chirpDiag, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext j; ring
    calc diagonal signsHalf * (chirpDiag * shiftFive * chirpDiagᴴ)
        = chirpDiag * (diagonal signsHalf * shiftFive) * chirpDiagᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc chirpDiag]
      _ = -(chirpDiag * (shiftFive * diagonal signsHalf) * chirpDiagᴴ) := by
          rw [r01, Matrix.mul_neg, Matrix.neg_mul]
      _ = -(chirpDiag * shiftFive * chirpDiagᴴ * diagonal signsHalf) := by
          rw [← Matrix.mul_assoc chirpDiag shiftFive, Matrix.mul_assoc (chirpDiag * shiftFive), hc',
            ← Matrix.mul_assoc]
  refine ⟨![signsHalf, s, s], fun x => ?_, fun x y hxy => ?_⟩
  · fin_cases x <;> simpa
  · have h1 : signInv (fourier 10) s = shiftFive := signInv_fourier_signs
    fin_cases x <;> fin_cases y <;> (try exact absurd rfl hxy) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
    · exact r01
    · exact r02
    · rw [r01, neg_neg]
    · exact shiftFive_anticomm_chirp
    · rw [r02, neg_neg]
    · rw [shiftFive_anticomm_chirp, neg_neg]

end MubTenMaximum
