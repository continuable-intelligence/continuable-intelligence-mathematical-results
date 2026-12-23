import MubTenMaximum.RamifiedParity
import MubTenMaximum.FiveAdicFrames

/-!
# The place over `5` of `ℚ(√-15)`: descent and residues

For the class of bases whose scaled entries `√10 H a b` lie in `ℚ(√-15)`:

* `five_dvd_of_norm`, `descent_five`, `integral_of_embEntries`: the `5`-integrality descent. An
  element of `ℤ[√-15]` of norm `25 t` is divisible by `5`, so a common denominator divisible by
  `5` can be divided by `5`; every such basis has `√10 q H = emb E` with `E` over `ℤ[√-15]` and
  `5 ∤ q`.
* `rho`, `iota`, `reM`, `imM`: the residues modulo `5` of the rational and irrational parts;
  `rho` is the ring map `ℤ[√-15] → 𝔽₅`, `√-15 ↦ 0`, and `reM (Mᴴ N) = (reM M)ᵀ (reM N)`,
  `imM (Mᴴ N) = (reM M)ᵀ (imM N) - (imM M)ᵀ (reM N)`.
* `frameResidues_of_integral`: integral transition matrices `Y a b` over `ℤ[√-15]` with residues
  `±q a q b`, Gram identities `(Y a b)ᴴ Y a b = m • 1` (`5 ∣ m`) and
  `k • (Y a b)ᴴ Y a c = l • (√-15 • Y b c)` (`k ≢ 0`, `k (2 q a²) ≡ l` mod `5`) give residue data
  `FrameResidues`, which do not exist (`FrameResidues.false`).
-/

namespace MubTenMaximum

namespace FiveAdic

open Matrix Finset

/-- The residue field `𝔽₅` is a field. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The ring `ℤ[√-15]`. -/
abbrev Z15 := Zsqrtd (-15)

/-- The uniformiser `√-15` of the place over `5`. -/
def w15 : Z15 := ⟨0, 1⟩

/-- The residue of the rational part: the ring map `ℤ[√-15] → 𝔽₅`, `√-15 ↦ 0`. -/
def rho : Z15 →+* ZMod 5 :=
  Zsqrtd.lift ⟨0, by
    rw [mul_zero]
    exact ((ZMod.intCast_zmod_eq_zero_iff_dvd (-15) 5).2 (by norm_num)).symm⟩

theorem rho_apply (z : Z15) : rho z = ((z.re : ℤ) : ZMod 5) := by
  simp [rho]

/-- The residue of the irrational part. -/
def iota : Z15 →+ ZMod 5 where
  toFun z := ((z.im : ℤ) : ZMod 5)
  map_zero' := by simp
  map_add' a b := by simp [Zsqrtd.im_add]

theorem iota_apply (z : Z15) : iota z = ((z.im : ℤ) : ZMod 5) := rfl

theorem rho_star (z : Z15) : rho (star z) = rho z := by
  simp [rho_apply, Zsqrtd.re_star]

theorem iota_star_mul (x y : Z15) : iota (star x * y) = rho x * iota y - iota x * rho y := by
  simp only [iota_apply, rho_apply, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring

theorem rho_w15_mul (z : Z15) : rho (w15 * z) = 0 := by
  rw [map_mul]
  simp [rho_apply, w15]

theorem iota_w15_mul (z : Z15) : iota (w15 * z) = rho z := by
  simp [iota_apply, rho_apply, w15, Zsqrtd.im_mul]

theorem iota_intCast_mul (k : ℤ) (z : Z15) : iota ((k : Z15) * z) = (k : ZMod 5) * iota z := by
  simp [iota_apply, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]

/-- The residue matrix of the rational parts. -/
def reM (M : Matrix (Fin 10) (Fin 10) Z15) : Matrix (Fin 10) (Fin 10) (ZMod 5) := M.map rho

/-- The residue matrix of the irrational parts. -/
def imM (M : Matrix (Fin 10) (Fin 10) Z15) : Matrix (Fin 10) (Fin 10) (ZMod 5) := M.map iota

theorem reM_conjTranspose_mul (M N : Matrix (Fin 10) (Fin 10) Z15) :
    reM (Mᴴ * N) = (reM M)ᵀ * reM N := by
  ext i j
  simp only [reM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, map_sum, map_mul, rho_star]

theorem imM_conjTranspose_mul (M N : Matrix (Fin 10) (Fin 10) Z15) :
    imM (Mᴴ * N) = (reM M)ᵀ * imM N - (imM M)ᵀ * reM N := by
  ext i j
  simp only [imM, reM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.sub_apply, map_sum, iota_star_mul, Finset.sum_sub_distrib]

theorem reM_w15_smul (M : Matrix (Fin 10) (Fin 10) Z15) : reM (w15 • M) = 0 := by
  ext i j
  simp only [reM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, rho_w15_mul,
    Matrix.zero_apply]

theorem imM_w15_smul (M : Matrix (Fin 10) (Fin 10) Z15) : imM (w15 • M) = reM M := by
  ext i j
  simp only [imM, reM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, iota_w15_mul]

theorem reM_intCast_smul (k : ℤ) (M : Matrix (Fin 10) (Fin 10) Z15) :
    reM ((k : Z15) • M) = (k : ZMod 5) • reM M := by
  ext i j
  simp only [reM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_intCast]

theorem imM_intCast_smul (k : ℤ) (M : Matrix (Fin 10) (Fin 10) Z15) :
    imM ((k : Z15) • M) = (k : ZMod 5) • imM M := by
  ext i j
  simp only [imM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, iota_intCast_mul]

theorem reM_intCast_smul_one (m : ℤ) :
    reM ((m : Z15) • (1 : Matrix (Fin 10) (Fin 10) Z15)) = (m : ZMod 5) • 1 := by
  rw [reM_intCast_smul]
  congr 1
  ext i j
  simp only [reM, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem imM_intCast_smul_one (m : ℤ) :
    imM ((m : Z15) • (1 : Matrix (Fin 10) (Fin 10) Z15)) = 0 := by
  rw [imM_intCast_smul]
  have : imM (1 : Matrix (Fin 10) (Fin 10) Z15) = 0 := by
    ext i j
    simp only [imM, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp [iota_apply]
  rw [this, smul_zero]

theorem smul_combination (α β : ZMod 5) (R₁ I₁ R₂ I₂ : Matrix (Fin 10) (Fin 10) (ZMod 5)) :
    (α • R₁)ᵀ * ((2 * β) • I₂) - ((2 * α) • I₁)ᵀ * (β • R₂) =
      (2 * α * β) • (R₁ᵀ * I₂ - I₁ᵀ * R₂) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  module

/-- **Residues of integral frames.** Integral transition matrices over `ℤ[√-15]` with sign
residues, Gram identities of order `0` and `√-15`-cross identities give `FrameResidues`. -/
theorem frameResidues_of_integral (Y : Fin 4 → Fin 4 → Matrix (Fin 10) (Fin 10) Z15)
    (q : Fin 4 → ℤ) (hq : ∀ a, (q a : ZMod 5) ≠ 0)
    (hsign : ∀ a b, a ≠ b → ∀ i j, rho (Y a b i j) = (q a : ZMod 5) * q b ∨
      rho (Y a b i j) = -((q a : ZMod 5) * q b))
    (hself : ∀ a b, a ≠ b → ∃ m : ℤ, (m : ZMod 5) = 0 ∧ (Y a b)ᴴ * Y a b = (m : Z15) • 1)
    (hcross : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∃ k l : ℤ, (k : ZMod 5) ≠ 0 ∧
      (k : ZMod 5) * (2 * (q a : ZMod 5) ^ 2) = l ∧
      (k : Z15) • ((Y a b)ᴴ * Y a c) = (l : Z15) • (w15 • Y b c)) :
    FrameResidues (fun a b => ((q a : ZMod 5) * q b)⁻¹ • reM (Y a b))
      (fun a b => (2 * ((q a : ZMod 5) * q b)⁻¹) • imM (Y a b)) := by
  have hne : ∀ a b, (q a : ZMod 5) * q b ≠ 0 := fun a b => mul_ne_zero (hq a) (hq b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab i j
    simp only [Matrix.smul_apply, smul_eq_mul, reM, Matrix.map_apply]
    rcases hsign a b hab i j with h | h <;> rw [h]
    · exact Or.inl (inv_mul_cancel₀ (hne a b))
    · exact Or.inr (by rw [mul_neg, inv_mul_cancel₀ (hne a b)])
  · intro a b c hab hac
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [← reM_conjTranspose_mul]
    by_cases hbc : b = c
    · subst hbc
      obtain ⟨m, hm, he⟩ := hself a b hab
      rw [he, reM_intCast_smul_one, hm, zero_smul, smul_zero, smul_zero]
    · obtain ⟨k, l, hk, _, he⟩ := hcross a b c hab hac hbc
      have h := congrArg reM he
      rw [reM_intCast_smul, reM_intCast_smul, reM_w15_smul, smul_zero] at h
      rw [(smul_eq_zero.1 h).resolve_left hk, smul_zero, smul_zero]
  · intro a b c hab hac hbc
    obtain ⟨k, l, hk, hkl, he⟩ := hcross a b c hab hac hbc
    have h := congrArg imM he
    rw [imM_intCast_smul, imM_intCast_smul, imM_w15_smul] at h
    have hI : imM ((Y a b)ᴴ * Y a c) = (2 * (q a : ZMod 5) ^ 2) • reM (Y b c) := by
      calc imM ((Y a b)ᴴ * Y a c)
          = (k : ZMod 5)⁻¹ • ((k : ZMod 5) • imM ((Y a b)ᴴ * Y a c)) := by
            rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
        _ = ((k : ZMod 5)⁻¹ * l) • reM (Y b c) := by rw [h, smul_smul]
        _ = (2 * (q a : ZMod 5) ^ 2) • reM (Y b c) := by
            rw [← hkl, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    rw [smul_combination, ← imM_conjTranspose_mul, hI, smul_smul, ← neg_smul]
    congr 1
    have h4 : (4 : ZMod 5) = -1 := by decide
    have ha := hq a
    calc 2 * ((q a : ZMod 5) * q b)⁻¹ * ((q a : ZMod 5) * q c)⁻¹ * (2 * (q a : ZMod 5) ^ 2)
        = 4 * (((q a : ZMod 5))⁻¹ * q a) * (((q a : ZMod 5))⁻¹ * q a) *
            (((q b : ZMod 5))⁻¹ * ((q c : ZMod 5))⁻¹) := by
          rw [mul_inv, mul_inv]; ring
      _ = -((q b : ZMod 5) * q c)⁻¹ := by
          rw [inv_mul_cancel₀ ha, mul_inv, h4]; ring
  · intro a b hab
    rw [smul_combination, ← imM_conjTranspose_mul]
    obtain ⟨m, _, he⟩ := hself a b hab
    rw [he, imM_intCast_smul_one, smul_zero]

/-! ### The descent at `5` -/

/-- The imaginary unit times `√15`, a square root of `-15` in `ℂ`. -/
noncomputable def r15 : ℂ := Complex.I * (Real.sqrt 15 : ℂ)

theorem r15_mul_self : r15 * r15 = ((-15 : ℤ) : ℂ) := by
  have h : (Real.sqrt 15 : ℂ) * (Real.sqrt 15 : ℂ) = 15 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  calc r15 * r15 = Complex.I * Complex.I * ((Real.sqrt 15 : ℂ) * (Real.sqrt 15 : ℂ)) := by
        unfold r15; ring
    _ = ((-15 : ℤ) : ℂ) := by rw [Complex.I_mul_I, h]; push_cast; ring

theorem conj_r15 : starRingEnd ℂ r15 = -r15 := by
  unfold r15
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- An element of `ℤ[√-15]` of norm `25 t` is divisible by `5`: `x² + 15 y² ≡ 0` forces
`5 ∣ x`, and then `3 y² ≡ 0` forces `5 ∣ y`. -/
theorem five_dvd_of_norm (z : Z15) (t : ℤ) (h : z.norm = 25 * t) : (5 : Z15) ∣ z := by
  rw [Zsqrtd.norm_def] at h
  have h15 : (15 : ZMod 5) = 0 := by decide
  have h25 : (25 : ZMod 5) = 0 := by decide
  have h6 : (6 : ZMod 5) = 1 := by decide
  have h10 : (10 : ZMod 5) = 0 := by decide
  have hre : (5 : ℤ) ∣ z.re := by
    have h1 : ((z.re : ℤ) : ZMod 5) ^ 2 = 0 := by
      have := congrArg (fun x : ℤ => (x : ZMod 5)) h
      push_cast at this
      linear_combination this - ((z.im : ZMod 5) * z.im) * h15 + (t : ZMod 5) * h25
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 ((pow_eq_zero_iff (by norm_num)).1 h1)
  obtain ⟨a, ha⟩ := hre
  have h2 : 3 * (z.im * z.im) = 5 * (t - a * a) := by
    rw [ha] at h
    linarith
  have him : (5 : ℤ) ∣ z.im := by
    have h3 : ((z.im : ℤ) : ZMod 5) ^ 2 = 0 := by
      have := congrArg (fun x : ℤ => (x : ZMod 5)) h2
      push_cast at this
      linear_combination 2 * this - ((z.im : ZMod 5) * z.im) * h6 +
        ((t : ZMod 5) - (a : ZMod 5) * a) * h10
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 ((pow_eq_zero_iff (by norm_num)).1 h3)
  obtain ⟨b, hb⟩ := him
  exact ⟨⟨a, b⟩, by rw [Zsqrtd.ext_iff]; simp [Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]⟩

/-- **The `5`-integrality descent for `ℚ(√-15)`.** A common denominator of the scaled entries of a
basis unbiased to `1` can be taken prime to `5`. -/
theorem descent_five {H : Matrix (Fin 10) (Fin 10) ℂ} (o : Unbiased 1 H) :
    ∀ Q : ℕ, 0 < Q → ∀ E : Matrix (Fin 10) (Fin 10) Z15,
      (∀ a b, emb r15_mul_self (E a b) =
        (((Q : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ) * H a b) →
      ∃ Q' : ℕ, 0 < Q' ∧ ¬ 5 ∣ Q' ∧ ∃ E' : Matrix (Fin 10) (Fin 10) Z15,
        ∀ a b, emb r15_mul_self (E' a b) =
          (((Q' : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ) * H a b := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    intro hQ E hE
    by_cases h5 : 5 ∣ Q
    · obtain ⟨Q', hQ'⟩ := h5
      have hdiv : ∀ a b, (5 : Z15) ∣ E a b := by
        intro a b
        have hn := entry_norm_emb r15_mul_self conj_r15 (by norm_num) hE o a b
        rw [hQ'] at hn
        exact five_dvd_of_norm (E a b) ((Q' : ℤ) ^ 2) (by rw [hn]; push_cast; ring)
      choose E' hE' using hdiv
      refine ih Q' (by omega) (by omega) (Matrix.of E') fun a b => ?_
      have h1 := hE a b
      rw [hE' a b, hQ'] at h1
      simp only [map_mul, map_ofNat] at h1
      rw [Matrix.of_apply]
      push_cast at h1 ⊢
      linear_combination h1 / 5
    · exact ⟨Q, hQ, h5, E, hE⟩

/-- Every basis unbiased to `1` with scaled entries in `ℚ(√-15)` has an integral form over
`ℤ[√-15]` with a common denominator prime to `5`. -/
theorem integral_of_embEntries {H : Matrix (Fin 10) (Fin 10) ℂ} (o : Unbiased 1 H)
    (h : EmbEntries r15_mul_self H) :
    ∃ Q : ℕ, 0 < Q ∧ ¬ 5 ∣ Q ∧ ∃ E : Matrix (Fin 10) (Fin 10) Z15,
      ∀ a b, emb r15_mul_self (E a b) =
        (((Q : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ) * H a b := by
  obtain ⟨Q, hQ, E, hE⟩ := common_denominator_emb r15_mul_self h
  exact descent_five o Q hQ E hE

end FiveAdic

end MubTenMaximum
