import CasasAlveroThreeTerm.ArchTwo

set_option autoImplicit false

/-!
# The archimedean chain ARCH-E on `F1`

The strongly silent `q` start at `15` (`fifteen_le_of_strongSilentF`: the F1-law excludes prime
powers, and the least odd number with two distinct prime factors is `3 · 5`). From `q = 15` on,
`8 q³ ≤ 2^q` and `784 q² ≤ 3^q` (`eight_mul_cube_le_two_pow`, `sq_le_three_pow`); these and the
central-binomial bounds of mathlib are the only exponential facts the chain uses.

The chain: the X-side of `archSystem_F₁` is small (`|x| < 1/2`) or in the middle regime
(`archE_xside`; X-gap and X-top are empty), and each is inconsistent with the Y-side
(`archE_ysmall`, `archE_ymid`); every constant is one of the polynomial certificates
`archE_cI1` … `archE_cI11`, valid for all `q ≥ 15`. Hence `not_normalForm_F₁_complex`
(`q ≥ 15`), NF-SS over `ℂ` on `F1` (`noNormalForm_F₁_strongSilent`) and the reduction of
`Statement` to H-CP, `LastCoreFour` and NF-SS over `ℂ` on `F2`
(`statement_of_commonPrime_lastCoreFour_F₂`).
-/

namespace CasasAlveroThreeTerm

/-- `8 q³ ≤ 2^q` from `q = 15` on (it fails at `q = 14`). -/
lemma eight_mul_cube_le_two_pow {q : ℕ} (hq : 15 ≤ q) : 8 * q ^ 3 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have : 15 * n ^ 2 ≤ n ^ 3 := by
        calc 15 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
          _ = n ^ 3 := by ring
      nlinarith
    calc 8 * (n + 1) ^ 3 ≤ 2 * (8 * n ^ 3) := by omega
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-- `784 q² ≤ 3^q` from `q = 15` on. -/
lemma sq_le_three_pow {q : ℕ} (hq : 15 ≤ q) : 784 * q ^ 2 ≤ 3 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 3 * n ^ 2 := by nlinarith
    calc 784 * (n + 1) ^ 2 ≤ 3 * (784 * n ^ 2) := by omega
      _ ≤ 3 * 3 ^ n := by omega
      _ = 3 ^ (n + 1) := by ring

/-- **THR.** A strongly silent `q` is at least `15`. -/
theorem fifteen_le_of_strongSilentF {q : ℕ} (h : StrongSilentF q) : 15 ≤ q := by
  have hS := silentF_of_strongSilentF h
  obtain ⟨hodd, hq3, -⟩ := h
  have hq0 : q ≠ 0 := by omega
  -- `q` is not a prime power
  have npow : ∀ p e : ℕ, p.Prime → q ≠ p ^ e := by
    rintro p e hp rfl
    obtain ⟨p', hp', hpq, hc⟩ := (coverAt_family₁_iff hq3 hodd).1 (coverAt_family₁ hp hq3)
    exact hc (hS.2.2 p' hp' hpq)
  set p := q.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ∣ q := Nat.minFac_dvd q
  have hodd_dvd : ∀ r : ℕ, r ∣ q → r ≠ 2 := by
    rintro r hr rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hr)
  set m := q / p ^ q.factorization p with hm
  have hqm : p ^ q.factorization p * m = q := Nat.ordProj_mul_ordCompl_eq_self q p
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hqm
    exact npow p _ hp hqm.symm
  have hm0 : m ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hqm
    exact hq0 hqm.symm
  set p₂ := m.minFac
  have hp₂ : p₂.Prime := Nat.minFac_prime hm1
  have hp₂m : p₂ ∣ m := Nat.minFac_dvd m
  have hp₂q : p₂ ∣ q := hp₂m.trans ⟨_, by rw [← hqm, mul_comm]⟩
  have hne : p₂ ≠ p := by
    intro e
    have hpm : p ∣ m := by rw [← e]; exact hp₂m
    exact Nat.not_dvd_ordCompl hp hq0 hpm
  have hle : p ≤ p₂ := Nat.minFac_le_of_dvd hp₂.two_le hp₂q
  have hp3 : 3 ≤ p := by have := hp.two_le; have := hodd_dvd p hpq; omega
  have hp₂5 : 5 ≤ p₂ := by
    have h2 := hodd_dvd p₂ hp₂q
    have h4 : p₂ ≠ 4 := by rintro e; rw [e] at hp₂; norm_num at hp₂
    omega
  have hcop : Nat.Coprime p p₂ := (Nat.coprime_primes hp hp₂).2 (Ne.symm hne)
  have hdvd : p * p₂ ∣ q := hcop.mul_dvd_of_dvd_of_dvd hpq hp₂q
  have := Nat.le_of_dvd (by omega) hdvd
  nlinarith

/-! ### Polynomial certificates of the chain (all `q ≥ 15`) -/

/-- Certificate I1 of the chain (X-gap margin);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI1 {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    (Q - 1) * (A - 1) + 2 * (2 * Q - 3) * A + 8 * (2 * Q - 1) + 32 * Q < 8 * (Q - 2) * A := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3]

/-- Certificate I2 of the chain (X-top margin);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI2 {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    (3 * Q - 5) * A + 3 * Q - 1 < 4 * (Q - 1) * (A - 1) := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3]

/-- Certificate I3 of the chain (X-small: `|w| ≤ 3/10`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI3 {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    10 * (Q - 1) * (A - 1) + 20 * (2 * Q - 3) * A * Q ^ 3 + 80 * (2 * Q - 1) * Q ^ 3
      < 96 * Q ^ 6 := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6]

/-- Certificate I5 of the chain (X-small against `T ≥ 2`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI5 {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    4 * A * (Q - 1) * (Q + 3 / 10) ^ 2 < ((Q - 2) * A) ^ 2 := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6]

/-- Certificate I6a of the chain (`16 σ ≤ 1`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI6a {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    16 * (Q + 3 / 10) ≤ (Q - 2) * A := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3]

/-- Certificate I6 of the chain (X-small against `1/2 ≤ T < 2`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI6 {Q A C : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1))
    (hC : C = Q * (Q - 1) / 2) :
    16 * (Q - 1) ^ 2 * (2 * C + 1) ^ 2 * 16 ^ 8 * (Q + 3 / 10) ^ 8 < ((Q - 2) * A) ^ 8 := by
  subst hA hC
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8, pow_nonneg hu 9, pow_nonneg hu 10,
    pow_nonneg hu 11, pow_nonneg hu 12, pow_nonneg hu 13, pow_nonneg hu 14, pow_nonneg hu 15,
    pow_nonneg hu 16, pow_nonneg hu 17, pow_nonneg hu 18, pow_nonneg hu 19, pow_nonneg hu 20,
    pow_nonneg hu 21, pow_nonneg hu 22, pow_nonneg hu 23, pow_nonneg hu 24]

/-- Certificate I7 of the chain (X-small against `T < 1/2`, `|Cy² - 1| ≥ 1/2`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI7 {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    8 * A < 64 * Q ^ 5 := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5]

/-- Certificate I8a of the chain (`Λ ≤ 28`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI8a {Q A C : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1))
    (hC : C = Q * (Q - 1) / 2) :
    3 * A ≤ 13 * C := by
  subst hA hC
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2]

/-- Certificate I8b of the chain (`ρ ≥ 3`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI8b {Q A C : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1))
    (hC : C = Q * (Q - 1) / 2) :
    192 * Q ^ 5 * (Q + 3 / 10) * C ≤ (64 * Q ^ 5 - 28) * (Q - 2) * A := by
  subst hA hC
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8]

/-- Certificate I9a of the chain (`M / N ≤ 1/10`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI9a {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    80 * (4 * (2 * Q - 3) * A + 2 * Q - 1) ≤ 64 * Q ^ 5 * (Q - 1) := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6]

/-- Certificate I9 of the chain (X-mid against `|y| ≤ 1`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI9 {Q A C : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1))
    (hC : C = Q * (Q - 1) / 2) :
    1331 * (16 * (4 * (2 * Q - 3) * A + 2 * Q - 1) + A * (Q - 1))
      < 100 * C ^ 2 * (9 * A - 10 * C) * (Q - 1) := by
  subst hA hC
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6, pow_nonneg hu 7]

/-- Certificate I10 of the chain (X-mid against `|y| > 1`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI10 {Q A C : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1))
    (hC : C = Q * (Q - 1) / 2) :
    4096 * (4 * (2 * Q - 3) * A + 2 * Q - 1)
        * ((1 + A) * (Q - 1) + 8 * (4 * (2 * Q - 3) * A + 2 * Q - 1))
      < 64 * Q ^ 5 * (C - 1) * ((Q - 2) * A - 4 * Q) * (Q - 1) := by
  subst hA hC
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
    pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8, pow_nonneg hu 9, pow_nonneg hu 10,
    pow_nonneg hu 11]

/-- Certificate I11 of the chain (`m > 0`);
`P(15 + u)` has nonnegative coefficients. -/
lemma archE_cI11 {Q A : ℝ} (hQ : 15 ≤ Q) (hA : A = Q * (2 * Q - 1)) :
    4 * Q < (Q - 2) * A := by
  subst hA
  have hu : 0 ≤ Q - 15 := by linarith
  nlinarith [hu, pow_nonneg hu 2, pow_nonneg hu 3]

/-! ### The X-side -/

/-- Power bookkeeping: `s^q = s^(q-1) s`, `s^(q+1) = s^(q-1) s²`, `s^(2q-1) = (s^(q-1))² s`,
`s^(q-1) = s^(q-2) s`, `s^(2q-1) = s^(q-2) s^(q+1)`. -/
lemma archE_pows {M : Type*} [Monoid M] {q : ℕ} (hq : 2 ≤ q) (s : M) :
    s ^ q = s ^ (q - 1) * s ∧ s ^ (q + 1) = s ^ (q - 1) * s ^ 2 ∧
      s ^ (2 * q - 1) = (s ^ (q - 1)) ^ 2 * s ∧ s ^ (q - 1) = s ^ (q - 2) * s ∧
      s ^ (2 * q - 1) = s ^ (q - 2) * s ^ (q + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_succ]; congr 1; omega
  · rw [← pow_add]; congr 1; omega
  · rw [← pow_mul, ← pow_succ]; congr 1; omega
  · rw [← pow_succ]; congr 1; omega
  · rw [← pow_add]; congr 1; omega

/-- Small `x`: `s < 1/2` gives `q³ s^(q-1) ≤ 1/4` (from `8 q³ ≤ 2^q`). -/
lemma archE_small_pow {q : ℕ} (hq : 15 ≤ q) {s : ℝ} (hs : 0 < s) (h1 : s < 1 / 2) :
    (q : ℝ) ^ 3 * s ^ (q - 1) ≤ 1 / 4 := by
  have hE := eight_mul_cube_le_two_pow hq
  have hE' : (8 : ℝ) * q ^ 3 ≤ 2 * 2 ^ (q - 1) := by
    have : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
    rw [← this]; exact_mod_cast hE
  have htp : s ^ (q - 1) * 2 ^ (q - 1) ≤ 1 := by
    have : s ^ (q - 1) ≤ (1 / 2) ^ (q - 1) := pow_le_pow_left₀ hs.le h1.le _
    calc s ^ (q - 1) * 2 ^ (q - 1) ≤ (1 / 2) ^ (q - 1) * 2 ^ (q - 1) := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have h0 : 0 ≤ s ^ (q - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hE' h0]

/-- Small `x`: `|w| ≤ 3/10` (certificate I3). -/
lemma archE_small_W {q : ℕ} (hq : 15 ≤ q) {A s W : ℝ} (hA : A = q * (2 * q - 1)) (hs : 0 < s)
    (h1 : s < 1 / 2)
    (Fw : W ≤ (2 * q - 3) * A * s ^ (q - 1) * s ^ 2 + (2 * q - 1) * s ^ (q - 1)
      + (q - 1) * (A - 1) * (s ^ (q - 1)) ^ 2 * s) : W ≤ 3 / 10 := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  have hz := archE_small_pow hq hs h1
  have c := archE_cI3 hQ hA
  set t := s ^ (q - 1)
  have ht : 0 ≤ t := by positivity
  set z := (q : ℝ) ^ 3 * t with hzdef
  have hz0 : 0 ≤ z := by positivity
  have ha : 0 ≤ (2 * (q : ℝ) - 3) * A := mul_nonneg (by linarith) (by rw [hA]; nlinarith)
  have hb : 0 ≤ ((q : ℝ) - 1) * (A - 1) := mul_nonneg (by linarith) (by rw [hA]; nlinarith)
  have hc : 0 ≤ 2 * (q : ℝ) - 1 := by linarith
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have k1 : (2 * (q : ℝ) - 3) * A * t * s ^ 2 ≤ (2 * q - 3) * A * t / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg ha ht)]
  have k2 : ((q : ℝ) - 1) * (A - 1) * t ^ 2 * s ≤ (q - 1) * (A - 1) * t ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1.le (mul_nonneg hb (sq_nonneg t))]
  have hq3 : (0 : ℝ) < q ^ 3 := by positivity
  have hq6 : (q : ℝ) ^ 6 = q ^ 3 * q ^ 3 := by ring
  have m1 : (2 * (q : ℝ) - 3) * A * q ^ 3 * z ≤ (2 * q - 3) * A * q ^ 3 / 4 :=
    by nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg ha hq3.le)]
  have m2 : (2 * (q : ℝ) - 1) * q ^ 3 * z ≤ (2 * q - 1) * q ^ 3 / 4 :=
    by nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg hc hq3.le)]
  have m3 : ((q : ℝ) - 1) * (A - 1) * z ^ 2 ≤ (q - 1) * (A - 1) / 16 := by
    have : z ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hb]
  have key : 160 * q ^ 6 * W ≤ 48 * q ^ 6 := by
    have e : 160 * (q : ℝ) ^ 6 * ((2 * q - 3) * A * t / 4 + (2 * q - 1) * t
        + (q - 1) * (A - 1) * t ^ 2 / 2)
        = 40 * ((2 * q - 3) * A * q ^ 3 * z) + 160 * ((2 * q - 1) * q ^ 3 * z)
          + 80 * ((q - 1) * (A - 1) * z ^ 2) := by rw [hzdef]; ring
    have hW' : W ≤ (2 * q - 3) * A * t / 4 + (2 * q - 1) * t + (q - 1) * (A - 1) * t ^ 2 / 2 := by
      linarith
    have := mul_le_mul_of_nonneg_left hW' (show (0 : ℝ) ≤ 160 * q ^ 6 by positivity)
    nlinarith
  have : (0 : ℝ) < 160 * q ^ 6 := by positivity
  nlinarith

/-- **X-gap**: no root `x` of `Q3` with `1/2 ≤ |x|` and `|x|^(q-1) ≤ 1/4`, in the real
form `(q-2) A s² ≤ q + (terms of Q3)` (certificate I1). -/
lemma archE_xgap {q : ℕ} (hq : 15 ≤ q) {A s : ℝ} (hA : A = q * (2 * q - 1)) (h1 : 1 / 2 ≤ s)
    (h2 : s ^ (q - 1) ≤ 1 / 4)
    (F : (q - 2) * A * s ^ 2 ≤ q + ((2 * q - 3) * A * s ^ (q - 1) * s ^ 2
      + (2 * q - 1) * s ^ (q - 1) + (q - 1) * (A - 1) * (s ^ (q - 1)) ^ 2 * s)) : False := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  have c := archE_cI1 hQ hA
  set t := s ^ (q - 1)
  have ht : 0 ≤ t := by positivity
  have hs2 : 1 / 4 ≤ s ^ 2 := by nlinarith
  have ha : 0 ≤ (2 * (q : ℝ) - 3) * A := mul_nonneg (by linarith) (by rw [hA]; nlinarith)
  have hb : 0 ≤ ((q : ℝ) - 1) * (A - 1) := mul_nonneg (by linarith) (by rw [hA]; nlinarith)
  have k1 : t ^ 2 * s ≤ s ^ 2 / 8 := by
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht2 (by linarith : (0 : ℝ) ≤ s)]
  have k2 : (2 * (q : ℝ) - 3) * A * t * s ^ 2 ≤ (2 * q - 3) * A * s ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg ha (sq_nonneg s))]
  have k3 : (2 * (q : ℝ) - 1) * t ≤ (2 * q - 1) * s ^ 2 := by nlinarith
  have k4 : ((q : ℝ) - 1) * (A - 1) * t ^ 2 * s ≤ (q - 1) * (A - 1) * (s ^ 2 / 8) := by
    have := mul_le_mul_of_nonneg_left k1 hb
    linarith
  have k5 : (q : ℝ) ≤ 4 * q * s ^ 2 := by nlinarith
  have key := mul_lt_mul_of_pos_right c (show 0 < s ^ 2 / 8 by positivity)
  nlinarith

/-- **X-top**: no root with `|x|^(q-2) ≥ 4` (certificate I2). -/
lemma archE_xtop {q : ℕ} (hq : 15 ≤ q) {A s : ℝ} (hA : A = q * (2 * q - 1)) (hs : 0 < s)
    (h3 : 4 ≤ s ^ (q - 2))
    (F : (q - 1) * (A - 1) * s ^ (2 * q - 1)
      ≤ (2 * q - 3) * A * s ^ (q + 1) + (2 * q - 1) * s ^ (q - 1) + (q - 2) * A * s ^ 2 + q) :
    False := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨-, -, -, -, e5⟩ := archE_pows (by omega : 2 ≤ q) s
  have hs1 : 1 ≤ s := by
    by_contra hc
    push Not at hc
    have : s ^ (q - 2) ≤ 1 := pow_le_one₀ hs.le hc.le
    linarith
  have c := archE_cI2 hQ hA
  rw [e5] at F
  set u := s ^ (q - 2)
  set v := s ^ (q + 1)
  have hv1 : 1 ≤ v := one_le_pow₀ hs1
  have k1 : s ^ (q - 1) ≤ v := pow_le_pow_right₀ hs1 (by omega)
  have k2 : s ^ 2 ≤ v := pow_le_pow_right₀ hs1 (by omega)
  have hA0 : 0 ≤ A := by rw [hA]; nlinarith
  have hb : 0 ≤ ((q : ℝ) - 1) * (A - 1) := mul_nonneg (by linarith) (by rw [hA]; nlinarith)
  have l1 : 4 * ((q - 1) * (A - 1)) * v ≤ (q - 1) * (A - 1) * (u * v) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hb (by linarith : (0 : ℝ) ≤ v))]
  have r1 : (2 * (q : ℝ) - 1) * s ^ (q - 1) ≤ (2 * q - 1) * v :=
    mul_le_mul_of_nonneg_left k1 (by linarith)
  have r2 : ((q : ℝ) - 2) * A * s ^ 2 ≤ (q - 2) * A * v :=
    mul_le_mul_of_nonneg_left k2 (mul_nonneg (by linarith) hA0)
  have r3 : (q : ℝ) ≤ q * v := by nlinarith
  have key := mul_lt_mul_of_pos_right c (show 0 < v by linarith)
  nlinarith

/-- **X-mid**: `1/2 ≤ s`, `s^(q-1) > 1/4`, `s^(q-2) < 4` give `(q-1)|β| < 8K` and
`(q-2)A - 4q < 512 (q-1) |γ|` (certificate I11). -/
lemma archE_xmid {q : ℕ} (hq : 15 ≤ q) {A s P G : ℝ} (hA : A = q * (2 * q - 1)) (hs : 0 < s)
    (hP : 0 ≤ P) (hG : 0 ≤ G) (h1 : 1 / 2 ≤ s) (h2 : 1 / 4 < s ^ (q - 1)) (h3 : s ^ (q - 2) < 4)
    (F3a : (q - 1) * P * s ^ q ≤ (2 * q - 3) * A * s ^ 2 + (2 * q - 1))
    (F4 : (q - 2) * A * s ^ 2 - q ≤ (q - 1) * G * s ^ (2 * q - 1)) :
    (q - 1) * P < 8 * (4 * (2 * q - 3) * A + 2 * q - 1) ∧
      (q - 2) * A - 4 * q < 512 * (q - 1) * G := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨e1, -, e3, e4, -⟩ := archE_pows (by omega : 2 ≤ q) s
  have hA0 : 0 < A := by rw [hA]; nlinarith
  have hs4 : s ^ 2 < 4 := by
    by_cases hs1 : 1 ≤ s
    · have : s ^ 2 ≤ s ^ (q - 2) := pow_le_pow_right₀ hs1 (by omega)
      linarith
    · push Not at hs1; nlinarith
  have hsq : 1 / 8 < s ^ q := by rw [e1]; nlinarith
  have hs3 : s ^ 3 < 8 := by nlinarith
  have h2q : s ^ (2 * q - 1) < 128 := by
    have hu0 : 0 ≤ s ^ (q - 2) := by positivity
    rw [e3, e4]
    have : (s ^ (q - 2)) ^ 2 < 16 := by nlinarith
    nlinarith [mul_pos (mul_pos hs hs) hs]
  constructor
  · have c2 : (0 : ℝ) < (2 * q - 3) * A := mul_pos (by linarith) hA0
    have hq1 : (0 : ℝ) ≤ (q - 1) * P := mul_nonneg (by linarith) hP
    nlinarith [mul_le_mul_of_nonneg_left hsq.le hq1]
  · have c := archE_cI11 hQ hA
    have hs2 : 1 / 4 ≤ s ^ 2 := by nlinarith
    have hq1 : (0 : ℝ) ≤ (q - 1) * G := mul_nonneg (by linarith) hG
    have l : ((q : ℝ) - 2) * A / 4 - q ≤ (q - 1) * G * s ^ (2 * q - 1) := by
      have c3 : (0 : ℝ) ≤ (q - 2) * A := mul_nonneg (by linarith) hA0.le
      nlinarith [mul_le_mul_of_nonneg_left hs2 c3]
    rcases hq1.lt_or_eq with hlt | heq
    · nlinarith [mul_lt_mul_of_pos_left h2q hlt]
    · rw [← heq] at l; nlinarith

/-- **The X-side of ARCH-E** (real form): small `x` or middle `x`. -/
theorem archE_xside {q : ℕ} (hq : 15 ≤ q) {A s P G W : ℝ} (hA : A = q * (2 * q - 1)) (hs : 0 < s)
    (hP : 0 ≤ P) (hG : 0 ≤ G)
    (Fw : W ≤ (2 * q - 3) * A * s ^ (q - 1) * s ^ 2 + (2 * q - 1) * s ^ (q - 1)
      + (q - 1) * (A - 1) * (s ^ (q - 1)) ^ 2 * s)
    (Fs : (q - 2) * A * s ^ 2 ≤ q + W)
    (F3a : (q - 1) * P * s ^ q ≤ (2 * q - 3) * A * s ^ 2 + (2 * q - 1))
    (F3l : (2 * q - 2) - (2 * q - 3) * W ≤ (q - 2) * ((q - 1) * P * s ^ q))
    (F4 : (q - 2) * A * s ^ 2 - q ≤ (q - 1) * G * s ^ (2 * q - 1))
    (Ftop : (q - 1) * (A - 1) * s ^ (2 * q - 1)
      ≤ (2 * q - 3) * A * s ^ (q + 1) + (2 * q - 1) * s ^ (q - 1) + (q - 2) * A * s ^ 2 + q) :
    (s < 1 / 2 ∧ (q - 2) * A * s ^ 2 ≤ q + 3 / 10 ∧ 1 ≤ (q - 1) * P * s ^ q) ∨
      ((q - 1) * P < 8 * (4 * (2 * q - 3) * A + 2 * q - 1) ∧
        (q - 2) * A - 4 * q < 512 * (q - 1) * G) := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases h1 : s < 1 / 2
  · left
    have hW := archE_small_W hq hA hs h1 Fw
    refine ⟨h1, by linarith, ?_⟩
    have l : (q : ℝ) - 2 ≤ (q - 2) * ((q - 1) * P * s ^ q) := by nlinarith
    by_contra hc
    push Not at hc
    have h2 : (0 : ℝ) < q - 2 := by linarith
    nlinarith
  · push Not at h1
    by_cases h2 : s ^ (q - 1) ≤ 1 / 4
    · exact (archE_xgap hq hA h1 h2 (Fs.trans (by linarith))).elim
    · push Not at h2
      by_cases h3 : 4 ≤ s ^ (q - 2)
      · exact (archE_xtop hq hA hs h3 Ftop).elim
      · push Not at h3
        exact Or.inr (archE_xmid hq hA hs hP hG h1 h2 h3 F3a F4)

/-! ### The Y-side -/

/-- **X-mid against the Y-side.** With `(q-1)|β| < 8K` and `(q-2)A - 4q < 512 (q-1) |γ|`, the
norm inequalities of `E1` and of the root equation at `y` are inconsistent (certificates I9a, I9,
I10; `N > 64 q^5`). -/
theorem archE_ymid {q : ℕ} (hq : 15 ≤ q) {A C N Y P G η : ℝ} (hA : A = q * (2 * q - 1))
    (hC : C = q * (q - 1) / 2) (hN : 64 * q ^ 5 < N) (hY : 0 < Y) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hM : (q - 1) * P < 8 * (4 * (2 * q - 3) * A + 2 * q - 1))
    (hm : (q - 2) * A - 4 * q < 512 * (q - 1) * G)
    (hE1 : P * Y ^ q = N * η)
    (hRy : A * Y ^ 2 - 1 ≤ P * Y ^ q + G * Y ^ (2 * q - 1))
    (hRy2 : G * Y ^ (2 * q - 1) ≤ 1 + A * Y ^ 2 + P * Y ^ q)
    (hη2 : C * Y ^ 2 ≤ 1 + η) (hη3 : 1 - η ≤ C * Y ^ 2) (hGP : G ≤ A - 1 + P) : False := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨e1, -, e3, -, -⟩ := archE_pows (by omega : 2 ≤ q) Y
  set K := 4 * (2 * (q : ℝ) - 3) * A + 2 * q - 1 with hK
  have hA0 : 0 < A := by rw [hA]; nlinarith
  have hC0 : 1 < C := by rw [hC]; nlinarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  by_cases hY1 : Y ≤ 1
  · have c9a := archE_cI9a hQ hA
    have c9 := archE_cI9 hQ hA hC
    have hYq : Y ^ q ≤ 1 := pow_le_one₀ hY.le hY1
    have hYq0 : 0 ≤ Y ^ q := by positivity
    have h10 : 10 * P < N := by
      have : (q - 1) * (10 * P) < (q - 1) * (64 * q ^ 5) := by linarith only [hM, c9a]
      linarith only [lt_of_mul_lt_mul_left this hq1.le, hN]
    have hηs : η < 1 / 10 := by
      have h1 : N * η ≤ P := by rw [← hE1]; nlinarith only [hYq, hP]
      have hN0 : 0 < N := by
        linarith only [hN, pow_pos (by linarith only [hQ] : (0 : ℝ) < q) 5]
      nlinarith only [h1, h10, hN0]
    have hY2q : Y ^ (2 * q - 1) ≤ Y ^ q := pow_le_pow_of_le_one hY.le hY1 (by omega)
    have hY6 : Y ^ q ≤ (Y ^ 2) ^ 3 := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hY.le hY1 (by omega)
    set Z := Y ^ 2 with hZ
    have hZ0 : 0 ≤ Z := by positivity
    have hPA : (0 : ℝ) ≤ 2 * P + A := by linarith only [hP, hA0]
    have r1 : A * Z - 1 ≤ (2 * P + A) * Z ^ 3 := by
      have h1 : P * Y ^ q + G * Y ^ (2 * q - 1) ≤ (2 * P + A) * Y ^ q := by
        have := mul_le_mul_of_nonneg_left hY2q hG
        nlinarith only [this, hGP, hYq0]
      have h2 := mul_le_mul_of_nonneg_left hY6 hPA
      linarith only [hRy, h1, h2]
    have hCZ1 : 9 / 10 < C * Z := by linarith only [hη3, hηs]
    have hCZ2 : C * Z < 11 / 10 := by linarith only [hη2, hηs]
    have r2 : C ^ 3 * (A * Z - 1) ≤ (2 * P + A) * (11 / 10) ^ 3 := by
      have h3 : (C * Z) ^ 3 ≤ (11 / 10) ^ 3 := pow_le_pow_left₀ (by positivity) hCZ2.le 3
      have hC3 : 0 ≤ C ^ 3 := by positivity
      have k1 := mul_le_mul_of_nonneg_left r1 hC3
      have k2 := mul_le_mul_of_nonneg_left h3 hPA
      have e : C ^ 3 * ((2 * P + A) * Z ^ 3) = (2 * P + A) * (C * Z) ^ 3 := by ring
      linarith only [k1, k2, e]
    have r3 : C ^ 2 * (9 * A / 10 - C) ≤ C ^ 3 * (A * Z - 1) := by
      have h0 : 0 ≤ C ^ 2 * A := by positivity
      have := mul_le_mul_of_nonneg_left hCZ1.le h0
      have e : C ^ 3 * (A * Z - 1) = C ^ 2 * A * (C * Z) - C ^ 3 := by ring
      nlinarith only [this, e]
    have r4 : 100 * C ^ 2 * (9 * A - 10 * C) * (q - 1) ≤ 1331 * (2 * P + A) * (q - 1) := by
      have := mul_le_mul_of_nonneg_right (r3.trans r2)
        (by linarith only [hq1] : (0 : ℝ) ≤ 1000 * (q - 1))
      nlinarith only [this]
    nlinarith only [r4, c9, hM]
  · push Not at hY1
    have c10 := archE_cI10 hQ hA hC
    have c11 := archE_cI11 hQ hA
    set T := Y ^ (q - 1) with hT
    have hT1 : 1 ≤ T := one_le_pow₀ hY1.le
    have hYq : Y ^ q = T * Y := e1
    have hN0 : 0 < N := by
      linarith only [hN, pow_pos (by linarith only [hQ] : (0 : ℝ) < q) 5]
    -- `N (C - 1) ≤ P T`
    have s1 : N * (C - 1) ≤ P * T := by
      have hY2 : 1 ≤ Y ^ 2 := by nlinarith only [hY1]
      have h1 : (C - 1) * Y ^ 2 ≤ η := by nlinarith only [hη2, hY2]
      have h2 : N * ((C - 1) * Y ^ 2) ≤ N * η := mul_le_mul_of_nonneg_left h1 hN0.le
      have h3 : N * (C - 1) * Y * Y ≤ P * T * Y := by
        have e : P * T * Y = P * Y ^ q := by rw [hYq]; ring
        rw [e, hE1]; nlinarith only [h2]
      have h4 : N * (C - 1) * Y ≤ P * T := le_of_mul_le_mul_right h3 hY
      have h5 : 0 ≤ N * (C - 1) := by nlinarith only [hN0, hC0]
      nlinarith only [h4, h5, hY1]
    -- `G T ≤ 1 + A + P`
    have s2 : G * T ≤ 1 + A + P := by
      have hYq1 : 1 ≤ Y ^ q := one_le_pow₀ hY1.le
      have hY2q : Y ^ 2 ≤ Y ^ q := pow_le_pow_right₀ hY1.le (by omega)
      have e : Y ^ (2 * q - 1) = T * Y ^ q := by rw [e3, hYq]; ring
      rw [e] at hRy2
      have h1 : G * T * Y ^ q ≤ (1 + A + P) * Y ^ q := by
        nlinarith only [hRy2, hYq1, hY2q, hA0, hP]
      exact le_of_mul_le_mul_right h1 (by linarith only [hYq1])
    have hD : 0 < (q - 2) * A - 4 * q := by linarith only [c11]
    have s3 : N * (C - 1) * G ≤ P * (1 + A + P) := by
      have h1 := mul_le_mul_of_nonneg_right s1 hG
      have h2 := mul_le_mul_of_nonneg_left s2 hP
      nlinarith only [h1, h2]
    have hNC : 0 < N * (C - 1) := by nlinarith only [hN0, hC0]
    have s4 : N * (C - 1) * ((q - 2) * A - 4 * q) < 512 * (q - 1) * (P * (1 + A + P)) := by
      have h1 := mul_lt_mul_of_pos_left hm hNC
      nlinarith only [h1, s3, hq1]
    have hK0 : 0 < K := by nlinarith only [hA0, hQ]
    have s5 : (q - 1) * P * (1 + A + P) * (q - 1) < 8 * K * ((1 + A) * (q - 1) + 8 * K) := by
      have hqP : 0 ≤ (q - 1) * P := mul_nonneg hq1.le hP
      have h1 : (q - 1) * P * (1 + A + P) * (q - 1)
          = (q - 1) * P * ((1 + A) * (q - 1) + (q - 1) * P) := by ring
      have hB : 0 < (1 + A) * (q - 1) := by nlinarith only [hA0, hq1]
      rw [h1]
      have h2 : (q - 1) * P * ((1 + A) * (q - 1) + (q - 1) * P)
          ≤ (q - 1) * P * ((1 + A) * (q - 1) + 8 * K) := by
        apply mul_le_mul_of_nonneg_left _ hqP; linarith only [hM]
      have h3 : (q - 1) * P * ((1 + A) * (q - 1) + 8 * K) < 8 * K * ((1 + A) * (q - 1) + 8 * K) :=
        mul_lt_mul_of_pos_right hM (by linarith only [hB, hK0])
      linarith only [h2, h3]
    have s6 : 64 * q ^ 5 * ((C - 1) * ((q - 2) * A - 4 * q) * (q - 1))
        < N * ((C - 1) * ((q - 2) * A - 4 * q) * (q - 1)) := by
      have : 0 < (C - 1) * ((q - 2) * A - 4 * q) * (q - 1) := by
        have : 0 < C - 1 := by linarith only [hC0]
        positivity
      exact mul_lt_mul_of_pos_right hN this
    have s7 : N * ((C - 1) * ((q - 2) * A - 4 * q) * (q - 1))
        < 4096 * K * ((1 + A) * (q - 1) + 8 * K) := by
      have h1 := mul_lt_mul_of_pos_right s4 hq1
      nlinarith only [h1, s5]
    nlinarith only [s6, s7, c10]

/-- **X-small against the Y-side.** With `s < 1/2`, `(q-2)A s² ≤ q + 3/10` and
`(q-1)|β| s^q ≥ 1`, the norm inequalities of `E1`, `E2` and of the root equation at `y` are
inconsistent: split by `T = |y|^(q-1)` (`T ≥ 2`; `1/2 ≤ T < 2`; `T < 1/2` with `|Cy² - 1| ≥ 1/2`
or `< 1/2`), certificates I5, I6a, I6, I7, I8a, I8b and `784 q² ≤ 3^q`. -/
theorem archE_ysmall {q : ℕ} (hq : 15 ≤ q) {A C N Y P s η : ℝ} (hA : A = q * (2 * q - 1))
    (hC : C = q * (q - 1) / 2) (hN : 64 * q ^ 5 < N) (hN4 : N ≤ 4 ^ q) (hY : 0 < Y)
    (hP : 0 ≤ P) (hη : 0 ≤ η) (hs : 0 < s) (hs1 : s < 1 / 2)
    (hσ : (q - 2) * A * s ^ 2 ≤ q + 3 / 10) (hX : 1 ≤ (q - 1) * P * s ^ q)
    (hE1 : P * Y ^ q = N * η)
    (hY1 : P * Y ^ q * (Y ^ (q - 1) - 1) ≤ A * Y ^ 2 + 1 + (A - 1) * Y ^ (2 * q - 1))
    (hE2 : N * η * (1 - Y ^ (q - 1)) ≤ A * Y ^ 2 + 1 + (A - 1) * Y ^ (2 * q - 1))
    (hη1 : η ≤ C * Y ^ 2 + 1) (hη2 : C * Y ^ 2 ≤ 1 + η) (hη3 : 1 - η ≤ C * Y ^ 2) : False := by
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨e1, -, e3, -, -⟩ := archE_pows (by omega : 2 ≤ q) Y
  have hA0 : 0 < A := by rw [hA]; nlinarith
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hC0 : 0 < C := by rw [hC]; nlinarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  set B := ((q : ℝ) - 2) * A with hB
  have hB0 : 0 < B := mul_pos (by linarith) hA0
  have hN0 : 0 < N := by linarith only [hN, pow_pos (by linarith only [hQ] : (0 : ℝ) < q) 5]
  have hsq0 : 0 < s ^ q := by positivity
  have hs4 : s ^ q ≤ (s ^ 2) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hs.le (by linarith only [hs1]) (by omega)
  set T := Y ^ (q - 1) with hT
  have hT0 : 0 ≤ T := by positivity
  have hYq : Y ^ q = T * Y := e1
  have hY2q : Y ^ (2 * q - 1) = T ^ 2 * Y := e3
  rw [hYq] at hE1 hY1
  rw [hY2q] at hY1 hE2
  have hPYq : 0 ≤ P * (T * Y) := by positivity
  by_cases hT2 : 2 ≤ T
  · -- `|y|^(q-1) ≥ 2`: `|β| ≤ 4A`
    have hYge : 1 ≤ Y := by
      by_contra hc; push Not at hc
      have : T ≤ 1 := pow_le_one₀ hY.le hc.le
      linarith only [this, hT2]
    have hYT : Y ≤ T := by
      have := pow_le_pow_right₀ hYge (show 1 ≤ q - 1 by omega); rwa [pow_one] at this
    have k1 : Y ^ 2 ≤ T ^ 2 * Y := by nlinarith only [hYT, hT2, hYge]
    have k2 : 1 ≤ T ^ 2 * Y := by nlinarith only [hT2, hYge]
    have k3 : P * (T * Y) * (T / 2) ≤ P * (T * Y) * (T - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hT2]) hPYq
    have k4 : P * (T ^ 2 * Y) ≤ 4 * A * (T ^ 2 * Y) := by
      nlinarith only [k1, k2, k3, hY1, hA1]
    have hP4 : P ≤ 4 * A := le_of_mul_le_mul_right k4 (by positivity)
    have c5 := archE_cI5 hQ hA
    have k5 : 1 ≤ 4 * A * (q - 1) * (s ^ 2) ^ 2 := by
      have h1 : (q - 1) * P * s ^ q ≤ (q - 1) * (4 * A) * s ^ q := by
        have := mul_le_mul_of_nonneg_left hP4 hq1.le
        exact mul_le_mul_of_nonneg_right this hsq0.le
      have h2 : (q - 1) * (4 * A) * s ^ q ≤ (q - 1) * (4 * A) * (s ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hs4 (by positivity)
      linarith only [hX, h1, h2]
    have k6 : B ^ 2 ≤ 4 * A * (q - 1) * (B * s ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_left k5 (sq_nonneg B)
      nlinarith only [this]
    have k7 : (B * s ^ 2) ^ 2 ≤ (q + 3 / 10) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hσ]) 2
    have k8 := mul_le_mul_of_nonneg_left k7 (show 0 ≤ 4 * A * (q - 1) by positivity)
    linarith only [k6, k8, c5]
  · push Not at hT2
    by_cases hTh : 1 / 2 ≤ T
    · -- `1/2 ≤ |y|^(q-1) < 2`
      have hYh : 1 / 2 ≤ Y := by
        by_cases hY1' : Y < 1
        · have : T ≤ Y := pow_le_of_le_one hY.le hY1'.le (by omega)
          linarith only [this, hTh]
        · push Not at hY1'; linarith only [hY1']
      have hY2 : Y ^ 2 < 2 := by
        by_cases hY1' : 1 ≤ Y
        · have : Y ^ 2 ≤ T := pow_le_pow_right₀ hY1' (by omega)
          linarith only [this, hT2]
        · push Not at hY1'; nlinarith only [hY1', hY]
      have hTY : 1 / 4 ≤ T * Y := by nlinarith only [hTh, hYh]
      have hη' : η ≤ 2 * C + 1 := by nlinarith only [hη1, hY2, hC0]
      have k1 : P ≤ 4 * (4 ^ q * (2 * C + 1)) := by
        have h1 : P / 4 ≤ P * (T * Y) := by nlinarith only [hTY, hP]
        have h2 : N * η ≤ 4 ^ q * (2 * C + 1) := by
          have := mul_le_mul hN4 hη' hη (by positivity)
          linarith only [this]
        linarith only [h1, h2, hE1]
      set W := (4 : ℝ) ^ q * s ^ q with hW
      have hW0 : 0 ≤ W := by positivity
      have k2 : 1 ≤ 4 * (q - 1) * (2 * C + 1) * W := by
        have := mul_le_mul_of_nonneg_left k1 hq1.le
        have := mul_le_mul_of_nonneg_right this hsq0.le
        have e : (q - 1) * (4 * (4 ^ q * (2 * C + 1))) * s ^ q = 4 * (q - 1) * (2 * C + 1) * W := by
          rw [hW]; ring
        linarith only [hX, this, e]
      have k3 : 1 ≤ 16 * (q - 1) ^ 2 * (2 * C + 1) ^ 2 * (16 * s ^ 2) ^ q := by
        have h0 : 0 ≤ 4 * (q - 1) * (2 * C + 1) * W := by linarith only [k2]
        have h1 : 1 ≤ (4 * (q - 1) * (2 * C + 1) * W) ^ 2 := by nlinarith only [k2, h0]
        have e : (4 * (q - 1) * (2 * C + 1) * W) ^ 2
            = 16 * (q - 1) ^ 2 * (2 * C + 1) ^ 2 * (16 * s ^ 2) ^ q := by
          have e0 : ((4 : ℝ) ^ q * s ^ q) ^ 2 = (16 * s ^ 2) ^ q := by
            rw [← mul_pow, ← pow_mul, mul_comm q 2, pow_mul]; congr 1; ring
          rw [hW, show (4 * (q - 1) * (2 * C + 1) * (4 ^ q * s ^ q)) ^ 2
            = 16 * ((q : ℝ) - 1) ^ 2 * (2 * C + 1) ^ 2 * ((4 ^ q * s ^ q) ^ 2) by ring, e0]
        linarith only [h1, e]
      have c6a := archE_cI6a hQ hA
      have c6 := archE_cI6 hQ hA hC
      have h16 : 16 * s ^ 2 ≤ 1 := by
        have : B * (16 * s ^ 2) ≤ B * 1 := by nlinarith only [hσ, c6a]
        exact le_of_mul_le_mul_left this hB0
      have k4 : (16 * s ^ 2) ^ q ≤ (16 * s ^ 2) ^ 8 :=
        pow_le_pow_of_le_one (by positivity) h16 (by omega)
      have k5 : (B * (16 * s ^ 2)) ^ 8 ≤ (16 * (q + 3 / 10)) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith only [hσ]) 8
      have hK : 0 ≤ 16 * ((q : ℝ) - 1) ^ 2 * (2 * C + 1) ^ 2 := by positivity
      have k6 : B ^ 8 ≤ 16 * (q - 1) ^ 2 * (2 * C + 1) ^ 2 * (B * (16 * s ^ 2)) ^ 8 := by
        have h1 := mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_left k4 hK))
          (pow_nonneg hB0.le 8)
        have e : B ^ 8 * (16 * (q - 1) ^ 2 * (2 * C + 1) ^ 2 * (16 * s ^ 2) ^ 8)
            = 16 * (q - 1) ^ 2 * (2 * C + 1) ^ 2 * (B * (16 * s ^ 2)) ^ 8 := by ring
        linarith only [h1, e]
      have k7 := mul_le_mul_of_nonneg_left k5 hK
      have e : (16 * ((q : ℝ) + 3 / 10)) ^ 8 = 16 ^ 8 * (q + 3 / 10) ^ 8 := by ring
      nlinarith only [k6, k7, e, c6]
    · push Not at hTh
      have hYlt : Y < 1 := by
        by_contra hc; push Not at hc
        have : 1 ≤ T := one_le_pow₀ hc
        linarith only [this, hTh]
      have hTY : T ≤ Y := pow_le_of_le_one hY.le hYlt.le (by omega)
      have hT2Y : T ^ 2 * Y ≤ Y ^ 2 := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0 hTY 2) hY.le
        nlinarith only [this, hYlt, sq_nonneg Y]
      have hY21 : Y ^ 2 ≤ 1 := by nlinarith only [hYlt, hY]
      have hNη0 : 0 ≤ N * η := mul_nonneg hN0.le hη
      by_cases hηh : 1 / 2 ≤ η
      · -- `|Cy² - 1| ≥ 1/2`: `N ≤ 8A`
        have c7 := archE_cI7 hQ hA
        have h1 : N / 4 ≤ N * η * (1 - T) := by
          have : N * (1 / 2) ≤ N * η := mul_le_mul_of_nonneg_left hηh hN0.le
          nlinarith only [this, hNη0, hTh]
        have h2 : A * Y ^ 2 + 1 + (A - 1) * (T ^ 2 * Y) ≤ 2 * A := by
          nlinarith only [hT2Y, hY21, hA1]
        linarith only [h1, h2, hE2, c7, hN]
      · push Not at hηh
        have c8a := archE_cI8a hQ hA hC
        have c8b := archE_cI8b hQ hA hC
        have hNη : N * η < 28 := by
          have h1 : N * η / 2 ≤ N * η * (1 - T) := by nlinarith only [hNη0, hTh]
          have h2 : A * Y ^ 2 + 1 + (A - 1) * (T ^ 2 * Y) ≤ 2 * A * Y ^ 2 + 1 := by
            nlinarith only [hT2Y, hA1]
          have h3 : C * (2 * A * Y ^ 2) < 3 * A := by nlinarith only [hη2, hηh, hA0]
          have h4 : C * (N * η) < C * 28 := by nlinarith only [h1, h2, h3, hE2, c8a, hC0]
          exact lt_of_mul_lt_mul_left h4 hC0.le
        have hq5 : (0 : ℝ) < 64 * q ^ 5 := by positivity
        have hηq : 64 * q ^ 5 * η ≤ 28 := by
          have := mul_le_mul_of_nonneg_right hN.le hη
          linarith only [this, hNη]
        have h3s : 3 * s ^ 2 ≤ Y ^ 2 := by
          have h1 : 64 * q ^ 5 * (B * (3 * s ^ 2 * C)) ≤ 64 * q ^ 5 * (B * (1 - η)) := by
            have k1 : B * (3 * s ^ 2 * C) ≤ 3 * (q + 3 / 10) * C := by
              have := mul_le_mul_of_nonneg_right hσ (show 0 ≤ 3 * C by positivity)
              nlinarith only [this]
            have k2 := mul_le_mul_of_nonneg_left k1 hq5.le
            have k3 : (64 * q ^ 5 - 28) * B ≤ 64 * q ^ 5 * (1 - η) * B :=
              mul_le_mul_of_nonneg_right (by linarith only [hηq]) hB0.le
            nlinarith only [k2, k3, c8b]
          have h2 : 3 * s ^ 2 * C ≤ 1 - η :=
            le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hq5) hB0
          have h3 : C * (3 * s ^ 2) ≤ C * Y ^ 2 := by linarith only [h2, hη3]
          exact le_of_mul_le_mul_left h3 hC0
        have hYq28 : T * Y ≤ 28 * (q - 1) * s ^ q := by
          have h1 : T * Y ≤ (q - 1) * P * s ^ q * (T * Y) := by
            have := mul_le_mul_of_nonneg_right hX (show 0 ≤ T * Y by positivity)
            linarith only [this]
          have e : (q - 1) * P * s ^ q * (T * Y) = (q - 1) * s ^ q * (N * η) := by
            rw [← hE1]; ring
          have h2 : (q - 1) * s ^ q * (N * η) ≤ (q - 1) * s ^ q * 28 :=
            mul_le_mul_of_nonneg_left hNη.le (by positivity)
          linarith only [h1, e, h2]
        have k1 : (3 : ℝ) ^ q * (s ^ q) ^ 2 ≤ (T * Y) ^ 2 := by
          have : (3 * s ^ 2) ^ q ≤ (Y ^ 2) ^ q := pow_le_pow_left₀ (by positivity) h3s q
          have hYsq : (T * Y) ^ 2 = (Y ^ 2) ^ q := by
            rw [← hYq, ← pow_mul, ← pow_mul, mul_comm]
          have hssq : (3 * s ^ 2) ^ q = (3 : ℝ) ^ q * (s ^ q) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 q]
          rw [hssq, ← hYsq] at this
          exact this
        have k2 : (T * Y) ^ 2 ≤ 784 * (q - 1) ^ 2 * (s ^ q) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hYq28 2
          nlinarith only [this]
        have k3 : (3 : ℝ) ^ q ≤ 784 * (q - 1) ^ 2 :=
          le_of_mul_le_mul_right (by nlinarith only [k1, k2])
            (by positivity : (0 : ℝ) < (s ^ q) ^ 2)
        have k4 : (784 : ℝ) * q ^ 2 ≤ 3 ^ q := by exact_mod_cast sq_le_three_pow hq
        nlinarith only [k3, k4, hQ]

/-! ### From the complex system to the real chain; NF-SS(ℂ, F1) -/

/-- `‖(r : ℂ)‖ = r` for `0 ≤ r`. -/
lemma archE_norm_real {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- `‖(r : ℂ) * z‖ = r ‖z‖` for `0 ≤ r`. -/
lemma archE_norm_real_mul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
  rw [norm_mul, archE_norm_real hr]

/-- `64 q^5 < C(2q, q) ≤ 4^q` for `q ≥ 15` (mathlib's central-binomial bounds and `8q³ ≤ 2^q`). -/
lemma archE_centralBinom {q : ℕ} (hq : 15 ≤ q) :
    64 * (q : ℝ) ^ 5 < ((2 * q).choose q : ℕ) ∧ (((2 * q).choose q : ℕ) : ℝ) ≤ 4 ^ q := by
  have h1 := Nat.four_pow_lt_mul_centralBinom q (by omega)
  have h2 := Nat.centralBinom_le_four_pow q
  rw [Nat.centralBinom_eq_two_mul_choose] at h1 h2
  have h3 := eight_mul_cube_le_two_pow hq
  have h4 : 64 * q ^ 6 ≤ 4 ^ q := by
    have : (4 : ℕ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
    rw [this, show 64 * q ^ 6 = (8 * q ^ 3) * (8 * q ^ 3) by ring]
    exact Nat.mul_le_mul h3 h3
  have h5 : 64 * q ^ 5 * q < q * (2 * q).choose q := by nlinarith
  have h6 : 64 * q ^ 5 < (2 * q).choose q := by
    have : 0 < q := by omega
    nlinarith
  constructor
  · exact_mod_cast h6
  · exact_mod_cast h2

/-- **NF(ℂ, F1) for `q ≥ 15`.** The normal form of the support `F1(q) = (2q, 2, q, 2q-1)` has no
complex solution once `q ≥ 15` (chain ARCH-E: `archE_xside`, `archE_ymid`, `archE_ysmall`). -/
theorem not_normalForm_F₁_complex {q : ℕ} (hq : 15 ≤ q) :
    ¬ NormalForm ℂ (2 * q) 2 q (2 * q - 1) := by
  intro hNF
  have hQ : (15 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨β, y, x, hy, hx, -, -, E1, E2, E3, E4⟩ := archSystem_F₁ (by omega) hNF
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = q * (2 * q - 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = q * (q - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = (((2 * q).choose q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hAc : (((2 * q).choose 2 : ℕ) : ℂ) = (A : ℂ) := by
    rw [hA, Nat.cast_choose_two]; push_cast; ring
  have hCc : ((q.choose 2 : ℕ) : ℂ) = (C : ℂ) := by
    rw [hC, Nat.cast_choose_two]; push_cast; ring
  have hNc : (((2 * q).choose q : ℕ) : ℂ) = (N : ℂ) := by rw [hNd]; push_cast; rfl
  simp only [hAc, hCc, hNc] at E1 E2 E3 E4
  obtain ⟨hN, hN4⟩ := archE_centralBinom hq
  rw [← hNd] at hN hN4
  have hN0 : 0 ≤ N := by rw [hNd]; positivity
  have hA0 : 0 < A := by rw [hA]; nlinarith
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hC0 : 0 ≤ C := by rw [hC]; nlinarith
  obtain ⟨px1, px2, px3, -, -⟩ := archE_pows (by omega : 2 ≤ q) x
  obtain ⟨py1, -, py3, -, -⟩ := archE_pows (by omega : 2 ≤ q) y
  set γ : ℂ := (A : ℂ) - 1 - β with hγ
  -- real data
  set s := ‖x‖ with hs
  set Y := ‖y‖ with hYd
  set P := ‖β‖ with hP
  set G := ‖γ‖ with hG
  have hs0 : 0 < s := norm_pos_iff.2 hx
  have hY0 : 0 < Y := norm_pos_iff.2 hy
  have nq : ‖((q : ℝ) : ℂ)‖ = q := archE_norm_real (by positivity)
  -- coefficients
  have c1 : (0 : ℝ) ≤ q - 1 := by linarith
  have c2 : (0 : ℝ) ≤ (q - 2) * A := mul_nonneg (by linarith) hA0.le
  have c3 : (0 : ℝ) ≤ (2 * q - 3) * A := mul_nonneg (by linarith) hA0.le
  have c4 : (0 : ℝ) ≤ 2 * q - 1 := by linarith
  have c5 : (0 : ℝ) ≤ (q - 1) * (A - 1) := mul_nonneg c1 (by linarith)
  have c6 : (0 : ℝ) ≤ (q - 2) * (q - 1) := mul_nonneg (by linarith) c1
  have c7 : (0 : ℝ) ≤ 2 * q - 2 := by linarith
  have c8 : (0 : ℝ) ≤ 2 * q - 3 := by linarith
  -- the identities with real coefficients
  have I3 : (((q : ℝ) - 1 : ℝ) : ℂ) * (β * x ^ q)
      = ((((2 * q - 3) * A : ℝ)) : ℂ) * x ^ 2 - ((2 * q - 1 : ℝ) : ℂ) := by
    push_cast; linear_combination E3
  have I4 : (((q : ℝ) - 1 : ℝ) : ℂ) * (γ * x ^ (2 * q - 1))
      = ((q : ℝ) : ℂ) - ((((q - 2) * A : ℝ)) : ℂ) * x ^ 2 := by
    push_cast; linear_combination E4
  set w : ℂ := ((((q - 2) * A : ℝ)) : ℂ) * x ^ 2 - ((q : ℝ) : ℂ) with hw
  have Iw : w = ((((2 * q - 3) * A : ℝ)) : ℂ) * (x ^ (q - 1) * x ^ 2)
      - ((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1)
      - ((((q - 1) * (A - 1) : ℝ)) : ℂ) * ((x ^ (q - 1)) ^ 2 * x) := by
    rw [hw]; push_cast; rw [px1] at E3; rw [px3] at E4
    linear_combination (x ^ (q - 1)) * E3 + E4 - ((q : ℂ) - 1) * ((x ^ (q - 1)) ^ 2 * x) * hγ
  have Itop : ((((q - 1) * (A - 1) : ℝ)) : ℂ) * x ^ (2 * q - 1)
      = ((((2 * q - 3) * A : ℝ)) : ℂ) * x ^ (q + 1) - ((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1)
        - ((((q - 2) * A : ℝ)) : ℂ) * x ^ 2 + ((q : ℝ) : ℂ) := by
    push_cast; rw [px1] at E3; rw [px3] at E4; rw [px2, px3]
    linear_combination (x ^ (q - 1)) * E3 + E4 - ((q : ℂ) - 1) * ((x ^ (q - 1)) ^ 2 * x) * hγ
  have I3l : ((((q - 2) * (q - 1) : ℝ)) : ℂ) * (β * x ^ q)
      = ((2 * q - 2 : ℝ) : ℂ) + ((2 * q - 3 : ℝ) : ℂ) * w := by
    rw [hw]; push_cast; linear_combination ((q : ℂ) - 2) * E3
  -- X facts
  have Fw : ‖w‖ ≤ (2 * q - 3) * A * s ^ (q - 1) * s ^ 2 + (2 * q - 1) * s ^ (q - 1)
      + (q - 1) * (A - 1) * (s ^ (q - 1)) ^ 2 * s := by
    rw [Iw]
    have h1 := norm_sub_le (((((2 * q - 3) * A : ℝ)) : ℂ) * (x ^ (q - 1) * x ^ 2)
      - ((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1))
      (((((q - 1) * (A - 1) : ℝ)) : ℂ) * ((x ^ (q - 1)) ^ 2 * x))
    have h2 := norm_sub_le (((((2 * q - 3) * A : ℝ)) : ℂ) * (x ^ (q - 1) * x ^ 2))
      (((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1))
    simp only [norm_mul, norm_pow, archE_norm_real c5] at h1
    simp only [norm_mul, norm_pow, archE_norm_real c3, archE_norm_real c4] at h2
    have e1 : (2 * (q : ℝ) - 3) * A * (s ^ (q - 1) * s ^ 2)
        = (2 * q - 3) * A * s ^ (q - 1) * s ^ 2 := by ring
    have e2 : ((q : ℝ) - 1) * (A - 1) * ((s ^ (q - 1)) ^ 2 * s)
        = (q - 1) * (A - 1) * (s ^ (q - 1)) ^ 2 * s := by ring
    linarith
  have Fs : (q - 2) * A * s ^ 2 ≤ q + ‖w‖ := by
    have : ((((q - 2) * A : ℝ)) : ℂ) * x ^ 2 = w + ((q : ℝ) : ℂ) := by rw [hw]; ring
    have h := norm_add_le w ((q : ℝ) : ℂ)
    rw [← this, archE_norm_real_mul c2, norm_pow, nq] at h
    linarith
  have F3a : (q - 1) * P * s ^ q ≤ (2 * q - 3) * A * s ^ 2 + (2 * q - 1) := by
    have h := congrArg norm I3
    rw [archE_norm_real_mul c1, norm_mul, norm_pow] at h
    have h2 := norm_sub_le ((((2 * q - 3) * A : ℝ) : ℂ) * x ^ 2) ((2 * q - 1 : ℝ) : ℂ)
    rw [archE_norm_real_mul c3, norm_pow, archE_norm_real c4] at h2
    rw [mul_assoc]; linarith
  have F3l : (2 * q - 2) - (2 * q - 3) * ‖w‖ ≤ (q - 2) * ((q - 1) * P * s ^ q) := by
    have h := congrArg norm I3l
    rw [archE_norm_real_mul c6, norm_mul, norm_pow] at h
    have h2 := norm_sub_le (((2 * q - 2 : ℝ) : ℂ) + ((2 * q - 3 : ℝ) : ℂ) * w)
      (((2 * q - 3 : ℝ) : ℂ) * w)
    rw [add_sub_cancel_right, archE_norm_real c7, archE_norm_real_mul c8] at h2
    have e : ((q : ℝ) - 2) * ((q - 1) * P * s ^ q) = (q - 2) * (q - 1) * (P * s ^ q) := by ring
    rw [e]; linarith
  have F4 : (q - 2) * A * s ^ 2 - q ≤ (q - 1) * G * s ^ (2 * q - 1) := by
    have h := congrArg norm I4
    rw [archE_norm_real_mul c1, norm_mul, norm_pow] at h
    have h2 := norm_sub_norm_le ((((q - 2) * A : ℝ) : ℂ) * x ^ 2) ((q : ℝ) : ℂ)
    rw [archE_norm_real_mul c2, norm_pow, nq, norm_sub_rev] at h2
    rw [mul_assoc]; linarith
  have Ftop : (q - 1) * (A - 1) * s ^ (2 * q - 1)
      ≤ (2 * q - 3) * A * s ^ (q + 1) + (2 * q - 1) * s ^ (q - 1) + (q - 2) * A * s ^ 2 + q := by
    have h := congrArg norm Itop
    rw [archE_norm_real_mul c5, norm_pow] at h
    have h1 := norm_add_le (((((2 * q - 3) * A : ℝ)) : ℂ) * x ^ (q + 1)
      - ((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1) - ((((q - 2) * A : ℝ)) : ℂ) * x ^ 2) ((q : ℝ) : ℂ)
    have h2 := norm_sub_le (((((2 * q - 3) * A : ℝ)) : ℂ) * x ^ (q + 1)
      - ((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1)) (((((q - 2) * A : ℝ)) : ℂ) * x ^ 2)
    have h3 := norm_sub_le (((((2 * q - 3) * A : ℝ)) : ℂ) * x ^ (q + 1))
      (((2 * q - 1 : ℝ) : ℂ) * x ^ (q - 1))
    rw [nq] at h1
    rw [archE_norm_real_mul c2, norm_pow] at h2
    rw [archE_norm_real_mul c3, archE_norm_real_mul c4, norm_pow, norm_pow] at h3
    linarith
  -- Y facts
  set η := ‖(C : ℂ) * y ^ 2 - 1‖ with hη
  have hE1 : P * Y ^ q = N * η := by
    have h := congrArg norm E1
    rw [norm_mul, norm_pow, archE_norm_real_mul hN0] at h
    exact h
  have hRy0 : (A : ℂ) * y ^ 2 - 1 = β * y ^ q + γ * y ^ (2 * q - 1) := by
    rw [hγ]; rw [py1] at E1 ⊢; rw [py3] at E2 ⊢
    linear_combination -E2 - (1 - y ^ (q - 1)) * E1 - ((y ^ (q - 1)) ^ 2 * y) * hγ
  have hRy : A * Y ^ 2 - 1 ≤ P * Y ^ q + G * Y ^ (2 * q - 1) := by
    have h1 := norm_sub_norm_le ((A : ℂ) * y ^ 2) 1
    rw [hRy0, archE_norm_real_mul hA0.le, norm_pow, norm_one] at h1
    have h2 := norm_add_le (β * y ^ q) (γ * y ^ (2 * q - 1))
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at h2
    linarith
  have hRy2 : G * Y ^ (2 * q - 1) ≤ 1 + A * Y ^ 2 + P * Y ^ q := by
    have e : γ * y ^ (2 * q - 1) = ((A : ℂ) * y ^ 2 - 1) - β * y ^ q := by rw [hRy0]; ring
    have h := congrArg norm e
    rw [norm_mul, norm_pow] at h
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_sub_le ((A : ℂ) * y ^ 2) 1
    rw [archE_norm_real_mul hA0.le, norm_pow, norm_one] at h1
    rw [norm_mul, norm_pow]; linarith
  have hsub : ∀ z : ℂ, ‖z‖ - 1 ≤ ‖1 - z‖ ∧ 1 - ‖z‖ ≤ ‖1 - z‖ := fun z => by
    constructor
    · have := norm_sub_norm_le z 1; rw [norm_one, norm_sub_rev] at this; exact this
    · have := norm_sub_norm_le 1 z; rw [norm_one] at this; exact this
  have hsplit : ((A : ℂ) * y ^ 2 - 1) - ((A - 1 : ℝ) : ℂ) * y ^ (2 * q - 1)
      = (N : ℂ) * ((C : ℂ) * y ^ 2 - 1) * (1 - y ^ (q - 1)) := by
    push_cast; linear_combination -E2
  have hrhs : ‖((A : ℂ) * y ^ 2 - 1) - ((A - 1 : ℝ) : ℂ) * y ^ (2 * q - 1)‖
      ≤ A * Y ^ 2 + 1 + (A - 1) * Y ^ (2 * q - 1) := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_sub_le ((A : ℂ) * y ^ 2) 1
    rw [archE_norm_real_mul hA0.le, norm_pow, norm_one] at h1
    rw [archE_norm_real_mul (by linarith), norm_pow]; linarith
  have hY1 : P * Y ^ q * (Y ^ (q - 1) - 1) ≤ A * Y ^ 2 + 1 + (A - 1) * Y ^ (2 * q - 1) := by
    have e : (N : ℂ) * ((C : ℂ) * y ^ 2 - 1) * (1 - y ^ (q - 1))
        = β * y ^ q * (1 - y ^ (q - 1)) := by rw [E1]
    rw [e] at hsplit
    have h := congrArg norm hsplit
    rw [norm_mul, norm_mul, norm_pow] at h
    have h3 := (hsub (y ^ (q - 1))).1
    rw [norm_pow] at h3
    have : 0 ≤ P * Y ^ q := by positivity
    have k := mul_le_mul_of_nonneg_left h3 this
    linarith only [k, h, hrhs]
  have hE2 : N * η * (1 - Y ^ (q - 1)) ≤ A * Y ^ 2 + 1 + (A - 1) * Y ^ (2 * q - 1) := by
    have h := congrArg norm hsplit
    rw [norm_mul, norm_mul, archE_norm_real hN0] at h
    have h3 := (hsub (y ^ (q - 1))).2
    rw [norm_pow] at h3
    have : 0 ≤ N * η := by positivity
    have k := mul_le_mul_of_nonneg_left h3 this
    linarith only [k, h, hrhs]
  have hCy : ‖(C : ℂ) * y ^ 2‖ = C * Y ^ 2 := by rw [archE_norm_real_mul hC0, norm_pow]
  have hη1 : η ≤ C * Y ^ 2 + 1 := by
    have := norm_sub_le ((C : ℂ) * y ^ 2) 1; rw [hCy, norm_one] at this; exact this
  have hη2 : C * Y ^ 2 ≤ 1 + η := by
    have := norm_sub_norm_le ((C : ℂ) * y ^ 2) 1; rw [hCy, norm_one] at this; linarith
  have hη3 : 1 - η ≤ C * Y ^ 2 := by
    have := norm_sub_norm_le 1 ((C : ℂ) * y ^ 2); rw [hCy, norm_one, norm_sub_rev] at this
    linarith
  have hGP : G ≤ A - 1 + P := by
    have := norm_sub_le ((A : ℂ) - 1) β
    have e : ‖(A : ℂ) - 1‖ = A - 1 := by
      rw [show (A : ℂ) - 1 = ((A - 1 : ℝ) : ℂ) by push_cast; ring]
      exact archE_norm_real (by linarith)
    rw [e] at this; exact this
  -- the chain
  rcases archE_xside hq hA hs0 (norm_nonneg _) (norm_nonneg _) Fw Fs F3a F3l F4 Ftop with
    ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact archE_ysmall hq hA hC hN hN4 hY0 (norm_nonneg _) (norm_nonneg _) hs0 h1 h2 h3 hE1 hY1 hE2
      hη1 hη2 hη3
  · exact archE_ymid hq hA hC hN hY0 (norm_nonneg _) (norm_nonneg _) h1 h2 hE1 hRy hRy2 hη2 hη3
      hGP

/-- **NF-SS(ℂ, F1).** No strongly silent `q` carries a complex solution of the normal form of
`F1(q)` (THR and `not_normalForm_F₁_complex`). -/
theorem noNormalForm_F₁_strongSilent (q : ℕ) (h : StrongSilentF q) :
    ¬ NormalForm ℂ (2 * q) 2 q (2 * q - 1) :=
  not_normalForm_F₁_complex (fifteen_le_of_strongSilentF h)

/-- **Reduction.** `Statement` follows from H-CP, `LastCoreFour` and NF-SS over `ℂ`
on `F2` alone; the three are the subject of the implication, not premises of a main theorem. -/
theorem statement_of_commonPrime_lastCoreFour_F₂ (hH : CommonPrimeOffLine) (hL : LastCoreFour)
    (h₂ : ∀ q : ℕ, StrongSilentF q → ¬ NormalForm ℂ (2 * q) q (2 * q - 2) (2 * q - 1)) :
    Statement :=
  statement_of_commonPrime_lastCoreFour hH hL noNormalForm_F₁_strongSilent h₂

end CasasAlveroThreeTerm
