import MubTenMaximum.SqrtNegFifteen

/-!
# No four mutually unbiased bases of `ℂ^10` with entries in `ℚ(√-15)`

Let `1, H₁, H₂, H₃` be four mutually unbiased bases of `ℂ^10` whose scaled entries `√10 Hᵢ a b` lie
in `ℚ(√-15)`. By the `5`-integrality descent (`integral_of_embEntries`) `√10 qᵢ Hᵢ = Eᵢ` with
`Eᵢ` over `ℤ[√-15]` and `5 ∤ qᵢ`. With `w = √-15` and `Xᵢⱼ = Eᵢᴴ Eⱼ` (entries of norm
`10 qᵢ² qⱼ²`, so `5 ∣ re`), the integral transitions `Y 0 b = E_b`, `Y a 0 = -E_aᴴ` and
`Y a b = div5 X_ab` with `w Y a b = 3 X_ab` (`frameY`) satisfy

* `Y_abᴴ Y_ab = m • 1` with `5 ∣ m`;
* `3 Y_0bᴴ Y_0c = w Y_bc` and `Y_abᴴ Y_ac = 2 q_a² w Y_bc` for `a ≠ 0`;
* the rational parts of the entries of `Y a b` are `± q_a q_b` modulo `5`.

These are the hypotheses of `frameResidues_of_integral`, and `FrameResidues.false` closes the
class (`no_integral_frames`, `U10_sqrtNegFifteen`). The cases `a = 0`, `b = 0`, `c = 0` and the
three nonzero indices of `Fin 4` are fixed indices (`fin_cases` on `Fin 4`, `decide` on fixed
inequalities of `Fin 4` and of `ZMod 5`).
-/

namespace MubTenMaximum

namespace FiveAdic

open Matrix

/-- The residue field `𝔽₅` is a field. -/
local instance factPrimeFive' : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem w15_ne_zero : w15 ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.im h
  simp [w15] at this

theorem w15_mul_self : w15 * w15 = -15 := by
  rw [Zsqrtd.ext_iff]
  constructor <;> simp [w15, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem star_w15 : star w15 = -w15 := by
  rw [Zsqrtd.ext_iff]
  constructor <;> simp [w15]

theorem star_w15_mul_w15 : star w15 * w15 = 15 := by
  rw [star_w15, neg_mul, w15_mul_self, neg_neg]

/-- Cancellation in `ℤ[√-15]` through the injective embedding into `ℂ`. -/
theorem mul_cancel_z15 {c x y : Z15} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have hi := emb_injective r15_mul_self conj_r15 (by norm_num)
  have hc' : emb r15_mul_self c ≠ 0 := fun h0 => hc (hi (by rw [h0, map_zero]))
  apply hi
  have := congrArg (emb r15_mul_self) h
  rw [map_mul, map_mul] at this
  exact mul_left_cancel₀ hc' this

theorem smul_cancel {c : Z15} (hc : c ≠ 0) {M N : Matrix (Fin 10) (Fin 10) Z15}
    (h : c • M = c • N) : M = N := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_cancel_z15 hc this

theorem w15_smul_conjTranspose (M : Matrix (Fin 10) (Fin 10) Z15) :
    w15 • Mᴴ = -(w15 • M)ᴴ := by
  rw [Matrix.conjTranspose_smul, star_w15, neg_smul, neg_neg]

/-- The `√-15`-quotient of a cross entry: `w15 * div5 z = 3 z` when `5 ∣ re z`. -/
def div5 (z : Z15) : Z15 := ⟨3 * z.im, -(z.re / 5)⟩

theorem w15_mul_div5 {z : Z15} (h : (5 : ℤ) ∣ z.re) : w15 * div5 z = 3 * z := by
  obtain ⟨s, hs⟩ := h
  have e : 5 * s / 5 = s := by omega
  rw [Zsqrtd.ext_iff]
  constructor
  · simp only [w15, div5, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, hs, e]
    push_cast
    ring
  · simp only [w15, div5, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, hs]
    push_cast
    ring

theorem five_dvd_re_of_norm {z : Z15} {m : ℤ} (h : z.norm = m * 10) : (5 : ℤ) ∣ z.re := by
  rw [Zsqrtd.norm_def] at h
  have h15 : (15 : ZMod 5) = 0 := by decide
  have h10 : (10 : ZMod 5) = 0 := by decide
  have h1 : ((z.re : ℤ) : ZMod 5) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod 5)) h
    push_cast at this
    linear_combination this - ((z.im : ZMod 5) * z.im) * h15 + (m : ZMod 5) * h10
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 ((pow_eq_zero_iff (by norm_num)).1 h1)

theorem rho_sq_of_norm {z : Z15} {m : ℤ} (h : z.norm = m ^ 2) :
    rho z ^ 2 = (m : ZMod 5) ^ 2 := by
  rw [Zsqrtd.norm_def] at h
  have h15 : (15 : ZMod 5) = 0 := by decide
  rw [rho_apply]
  have := congrArg (fun x : ℤ => (x : ZMod 5)) h
  push_cast at this
  linear_combination this - ((z.im : ZMod 5) * z.im) * h15

theorem rho_div5_sq {z : Z15} {m : ℤ} (h : z.norm = m * 10) : rho (div5 z) ^ 2 = (m : ZMod 5) := by
  obtain ⟨s, hs⟩ := five_dvd_re_of_norm h
  rw [Zsqrtd.norm_def, hs] at h
  have h2 : 5 * (s * s) + 3 * (z.im * z.im) = 2 * m := by linarith
  have h15 : (15 : ZMod 5) = 0 := by decide
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [rho_apply]
  have := congrArg (fun x : ℤ => (x : ZMod 5)) h2
  push_cast at this
  simp only [div5]
  push_cast
  linear_combination 3 * this - ((s : ZMod 5) * s) * h15 + (m : ZMod 5) * h5

theorem norm_cross_swap (M N : Matrix (Fin 10) (Fin 10) Z15) (i j : Fin 10) :
    ((Nᴴ * M) i j).norm = ((Mᴴ * N) j i).norm := by
  have e : Nᴴ * M = (Mᴴ * N)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [e, Matrix.conjTranspose_apply, Zsqrtd.norm_conj]

/-- The integral transition matrices of the frames `1, E 1, E 2, E 3`. -/
def frameY (E : Fin 4 → Matrix (Fin 10) (Fin 10) Z15) (a b : Fin 4) :
    Matrix (Fin 10) (Fin 10) Z15 :=
  if a = 0 then E b else if b = 0 then -(E a)ᴴ else ((E a)ᴴ * E b).map div5

theorem frameY_zero_left (E : Fin 4 → Matrix (Fin 10) (Fin 10) Z15) (b : Fin 4) :
    frameY E 0 b = E b := by
  simp [frameY]

theorem frameY_zero_right (E : Fin 4 → Matrix (Fin 10) (Fin 10) Z15) {a : Fin 4} (ha : a ≠ 0) :
    frameY E a 0 = -(E a)ᴴ := by
  simp [frameY, ha]

theorem frameY_of_ne (E : Fin 4 → Matrix (Fin 10) (Fin 10) Z15) {a b : Fin 4} (ha : a ≠ 0)
    (hb : b ≠ 0) : frameY E a b = ((E a)ᴴ * E b).map div5 := by
  simp [frameY, ha, hb]

/-- **No integral four-frame over `ℤ[√-15]`.** Integral forms `E 1, E 2, E 3` of three bases
(entries of norm `q²`, `E Eᴴ = Eᴴ E = 10 q² • 1`, cross entries of norm `10 q_a² q_b²`, `5 ∤ q`)
do not exist. -/
theorem no_integral_frames (E : Fin 4 → Matrix (Fin 10) (Fin 10) Z15) (q : Fin 4 → ℤ)
    (hq0 : q 0 = 1) (hq : ∀ a, ¬ (5 : ℤ) ∣ q a)
    (hnorm : ∀ b, b ≠ 0 → ∀ i j, (E b i j).norm = q b ^ 2)
    (hgram : ∀ b, b ≠ 0 → E b * (E b)ᴴ = ((q b ^ 2 * 10 : ℤ) : Z15) • 1)
    (hgram' : ∀ b, b ≠ 0 → (E b)ᴴ * E b = ((q b ^ 2 * 10 : ℤ) : Z15) • 1)
    (hcross : ∀ a b, a ≠ 0 → b ≠ 0 → a < b → ∀ i j,
      (((E a)ᴴ * E b) i j).norm = q a ^ 2 * q b ^ 2 * 10) : False := by
  have hq' : ∀ a, ((q a : ℤ) : ZMod 5) ≠ 0 := fun a h =>
    hq a ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h)
  have hcr : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ i j,
      (((E a)ᴴ * E b) i j).norm = q a ^ 2 * q b ^ 2 * 10 := by
    intro a b ha hb hab i j
    rcases lt_or_gt_of_ne hab with h | h
    · exact hcross a b ha hb h i j
    · rw [norm_cross_swap, hcross b a hb ha h j i]
      ring
  have hw : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b →
      w15 • frameY E a b = (3 : Z15) • ((E a)ᴴ * E b) := by
    intro a b ha hb hab
    rw [frameY_of_ne E ha hb]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact w15_mul_div5 (five_dvd_re_of_norm (m := q a ^ 2 * q b ^ 2) (hcr a b ha hb hab i j))
  have hc0 : star w15 * w15 ≠ 0 := by
    rw [star_w15_mul_w15]
    norm_num
  have hsign : ∀ a b, a ≠ b → ∀ i j, rho (frameY E a b i j) = (q a : ZMod 5) * q b ∨
      rho (frameY E a b i j) = -((q a : ZMod 5) * q b) := by
    intro a b hab i j
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun h => hab h.symm
      rw [frameY_zero_left, rho_sq_of_norm (hnorm b hb i j), hq0]
      push_cast
      ring
    · by_cases hb : b = 0
      · subst hb
        rw [frameY_zero_right E ha, Matrix.neg_apply, Matrix.conjTranspose_apply, map_neg,
          rho_star, neg_sq, rho_sq_of_norm (hnorm a ha j i), hq0]
        push_cast
        ring
      · rw [frameY_of_ne E ha hb, Matrix.map_apply,
          rho_div5_sq (m := q a ^ 2 * q b ^ 2) (hcr a b ha hb hab i j)]
        push_cast
        ring
  have hself : ∀ a b, a ≠ b → ∃ m : ℤ, (m : ZMod 5) = 0 ∧
      (frameY E a b)ᴴ * frameY E a b = (m : Z15) • 1 := by
    intro a b hab
    have h10 : (10 : ZMod 5) = 0 := by decide
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun h => hab h.symm
      refine ⟨q b ^ 2 * 10, ?_, ?_⟩
      · push_cast
        rw [h10, mul_zero]
      · rw [frameY_zero_left, hgram' b hb]
    · by_cases hb : b = 0
      · subst hb
        refine ⟨q a ^ 2 * 10, ?_, ?_⟩
        · push_cast
          rw [h10, mul_zero]
        · rw [frameY_zero_right E ha, Matrix.conjTranspose_neg,
            Matrix.conjTranspose_conjTranspose, neg_mul_neg, hgram a ha]
      · refine ⟨q a ^ 2 * q b ^ 2 * 60, ?_, ?_⟩
        · push_cast
          rw [show (60 : ZMod 5) = 0 by decide, mul_zero]
        · apply smul_cancel hc0
          calc (star w15 * w15) • ((frameY E a b)ᴴ * frameY E a b)
              = (w15 • frameY E a b)ᴴ * (w15 • frameY E a b) := by
                rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = ((3 : Z15) • ((E a)ᴴ * E b))ᴴ * ((3 : Z15) • ((E a)ᴴ * E b)) := by
                rw [hw a b ha hb hab]
            _ = ((3 : Z15) * 3) • ((E b)ᴴ * (E a * (E a)ᴴ) * E b) := by
                rw [Matrix.conjTranspose_ofNat_smul, Matrix.conjTranspose_mul,
                  Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
                  smul_smul]
                simp only [Matrix.mul_assoc]
            _ = (star w15 * w15) • (((q a ^ 2 * q b ^ 2 * 60 : ℤ) : Z15) • 1) := by
                rw [hgram a ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
                  hgram' b hb]
                simp only [smul_smul]
                rw [star_w15_mul_w15]
                congr 1
                push_cast
                ring
  have hcr' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∃ k l : ℤ, (k : ZMod 5) ≠ 0 ∧
      (k : ZMod 5) * (2 * (q a : ZMod 5) ^ 2) = l ∧
      (k : Z15) • ((frameY E a b)ᴴ * frameY E a c) = (l : Z15) • (w15 • frameY E b c) := by
    intro a b c hab hac hbc
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun h => hab h.symm
      have hc : c ≠ 0 := fun h => hac h.symm
      refine ⟨3, 1, by push_cast; decide, ?_, ?_⟩
      · rw [hq0]
        push_cast
        decide
      · rw [frameY_zero_left, frameY_zero_left, hw b c hb hc hbc]
        simp only [Int.cast_ofNat, Int.cast_one, one_smul]
    · by_cases hb : b = 0
      · subst hb
        have hc : c ≠ 0 := fun h => hbc h.symm
        refine ⟨1, 2 * q a ^ 2, by simp, by push_cast; ring, ?_⟩
        rw [frameY_zero_right E ha, frameY_zero_left, Matrix.conjTranspose_neg,
          Matrix.conjTranspose_conjTranspose, Int.cast_one, one_smul]
        apply smul_cancel w15_ne_zero
        rw [Matrix.neg_mul, smul_neg, ← Matrix.mul_smul, hw a c ha hc hac, Matrix.mul_smul,
          ← Matrix.mul_assoc, hgram a ha, Matrix.smul_mul, Matrix.one_mul]
        simp only [smul_smul]
        rw [← neg_smul]
        congr 1
        push_cast
        linear_combination (-(2 * (q a : Z15) ^ 2)) * w15_mul_self
      · by_cases hc : c = 0
        · subst hc
          refine ⟨1, 2 * q a ^ 2, by simp, by push_cast; ring, ?_⟩
          rw [frameY_zero_right E ha, frameY_zero_right E hb, Int.cast_one, one_smul]
          apply smul_cancel w15_ne_zero
          rw [← Matrix.smul_mul, w15_smul_conjTranspose, hw a b ha hb hab, neg_mul_neg,
            Matrix.conjTranspose_ofNat_smul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_assoc, hgram a ha,
            Matrix.mul_smul, Matrix.mul_one]
          simp only [smul_neg, smul_smul]
          rw [← neg_smul]
          congr 1
          push_cast
          linear_combination (2 * (q a : Z15) ^ 2) * w15_mul_self
        · refine ⟨1, 2 * q a ^ 2, by simp, by push_cast; ring, ?_⟩
          rw [Int.cast_one, one_smul]
          apply smul_cancel hc0
          calc (star w15 * w15) • ((frameY E a b)ᴴ * frameY E a c)
              = (w15 • frameY E a b)ᴴ * (w15 • frameY E a c) := by
                rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = ((3 : Z15) • ((E a)ᴴ * E b))ᴴ * ((3 : Z15) • ((E a)ᴴ * E c)) := by
                rw [hw a b ha hb hab, hw a c ha hc hac]
            _ = ((3 : Z15) * 3) • ((E b)ᴴ * (E a * (E a)ᴴ) * E c) := by
                rw [Matrix.conjTranspose_ofNat_smul, Matrix.conjTranspose_mul,
                  Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
                  smul_smul]
                simp only [Matrix.mul_assoc]
            _ = (star w15 * w15) • (((2 * q a ^ 2 : ℤ) : Z15) • (w15 • frameY E b c)) := by
                rw [hgram a ha, hw b c hb hc hbc, Matrix.mul_smul, Matrix.mul_one,
                  Matrix.smul_mul]
                simp only [smul_smul]
                rw [star_w15_mul_w15]
                congr 1
                push_cast
                ring
  exact FrameResidues.false (frameResidues_of_integral (frameY E) q hq' hsign hself hcr')

/-- Hermitian transpose of an integral form. -/
theorem emb_conjTranspose {H : Matrix (Fin 10) (Fin 10) ℂ} {Q : ℕ}
    {E : Matrix (Fin 10) (Fin 10) Z15}
    (hE : ∀ a b, emb r15_mul_self (E a b) =
      (((Q : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ) * H a b) (a b : Fin 10) :
    emb r15_mul_self (Eᴴ a b) = (((Q : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ) * Hᴴ a b := by
  rw [Matrix.conjTranspose_apply, emb_star r15_mul_self conj_r15, hE, map_mul,
    Complex.conj_ofReal, Matrix.conjTranspose_apply, starRingEnd_apply]

/-- The integral data of one basis of the `ℚ(√-15)`-class. -/
theorem integral_data {H : Matrix (Fin 10) (Fin 10) ℂ} (u : H ∈ unitaryGroup (Fin 10) ℂ)
    (o : Unbiased 1 H) (h : EmbEntries r15_mul_self H) :
    ∃ Q : ℕ, ¬ 5 ∣ Q ∧ ∃ E : Matrix (Fin 10) (Fin 10) Z15,
      (∀ a b, emb r15_mul_self (E a b) =
        (((Q : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ) * H a b) ∧
      (∀ i j, (E i j).norm = (Q : ℤ) ^ 2) ∧
      E * Eᴴ = (((Q : ℤ) ^ 2 * 10 : ℤ) : Z15) • 1 ∧
      Eᴴ * E = (((Q : ℤ) ^ 2 * 10 : ℤ) : Z15) • 1 := by
  obtain ⟨Q, _, h5, E, hE⟩ := integral_of_embEntries o h
  refine ⟨Q, h5, E, hE, entry_norm_emb r15_mul_self conj_r15 (by norm_num) hE o, ?_, ?_⟩
  · have := gram_emb r15_mul_self conj_r15 (by norm_num) u hE
    simpa using this
  · have u' : Hᴴ ∈ unitaryGroup (Fin 10) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem u
    have := gram_emb r15_mul_self conj_r15 (by norm_num) u' (emb_conjTranspose hE)
    rw [Matrix.conjTranspose_conjTranspose] at this
    simpa using this

/-- **No four mutually unbiased bases of `ℂ^10` in the `ℚ(√-15)`-class**: `U10` on the class
(all hypotheses of `U10` plus `EmbEntries r15_mul_self Hᵢ`). -/
theorem U10_sqrtNegFifteen (H₁ H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ)
    (u₁ : H₁ ∈ unitaryGroup (Fin 10) ℂ) (u₂ : H₂ ∈ unitaryGroup (Fin 10) ℂ)
    (u₃ : H₃ ∈ unitaryGroup (Fin 10) ℂ) (o₁ : Unbiased 1 H₁) (o₂ : Unbiased 1 H₂)
    (o₃ : Unbiased 1 H₃) (q₁ : EmbEntries r15_mul_self H₁) (q₂ : EmbEntries r15_mul_self H₂)
    (q₃ : EmbEntries r15_mul_self H₃) :
    ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃) := by
  rintro ⟨b₁₂, b₁₃, b₂₃⟩
  obtain ⟨Q₁, h₁, E₁, hE₁, n₁, g₁, g₁'⟩ := integral_data u₁ o₁ q₁
  obtain ⟨Q₂, h₂, E₂, hE₂, n₂, g₂, g₂'⟩ := integral_data u₂ o₂ q₂
  obtain ⟨Q₃, h₃, E₃, hE₃, n₃, g₃, g₃'⟩ := integral_data u₃ o₃ q₃
  have c₁₂ : ∀ i j, ((E₁ᴴ * E₂) i j).norm = (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 * 10 := fun i j => by
    have := cross_norm_emb r15_mul_self conj_r15 (by norm_num) hE₁ hE₂ b₁₂ i j
    rwa [Nat.cast_ofNat] at this
  have c₁₃ : ∀ i j, ((E₁ᴴ * E₃) i j).norm = (Q₁ : ℤ) ^ 2 * (Q₃ : ℤ) ^ 2 * 10 := fun i j => by
    have := cross_norm_emb r15_mul_self conj_r15 (by norm_num) hE₁ hE₃ b₁₃ i j
    rwa [Nat.cast_ofNat] at this
  have c₂₃ : ∀ i j, ((E₂ᴴ * E₃) i j).norm = (Q₂ : ℤ) ^ 2 * (Q₃ : ℤ) ^ 2 * 10 := fun i j => by
    have := cross_norm_emb r15_mul_self conj_r15 (by norm_num) hE₂ hE₃ b₂₃ i j
    rwa [Nat.cast_ofNat] at this
  have h5 : ∀ Q : ℕ, ¬ 5 ∣ Q → ¬ (5 : ℤ) ∣ (Q : ℤ) := fun Q h h' => h (by exact_mod_cast h')
  have h51 : ¬ (5 : ℤ) ∣ 1 := by norm_num
  refine no_integral_frames ![1, E₁, E₂, E₃] ![1, (Q₁ : ℤ), Q₂, Q₃] rfl ?_ ?_ ?_ ?_ ?_
  · intro a
    fin_cases a
    · exact h51
    · exact h5 Q₁ h₁
    · exact h5 Q₂ h₂
    · exact h5 Q₃ h₃
  · intro b hb i j
    fin_cases b
    · exact absurd rfl hb
    · exact n₁ i j
    · exact n₂ i j
    · exact n₃ i j
  · intro b hb
    fin_cases b
    · exact absurd rfl hb
    · exact g₁
    · exact g₂
    · exact g₃
  · intro b hb
    fin_cases b
    · exact absurd rfl hb
    · exact g₁'
    · exact g₂'
    · exact g₃'
  · intro a b ha hb hab i j
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl ha
      | exact absurd rfl hb
      | exact absurd hab (by decide)
      | exact c₁₂ i j
      | exact c₁₃ i j
      | exact c₂₃ i j

end FiveAdic

end MubTenMaximum
