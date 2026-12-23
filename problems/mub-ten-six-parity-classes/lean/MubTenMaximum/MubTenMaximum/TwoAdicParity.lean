import MubTenMaximum.Reduction

set_option autoImplicit false

/-!
# The 2-adic parity law for mutually unbiased bases in dimension 2 m, m odd

The arithmetic of the dimension enters the question `N(d) = 3` only through `v_2(d) = 1` (no prime
power `q ≥ 3`, where `N(q) = q + 1`, has it). This module states and proves, in the kernel, the
parity law of the 2-adic place of `ℚ(i)` and its consequence for every `d = 2 m` with `m` odd.

* `gaussPar : ℤ[i] →+* 𝔽₂[ε]/(ε²)`, `a + b i ↦ (a + b) + b ε` (the ring map with `i ↦ 1 + ε`);
  it is invariant under conjugation (`gaussPar_star`) and its kernel is `2 ℤ[i]`
  (`two_dvd_of_gaussPar_eq_zero`).
* `parity_two_step` (the abstract parity law): over any commutative ring with a ring map
  `ψ` to `𝔽₂[ε]/(ε²)` invariant under `star`, if `E_y Y_yz = κ E_z`, `Y_xy E_yᴴ = κ E_xᴴ`,
  `ψ κ = ε` and every entry has `fst ψ = 1`, then `ψ ((Y_xy Y_yz) a c) = 0`.
* `gauss_two_step`: for Gaussian integer matrices with odd entries, `E_y E_yᴴ = 2k`,
  `k` odd, and every entry of `E_xᴴ E_y`, `E_yᴴ E_z` of odd real and imaginary part, every entry
  of `E_xᴴ E_z` is divisible by `2`; `gauss_no_three`: such `x, z` are never unbiased.
* `no_three_gaussRational`: for `d = 2 m`, `m` odd, three unitaries unbiased to the standard basis
  whose entries lie in `ℚ(i)` up to `1 / √d` (an odd common denominator, `GaussRational`) are
  never pairwise mutually unbiased. The quaternary class (entries `± 1 / √d`, `± i / √d`) is
  `L = 1`.
* `gaussRational_of_qiEntries`: if `H` is unbiased to the standard basis and every entry of `√d H`
  lies in `ℚ(i)` (`QiEntries`), the common denominator can be taken odd (descent at `1 + i`:
  a unimodular element of `ℚ(i)` is a unit at `1 + i`).
* `no_four_qi`: for `d = 2 m`, `m` odd, no four mutually unbiased bases `B 0, …, B 3` of `ℂ^d`
  have all transition matrices `(B 0)ᴴ B i` (`i ≠ 0`) with entries in `ℚ(i) / √d`;
  `no_four_qi_ten` is `d = 10`, and `U10_qi` is `U10` on this class. At `d = 10`
  the class has unbiased pairs (quaternary ones), so the law acts on the third basis.

The same text as the module `MubSixMaximum.TwoAdicParity` of the project for dimension six in
this package (namespace renamed, `U6_gaussRational` left out), with `QiEntries`, the descent and
`no_four_qi` added; nothing is imported from that project.
-/

namespace MubTenMaximum

open Matrix

/-! ### The parity character of `ℤ[i]` -/

/-- `1 + ε` is a square root of `-1` in the dual numbers over `ZMod 2`. -/
theorem one_add_eps_mul_self :
    (1 + DualNumber.eps : DualNumber (ZMod 2)) * (1 + DualNumber.eps) =
      ((-1 : ℤ) : DualNumber (ZMod 2)) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_one, DualNumber.fst_eps]
    decide
  · rw [DualNumber.snd_mul, TrivSqZeroExt.snd_intCast, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, DualNumber.fst_eps,
      DualNumber.snd_eps]
    decide

/-- The parity character `ℤ[i] → 𝔽₂[ε]/(ε²)`, `a + b i ↦ a + b (1 + ε)`. -/
def gaussPar : GaussianInt →+* DualNumber (ZMod 2) :=
  Zsqrtd.lift ⟨1 + DualNumber.eps, one_add_eps_mul_self⟩

theorem gaussPar_apply (z : GaussianInt) :
    gaussPar z = ((z.re : ℤ) : DualNumber (ZMod 2)) +
      ((z.im : ℤ) : DualNumber (ZMod 2)) * (1 + DualNumber.eps) := by
  simp [gaussPar]

theorem gaussPar_fst (z : GaussianInt) : (gaussPar z).fst = ((z.re + z.im : ℤ) : ZMod 2) := by
  rw [gaussPar_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast,
    TrivSqZeroExt.fst_intCast, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, DualNumber.fst_eps]
  push_cast
  ring

theorem gaussPar_snd (z : GaussianInt) : (gaussPar z).snd = ((z.im : ℤ) : ZMod 2) := by
  rw [gaussPar_apply, TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.snd_intCast,
    TrivSqZeroExt.snd_intCast, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_one, DualNumber.snd_eps,
    DualNumber.fst_eps]
  ring

theorem gaussPar_star (z : GaussianInt) : gaussPar (star z) = gaussPar z := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [gaussPar_fst, gaussPar_fst, Zsqrtd.re_star, Zsqrtd.im_star]
    push_cast
    rw [ZMod.neg_eq_self_mod_two]
  · rw [gaussPar_snd, gaussPar_snd, Zsqrtd.im_star]
    push_cast
    exact ZMod.neg_eq_self_mod_two _

theorem intCast_zmod_two_of_odd {k : ℤ} (hk : Odd k) : ((k : ℤ) : ZMod 2) = 1 := by
  obtain ⟨j, rfl⟩ := hk
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

theorem two_dvd_of_gaussPar_eq_zero {z : GaussianInt} (h : gaussPar z = 0) :
    (2 : GaussianInt) ∣ z := by
  have h1 : ((z.re + z.im : ℤ) : ZMod 2) = 0 := by
    rw [← gaussPar_fst, h, TrivSqZeroExt.fst_zero]
  have h2 : ((z.im : ℤ) : ZMod 2) = 0 := by
    rw [← gaussPar_snd, h, TrivSqZeroExt.snd_zero]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  have h3 : ((2 : ℕ) : ℤ) ∣ z.re := by
    have := dvd_sub h1 h2
    rwa [add_sub_cancel_right] at this
  have h4 := (Zsqrtd.intCast_dvd 2 z).2 ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
  exact_mod_cast h4

/-! ### The abstract parity law -/

/-- A sum of products of dual numbers with first component `1`. -/
theorem sum_mul_fst_snd {n : ℕ} (u v : Fin n → DualNumber (ZMod 2))
    (hu : ∀ b, (u b).fst = 1) (hv : ∀ b, (v b).fst = 1) :
    (∑ b, u b * v b).fst = n ∧
      (∑ b, u b * v b).snd = ∑ b, (u b).snd + ∑ b, (v b).snd := by
  refine ⟨?_, ?_⟩
  · rw [TrivSqZeroExt.fst_sum]
    simp [TrivSqZeroExt.fst_mul, hu, hv]
  · rw [TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [DualNumber.snd_mul, hu, hv, one_mul, mul_one, add_comm]

/-- The parity bookkeeping of two unbiased steps `x ~ y ~ z`, over any commutative ring
with a `star`-invariant ring map `ψ` to `𝔽₂[ε]/(ε²)`. -/
theorem parity_two_step {R : Type*} [CommRing R] [StarRing R]
    (ψ : R →+* DualNumber (ZMod 2)) (hψ : ∀ r, ψ (star r) = ψ r) {n : ℕ}
    (Ex Ey Ez Yxy Yyz : Matrix (Fin n) (Fin n) R) (κ : R) (hκ : ψ κ = DualNumber.eps)
    (hEx : ∀ a b, (ψ (Ex a b)).fst = 1) (hEy : ∀ a b, (ψ (Ey a b)).fst = 1)
    (hEz : ∀ a b, (ψ (Ez a b)).fst = 1) (hYxy : ∀ a b, (ψ (Yxy a b)).fst = 1)
    (hYyz : ∀ a b, (ψ (Yyz a b)).fst = 1)
    (h1 : Ey * Yyz = κ • Ez) (h2 : Yxy * Eyᴴ = κ • Exᴴ) (a c : Fin n) :
    ψ ((Yxy * Yyz) a c) = 0 := by
  have e1 := congrArg (fun M => ψ (M a c)) h1
  have e2 := congrArg (fun M => ψ (M a a)) h2
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Matrix.conjTranspose_apply, hψ, hκ] at e1 e2
  have f1 : (∑ b, ψ (Ey a b) * ψ (Yyz b c)).fst = n :=
    (sum_mul_fst_snd _ _ (fun b => hEy a b) (fun b => hYyz b c)).1
  have s1 : (∑ b, ψ (Ey a b) * ψ (Yyz b c)).snd =
      ∑ b, (ψ (Ey a b)).snd + ∑ b, (ψ (Yyz b c)).snd :=
    (sum_mul_fst_snd _ _ (fun b => hEy a b) (fun b => hYyz b c)).2
  have s2 : (∑ b, ψ (Yxy a b) * ψ (Ey a b)).snd =
      ∑ b, (ψ (Yxy a b)).snd + ∑ b, (ψ (Ey a b)).snd :=
    (sum_mul_fst_snd _ _ (fun b => hYxy a b) (fun b => hEy a b)).2
  have f3 : (∑ b, ψ (Yxy a b) * ψ (Yyz b c)).fst = n :=
    (sum_mul_fst_snd _ _ (fun b => hYxy a b) (fun b => hYyz b c)).1
  have s3 : (∑ b, ψ (Yxy a b) * ψ (Yyz b c)).snd =
      ∑ b, (ψ (Yxy a b)).snd + ∑ b, (ψ (Yyz b c)).snd :=
    (sum_mul_fst_snd _ _ (fun b => hYxy a b) (fun b => hYyz b c)).2
  have r1f := congrArg TrivSqZeroExt.fst e1
  have r1 := congrArg TrivSqZeroExt.snd e1
  have r2 := congrArg TrivSqZeroExt.snd e2
  rw [f1, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul] at r1f
  rw [s1, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, hEz, zero_mul, zero_add,
    one_mul] at r1
  rw [s2, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, hEx, zero_mul, zero_add,
    one_mul] at r2
  have two : (2 : ZMod 2) = 0 := rfl
  simp only [Matrix.mul_apply, map_sum, map_mul]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [f3, TrivSqZeroExt.fst_zero, r1f]
  · rw [s3, TrivSqZeroExt.snd_zero]
    linear_combination r1 + r2 + (1 - ∑ b, (ψ (Ey a b)).snd) * two

/-! ### The Gaussian instance -/

/-- `1 + i`, the prime of `ℤ[i]` above `2`. -/
def gaussPi : GaussianInt := ⟨1, 1⟩

theorem gaussPi_ne_zero : gaussPi ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp [gaussPi] at this

theorem two_ne_zero_gauss : (2 : GaussianInt) ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp at this

/-- An element with odd real and imaginary part is `(1 + i)` times an odd element. -/
theorem exists_half {X : GaussianInt} (hre : Odd X.re) (him : Odd X.im) :
    ∃ Y : GaussianInt, gaussPi * Y = X ∧ (gaussPar Y).fst = 1 := by
  obtain ⟨s, hs⟩ := hre
  obtain ⟨t, ht⟩ := him
  refine ⟨⟨s + t + 1, t - s⟩, ?_, ?_⟩
  · ext
    · simp only [gaussPi, Zsqrtd.re_mul]
      omega
    · simp only [gaussPi, Zsqrtd.im_mul]
      omega
  · rw [gaussPar_fst]
    exact intCast_zmod_two_of_odd ⟨t, by ring⟩

/-- Two unbiased steps `x ~ y ~ z` of odd Gaussian matrices with `E_y E_yᴴ = 2 k`,
`k` odd, force `2 ∣ E_xᴴ E_z` entrywise. -/
theorem gauss_two_step {n : ℕ} (k : ℤ) (hk : Odd k)
    (Ex Ey Ez : Matrix (Fin n) (Fin n) GaussianInt)
    (hEx : ∀ a b, (gaussPar (Ex a b)).fst = 1) (hEy : ∀ a b, (gaussPar (Ey a b)).fst = 1)
    (hEz : ∀ a b, (gaussPar (Ez a b)).fst = 1)
    (hy : Ey * Eyᴴ = ((2 * k : ℤ) : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt))
    (hxy : ∀ a b, Odd ((Exᴴ * Ey) a b).re ∧ Odd ((Exᴴ * Ey) a b).im)
    (hyz : ∀ a b, Odd ((Eyᴴ * Ez) a b).re ∧ Odd ((Eyᴴ * Ez) a b).im) (a c : Fin n) :
    (2 : GaussianInt) ∣ (Exᴴ * Ez) a c := by
  choose Yxy hYxy hYxyf using fun a b => exists_half (hxy a b).1 (hxy a b).2
  choose Yyz hYyz hYyzf using fun a b => exists_half (hyz a b).1 (hyz a b).2
  set Y1 : Matrix (Fin n) (Fin n) GaussianInt := Matrix.of Yxy with hY1
  set Y2 : Matrix (Fin n) (Fin n) GaussianInt := Matrix.of Yyz with hY2
  have eXY : Exᴴ * Ey = gaussPi • Y1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, hY1, Matrix.of_apply, smul_eq_mul, hYxy]
  have eYZ : Eyᴴ * Ez = gaussPi • Y2 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, hY2, Matrix.of_apply, smul_eq_mul, hYyz]
  set κ : GaussianInt := ⟨k, -k⟩ with hκdef
  have hπκ : gaussPi * κ = ((2 * k : ℤ) : GaussianInt) := by
    ext
    · simp only [gaussPi, hκdef, Zsqrtd.re_mul, Zsqrtd.re_intCast]
      ring
    · simp only [gaussPi, hκdef, Zsqrtd.im_mul, Zsqrtd.im_intCast]
      ring
  have h1' : gaussPi • (Ey * Y2) = gaussPi • (κ • Ez) := by
    rw [smul_smul, hπκ, ← Matrix.mul_smul, ← eYZ, ← Matrix.mul_assoc, hy, Matrix.smul_mul,
      Matrix.one_mul]
  have h2' : gaussPi • (Y1 * Eyᴴ) = gaussPi • (κ • Exᴴ) := by
    rw [smul_smul, hπκ, ← Matrix.smul_mul, ← eXY, Matrix.mul_assoc, hy, Matrix.mul_smul,
      Matrix.mul_one]
  have h1 : Ey * Y2 = κ • Ez := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h1' i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ gaussPi_ne_zero this
  have h2 : Y1 * Eyᴴ = κ • Exᴴ := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h2' i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ gaussPi_ne_zero this
  have hκ : gaussPar κ = DualNumber.eps := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [gaussPar_fst, DualNumber.fst_eps, hκdef]
      simp
    · rw [gaussPar_snd, DualNumber.snd_eps, hκdef]
      push_cast
      rw [ZMod.neg_eq_self_mod_two, intCast_zmod_two_of_odd hk]
  have hW := two_dvd_of_gaussPar_eq_zero
    (parity_two_step gaussPar gaussPar_star Ex Ey Ez Y1 Y2 κ hκ hEx hEy hEz
      (fun i j => hYxyf i j) (fun i j => hYyzf i j) h1 h2 a c)
  obtain ⟨W, hW⟩ := hW
  have e3 : ((2 * k : ℤ) : GaussianInt) • (Exᴴ * Ez) = (gaussPi * gaussPi) • (Y1 * Y2) := by
    calc ((2 * k : ℤ) : GaussianInt) • (Exᴴ * Ez)
        = Exᴴ * (((2 * k : ℤ) : GaussianInt) • 1) * Ez := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = Exᴴ * Ey * (Eyᴴ * Ez) := by
          rw [← hy]
          simp only [Matrix.mul_assoc]
      _ = (gaussPi • Y1) * (gaussPi • Y2) := by rw [eXY, eYZ]
      _ = (gaussPi * gaussPi) • (Y1 * Y2) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e4 := congrFun (congrFun e3 a) c
  simp only [Matrix.smul_apply, smul_eq_mul] at e4
  rw [hW] at e4
  have hπ2 : gaussPi * gaussPi = 2 * ⟨0, 1⟩ := by
    ext
    · simp [gaussPi]
    · simp [gaussPi]
  rw [hπ2] at e4
  push_cast at e4
  have e5 : (2 : GaussianInt) * ((k : GaussianInt) * (Exᴴ * Ez) a c) =
      2 * (2 * ((⟨0, 1⟩ : GaussianInt) * W)) := by
    linear_combination e4
  have e6 := mul_left_cancel₀ two_ne_zero_gauss e5
  obtain ⟨j, rfl⟩ := hk
  have e7 : (Exᴴ * Ez) a c = ((2 * j + 1 : ℤ) : GaussianInt) * (Exᴴ * Ez) a c -
      2 * ((j : GaussianInt) * (Exᴴ * Ez) a c) := by
    push_cast
    ring
  rw [e7, e6]
  exact Dvd.dvd.sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- Gaussian form: the two ends of two unbiased steps are never unbiased. -/
theorem gauss_no_three {n : ℕ} (k : ℤ) (hk : Odd k)
    (Ex Ey Ez : Matrix (Fin n) (Fin n) GaussianInt)
    (hEx : ∀ a b, (gaussPar (Ex a b)).fst = 1) (hEy : ∀ a b, (gaussPar (Ey a b)).fst = 1)
    (hEz : ∀ a b, (gaussPar (Ez a b)).fst = 1)
    (hy : Ey * Eyᴴ = ((2 * k : ℤ) : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt))
    (hxy : ∀ a b, Odd ((Exᴴ * Ey) a b).re ∧ Odd ((Exᴴ * Ey) a b).im)
    (hyz : ∀ a b, Odd ((Eyᴴ * Ez) a b).re ∧ Odd ((Eyᴴ * Ez) a b).im)
    (hxz : ∀ a b, Odd ((Exᴴ * Ez) a b).re ∧ Odd ((Exᴴ * Ez) a b).im) (a : Fin n) : False := by
  have h := gauss_two_step k hk Ex Ey Ez hEx hEy hEz hy hxy hyz a a
  have h' := (Zsqrtd.intCast_dvd 2 ((Exᴴ * Ez) a a)).1 (by exact_mod_cast h)
  exact (Int.not_even_iff_odd.mpr (hxz a a).1) (even_iff_two_dvd.mpr h'.1)

/-! ### The Gaussian-rational class of `U_d`, `d = 2 m`, `m` odd -/

/-- The entries of `H` lie in `ℚ(i)` up to the factor `1 / √d`, with an odd common denominator:
`L √d H = E` for an odd `L` and a Gaussian integer matrix `E`. With `L = 1` and `H` unbiased to
the standard basis this is the quaternary class (entries `± 1 / √d`, `± i / √d`). -/
def GaussRational {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ L : ℕ, Odd L ∧ ∃ E : Matrix (Fin d) (Fin d) GaussianInt,
    ∀ a b, (E a b : ℂ) = (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b

theorem scale_mul_self (L d : ℕ) :
    ((L : ℝ) * Real.sqrt d) * ((L : ℝ) * Real.sqrt d) = (L : ℝ) ^ 2 * d := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  ring

theorem odd_add_of_odd_norm {x y : ℤ} (h : Odd (x * x + y * y)) : Odd (x + y) := by
  rw [Int.odd_add] at h ⊢
  rw [Int.odd_mul, Int.even_mul] at h
  simpa using h

theorem odd_odd_of_norm {x y j : ℤ} (h : x * x + y * y = 2 * j) (hj : Odd j) :
    Odd x ∧ Odd y := by
  obtain ⟨c, rfl⟩ := hj
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exfalso
    have h' : 2 * (2 * (a * a + b * b)) = 2 * (2 * c + 1) := by linear_combination h
    generalize a * a + b * b = A at h'
    omega
  · exfalso
    have h' : 2 * (2 * (a * a + b * b + b)) + 1 = 2 * (2 * c + 1) := by linear_combination h
    generalize a * a + b * b + b = A at h'
    omega
  · exfalso
    have h' : 2 * (2 * (a * a + a + b * b)) + 1 = 2 * (2 * c + 1) := by linear_combination h
    generalize a * a + a + b * b = A at h'
    omega
  · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

theorem norm_eq_sq_add_sq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  rw [Zsqrtd.norm_def]
  ring

theorem gaussPar_fst_of_norm_odd {z : GaussianInt} (h : Odd z.norm) : (gaussPar z).fst = 1 := by
  rw [gaussPar_fst]
  apply intCast_zmod_two_of_odd
  apply odd_add_of_odd_norm
  rwa [norm_eq_sq_add_sq] at h

theorem odd_parts_of_norm {z : GaussianInt} {j : ℤ} (h : z.norm = 2 * j) (hj : Odd j) :
    Odd z.re ∧ Odd z.im := by
  apply odd_odd_of_norm _ hj
  rw [← h, norm_eq_sq_add_sq]

/-- Entries of a scaled basis unbiased to the standard basis have norm `L ^ 2`. -/
theorem entry_norm {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ} {L : ℕ}
    {E : Matrix (Fin d) (Fin d) GaussianInt}
    (hE : ∀ a b, (E a b : ℂ) = (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b)
    (o : Unbiased 1 H) (a b : Fin d) : (E a b).norm = (L : ℤ) ^ 2 := by
  have h1 := o a b
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h1
  have h2 := GaussianInt.intCast_real_norm (E a b)
  rw [hE, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, h1,
    scale_mul_self] at h2
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_assoc, mul_inv_cancel₀ hd', mul_one] at h2
  exact_mod_cast h2

theorem cross_toComplex {d : ℕ} {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ} {L₁ L₂ : ℕ}
    {E₁ E₂ : Matrix (Fin d) (Fin d) GaussianInt}
    (hE₁ : ∀ a b, (E₁ a b : ℂ) = (((L₁ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₁ a b)
    (hE₂ : ∀ a b, (E₂ a b : ℂ) = (((L₂ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₂ a b) (a b : Fin d) :
    (((E₁ᴴ * E₂) a b : GaussianInt) : ℂ) = (((L₁ : ℝ) * Real.sqrt d : ℝ) : ℂ) *
      (((L₂ : ℝ) * Real.sqrt d : ℝ) : ℂ) * (H₁ᴴ * H₂) a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [GaussianInt.toComplex_star, hE₁, hE₂, map_mul, Complex.conj_ofReal, starRingEnd_apply]
  ring

/-- Cross entries of two scaled mutually unbiased bases have norm `L₁ ^ 2 L₂ ^ 2 d`. -/
theorem cross_norm {d : ℕ} (hd : 0 < d) {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ} {L₁ L₂ : ℕ}
    {E₁ E₂ : Matrix (Fin d) (Fin d) GaussianInt}
    (hE₁ : ∀ a b, (E₁ a b : ℂ) = (((L₁ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₁ a b)
    (hE₂ : ∀ a b, (E₂ a b : ℂ) = (((L₂ : ℝ) * Real.sqrt d : ℝ) : ℂ) * H₂ a b)
    (hb : Unbiased H₁ H₂) (a b : Fin d) :
    ((E₁ᴴ * E₂) a b).norm = (L₁ : ℤ) ^ 2 * (L₂ : ℤ) ^ 2 * d := by
  have h2 := GaussianInt.intCast_real_norm ((E₁ᴴ * E₂) a b)
  rw [cross_toComplex hE₁ hE₂, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hb a b, scale_mul_self,
    scale_mul_self] at h2
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (L₁ : ℝ) ^ 2 * d * ((L₂ : ℝ) ^ 2 * d) * (d : ℝ)⁻¹ = (L₁ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * d := by
    field_simp
  rw [e] at h2
  exact_mod_cast h2

/-- The Gram identity of a scaled unitary: `E Eᴴ = L ^ 2 d`. -/
theorem gram_gauss {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (u : H ∈ unitaryGroup (Fin d) ℂ)
    {L : ℕ} {E : Matrix (Fin d) (Fin d) GaussianInt}
    (hE : ∀ a b, (E a b : ℂ) = (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b) :
    E * Eᴴ = (((L : ℤ) ^ 2 * d : ℤ) : GaussianInt) •
      (1 : Matrix (Fin d) (Fin d) GaussianInt) := by
  have hH : H * Hᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 u
  have hs : (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) * (((L : ℝ) * Real.sqrt d : ℝ) : ℂ) =
      (L : ℂ) ^ 2 * d := by
    have := scale_mul_self L d
    exact_mod_cast this
  refine Matrix.ext fun i j => GaussianInt.toComplex_injective ?_
  have hij := congrFun (congrFun hH i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hij
  have key : ∑ x, GaussianInt.toComplex (E i x) * GaussianInt.toComplex (star (E j x)) =
      ((L : ℂ) ^ 2 * d) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    rw [← hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [GaussianInt.toComplex_star, hE, hE, map_mul, Complex.conj_ofReal, starRingEnd_apply]
    linear_combination (H i x * star (H j x)) * hs
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul]
  rw [key]
  by_cases hij' : i = j
  · simp [hij', Matrix.one_apply]
  · simp [hij']

/-- The Gaussian-rational class of `U_d` for `d = 2 m`, `m` odd: three unitaries unbiased to the
standard basis, with entries in `ℚ(i)` up to `1 / √d` (`GaussRational`), are never pairwise
mutually unbiased. Only the middle basis needs unitarity; the others enter through their
entries. -/
theorem no_three_gaussRational {m : ℕ} (hm : Odd m)
    (H₁ H₂ H₃ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (u₂ : H₂ ∈ unitaryGroup (Fin (2 * m)) ℂ)
    (o₁ : Unbiased 1 H₁) (o₂ : Unbiased 1 H₂) (o₃ : Unbiased 1 H₃)
    (g₁ : GaussRational H₁) (g₂ : GaussRational H₂) (g₃ : GaussRational H₃) :
    ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃) := by
  rintro ⟨b12, b13, b23⟩
  obtain ⟨L₁, hL₁, E₁, hE₁⟩ := g₁
  obtain ⟨L₂, hL₂, E₂, hE₂⟩ := g₂
  obtain ⟨L₃, hL₃, E₃, hE₃⟩ := g₃
  have hd : 0 < 2 * m := by
    have := hm.pos
    omega
  have oL : ∀ L : ℕ, Odd L → Odd ((L : ℤ) ^ 2) := fun L hL => (Int.odd_coe_nat L |>.2 hL).pow
  have om : Odd (m : ℤ) := Int.odd_coe_nat m |>.2 hm
  have fst_of : ∀ {L : ℕ} {E : Matrix (Fin (2 * m)) (Fin (2 * m)) GaussianInt}
      {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}, Odd L →
      (∀ a b, (E a b : ℂ) = (((L : ℝ) * Real.sqrt (2 * m : ℕ) : ℝ) : ℂ) * H a b) →
      Unbiased 1 H → ∀ a b, (gaussPar (E a b)).fst = 1 := by
    intro L E H hL hE o a b
    apply gaussPar_fst_of_norm_odd
    rw [entry_norm hd hE o a b]
    exact oL L hL
  have cross_of : ∀ {L L' : ℕ} {E E' : Matrix (Fin (2 * m)) (Fin (2 * m)) GaussianInt}
      {H H' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}, Odd L → Odd L' →
      (∀ a b, (E a b : ℂ) = (((L : ℝ) * Real.sqrt (2 * m : ℕ) : ℝ) : ℂ) * H a b) →
      (∀ a b, (E' a b : ℂ) = (((L' : ℝ) * Real.sqrt (2 * m : ℕ) : ℝ) : ℂ) * H' a b) →
      Unbiased H H' → ∀ a b, Odd ((Eᴴ * E') a b).re ∧ Odd ((Eᴴ * E') a b).im := by
    intro L L' E E' H H' hL hL' hE hE' hb a b
    refine odd_parts_of_norm (j := (L : ℤ) ^ 2 * (L' : ℤ) ^ 2 * m) ?_
      (((oL L hL).mul (oL L' hL')).mul om)
    rw [cross_norm hd hE hE' hb a b]
    push_cast
    ring
  have hy : E₂ * E₂ᴴ = ((2 * ((L₂ : ℤ) ^ 2 * m) : ℤ) : GaussianInt) •
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) GaussianInt) := by
    rw [gram_gauss u₂ hE₂]
    congr 2
    push_cast
    ring
  exact gauss_no_three ((L₂ : ℤ) ^ 2 * m) ((oL L₂ hL₂).mul om) E₁ E₂ E₃
    (fst_of hL₁ hE₁ o₁) (fst_of hL₂ hE₂ o₂) (fst_of hL₃ hE₃ o₃) hy
    (cross_of hL₁ hL₂ hE₁ hE₂ b12) (cross_of hL₂ hL₃ hE₂ hE₃ b23)
    (cross_of hL₁ hL₃ hE₁ hE₃ b13) ⟨0, hd⟩

/-! ### Entries in `ℚ(i)`: the odd common denominator -/

/-- Every entry of `√d H` lies in `ℚ(i)`: it is `z / q` with `z ∈ ℤ[i]` and `q` a positive
integer. -/
def QiEntries {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ a b, ∃ z : GaussianInt, ∃ q : ℕ, 0 < q ∧ (q : ℂ) * ((Real.sqrt d : ℂ) * H a b) = z

theorem even_even_of_norm {x y t : ℤ} (h : x * x + y * y = 4 * t) : Even x ∧ Even y := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · exfalso
    have h' : 2 * (2 * (a * a + b * b + b)) + 1 = 2 * (2 * t) := by linear_combination h
    generalize a * a + b * b + b = A at h'
    omega
  · exfalso
    have h' : 2 * (2 * (a * a + a + b * b)) + 1 = 2 * (2 * t) := by linear_combination h
    generalize a * a + a + b * b = A at h'
    omega
  · exfalso
    have h' : 2 * (2 * (a * a + a + b * b + b)) + 2 = 2 * (2 * t) := by linear_combination h
    generalize a * a + a + b * b + b = A at h'
    omega

/-- A common denominator: the product of the denominators of the entries. -/
theorem common_denominator {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (h : QiEntries H) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ E : Matrix (Fin d) (Fin d) GaussianInt,
      ∀ a b, (E a b : ℂ) = (((Q : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b := by
  choose z q hq hz using h
  refine ⟨∏ p : Fin d × Fin d, q p.1 p.2, Finset.prod_pos fun p _ => hq p.1 p.2,
    Matrix.of fun a b => z a b * (((∏ p : Fin d × Fin d, q p.1 p.2) / q a b : ℕ) : GaussianInt),
    fun a b => ?_⟩
  have hdvd : q a b ∣ ∏ p : Fin d × Fin d, q p.1 p.2 :=
    Finset.dvd_prod_of_mem (fun p : Fin d × Fin d => q p.1 p.2) (Finset.mem_univ (a, b))
  obtain ⟨c, hc⟩ := hdvd
  rw [Matrix.of_apply, hc, Nat.mul_div_cancel_left c (hq a b), map_mul, ← hz a b, map_natCast]
  push_cast
  ring

/-- Descent at `1 + i`: an even common denominator of the entries of a matrix unbiased to the
standard basis can be halved, since every entry of `E` then has norm `Q ^ 2 ≡ 0 (mod 4)`. -/
theorem descent {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ} (o : Unbiased 1 H) :
    ∀ Q : ℕ, 0 < Q → ∀ E : Matrix (Fin d) (Fin d) GaussianInt,
      (∀ a b, (E a b : ℂ) = (((Q : ℝ) * Real.sqrt d : ℝ) : ℂ) * H a b) → GaussRational H := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    intro hQ E hE
    rcases Nat.even_or_odd Q with ⟨Q', hQ'⟩ | hodd
    · have hdiv : ∀ a b, (2 : GaussianInt) ∣ E a b := by
        intro a b
        have hn := entry_norm hd hE o a b
        rw [norm_eq_sq_add_sq, hQ'] at hn
        have he := even_even_of_norm (t := (Q' : ℤ) ^ 2) (by rw [hn]; push_cast; ring)
        have h2 := (Zsqrtd.intCast_dvd 2 (E a b)).2
          ⟨even_iff_two_dvd.mp he.1, even_iff_two_dvd.mp he.2⟩
        exact_mod_cast h2
      choose E' hE' using hdiv
      refine ih Q' (by omega) (by omega) (Matrix.of E') fun a b => ?_
      have h1 := hE a b
      rw [hE' a b, hQ'] at h1
      simp only [map_mul, map_ofNat] at h1
      rw [Matrix.of_apply]
      push_cast at h1 ⊢
      linear_combination h1 / 2
    · exact ⟨Q, hodd, E, hE⟩

/-- The `ℚ(i)`-class is the Gaussian-rational class: entries of `√d H` in `ℚ(i)` admit an odd
common denominator when `H` is unbiased to the standard basis. -/
theorem gaussRational_of_qiEntries {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (o : Unbiased 1 H) (h : QiEntries H) : GaussRational H := by
  obtain ⟨Q, hQ, E, hE⟩ := common_denominator h
  exact descent hd o Q hQ E hE

/-- The `ℚ(i)`-class of `U_d`, `d = 2 m`, `m` odd. -/
theorem no_three_qi {m : ℕ} (hm : Odd m) (H₁ H₂ H₃ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (u₂ : H₂ ∈ unitaryGroup (Fin (2 * m)) ℂ)
    (o₁ : Unbiased 1 H₁) (o₂ : Unbiased 1 H₂) (o₃ : Unbiased 1 H₃)
    (q₁ : QiEntries H₁) (q₂ : QiEntries H₂) (q₃ : QiEntries H₃) :
    ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃) := by
  have hd : 0 < 2 * m := by
    have := hm.pos
    omega
  exact no_three_gaussRational hm H₁ H₂ H₃ u₂ o₁ o₂ o₃ (gaussRational_of_qiEntries hd o₁ q₁)
    (gaussRational_of_qiEntries hd o₂ q₂) (gaussRational_of_qiEntries hd o₃ q₃)

/-- `U10` (`MubTenMaximum.U10`) on the `ℚ(i)`-class: all hypotheses of `U10` plus
`QiEntries Hᵢ`. -/
theorem U10_qi (H₁ H₂ H₃ : Matrix (Fin 10) (Fin 10) ℂ)
    (_u₁ : H₁ ∈ unitaryGroup (Fin 10) ℂ) (u₂ : H₂ ∈ unitaryGroup (Fin 10) ℂ)
    (_u₃ : H₃ ∈ unitaryGroup (Fin 10) ℂ) (o₁ : Unbiased 1 H₁) (o₂ : Unbiased 1 H₂)
    (o₃ : Unbiased 1 H₃) (q₁ : QiEntries H₁) (q₂ : QiEntries H₂) (q₃ : QiEntries H₃) :
    ¬ (Unbiased H₁ H₂ ∧ Unbiased H₁ H₃ ∧ Unbiased H₂ H₃) :=
  no_three_qi (m := 5) ⟨2, rfl⟩ H₁ H₂ H₃ u₂ o₁ o₂ o₃ q₁ q₂ q₃

/-- No four mutually unbiased bases of `ℂ^(2m)`, `m` odd, whose transition matrices from the
first basis, `(B 0)ᴴ B i` for `i ≠ 0`, have every entry in `ℚ(i) / √(2m)`. -/
theorem no_four_qi {m : ℕ} (hm : Odd m) :
    ¬ ∃ B : Fin 4 → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
      (∀ i, B i ∈ unitaryGroup (Fin (2 * m)) ℂ) ∧ (∀ i j, i ≠ j → Unbiased (B i) (B j)) ∧
      ∀ i, i ≠ 0 → QiEntries ((B 0)ᴴ * B i) := by
  rintro ⟨B, hU, hB, hq⟩
  have o : ∀ i, i ≠ 0 → Unbiased 1 ((B 0)ᴴ * B i) := by
    intro i hi a b
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
    exact hB 0 i (Ne.symm hi) a b
  have b : ∀ i j, i ≠ j → Unbiased ((B 0)ᴴ * B i) ((B 0)ᴴ * B j) := by
    intro i j hij
    rw [← Matrix.star_eq_conjTranspose]
    exact unbiased_star_mul (hU 0) (hB i j hij)
  have u : (B 0)ᴴ * B 2 ∈ unitaryGroup (Fin (2 * m)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Submonoid.mul_mem _ (Unitary.star_mem (hU 0)) (hU 2)
  exact no_three_qi hm _ _ _ u (o 1 (by simp)) (o 2 (by simp)) (o 3 (by simp))
    (hq 1 (by simp)) (hq 2 (by simp)) (hq 3 (by simp))
    ⟨b 1 2 (by simp), b 1 3 (by simp), b 2 3 (by simp)⟩

/-- `d = 10`: no four mutually unbiased bases of `ℂ^10` whose transition matrices from the first
basis have every entry in `ℚ(i) / √10`. -/
theorem no_four_qi_ten :
    ¬ ∃ B : Fin 4 → Matrix (Fin 10) (Fin 10) ℂ,
      (∀ i, B i ∈ unitaryGroup (Fin 10) ℂ) ∧ (∀ i j, i ≠ j → Unbiased (B i) (B j)) ∧
      ∀ i, i ≠ 0 → QiEntries ((B 0)ᴴ * B i) :=
  no_four_qi (m := 5) ⟨2, rfl⟩

end MubTenMaximum
