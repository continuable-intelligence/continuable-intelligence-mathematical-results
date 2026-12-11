import DualMeanValueTwo.Statement

set_option autoImplicit false

/-!
# The shifted value polynomial on disks tangent at the origin

For integers `a, b ≥ 1` let `I(a,b;z) = ∫_0^1 (1-s)^a (1-zs)^b ds`. If `f' = (1 - z)^k (1 - z/v)^m`
then `f(1)/1 = I(k,m;1/v)` and `f(v)/v = I(m,k;v)`, so the two critical values of a polynomial with
exactly two distinct critical points are of this form. With `z = 1 - ζ` and the Beta integrals,
`(a+b+1) I(a,b;1-ζ) - 1 = S_{a,b}(ζ) = ∑_{j=1}^{b} C(b,j)/C(a+b,j) ζ^j` (the shift identity; it is
not used below). The proof needs `Re S_{a,b} ≥ 0` on closed disks
with a diameter `[0, D]` on the positive axis:

* LB(a, b), `b ≤ a + 1`: `D = (a + b - 1)/(b - 1)`, the first-order coefficient ratio, tight at 0;
* LA(a, b): `D = (a + b - 1)/b`.

Proved here, uniformly in the other parameter: `b = 2` for all `a` (both disks), `b = 3` for all
`a ≥ 2` (both disks), and `a = 1` for all `b` (LA(1, b): the Fejér kernel, by the minimum principle
for the real part). A closed disk with diameter `[0, D]` is written `|ζ|² ≤ D Re ζ`.
-/

namespace DualMeanValueTwo

open Finset Complex Metric

/-- The shifted value polynomial `S_{a,b}(ζ) = ∑_{j=1}^{b} C(b,j)/C(a+b,j) ζ^j`. -/
noncomputable def shiftedS (a b : ℕ) (ζ : ℂ) : ℂ :=
  ∑ j ∈ Icc 1 b, ((b.choose j : ℂ) / ((a + b).choose j : ℂ)) * ζ ^ j

/-- Minimum principle for the real part on a closed disk. -/
theorem re_nonneg_of_sphere (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (h : ∀ ζ ∈ sphere c r, 0 ≤ (f ζ).re) : ∀ ζ ∈ closedBall c r, 0 ≤ (f ζ).re := by
  intro ζ hζ
  have hd : DiffContOnCl ℂ (fun z => Complex.exp (-f z)) (ball c r) :=
    (Complex.differentiable_exp.comp hf.neg).diffContOnCl
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hd
    (C := 1) (by
      intro z hz
      rw [frontier_ball c hr.ne'] at hz
      rw [Complex.norm_exp]
      simp only [neg_re, Real.exp_le_one_iff, Left.neg_nonpos_iff]
      exact h z hz)
    (by rwa [closure_ball c hr.ne'])
  rw [Complex.norm_exp] at key
  simpa using key


/-- Closed disk with diameter `[0, D]` in coordinates: `‖ζ - D/2‖ ≤ D/2 ↔ |ζ|² ≤ D Re ζ`. -/
theorem mem_closedBall_iff (D : ℝ) (hD : 0 < D) (ζ : ℂ) :
    ζ ∈ closedBall ((D / 2 : ℝ) : ℂ) (D / 2) ↔ Complex.normSq ζ ≤ D * ζ.re := by
  rw [mem_closedBall, dist_eq_norm]
  have h0 : (0 : ℝ) ≤ D / 2 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) h0, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

theorem mem_sphere_iff (D : ℝ) (hD : 0 < D) (ζ : ℂ) :
    ζ ∈ sphere ((D / 2 : ℝ) : ℂ) (D / 2) ↔ Complex.normSq ζ = D * ζ.re := by
  rw [mem_sphere, dist_eq_norm]
  have h0 : (0 : ℝ) ≤ D / 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) h0, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

lemma Icc_one_two : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
lemma Icc_one_three : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide

lemma cast_choose_two (n : ℕ) : ((n + 2).choose 2 : ℂ) = (n + 2) * (n + 1) / 2 := by
  rw [Nat.cast_choose_two]; push_cast; ring

lemma cast_choose_three (n : ℕ) : ((n + 3).choose 3 : ℂ) = (n + 3) * (n + 2) * (n + 1) / 6 := by
  have h : (n + 3) * (n + 2).choose 2 = (n + 3).choose 3 * 3 := Nat.add_one_mul_choose_eq (n + 2) 2
  have e : ((n + 3).choose 3 : ℂ) * 3 = ((n : ℂ) + 3) * ((n + 2).choose 2 : ℂ) := by
    exact_mod_cast h.symm
  rw [cast_choose_two] at e
  linear_combination e / 3

/-- `S_{a,2}(ζ) = 2/(a+2) ζ + 2/((a+2)(a+1)) ζ²`. -/
lemma shiftedS_two (a : ℕ) (ζ : ℂ) :
    shiftedS a 2 ζ = 2 / (a + 2) * ζ + 2 / ((a + 2) * (a + 1)) * ζ ^ 2 := by
  have hc := cast_choose_two a
  have h1 : ((a + 2).choose 1 : ℂ) = a + 2 := by simp
  have ha : (a : ℂ) + 2 ≠ 0 := by norm_cast
  have ha' : (a : ℂ) + 1 ≠ 0 := by norm_cast
  simp only [shiftedS, Icc_one_two, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, h1, hc]
  simp only [Nat.choose_self, Nat.choose_one_right, pow_one]
  push_cast
  field_simp

/-- LB and LA at `b = 2`, uniformly in `a`: `Re S_{a,2} ≥ 0` on the closed disk with diameter
`[0, a + 1]` (the disk of LB(a, 2); the disk of LA(a, 2), diameter `[0, (a + 1)/2]`, lies in it). -/
theorem re_shiftedS_two_nonneg (a : ℕ) (ζ : ℂ) (hζ : Complex.normSq ζ ≤ (a + 1) * ζ.re) :
    0 ≤ (shiftedS a 2 ζ).re := by
  rw [shiftedS_two]
  have ha : (0 : ℝ) < a + 2 := by positivity
  have ha' : (0 : ℝ) < a + 1 := by positivity
  have e1 : (2 / ((a : ℂ) + 2) * ζ).re = 2 / (a + 2) * ζ.re := by
    rw [show (2 / ((a : ℂ) + 2)) = ((2 / ((a : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.re_ofReal_mul]
  have e2 : (2 / (((a : ℂ) + 2) * (a + 1)) * ζ ^ 2).re
      = 2 / ((a + 2) * (a + 1)) * (ζ.re ^ 2 - ζ.im ^ 2) := by
    rw [show (2 / (((a : ℂ) + 2) * (a + 1))) = ((2 / (((a : ℝ) + 2) * (a + 1)) : ℝ) : ℂ) by
      push_cast; ring]
    rw [Complex.re_ofReal_mul, pow_two, Complex.mul_re]; ring
  rw [Complex.add_re, e1, e2]
  rw [Complex.normSq_apply] at hζ
  have hx : 0 ≤ ζ.re := by nlinarith [mul_self_nonneg ζ.re, mul_self_nonneg ζ.im]
  have hsum : 2 / ((a : ℝ) + 2) * ζ.re + 2 / ((a + 2) * (a + 1)) * (ζ.re ^ 2 - ζ.im ^ 2)
      = (2 * (a + 1) * ζ.re + 2 * (ζ.re ^ 2 - ζ.im ^ 2)) / ((a + 2) * (a + 1)) := by
    field_simp
  rw [hsum]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_self_nonneg ζ.re]

/-- `S_{a,3}(ζ) = 3/(a+3) ζ + 6/((a+3)(a+2)) ζ² + 6/((a+3)(a+2)(a+1)) ζ³`. -/
lemma shiftedS_three (a : ℕ) (ζ : ℂ) :
    shiftedS a 3 ζ = 3 / (a + 3) * ζ + 6 / ((a + 3) * (a + 2)) * ζ ^ 2
      + 6 / ((a + 3) * (a + 2) * (a + 1)) * ζ ^ 3 := by
  have h3 := cast_choose_three a
  have h2 : ((a + 3).choose 2 : ℂ) = (a + 3) * (a + 2) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have h1 : ((a + 3).choose 1 : ℂ) = a + 3 := by simp
  have ha3 : (a : ℂ) + 3 ≠ 0 := by norm_cast
  have ha2 : (a : ℂ) + 2 ≠ 0 := by norm_cast
  have ha1 : (a : ℂ) + 1 ≠ 0 := by norm_cast
  simp only [shiftedS, Icc_one_three,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, h1, h2, h3]
  simp only [Nat.choose_self, Nat.choose_one_right, pow_one]
  norm_num
  field_simp
  ring

/-- LB and LA at `b = 3`, uniformly in `a ≥ 2`: `Re S_{a,3} ≥ 0` on the closed disk with diameter
`[0, (a + 2)/2]` (the disk of LB(a, 3); the disk of LA(a, 3), diameter `[0, (a + 2)/3]`, lies in
it). At `a = 2` the coefficient `a - 2` of the second-order term vanishes: the disk is extremal. -/
theorem re_shiftedS_three_nonneg (a : ℕ) (ha : 2 ≤ a) (ζ : ℂ)
    (hζ : 2 * Complex.normSq ζ ≤ (a + 2) * ζ.re) : 0 ≤ (shiftedS a 3 ζ).re := by
  rw [shiftedS_three]
  have hreal : ∀ (c : ℝ) (w : ℂ), ((c : ℂ) * w).re = c * w.re :=
    fun c w => Complex.re_ofReal_mul c w
  have e : 3 / ((a : ℂ) + 3) * ζ + 6 / ((a + 3) * (a + 2)) * ζ ^ 2
      + 6 / ((a + 3) * (a + 2) * (a + 1)) * ζ ^ 3
      = ((3 / ((a : ℝ) + 3) : ℝ) : ℂ) * ζ + ((6 / (((a : ℝ) + 3) * (a + 2)) : ℝ) : ℂ) * ζ ^ 2
      + ((6 / (((a : ℝ) + 3) * (a + 2) * (a + 1)) : ℝ) : ℂ) * ζ ^ 3 := by push_cast; ring
  rw [e, Complex.add_re, Complex.add_re, hreal, hreal, hreal]
  have p2 : (ζ ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
  have p3 : (ζ ^ 3).re = ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2 := by
    rw [pow_succ, pow_two, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  rw [p2, p3]
  rw [Complex.normSq_apply] at hζ
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hx : 0 ≤ ζ.re := by nlinarith [mul_self_nonneg ζ.re, mul_self_nonneg ζ.im]
  have hsum : 3 / ((a : ℝ) + 3) * ζ.re + 6 / ((a + 3) * (a + 2)) * (ζ.re ^ 2 - ζ.im ^ 2)
      + 6 / ((a + 3) * (a + 2) * (a + 1)) * (ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2)
      = 3 * ((a + 2) * (a + 1) * ζ.re + 2 * (a + 1) * (ζ.re ^ 2 - ζ.im ^ 2)
          + 2 * (ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2)) / ((a + 3) * (a + 2) * (a + 1)) := by
    field_simp; ring
  rw [hsum]
  apply div_nonneg _ (by positivity)
  have hr : 0 ≤ (a + 2) * ζ.re - 2 * (ζ.re * ζ.re + ζ.im * ζ.im) := by linarith
  have hw : 0 ≤ (a + 1) + 3 * ζ.re := by linarith
  nlinarith [mul_nonneg hr hw, mul_nonneg (sub_nonneg.mpr haR) (sq_nonneg ζ.re),
    pow_nonneg hx 3]

/-! ### `a = 1`, every `b`: the Fejér kernel -/

/-- `K_b(ζ) = ∑_{i<b} (b - i) ζ^{i+1}`, so that `S_{1,b} = K_b/(b+1)`. -/
noncomputable def fejer (b : ℕ) (ζ : ℂ) : ℂ := ∑ i ∈ range b, ((b : ℂ) - i) * ζ ^ (i + 1)

lemma coeff_one (b j : ℕ) (hj : j ≤ b) :
    ((b.choose j : ℂ) / ((1 + b).choose j : ℂ)) = ((b : ℂ) + 1 - j) / (b + 1) := by
  have h := Nat.choose_mul_succ_eq b j
  have hpos : 0 < (b + 1).choose j := Nat.choose_pos (by omega)
  rw [add_comm 1 b]
  have hc : ((b.choose j : ℂ)) * (b + 1) = ((b + 1).choose j : ℂ) * ((b : ℂ) + 1 - j) := by
    have e : ((b + 1 - j : ℕ) : ℂ) = (b : ℂ) + 1 - j := by
      rw [Nat.cast_sub (by omega : j ≤ b + 1)]; push_cast; ring
    rw [← e]; exact_mod_cast h
  have hne : ((b + 1).choose j : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hb : (b : ℂ) + 1 ≠ 0 := by norm_cast
  rw [div_eq_div_iff hne hb]
  linear_combination hc

lemma shiftedS_one (b : ℕ) (ζ : ℂ) : shiftedS 1 b ζ = fejer b ζ / (b + 1) := by
  have hI : Icc 1 b = Ico 1 (b + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [shiftedS, fejer, hI, Finset.sum_Ico_eq_sum_range, Finset.sum_div]
  simp only [Nat.succ_sub_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [coeff_one b (1 + i) (by omega)]
  push_cast
  rw [add_comm 1 i]
  ring

lemma fejer_succ (b : ℕ) (ζ : ℂ) :
    fejer (b + 1) ζ = fejer b ζ + ζ * ∑ i ∈ range (b + 1), ζ ^ i := by
  simp only [fejer, Finset.sum_range_succ]
  push_cast
  have : ∑ i ∈ range b, (((b : ℂ) + 1) - i) * ζ ^ (i + 1)
      = ∑ i ∈ range b, ((b : ℂ) - i) * ζ ^ (i + 1) + ∑ i ∈ range b, ζ * ζ ^ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, mul_add, Finset.mul_sum]; ring

/-- `(1 - ζ)² K_b(ζ) = ζ (b - (b+1) ζ + ζ^{b+1})`. -/
lemma fejer_closed (b : ℕ) (ζ : ℂ) :
    (1 - ζ) ^ 2 * fejer b ζ = ζ * (b - (b + 1) * ζ + ζ ^ (b + 1)) := by
  induction b with
  | zero => simp [fejer]
  | succ n ih =>
    rw [fejer_succ]
    have g := geom_sum_mul ζ (n + 1)
    push_cast
    linear_combination ih - (1 - ζ) * ζ * g

lemma norm_le_one_of_normSq_le_re (ζ : ℂ) (h : Complex.normSq ζ ≤ ζ.re) : ‖ζ‖ ≤ 1 := by
  have h1 : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
  have h2 : Complex.normSq ζ = ‖ζ‖ ^ 2 := Complex.normSq_eq_norm_sq ζ
  nlinarith [norm_nonneg ζ]

/-- On the circle `|ζ|² = Re ζ`: `Re K_b(ζ) = q² (1 - Re ζ^b) ≥ 0`, `q = Im (ζ/(1 - ζ))`. -/
lemma re_fejer_nonneg_of_sphere (b : ℕ) (ζ : ℂ) (h : Complex.normSq ζ = ζ.re) :
    0 ≤ (fejer b ζ).re := by
  by_cases h1 : ζ = 1
  · subst h1
    simp only [fejer, one_pow, mul_one, Complex.re_sum, Complex.sub_re, Complex.natCast_re]
    exact Finset.sum_nonneg fun i hi => by
      rw [Finset.mem_range] at hi
      have : (i : ℝ) ≤ b := by exact_mod_cast hi.le
      linarith
  have hne : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  set ν := ζ / (1 - ζ) with hνdef
  have hν : ν * (1 - ζ) = ζ := div_mul_cancel₀ ζ hne
  have hK : fejer b ζ = b * ν - ν ^ 2 * (1 - ζ ^ b) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    have hc := fejer_closed b ζ
    linear_combination hc + (-(b : ℂ) * (1 - ζ) + (ν * (1 - ζ) + ζ) * (1 - ζ ^ b)) * hν
  have hre : ν.re = 0 := by
    rw [hνdef, Complex.div_re, ← add_div]
    apply div_eq_zero_iff.mpr; left
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linarith
  have hνI : ν = (ν.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hpow : (ζ ^ b).re ≤ 1 := by
    have := Complex.re_le_norm (ζ ^ b)
    rw [norm_pow] at this
    have hn := norm_le_one_of_normSq_le_re ζ h.le
    have : ‖ζ‖ ^ b ≤ 1 := pow_le_one₀ (norm_nonneg ζ) hn
    linarith
  rw [hK, hνI]
  have e : ((b : ℂ) * ((ν.im : ℂ) * Complex.I) - ((ν.im : ℂ) * Complex.I) ^ 2 * (1 - ζ ^ b)).re
      = ν.im ^ 2 * (1 - (ζ ^ b).re) := by
    have hI : ((ν.im : ℂ) * Complex.I) ^ 2 = -((ν.im ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [hI, Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.one_re]
    simp [Complex.mul_re]
  rw [e]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- LA at `a = 1`, uniformly in `b`: `Re S_{1,b}(ζ) ≥ 0` on the closed disk with diameter `[0, 1]`
(the shifted form of LA(1, b); its `z`-disk has diameter `[0, 1]` as well). -/
theorem re_shiftedS_one_nonneg (b : ℕ) (ζ : ℂ) (h : Complex.normSq ζ ≤ ζ.re) :
    0 ≤ (shiftedS 1 b ζ).re := by
  rw [shiftedS_one]
  have hb : (b : ℂ) + 1 = (((b : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hb, Complex.div_ofReal_re]
  apply div_nonneg _ (by positivity)
  have hd : Differentiable ℂ (fejer b) := by unfold fejer; fun_prop
  have hball := (mem_closedBall_iff 1 one_pos ζ).mpr (by simpa using h)
  refine re_nonneg_of_sphere (fejer b) hd _ _ (by norm_num) ?_ ζ hball
  intro w hw
  exact re_fejer_nonneg_of_sphere b w (by simpa using (mem_sphere_iff 1 one_pos w).mp hw)

end DualMeanValueTwo
