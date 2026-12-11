import FivePointFuglede.FourPointDefs

set_option autoImplicit false

/-!
# The scalar part

Square roots of the directions of the sides of a triangle, the sum of the sines of its half-angles,
and the gauge of the matrix with entries `conj (a i - a j) / (a i - a j)`.
-/

namespace FivePointFuglede.FourPoint

open ComplexConjugate Complex

/-! ## Unimodular numbers -/

theorem mul_conj_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hz]; simp

theorem re_sq_add_im_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have := normSq_eq_norm_sq z
  rw [hz, normSq_apply] at this
  linarith

theorem exists_sqrt {z : ℂ} (hz : ‖z‖ = 1) : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  refine ⟨w, ?_, hw⟩
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, ← norm_pow, hw, hz]

/-- Half-angle form of a sum of two squares of unimodular numbers. -/
theorem sq_add_sq_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    z ^ 2 + w ^ 2 = z * w * ((2 * (z * conj w).re : ℝ) : ℂ) := by
  have h₁ := mul_conj_one hz
  have h₂ := mul_conj_one hw
  have h₃ : ((2 * (z * conj w).re : ℝ) : ℂ) = z * conj w + conj z * w := by
    have := add_conj (z * conj w)
    rw [map_mul, conj_conj] at this
    rw [this]
  rw [h₃]
  linear_combination (-z ^ 2) * h₂ - w ^ 2 * h₁

/-- The square roots of the directions of the sides of a triangle can be chosen with pairwise
nonpositive inner products. -/
theorem exists_roots {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : (x : ℂ) * a + y * b + z * c = 0) :
    ∃ α β γ : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖γ‖ = 1 ∧ α ^ 2 = a ∧ β ^ 2 = b ∧ γ ^ 2 = c ∧
      (α * conj β).re ≤ 0 ∧ (β * conj γ).re ≤ 0 ∧ (γ * conj α).re ≤ 0 := by
  obtain ⟨β, hβ, hβb⟩ := exists_sqrt hb
  obtain ⟨α, hα, hαa, hu⟩ : ∃ α : ℂ, ‖α‖ = 1 ∧ α ^ 2 = a ∧ (α * conj β).re ≤ 0 := by
    obtain ⟨α, hα, hαa⟩ := exists_sqrt ha
    rcases le_total (α * conj β).re 0 with h | h
    · exact ⟨α, hα, hαa, h⟩
    · exact ⟨-α, by rw [norm_neg, hα], by rw [neg_sq, hαa], by rw [neg_mul, neg_re]; linarith⟩
  obtain ⟨γ, hγ, hγc, hv, hv₀⟩ : ∃ γ : ℂ, ‖γ‖ = 1 ∧ γ ^ 2 = c ∧ (β * conj γ).re ≤ 0 ∧
      ((β * conj γ).re = 0 → (γ * conj α).re ≤ 0) := by
    obtain ⟨γ, hγ, hγc⟩ := exists_sqrt hc
    rcases lt_trichotomy (β * conj γ).re 0 with h | h | h
    · exact ⟨γ, hγ, hγc, h.le, fun h' => absurd h' h.ne⟩
    · rcases le_total (γ * conj α).re 0 with h' | h'
      · exact ⟨γ, hγ, hγc, h.le, fun _ => h'⟩
      · refine ⟨-γ, by rw [norm_neg, hγ], by rw [neg_sq, hγc], ?_, fun _ => ?_⟩
        · rw [map_neg, mul_neg, neg_re, h, neg_zero]
        · rw [neg_mul, neg_re]; linarith
    · refine ⟨-γ, by rw [norm_neg, hγ], by rw [neg_sq, hγc], ?_, fun h' => ?_⟩
      · rw [map_neg, mul_neg, neg_re]; linarith
      · rw [map_neg, mul_neg, neg_re] at h'; linarith
  refine ⟨α, β, γ, hα, hβ, hγ, hαa, hβb, hγc, hu, hv, ?_⟩
  by_contra! hpos
  have hv' : (β * conj γ).re < 0 := lt_of_le_of_ne hv fun h' => absurd (hv₀ h') (not_le.2 hpos)
  have hA := mul_conj_one hα
  have hB := mul_conj_one hβ
  have hC := mul_conj_one hγ
  have key : (x : ℂ) * (α * conj β) ^ 2 + y + z * (conj β * γ) ^ 2 = 0 := by
    rw [← hαa, ← hβb, ← hγc] at h
    linear_combination (conj β) ^ 2 * h - y * (β * conj β + 1) * hB
  have key₂ : (x : ℂ) * (α * conj γ) + y * (conj α * β * (β * conj γ)) + z * (conj α * γ) = 0 := by
    linear_combination (conj α * β * (β * conj γ)) * key
      - (x * (α * conj γ) * (β * conj β) ^ 2) * hA
      - (x * (α * conj γ) * (β * conj β + 1) +
          z * conj α * γ * (β * conj β + 1) * (γ * conj γ)) * hB
      - (z * conj α * γ) * hC
  have e₁ := congrArg Complex.im key
  have e₂ := congrArg Complex.re key₂
  generalize hue : α * conj β = u at *
  generalize hve : β * conj γ = v at *
  have h₁ : conj β * γ = conj v := by rw [← hve, map_mul, conj_conj]
  have h₂ : conj α * β = conj u := by rw [← hue, map_mul, conj_conj]
  rw [h₁] at e₁
  rw [h₂] at e₂
  have h₃ : (α * conj γ).re = (γ * conj α).re := by simp; ring
  have h₄ : (conj α * γ).re = (γ * conj α).re := by simp; ring
  simp only [add_im, add_re, mul_re, mul_im, ofReal_re, ofReal_im, pow_two, conj_re, conj_im,
    zero_im, zero_re, zero_mul, sub_zero, add_zero] at e₁ e₂ h₃ h₄ hpos
  have e₃ : x * (u.re * u.im) = z * (v.re * v.im) := by linarith
  have e₄ : (x + z) * (γ.re * α.re - γ.im * -α.im) = -(y * (u.re * v.re + u.im * v.im)) := by
    linear_combination e₂ - x * h₃ - z * h₄
  have e₅ : u.re * v.re + u.im * v.im < 0 := by
    by_contra! h'
    nlinarith [mul_pos (add_pos hx hz) hpos, mul_nonneg hy.le h']
  have e₆ : u.im * v.im < 0 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hu hv]
  have e₇ : x * u.re * u.im ^ 2 = z * v.re * (u.im * v.im) := by linear_combination u.im * e₃
  nlinarith [mul_nonneg hx.le (sq_nonneg u.im), mul_pos hz (mul_pos_of_neg_of_neg hv' e₆),
    mul_nonneg_of_nonpos_of_nonpos hu (neg_nonpos.2 (mul_nonneg hx.le (sq_nonneg u.im)))]

/-- The half-angle sum. -/
noncomputable def halfSum (α β γ : ℂ) : ℝ :=
  -((α * conj β).re + (β * conj γ).re + (γ * conj α).re)

theorem normSq_add_add {α β γ : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) :
    ‖α + β + γ‖ ^ 2 = 3 - 2 * halfSum α β γ := by
  have h₁ := re_sq_add_im_sq hα
  have h₂ := re_sq_add_im_sq hβ
  have h₃ := re_sq_add_im_sq hγ
  rw [← normSq_eq_norm_sq, normSq_apply, halfSum]
  simp only [add_re, add_im, mul_re, conj_re, conj_im]
  linear_combination h₁ + h₂ + h₃

theorem halfSum_le {α β γ : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) :
    halfSum α β γ ≤ 3 / 2 := by
  linarith [normSq_add_add hα hβ hγ, sq_nonneg ‖α + β + γ‖]

theorem one_le_halfSum {α β γ : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    (hu : (α * conj β).re ≤ 0) (hv : (β * conj γ).re ≤ 0) (hw : (γ * conj α).re ≤ 0) :
    1 ≤ halfSum α β γ := by
  have huv : (γ * conj α).re =
      (α * conj β).re * (β * conj γ).re - (α * conj β).im * (β * conj γ).im := by
    have h := re_sq_add_im_sq hβ
    simp only [mul_re, mul_im, conj_re, conj_im]
    linear_combination (-(γ.re * α.re + γ.im * α.im)) * h
  have h₁ := re_sq_add_im_sq (show ‖α * conj β‖ = 1 by rw [norm_mul, norm_conj, hα, hβ, one_mul])
  have h₂ := re_sq_add_im_sq (show ‖β * conj γ‖ = 1 by rw [norm_mul, norm_conj, hβ, hγ, one_mul])
  rw [halfSum, huv]
  rw [huv] at hw
  generalize (α * conj β).re = p at *
  generalize (β * conj γ).re = q at *
  generalize (α * conj β).im = p' at *
  generalize (β * conj γ).im = q' at *
  have hp : 0 ≤ 1 + p := by nlinarith [sq_nonneg p']
  have hq : 0 ≤ 1 + q := by nlinarith [sq_nonneg q']
  have hpq : 0 ≤ p' * q' := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hu hv]
  have : (1 + p) * (1 + q) ≤ p' * q' := by
    refine abs_le_of_sq_le_sq' ?_ hpq |>.2
    have e₁ : (1 + p) ^ 2 ≤ p' ^ 2 := by nlinarith
    have e₂ : (1 + q) ^ 2 ≤ q' ^ 2 := by nlinarith
    rw [mul_pow, mul_pow]
    exact mul_le_mul e₁ e₂ (sq_nonneg _) (sq_nonneg _)
  linarith

/-! ## Sines of half-angles -/

theorem sin_half_angle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (InnerProductGeometry.angle u (-v) / 2) =
      ‖conj u / (‖u‖ : ℂ) + conj v / (‖v‖ : ℂ)‖ / 2 := by
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h₀ := InnerProductGeometry.angle_nonneg u (-v)
  have h₁ := InnerProductGeometry.angle_le_pi u (-v)
  rw [Real.sin_half_eq_sqrt h₀ (by linarith [Real.pi_pos]), InnerProductGeometry.cos_angle,
    Real.sqrt_eq_iff_mul_self_eq (by
      rw [← InnerProductGeometry.cos_angle]
      linarith [Real.cos_le_one (InnerProductGeometry.angle u (-v))]) (by positivity)]
  have hn : ‖conj u / (‖u‖ : ℂ) + conj v / (‖v‖ : ℂ)‖ ^ 2 =
      2 + 2 * (u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖) := by
    have e₁ := normSq_eq_norm_sq u
    have e₂ := normSq_eq_norm_sq v
    rw [normSq_apply] at e₁ e₂
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, add_im, div_ofReal_re, div_ofReal_im, conj_re, conj_im]
    field_simp
    linear_combination ‖v‖ ^ 2 * e₁ + ‖u‖ ^ 2 * e₂
  have hi : inner ℝ u (-v) = -(u.re * v.re + u.im * v.im) := by
    rw [Complex.inner]; simp; ring
  rw [hi, norm_neg]
  have : ‖conj u / (‖u‖ : ℂ) + conj v / (‖v‖ : ℂ)‖ / 2 *
      (‖conj u / (‖u‖ : ℂ) + conj v / (‖v‖ : ℂ)‖ / 2) = (2 + 2 * (u.re * v.re + u.im * v.im) /
        (‖u‖ * ‖v‖)) / 4 := by
    rw [← hn]; ring
  rw [this]
  ring

theorem norm_direction {u : ℂ} (hu : u ≠ 0) : ‖conj u / (‖u‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_conj, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hu)]

theorem sin_half_of_roots {u v α β : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (h₁ : α ^ 2 = conj u / (‖u‖ : ℂ)) (h₂ : β ^ 2 = conj v / (‖v‖ : ℂ))
    (h : (α * conj β).re ≤ 0) :
    Real.sin (InnerProductGeometry.angle u (-v) / 2) = -(α * conj β).re := by
  rw [sin_half_angle hu hv, ← h₁, ← h₂, sq_add_sq_eq hα hβ, norm_mul, norm_mul, hα, hβ, norm_real,
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

/-! ## The gauge -/

theorem side_sum (a : Fin 4 → ℂ) : side a 0 + side a 1 + side a 2 = 0 := by
  simp only [side, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem side_ne_zero {a : Fin 4 → ℂ} (ha : Function.Injective a) (k : Fin 3) : side a k ≠ 0 := by
  have h : ∀ {i j}, i ≠ j → a i - a j ≠ 0 := fun hij => sub_ne_zero.2 (ha.ne hij)
  fin_cases k <;> simp only [side] <;> exact mul_ne_zero (h (by decide)) (h (by decide))

/-- The matrix `f (i xor j)` with `f 0 = e`. -/
def kleinMatrix (e a b c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![e, a, b, c; a, e, c, b; b, c, e, a; c, b, a, e]

/-- Square roots of the directions of the Ptolemy triangle and the gauge. -/
theorem exists_gauge {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ∃ (d : Fin 4 → ℂ) (α β γ : ℂ), (∀ i, ‖d i‖ = 1) ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖γ‖ = 1 ∧
      (α * conj β).re ≤ 0 ∧ (β * conj γ).re ≤ 0 ∧ (γ * conj α).re ≤ 0 ∧
      ptolemyConstant a = halfSum α β γ ∧
      ∀ i j, conj (a i - a j) =
        (a i - a j) * (d i * d j * kleinMatrix 0 (α ^ 2) (β ^ 2) (γ ^ 2) i j) := by
  have hs := side_ne_zero ha
  have hn : ∀ k, 0 < ‖side a k‖ := fun k => norm_pos_iff.2 (hs k)
  have hne : ∀ {i j}, i ≠ j → a i - a j ≠ 0 := fun hij => sub_ne_zero.2 (ha.ne hij)
  have hsum : ((‖side a 0‖ : ℝ) : ℂ) * (conj (side a 0) / (‖side a 0‖ : ℂ)) +
      (‖side a 1‖ : ℝ) * (conj (side a 1) / (‖side a 1‖ : ℂ)) +
        (‖side a 2‖ : ℝ) * (conj (side a 2) / (‖side a 2‖ : ℂ)) = 0 := by
    have : ∀ k, (‖side a k‖ : ℂ) ≠ 0 := fun k => ofReal_ne_zero.2 (hn k).ne'
    rw [mul_div_cancel₀ _ (this 0), mul_div_cancel₀ _ (this 1), mul_div_cancel₀ _ (this 2),
      ← map_add, ← map_add, side_sum, map_zero]
  obtain ⟨α, β, γ, hα, hβ, hγ, hαs, hβs, hγs, h₁, h₂, h₃⟩ :=
    exists_roots (norm_direction (hs 0)) (norm_direction (hs 1)) (norm_direction (hs 2))
      (hn 0) (hn 1) (hn 2) hsum
  -- the directions of the six differences
  let w : Fin 4 → Fin 4 → ℂ := fun i j => conj (a i - a j) / (‖a i - a j‖ : ℂ)
  have hw : ∀ {i j}, i ≠ j → ‖w i j‖ = 1 := fun hij => norm_direction (hne hij)
  have hw₀ : ∀ {i j}, i ≠ j → w i j ≠ 0 := fun hij => norm_ne_zero_iff.1 (by rw [hw hij]; simp)
  have hm : ∀ {i j}, i ≠ j → conj (a i - a j) = (a i - a j) * w i j ^ 2 := by
    intro i j hij
    have hz := hne hij
    have e : (‖a i - a j‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have e₂ : (a i - a j) * conj (a i - a j) = (‖a i - a j‖ : ℂ) ^ 2 := by
      rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
    simp only [w]
    rw [div_pow, ← e₂]
    have e₃ : conj (a i - a j) ≠ 0 := (map_ne_zero _).2 hz
    field_simp
  have hdir : ∀ x y : ℂ, conj (x * y) / (‖x * y‖ : ℂ) =
      conj x / (‖x‖ : ℂ) * (conj y / (‖y‖ : ℂ)) := by
    intro x y
    rw [map_mul, norm_mul, ofReal_mul, div_mul_div_comm]
  have hA : α ^ 2 = w 0 1 * w 2 3 := by rw [hαs]; exact hdir _ _
  have hB : β ^ 2 = w 0 2 * w 3 1 := by rw [hβs]; exact hdir _ _
  have hC : γ ^ 2 = w 0 3 * w 1 2 := by rw [hγs]; exact hdir _ _
  have n01 := hw₀ (show (0 : Fin 4) ≠ 1 by decide)
  have n02 := hw₀ (show (0 : Fin 4) ≠ 2 by decide)
  have n03 := hw₀ (show (0 : Fin 4) ≠ 3 by decide)
  have n12 := hw₀ (show (1 : Fin 4) ≠ 2 by decide)
  have n23 := hw₀ (show (2 : Fin 4) ≠ 3 by decide)
  have n31 := hw₀ (show (3 : Fin 4) ≠ 1 by decide)
  have hsym : ∀ {i j}, i ≠ j → w j i ^ 2 = w i j ^ 2 := by
    intro i j _
    simp only [w]
    rw [← neg_sub (a j) (a i), map_neg, norm_neg, neg_div, neg_sq]
  set r := w 0 1 / w 2 3 with hr
  set s := w 0 2 / w 3 1 with hs'
  set t := w 0 3 / w 1 2 with ht
  have nr : ‖r‖ = 1 := by rw [hr, norm_div, hw (by decide), hw (by decide), div_one]
  have ns : ‖s‖ = 1 := by rw [hs', norm_div, hw (by decide), hw (by decide), div_one]
  have nt : ‖t‖ = 1 := by rw [ht, norm_div, hw (by decide), hw (by decide), div_one]
  obtain ⟨σ, hσ, hσ₂⟩ := exists_sqrt (show ‖r * s * t‖ = 1 by
    rw [norm_mul, norm_mul, nr, ns, nt]; simp)
  refine ⟨![σ, σ / (s * t), σ / (r * t), σ / (r * s)], α, β, γ, ?_, hα, hβ, hγ, h₁, h₂, h₃, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hσ, nr, ns, nt]
  · rw [ptolemyConstant, sin_half_of_roots (hs 0) (hs 1) hα hβ hαs hβs h₁,
      sin_half_of_roots (hs 1) (hs 2) hβ hγ hβs hγs h₂,
      sin_half_of_roots (hs 2) (hs 0) hγ hα hγs hαs h₃, halfSum]
    ring
  have r₀ : r ≠ 0 := norm_ne_zero_iff.1 (by rw [nr]; simp)
  have s₀ : s ≠ 0 := norm_ne_zero_iff.1 (by rw [ns]; simp)
  have t₀ : t ≠ 0 := norm_ne_zero_iff.1 (by rw [nt]; simp)
  have d01 : σ * (σ / (s * t)) * α ^ 2 = w 0 1 ^ 2 := by
    rw [hA, show σ * (σ / (s * t)) = r by field_simp; rw [hσ₂]; ring, hr]
    field_simp
  have d23 : σ / (r * t) * (σ / (r * s)) * α ^ 2 = w 2 3 ^ 2 := by
    rw [hA, show σ / (r * t) * (σ / (r * s)) = r⁻¹ by field_simp; rw [hσ₂]; ring, hr]
    field_simp
  have d02 : σ * (σ / (r * t)) * β ^ 2 = w 0 2 ^ 2 := by
    rw [hB, show σ * (σ / (r * t)) = s by field_simp; rw [hσ₂]; ring, hs']
    field_simp
  have d13 : σ / (s * t) * (σ / (r * s)) * β ^ 2 = w 3 1 ^ 2 := by
    rw [hB, show σ / (s * t) * (σ / (r * s)) = s⁻¹ by field_simp; rw [hσ₂]; ring, hs']
    field_simp
  have d03 : σ * (σ / (r * s)) * γ ^ 2 = w 0 3 ^ 2 := by
    rw [hC, show σ * (σ / (r * s)) = t by field_simp; rw [hσ₂], ht]
    field_simp
  have d12 : σ / (s * t) * (σ / (r * t)) * γ ^ 2 = w 1 2 ^ 2 := by
    rw [hC, show σ / (s * t) * (σ / (r * t)) = t⁻¹ by field_simp; rw [hσ₂]; ring, ht]
    field_simp
  have hoff : ∀ {i j : Fin 4} {m : ℂ}, i ≠ j → m = w i j ^ 2 →
      conj (a i - a j) = (a i - a j) * m := by
    intro i j m hij h
    rw [h]; exact hm hij
  have hoff' : ∀ {i j : Fin 4} {x y z : ℂ}, i ≠ j → x * y * z = w i j ^ 2 →
      conj (a j - a i) = (a j - a i) * (y * x * z) := by
    intro i j x y z hij h
    rw [mul_comm y x, h, ← hsym hij]; exact hm hij.symm
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · exact hoff (by decide) d01
  · exact hoff (by decide) d02
  · exact hoff (by decide) d03
  · exact hoff' (by decide) d01
  · simp
  · exact hoff (by decide) d12
  · exact hoff (by decide) (d13.trans (hsym (by decide)))
  · exact hoff' (by decide) d02
  · exact hoff' (by decide) d12
  · simp
  · exact hoff (by decide) d23
  · exact hoff' (by decide) d03
  · exact hoff' (by decide) (d13.trans (hsym (by decide)))
  · exact hoff' (by decide) d23
  · simp

end FivePointFuglede.FourPoint
