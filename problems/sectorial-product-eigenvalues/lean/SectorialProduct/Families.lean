import SectorialProduct.Pad

set_option autoImplicit false

/-!
# Extremal and unbounded families
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ## Sectorial `2 × 2` matrices -/

/-- The matrix `[[1, i x], [i x, h]]`. -/
noncomputable def crossBlock (x h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, x * Complex.I; x * Complex.I, h]

/-- The matrix `[[1, 0], [2 x, h]]`. -/
noncomputable def lowerBlock (x h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2 * x, h]

/-- The matrix `diag (g, h)`. -/
noncomputable def diagBlock (g h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(g : ℂ), 0; 0, h]

lemma hermitianPart_crossBlock (x h : ℝ) : hermitianPart (crossBlock x h) = diagBlock 1 h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianPart, crossBlock, diagBlock] <;> ring

lemma hermitianPart_diagBlock (g h : ℝ) : hermitianPart (diagBlock g h) = diagBlock g h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianPart, diagBlock] <;> ring

lemma hermitianPart_lowerBlock (x h : ℝ) :
    hermitianPart (lowerBlock x h) = !![1, (x : ℂ); (x : ℂ), h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianPart, lowerBlock] <;> ring

lemma normSq_pos_of_ne_zero {x : Fin 2 → ℂ} (hx : x ≠ 0) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    0 < g * Complex.normSq (x 0) + h * Complex.normSq (x 1) := by
  have h0 := Complex.normSq_nonneg (x 0)
  have h1 := Complex.normSq_nonneg (x 1)
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro hx1
      refine hx (funext fun i => ?_)
      fin_cases i
      · exact hx0
      · exact hx1
    exact add_pos_of_nonneg_of_pos (mul_nonneg hg.le h0) (mul_pos hh (Complex.normSq_pos.mpr hx1))
  · exact add_pos_of_pos_of_nonneg (mul_pos hg (Complex.normSq_pos.mpr hx0)) (mul_nonneg hh.le h1)

lemma sector_crossBlock {α x h : ℝ} (ht : 0 ≤ tan α) (hh : 0 < h) (hx : x ^ 2 ≤ tan α ^ 2 * h) :
    Sector α (crossBlock x h) := by
  intro y hy
  have hP := normSq_pos_of_ne_zero hy one_pos hh
  have hform : star y ⬝ᵥ crossBlock x h *ᵥ y =
      ((1 * Complex.normSq (y 0) + h * Complex.normSq (y 1) : ℝ) : ℂ) +
        ((2 * x * ((y 0).re * (y 1).re + (y 0).im * (y 1).im) : ℝ) : ℂ) * Complex.I := by
    simp only [dotProduct, mulVec, crossBlock, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hform]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  refine ⟨hP, abs_le_of_sq_le_sq ?_ (mul_nonneg ht hP.le)⟩
  set a := (y 0).re
  set b := (y 0).im
  set c := (y 1).re
  set d := (y 1).im
  rw [Complex.normSq_apply, Complex.normSq_apply]
  have h1 : (a * c + b * d) ^ 2 ≤ (a * a + b * b) * (c * c + d * d) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have hQ : 0 ≤ (a * a + b * b) * (c * c + d * d) :=
    mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  calc (2 * x * (a * c + b * d)) ^ 2 = 4 * (x ^ 2 * (a * c + b * d) ^ 2) := by ring
    _ ≤ 4 * (tan α ^ 2 * h * ((a * a + b * b) * (c * c + d * d))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hx h1 (sq_nonneg _) (mul_nonneg (sq_nonneg _) hh.le)) (by norm_num)
    _ ≤ (tan α * (1 * (a * a + b * b) + h * (c * c + d * d))) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (tan α))
        (sq_nonneg ((a * a + b * b) - h * (c * c + d * d)))]

lemma sector_diagBlock {α g h : ℝ} (ht : 0 ≤ tan α) (hg : 0 < g) (hh : 0 < h) :
    Sector α (diagBlock g h) := by
  intro y hy
  have hP := normSq_pos_of_ne_zero hy hg hh
  have hform : star y ⬝ᵥ diagBlock g h *ᵥ y =
      ((g * Complex.normSq (y 0) + h * Complex.normSq (y 1) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, diagBlock, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hform, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨hP, mul_nonneg ht hP.le⟩

lemma sector_lowerBlock {α e : ℝ} (h0 : 0 ≤ α) (h1 : α < π / 2) (he : 0 < e) :
    Sector α (lowerBlock (e * sin α) (e ^ 2)) := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hs0 : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hsc := sin_sq_add_cos_sq α
  have hs1 : sin α < 1 := by nlinarith
  intro y hy
  have hP := normSq_pos_of_ne_zero hy one_pos (pow_pos he 2)
  have hform : star y ⬝ᵥ lowerBlock (e * sin α) (e ^ 2) *ᵥ y =
      ((1 * Complex.normSq (y 0) + e ^ 2 * Complex.normSq (y 1) +
          2 * e * sin α * ((y 0).re * (y 1).re + (y 0).im * (y 1).im) : ℝ) : ℂ) +
        ((2 * e * sin α * ((y 0).im * (y 1).re - (y 0).re * (y 1).im) : ℝ) : ℂ) * Complex.I := by
    simp only [dotProduct, mulVec, lowerBlock, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hform]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [Complex.normSq_apply, Complex.normSq_apply] at hP ⊢
  set a := (y 0).re
  set b := (y 0).im
  set c := (y 1).re
  set d := (y 1).im
  set s := sin α
  set k := cos α
  -- `P = |y 0|² + e² |y 1|²`, `R = 2 e Re`, `J = 2 e Im`, `R² + J² ≤ P²`
  set P := 1 * (a * a + b * b) + e ^ 2 * (c * c + d * d)
  set R := 2 * e * (a * c + b * d)
  set J := 2 * e * (b * c - a * d)
  have hRJ : R ^ 2 + J ^ 2 ≤ P ^ 2 := by
    have : P ^ 2 - (R ^ 2 + J ^ 2) = ((a * a + b * b) - e ^ 2 * (c * c + d * d)) ^ 2 := by
      simp only [P, R, J]
      ring
    nlinarith [sq_nonneg ((a * a + b * b) - e ^ 2 * (c * c + d * d))]
  have hR : |R| ≤ P := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg J]) hP.le
  have hre : 2 * e * s * (a * c + b * d) = s * R := by simp only [R]; ring
  have him : 2 * e * s * (b * c - a * d) = s * J := by simp only [J]; ring
  rw [hre, him]
  have hsR : -(s * P) ≤ s * R := by nlinarith [(abs_le.mp hR).1]
  have hpos : 0 < P + s * R := by nlinarith
  refine ⟨hpos, ?_⟩
  have hkJ : k * |J| ≤ P + s * R := by
    refine le_of_sq_le_sq ?_ hpos.le
    rw [mul_pow, sq_abs]
    have hk : k ^ 2 = 1 - s ^ 2 := by linarith
    rw [hk]
    nlinarith [sq_nonneg (R + s * P), mul_nonneg (sub_nonneg.mpr hs1.le)
      (sub_nonneg.mpr hRJ), mul_nonneg hs0 (sub_nonneg.mpr hRJ),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) hs0) (sub_nonneg.mpr hRJ)]
  rw [abs_mul, abs_of_nonneg hs0, tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hc]
  calc s * |J| * k = s * (k * |J|) := by ring
    _ ≤ s * (P + s * R) := mul_le_mul_of_nonneg_left hkJ hs0

/-! ## The largest and the smallest eigenvalues -/

lemma tan_nonneg' {α : ℝ} (h0 : 0 ≤ α) (h1 : α < π / 2) : 0 ≤ tan α :=
  tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le

/-- The pair for the items 4 and 5: the block of `A * B` has the double eigenvalue `r`, the block of
`Re A * Re B` has the eigenvalues `1` and `δ`. -/
theorem exists_extremal {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)
    (p q : ℕ) : ∃ (A B : Matrix (Fin (2 + (p + q))) (Fin (2 + (p + q))) ℂ) (r δ : ℝ),
      Sector α A ∧ Sector β B ∧ 0 < δ ∧ r = ((1 + sin α) * (1 + sin β))⁻¹ ∧
      r = ((1 - sin α) * (1 - sin β))⁻¹ * δ ∧
      moduli (A * B) = List.replicate p 1 ++ r :: r :: List.replicate q δ ∧
      moduli (hermitianPart A * hermitianPart B) =
        List.replicate p 1 ++ 1 :: δ :: List.replicate q δ := by
  have hca : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩
  have hcb : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβ1⟩
  have ha0 : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  have hb0 : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [pi_pos])
  have hsa := sin_sq_add_cos_sq α
  have hsb := sin_sq_add_cos_sq β
  have ha1 : sin α < 1 := by nlinarith
  have hb1 : sin β < 1 := by nlinarith
  set a := sin α with hadef
  set b := sin β with hbdef
  set x := cos α with hxdef
  set y := cos β with hydef
  set s := (1 - a) * (1 - b) / (x * y) with hs
  have hs0 : 0 < s := div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hca hcb)
  set r := ((1 + a) * (1 + b))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr (mul_pos (by linarith) (by linarith))
  have hx2 : x ^ 2 = (1 - a) * (1 + a) := by linarith
  have hy2 : y ^ 2 = (1 - b) * (1 + b) := by linarith
  have hxne := hca.ne'
  have hyne := hcb.ne'
  have ha1' : (1 + a) ≠ 0 := by linarith
  have hb1' : (1 + b) ≠ 0 := by linarith
  have ha2' : (1 - a) ≠ 0 := by linarith
  have hb2' : (1 - b) ≠ 0 := by linarith
  have hrs : r = s / (x * y) := by
    rw [hr, hs, div_div, eq_div_iff (by positivity), inv_mul_eq_div, div_eq_iff (by positivity)]
    calc x * y * (x * y) = x ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [hx2, hy2]; ring
  have hs2 : s ^ 2 = (1 - a) * (1 - b) * r := by
    rw [hrs, hs]
    ring
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hsr : s ^ 2 ≤ r := by
    rw [hs2]
    refine mul_le_of_le_one_left hr0.le ?_
    nlinarith
  have hta : tan α = a / x := tan_eq_sin_div_cos α
  have htb : tan β = b / y := tan_eq_sin_div_cos β
  have hta0 := tan_nonneg' hα0 hα1
  have htb0 := tan_nonneg' hβ0 hβ1
  have hA2 : Sector α (crossBlock (tan α * s) (s ^ 2)) :=
    sector_crossBlock hta0 (pow_pos hs0 2) (by rw [mul_pow])
  have hB2 : Sector β (crossBlock (tan β) 1) :=
    sector_crossBlock htb0 one_pos (by rw [mul_one])
  set d := tail p q (s ^ 2)
  have hd := tail_pos p q (pow_pos hs0 2)
  have htrR : 1 + s ^ 2 - 2 * (tan α * s * tan β) = r + r := by
    have e1 : r + r = 2 * s / (x * y) := by rw [hrs]; ring
    have e2 : 1 + s ^ 2 = 2 * s * (1 + a * b) / (x * y) := by
      rw [hs]
      field_simp
      have : x ^ 2 * y ^ 2 = (1 - a) * (1 + a) * ((1 - b) * (1 + b)) := by rw [hx2, hy2]
      linear_combination this
    rw [e1, e2, hta, htb]
    field_simp
    ring
  have hdetR : (s ^ 2 + (tan α * s) ^ 2) * (1 + tan β ^ 2) = r * r := by
    rw [hrs, hta, htb]
    field_simp
    have e1 : x ^ 2 + a ^ 2 = 1 := by linarith
    have e2 : y ^ 2 + b ^ 2 = 1 := by linarith
    rw [e1, e2]
    ring
  have hroots : (crossBlock (tan α * s) (s ^ 2) * crossBlock (tan β) 1).charpoly.roots =
      {(r : ℂ), (r : ℂ)} := by
    refine roots_fin_two ?_ ?_
    · rw [← Complex.ofReal_add, ← htrR, trace_fin_two]
      simp only [crossBlock, mul_apply, Fin.sum_univ_two]
      generalize tan α = u
      generalize tan β = v
      apply Complex.ext <;> simp
      ring
    · rw [← Complex.ofReal_mul, ← hdetR, det_mul, det_fin_two, det_fin_two]
      simp only [crossBlock]
      generalize tan α = u
      generalize tan β = v
      apply Complex.ext <;> simp [-Complex.ofReal_pow]
      ring
  have hroots2 : (diagBlock 1 (s ^ 2) * diagBlock 1 1).charpoly.roots =
      {((1 : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)} := by
    refine roots_fin_two ?_ ?_
    · rw [trace_fin_two]
      simp [diagBlock, mul_apply, Fin.sum_univ_two]
    · rw [det_mul, det_fin_two, det_fin_two]
      simp [diagBlock]
  have hone : (fun i : Fin (p + q) =>
      ((d i : ℝ) : ℂ) * (((fun _ => 1 : Fin (p + q) → ℝ) i : ℝ) : ℂ)) =
        fun i => ((d i : ℝ) : ℂ) := by
    ext i
    simp
  refine ⟨pad (crossBlock (tan α * s) (s ^ 2)) (fun i => (d i : ℂ)),
    pad (crossBlock (tan β) 1) (fun i => (((fun _ => 1 : Fin (p + q) → ℝ) i : ℝ) : ℂ)), r, s ^ 2,
    hA2.pad hta0 hd, hB2.pad htb0 fun _ => one_pos, pow_pos hs0 2, rfl, ?_, ?_, ?_⟩
  · rw [hs2, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha2' hb2'), one_mul]
  · rw [pad_mul, hone]
    refine moduli_pad ?_ hr1 le_rfl hsr (pow_pos hs0 2)
    rw [hroots]
    simp [abs_of_pos hr0]
  · rw [hermitianPart_pad, hermitianPart_pad, hermitianPart_crossBlock, hermitianPart_crossBlock,
      pad_mul, hone]
    refine moduli_pad ?_ le_rfl (hsr.trans hr1) le_rfl (pow_pos hs0 2)
    rw [hroots2]
    simp

end SectorialProduct
