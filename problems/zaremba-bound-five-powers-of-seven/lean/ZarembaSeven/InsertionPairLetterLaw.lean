import ZarembaSeven.InsertionPairRootFifteen

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The letter law of the pair `(1, 4)`: the row as a function of the rotation orbit.

At a level `a ≥ 2`, `n = a - 1`, a member of the class `(1, 4)` has the root
`z = (q - 2 b) + 2 b √2 = g c u` (`pair_one_four_root_form`). Under the two real embeddings
`√2 ↦ ±√2`, `r = -ψ(z) / φ(z) = (2 b √2 - (q - 2 b)) / (2 b √2 + (q - 2 b))` lies in
`(1, (2 √2 + 1) / (2 √2 - 1)]` by the window `b ≤ q < 2 b`, and
`q / b = 2 - 2 √2 tanh (log r / 2)` (`one_four_window_tanh`, `tanh_half_log`). The root form gives
`log r = log (3 + 2 √2) (j ∓ n θ)` with an integer `j` and the angle
`θ = log ((3 + √2) / (3 - √2)) / log (3 + 2 √2)` (`sevenAngle`), the sign by the branch. So
(`pair_one_four_letter_law`) on the branch `q ≡ b` the fractional part `{n θ}` is at least `θ` and
`q / b = 2 - 2 √2 tanh (log (3 + 2 √2) (1 - {n θ}) / 2)`; on the branch `q ≡ 3 b` it is at most
`1 - θ` and `q / b = 2 - 2 √2 tanh (log (3 + 2 √2) {n θ} / 2)` (`fract_window_left`,
`fract_window_right`). Every letter of `q / b` is a function of `{n θ}` alone. -/

/-- The rotation angle of the prime `3 + √2` over seven against the unit `3 + 2 √2`. -/
noncomputable def sevenAngle : ℝ :=
  Real.log ((3 + Real.sqrt 2) / (3 - Real.sqrt 2)) / Real.log (3 + 2 * Real.sqrt 2)

/-- `tanh (log r / 2) = (r - 1) / (r + 1)` for `r > 0`. -/
theorem tanh_half_log (r : ℝ) (hr : 0 < r) :
    Real.tanh (Real.log r / 2) = (r - 1) / (r + 1) := by
  have hE0 : 0 < Real.exp (Real.log r / 2) := Real.exp_pos _
  have hE2 : Real.exp (Real.log r / 2) * Real.exp (Real.log r / 2) = r := by
    rw [← Real.exp_add, add_halves, Real.exp_log hr]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  generalize Real.exp (Real.log r / 2) = E at hE0 hE2 ⊢
  subst hE2
  have hE : E ≠ 0 := hE0.ne'
  have h1 : E * E + 1 ≠ 0 := by positivity
  have h2 : E ^ 2 + 1 ≠ 0 := by positivity
  field_simp

/-- If `0 < j - t ≤ 1 - θ` with `θ ≥ 0`, then `θ ≤ {t}` and `1 - {t} = j - t`. -/
theorem fract_window_left (θ t : ℝ) (j : ℤ) (hθ : 0 ≤ θ) (h0 : 0 < j - t) (h1 : j - t ≤ 1 - θ) :
    θ ≤ Int.fract t ∧ 1 - Int.fract t = j - t := by
  have hf : Int.fract t = t - ((j - 1 : ℤ) : ℝ) := by
    rw [Int.fract_eq_iff]
    refine ⟨by push_cast; linarith, by push_cast; linarith, j - 1, by ring⟩
  rw [hf]
  push_cast
  constructor <;> linarith

/-- If `0 < t + j ≤ 1 - θ` with `θ > 0`, then `{t} = t + j ≤ 1 - θ`. -/
theorem fract_window_right (θ t : ℝ) (j : ℤ) (hθ : 0 < θ) (h0 : 0 < t + j) (h1 : t + j ≤ 1 - θ) :
    Int.fract t ≤ 1 - θ ∧ Int.fract t = t + j := by
  have hf : Int.fract t = t + j := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, -j, by push_cast; ring⟩
  exact ⟨hf ▸ h1, hf⟩

/-- The window `b ≤ q < 2 b`, `b ≥ 1`, of the pair `(1, 4)` read through
`r = (2 b √2 - (q - 2 b)) / (2 b √2 + (q - 2 b))`:
`0 < log r ≤ log (3 + 2 √2) - log ((3 + √2) / (3 - √2))`
and `q / b = 2 - 2 √2 tanh (log r / 2)`. -/
theorem one_four_window_tanh (Q B : ℤ) (hB1 : 1 ≤ B) (hBQ : B ≤ Q) (hQ2 : Q < 2 * B) :
    0 < Real.log ((2 * B * Real.sqrt 2 - (Q - 2 * B)) / (2 * B * Real.sqrt 2 + (Q - 2 * B))) ∧
    Real.log ((2 * B * Real.sqrt 2 - (Q - 2 * B)) / (2 * B * Real.sqrt 2 + (Q - 2 * B))) ≤
      Real.log (3 + 2 * Real.sqrt 2) - Real.log ((3 + Real.sqrt 2) / (3 - Real.sqrt 2)) ∧
    (Q : ℝ) / B = 2 - 2 * Real.sqrt 2 *
      Real.tanh (Real.log ((2 * B * Real.sqrt 2 - (Q - 2 * B)) /
        (2 * B * Real.sqrt 2 + (Q - 2 * B))) / 2) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  generalize Real.sqrt 2 = s at hs2 hs0 ⊢
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 3 / 2 := by nlinarith
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBQ' : (B : ℝ) ≤ Q := by exact_mod_cast hBQ
  have hQ2' : (Q : ℝ) < 2 * B := by exact_mod_cast hQ2
  generalize (Q : ℝ) = q at hBQ' hQ2' ⊢
  generalize (B : ℝ) = b at hB hBQ' hQ2' ⊢
  have hden : 0 < 2 * b * s + (q - 2 * b) := by nlinarith
  have hnum : 0 < 2 * b * s - (q - 2 * b) := by nlinarith
  have hr1 : 1 < (2 * b * s - (q - 2 * b)) / (2 * b * s + (q - 2 * b)) := by
    rw [one_lt_div hden]; linarith
  have hr0 : 0 < (2 * b * s - (q - 2 * b)) / (2 * b * s + (q - 2 * b)) := by linarith
  have hk : Real.log (3 + 2 * s) - Real.log ((3 + s) / (3 - s)) =
      Real.log ((2 * s + 1) / (2 * s - 1)) := by
    have h3 : (3 - s) ≠ 0 := by linarith
    rw [← Real.log_div (by linarith) (div_pos (by linarith) (by linarith)).ne']
    congr 1
    rw [div_div_eq_mul_div, div_eq_div_iff (by linarith) (by linarith)]
    linear_combination (6 - 4 * s) * hs2
  refine ⟨Real.log_pos hr1, ?_, ?_⟩
  · rw [hk]
    apply Real.log_le_log hr0
    rw [div_le_div_iff₀ hden (by linarith)]
    nlinarith
  · rw [tanh_half_log _ hr0]
    have hb0 : b ≠ 0 := by positivity
    have hs0' : s ≠ 0 := by positivity
    have hd0 := hden.ne'
    have hsum : 2 * b * s - (q - 2 * b) + (2 * b * s + (q - 2 * b)) ≠ 0 := by
      have : 0 < 2 * b * s - (q - 2 * b) + (2 * b * s + (q - 2 * b)) := by linarith
      exact this.ne'
    have hbs : 2 * b * s ≠ 0 := by positivity
    have e : ((2 * b * s - (q - 2 * b)) / (2 * b * s + (q - 2 * b)) - 1) /
        ((2 * b * s - (q - 2 * b)) / (2 * b * s + (q - 2 * b)) + 1) =
        -(q - 2 * b) / (2 * b * s) := by
      rw [div_sub_one hd0, div_add_one hd0, div_div_div_cancel_right₀ hd0,
        div_eq_div_iff hsum hbs]
      ring
    rw [e]
    field_simp
    ring

/-- The letter law of the pair `(1, 4)` at a level `a ≥ 2`, `n = a - 1`, `θ = sevenAngle`: either
`q ≡ b` modulo seven, `θ ≤ {n θ}` and `q / b = 2 - 2 √2 tanh (log (3 + 2 √2) (1 - {n θ}) / 2)`, or
`q ≡ 3 b`, `{n θ} ≤ 1 - θ` and `q / b = 2 - 2 √2 tanh (log (3 + 2 √2) {n θ} / 2)`. -/
theorem pair_one_four_letter_law (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    ((7 : ℤ) ∣ (mat x).q - (mat x).b ∧
        sevenAngle ≤ Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) ∧
        ((mat x).q : ℝ) / (mat x).b = 2 - 2 * Real.sqrt 2 * Real.tanh
          (Real.log (3 + 2 * Real.sqrt 2) * (1 - Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle)) / 2)) ∨
      ((7 : ℤ) ∣ (mat x).q - 3 * (mat x).b ∧
        Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) ≤ 1 - sevenAngle ∧
        ((mat x).q : ℝ) / (mat x).b = 2 - 2 * Real.sqrt 2 * Real.tanh
          (Real.log (3 + 2 * Real.sqrt 2) * Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) / 2)) := by
  obtain ⟨μ, -, hB1, hBQ, hQ2, -, -, -⟩ := pair_one_four_window a ha x y hx hy hd h
  obtain ⟨m, u, g, c, hu, hg, hc, hz⟩ := pair_one_four_root_form a ha x y hx hy hd h
  obtain ⟨hl0, hl1, hQB⟩ := one_four_window_tanh _ _ hB1 hBQ hQ2
  unfold sevenAngle
  generalize (mat x).q = Q at *
  generalize (mat x).b = B at *
  generalize a - 1 = n at *
  set s := Real.sqrt 2 with hs_def
  set r := (2 * (B : ℝ) * s - (Q - 2 * B)) / (2 * B * s + (Q - 2 * B)) with hr_def
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 3 := by nlinarith
  have hsq : s * s = ((2 : ℤ) : ℝ) := by rw [hs2]; norm_num
  have hsq' : -s * -s = ((2 : ℤ) : ℝ) := by rw [neg_mul_neg, hsq]
  set φ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨s, hsq⟩ with hφ_def
  set ψ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨-s, hsq'⟩ with hψ_def
  have hφ : ∀ w : ℤ√2, φ w = w.re + w.im * s := fun w => by
    rw [hφ_def, Zsqrtd.lift_apply_apply]
  have hψ : ∀ w : ℤ√2, ψ w = w.re - w.im * s := fun w => by
    rw [hψ_def, Zsqrtd.lift_apply_apply]
    change (w.re : ℝ) + w.im * (-s) = _
    ring
  have hnorm : ∀ w : ℤ√2, φ w * ψ w = (w.norm : ℝ) := fun w => by
    rw [hφ, hψ, Zsqrtd.norm_def]
    push_cast
    linear_combination (-(w.im : ℝ) ^ 2) * hs2
  let F : Pell.Solution₁ 2 →* ℝ :=
    { toFun := fun v => φ (v : ℤ√2)
      map_one' := map_one φ
      map_mul' := fun v w => map_mul φ (v : ℤ√2) w }
  have hFx : ∀ v : Pell.Solution₁ 2, F v = v.x + v.y * s := fun v => hφ (v : ℤ√2)
  have hFinv : ∀ v : Pell.Solution₁ 2, F v⁻¹ = (F v)⁻¹ := fun v =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  have hFneg : ∀ v : Pell.Solution₁ 2, F (-v) = -F v := fun v => by
    rw [hFx, hFx, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg]
    push_cast
    ring
  have hF3 : F threeTwo = 3 + 2 * s := by
    rw [hFx]
    simp [threeTwo]
  have hP2 : F u ^ 2 = ((3 + 2 * s) ^ m) ^ 2 := by
    rcases hu with rfl | rfl
    · rw [map_zpow' F hFinv, hF3]
    · rw [hFneg, map_zpow' F hFinv, hF3, neg_sq]
  have hun : (u : ℤ√2).norm = 1 := by
    rw [Zsqrtd.norm_def]
    have hp := u.prop
    change (u : ℤ√2).re ^ 2 - 2 * (u : ℤ√2).im ^ 2 = 1 at hp
    linear_combination hp
  have hFu : F u * ψ u = 1 := by
    have h1 := hnorm u
    rw [hun] at h1
    exact h1.trans (by norm_num)
  have hFu0 : F u ≠ 0 := left_ne_zero_of_mul_eq_one hFu
  have hψu : ψ u = (F u)⁻¹ := eq_inv_of_mul_eq_one_right hFu
  have hA : (Q : ℝ) - 2 * B + 2 * B * s = φ g * φ c * F u := by
    change _ = φ g * φ c * φ (u : ℤ√2)
    rw [← map_mul, ← map_mul, ← hz, hφ]
    push_cast
    ring
  have hA' : (Q : ℝ) - 2 * B - 2 * B * s = ψ g * ψ c * (F u)⁻¹ := by
    rw [← hψu, ← map_mul, ← map_mul, ← hz, hψ]
    push_cast
    ring
  have hLe : 0 < Real.log (3 + 2 * s) := Real.log_pos (by linarith)
  have hLk : 0 < Real.log ((3 + s) / (3 - s)) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hlogP : Real.log ((F u ^ 2)⁻¹) = -(2 * m * Real.log (3 + 2 * s)) := by
    rw [Real.log_inv, hP2, Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hP0 : (F u ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hFu0)
  obtain ⟨δ, hc0, hK0, hδ⟩ : ∃ δ : ℤ, φ c ≠ 0 ∧ 0 < -ψ c / φ c ∧
      Real.log (-ψ c / φ c) = δ * Real.log (3 + 2 * s) := by
    rcases hc with rfl | rfl
    · have e1 : φ ⟨-1, 1⟩ = s - 1 := by rw [hφ]; push_cast; ring
      have e2 : ψ ⟨-1, 1⟩ = -1 - s := by rw [hψ]; push_cast; ring
      have e3 : -ψ ⟨-1, 1⟩ / φ ⟨-1, 1⟩ = 3 + 2 * s := by
        rw [e1, e2, div_eq_iff (by linarith)]
        linear_combination (-2) * hs2
      refine ⟨1, by rw [e1]; linarith, by rw [e3]; linarith, by rw [e3]; push_cast; ring⟩
    · have e1 : φ ⟨0, 2⟩ = 2 * s := by rw [hφ]; push_cast; ring
      have e2 : ψ ⟨0, 2⟩ = -(2 * s) := by rw [hψ]; push_cast; ring
      have e3 : -ψ ⟨0, 2⟩ / φ ⟨0, 2⟩ = 1 := by
        rw [e1, e2, neg_neg, div_self (by positivity)]
      refine ⟨0, by rw [e1]; positivity, by rw [e3]; norm_num, by rw [e3]; simp⟩
  have hr_eq : ∀ hg0 : φ g ≠ 0, r = (ψ g / φ g) * (-ψ c / φ c) * (F u ^ 2)⁻¹ := fun hg0 => by
    rw [hr_def, show 2 * (B : ℝ) * s - (Q - 2 * B) = -(ψ g * ψ c * (F u)⁻¹) by linarith,
      show 2 * (B : ℝ) * s + (Q - 2 * B) = φ g * φ c * F u by linarith]
    field_simp
  set θ := Real.log ((3 + s) / (3 - s)) / Real.log (3 + 2 * s) with hθ_def
  have hθLe : θ * Real.log (3 + 2 * s) = Real.log ((3 + s) / (3 - s)) := by
    rw [hθ_def, div_mul_cancel₀ _ hLe.ne']
  have hθ0 : 0 < θ := div_pos hLk hLe
  have hE1 : Real.log (3 + 2 * s) * (1 - θ) =
      Real.log (3 + 2 * s) - Real.log ((3 + s) / (3 - s)) := by
    rw [← hθLe]
    ring
  have hq0 : 0 < (3 - s) / (3 + s) := div_pos (by linarith) (by linarith)
  have hq1 : 0 < (3 + s) / (3 - s) := div_pos (by linarith) (by linarith)
  have hlq : Real.log ((3 - s) / (3 + s)) = -Real.log ((3 + s) / (3 - s)) := by
    rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring
  rcases hg with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · have hφg : φ ((⟨3, 1⟩ : ℤ√2) ^ n) = (3 + s) ^ n := by
      rw [map_pow, hφ]; push_cast; ring
    have hψg : ψ ((⟨3, 1⟩ : ℤ√2) ^ n) = (3 - s) ^ n := by
      rw [map_pow, hψ]; push_cast; ring
    have hg0 : φ ((⟨3, 1⟩ : ℤ√2) ^ n) ≠ 0 := by
      rw [hφg]; exact (pow_pos (by linarith) n).ne'
    have hr2 : r = ((3 - s) / (3 + s)) ^ n * (-ψ c / φ c) * (F u ^ 2)⁻¹ := by
      rw [hr_eq hg0, hψg, hφg, div_pow]
    have hw : Real.log r = Real.log (3 + 2 * s) * (((δ - 2 * m : ℤ) : ℝ) - n * θ) := by
      rw [hr2, Real.log_mul (mul_ne_zero (pow_pos hq0 n).ne' hK0.ne') hP0,
        Real.log_mul (pow_pos hq0 n).ne' hK0.ne', Real.log_pow, hlq, hδ, hlogP, ← hθLe]
      push_cast
      ring
    have h0 : 0 < ((δ - 2 * m : ℤ) : ℝ) - n * θ := by
      have h' := hl0
      rw [hw] at h'
      exact pos_of_mul_pos_right h' hLe.le
    have h1 : ((δ - 2 * m : ℤ) : ℝ) - n * θ ≤ 1 - θ := by
      have h' : Real.log (3 + 2 * s) * (((δ - 2 * m : ℤ) : ℝ) - n * θ) ≤
          Real.log (3 + 2 * s) * (1 - θ) := by
        rw [← hw, hE1]
        exact hl1
      exact le_of_mul_le_mul_left h' hLe
    obtain ⟨hf1, hf2⟩ := fract_window_left θ (n * θ) (δ - 2 * m) hθ0.le h0 h1
    refine Or.inl ⟨hb, hf1, ?_⟩
    rw [hQB, hw, hf2]
  · have hφg : φ ((⟨3, -1⟩ : ℤ√2) ^ n) = (3 - s) ^ n := by
      rw [map_pow, hφ]; push_cast; ring
    have hψg : ψ ((⟨3, -1⟩ : ℤ√2) ^ n) = (3 + s) ^ n := by
      rw [map_pow, hψ]; push_cast; ring
    have hg0 : φ ((⟨3, -1⟩ : ℤ√2) ^ n) ≠ 0 := by
      rw [hφg]; exact (pow_pos (by linarith) n).ne'
    have hr2 : r = ((3 + s) / (3 - s)) ^ n * (-ψ c / φ c) * (F u ^ 2)⁻¹ := by
      rw [hr_eq hg0, hψg, hφg, div_pow]
    have hw : Real.log r = Real.log (3 + 2 * s) * (n * θ + ((δ - 2 * m : ℤ) : ℝ)) := by
      rw [hr2, Real.log_mul (mul_ne_zero (pow_pos hq1 n).ne' hK0.ne') hP0,
        Real.log_mul (pow_pos hq1 n).ne' hK0.ne', Real.log_pow, hδ, hlogP, ← hθLe]
      push_cast
      ring
    have h0 : 0 < n * θ + ((δ - 2 * m : ℤ) : ℝ) := by
      have h' := hl0
      rw [hw] at h'
      exact pos_of_mul_pos_right h' hLe.le
    have h1 : n * θ + ((δ - 2 * m : ℤ) : ℝ) ≤ 1 - θ := by
      have h' : Real.log (3 + 2 * s) * (n * θ + ((δ - 2 * m : ℤ) : ℝ)) ≤
          Real.log (3 + 2 * s) * (1 - θ) := by
        rw [← hw, hE1]
        exact hl1
      exact le_of_mul_le_mul_left h' hLe
    obtain ⟨hf1, hf2⟩ := fract_window_right θ (n * θ) (δ - 2 * m) hθ0 h0 h1
    refine Or.inr ⟨hb, hf1, ?_⟩
    rw [hQB, hw, hf2]

end ZarembaSeven
