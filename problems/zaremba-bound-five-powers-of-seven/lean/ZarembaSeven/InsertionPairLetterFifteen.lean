import ZarembaSeven.InsertionPairLetterLaw

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The letter law of the pair `(2, 3)` at even levels, the columns of both pairs, and the windows
where the two classes are empty.

At an even level `a ≥ 2`, `n = a - 1`, a member of the class `(2, 3)` has the root
`ζ = (2 q - 3 b) + b √15 = g c u` (`pair_two_three_root_form`) with `c = 1 ± √15`. Under the two
real embeddings, `r = -ψ(ζ) / φ(ζ) = (b √15 - (2 q - 3 b)) / (b √15 + (2 q - 3 b))` lies in
`(1, (8 + √15) / 7]` by the window `b ≤ q`, `2 q < 3 b`, and
`q / b = 3 / 2 - (√15 / 2) tanh (log r / 2)` (`two_three_window_tanh`). The root form gives
`log r = 2 log (4 + √15) (j ∓ n θ')` with an integer `j` and
`θ' = log ((8 + √15) / 7) / (2 log (4 + √15))` (`fifteenAngle`). So
(`pair_two_three_letter_law`) on the branch `q ≡ 2 b` the unit exponent is `-m = ⌈n θ'⌉`,
`{n θ'} ≥ 1 - θ'` and `q / b = 3 / 2 - (√15 / 2) tanh (log (4 + √15) (1 - {n θ'}))`; on the
branch `q ≡ b` it is `m = ⌊n θ'⌋`, `{n θ'} ≤ θ'` and the same formula with `{n θ'}`.

The columns follow from the windows: `q_y / a_y = 1 / 2 + 1 / σ` for `(1, 4)` with
`q / b = 2 - 2 σ` (`pair_one_four_column_law`), and `q_y / a_y = 1 + (√15 / 3) τ` for
`(2, 3)` with `q / b = 3 / 2 - (√15 / 2) τ` (`pair_two_three_column_law`).

Since `θ > 1 / 2` (`half_lt_sevenAngle`) the class `(1, 4)` is empty at every level with
`1 - θ < {n θ} < θ` (`pair_one_four_empty_window`); since `θ' < 1 / 2`
(`fifteenAngle_lt_half`) the class `(2, 3)` is empty at every even level with
`θ' < {n θ'} < 1 - θ'` (`pair_two_three_empty_window`). The member at `a = 2` lies on the
branch `q ≡ b` at the end `{θ'} ≤ θ'` of its window (`pair_two_three_letter_witness`). -/

/-- The rotation angle of `(8 + √15) / 7` against the square of the unit `4 + √15`. -/
noncomputable def fifteenAngle : ℝ :=
  Real.log ((8 + Real.sqrt 15) / 7) / (2 * Real.log (4 + Real.sqrt 15))

/-- The window `b ≤ q`, `2 q < 3 b`, `b ≥ 1`, of the pair `(2, 3)` read through
`r = (b √15 - (2 q - 3 b)) / (b √15 + (2 q - 3 b))`: `0 < log r ≤ log ((8 + √15) / 7)` and
`q / b = 3 / 2 - (√15 / 2) tanh (log r / 2)`. -/
theorem two_three_window_tanh (Q B : ℤ) (hB1 : 1 ≤ B) (hBQ : B ≤ Q) (hQ2 : 2 * Q < 3 * B) :
    0 < Real.log ((B * Real.sqrt 15 - (2 * Q - 3 * B)) / (B * Real.sqrt 15 + (2 * Q - 3 * B))) ∧
    Real.log ((B * Real.sqrt 15 - (2 * Q - 3 * B)) / (B * Real.sqrt 15 + (2 * Q - 3 * B))) ≤
      Real.log ((8 + Real.sqrt 15) / 7) ∧
    (Q : ℝ) / B = 3 / 2 - Real.sqrt 15 / 2 *
      Real.tanh (Real.log ((B * Real.sqrt 15 - (2 * Q - 3 * B)) /
        (B * Real.sqrt 15 + (2 * Q - 3 * B))) / 2) := by
  have hs2 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 15
  generalize Real.sqrt 15 = s at hs2 hs0 ⊢
  have hs1 : 3 < s := by nlinarith
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBQ' : (B : ℝ) ≤ Q := by exact_mod_cast hBQ
  have hQ2' : 2 * (Q : ℝ) < 3 * B := by exact_mod_cast hQ2
  generalize (Q : ℝ) = q at hBQ' hQ2' ⊢
  generalize (B : ℝ) = b at hB hBQ' hQ2' ⊢
  have hden : 0 < b * s + (2 * q - 3 * b) := by nlinarith
  have hnum : 0 < b * s - (2 * q - 3 * b) := by nlinarith
  have hr1 : 1 < (b * s - (2 * q - 3 * b)) / (b * s + (2 * q - 3 * b)) := by
    rw [one_lt_div hden]; linarith
  have hr0 : 0 < (b * s - (2 * q - 3 * b)) / (b * s + (2 * q - 3 * b)) := by linarith
  refine ⟨Real.log_pos hr1, ?_, ?_⟩
  · apply Real.log_le_log hr0
    rw [div_le_div_iff₀ hden (by norm_num)]
    have key : (8 + s) * (b * s + (2 * q - 3 * b)) - (b * s - (2 * q - 3 * b)) * 7 =
        (2 * q - 2 * b) * (s + 15) := by linear_combination b * hs2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * q - 2 * b by linarith)
      (show (0 : ℝ) ≤ s + 15 by linarith)]
  · rw [tanh_half_log _ hr0]
    have hb0 : b ≠ 0 := by positivity
    have hs0' : s ≠ 0 := by positivity
    have hd0 := hden.ne'
    have hsum : b * s - (2 * q - 3 * b) + (b * s + (2 * q - 3 * b)) ≠ 0 := by
      have : 0 < b * s - (2 * q - 3 * b) + (b * s + (2 * q - 3 * b)) := by linarith
      exact this.ne'
    have hbs : b * s ≠ 0 := by positivity
    have e : ((b * s - (2 * q - 3 * b)) / (b * s + (2 * q - 3 * b)) - 1) /
        ((b * s - (2 * q - 3 * b)) / (b * s + (2 * q - 3 * b)) + 1) =
        -(2 * q - 3 * b) / (b * s) := by
      rw [div_sub_one hd0, div_add_one hd0, div_div_div_cancel_right₀ hd0,
        div_eq_div_iff hsum hbs]
      ring
    rw [e]
    field_simp
    ring

/-- The angle `θ'` is positive and below one half: `(8 + √15) / 7 < 4 + √15`. -/
theorem fifteenAngle_pos : 0 < fifteenAngle := by
  have hs2 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 15
  unfold fifteenAngle
  generalize Real.sqrt 15 = s at hs2 hs0 ⊢
  have hs1 : 3 < s := by nlinarith
  apply div_pos
  · exact Real.log_pos (by rw [one_lt_div (by norm_num)]; linarith)
  · have := Real.log_pos (show (1 : ℝ) < 4 + s by linarith)
    linarith

/-- The angle `θ'` is below one half. -/
theorem fifteenAngle_lt_half : fifteenAngle < 1 / 2 := by
  have hs2 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 15
  unfold fifteenAngle
  generalize Real.sqrt 15 = s at hs2 hs0 ⊢
  have hs1 : 3 < s := by nlinarith
  have hL : 0 < Real.log (4 + s) := Real.log_pos (by linarith)
  have hlt : Real.log ((8 + s) / 7) < Real.log (4 + s) :=
    Real.log_lt_log (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The angle `θ` of the pair `(1, 4)` is above one half:
`(3 + 2 √2) (3 - √2) ^ 2 = 9 + 4 √2 < 11 + 6 √2 = (3 + √2) ^ 2`. -/
theorem half_lt_sevenAngle : 1 / 2 < sevenAngle := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  unfold sevenAngle
  generalize Real.sqrt 2 = s at hs2 hs0 ⊢
  have hs1 : 1 < s := by nlinarith
  have hs3 : s < 3 / 2 := by nlinarith
  have hL : 0 < Real.log (3 + 2 * s) := Real.log_pos (by linarith)
  have hk : 3 + 2 * s < ((3 + s) / (3 - s)) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  have hlt := Real.log_lt_log (by positivity) hk
  rw [Real.log_pow] at hlt
  push_cast at hlt
  rw [lt_div_iff₀ hL]
  linarith

/-- The letter law of the pair `(2, 3)` at an even level `a ≥ 2`, `n = a - 1`,
`θ' = fifteenAngle`: the root is `(8 ± √15) ^ ((a - 1) / 2) (1 ± √15) u` with
`u = ±(4 + √15) ^ m`, and
either `q ≡ 2 b` modulo seven, `-m = ⌈n θ'⌉`, `1 - θ' ≤ {n θ'}` and
`q / b = 3 / 2 - (√15 / 2) tanh (log (4 + √15) (1 - {n θ'}))`, or `q ≡ b`, `m = ⌊n θ'⌋`,
`{n θ'} ≤ θ'` and `q / b = 3 / 2 - (√15 / 2) tanh (log (4 + √15) {n θ'})`. -/
theorem pair_two_three_letter_law (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ (m : ℤ) (u : Pell.Solution₁ 15), (u = fourOne ^ m ∨ u = -fourOne ^ m) ∧
      (((7 : ℤ) ∣ (mat x).q - 2 * (mat x).b ∧
          (⟨2 * (mat x).q - 3 * (mat x).b, (mat x).b⟩ : ℤ√15) =
            (⟨8, 1⟩ : ℤ√15) ^ ((a - 1) / 2) * ⟨1, 1⟩ * (u : ℤ√15) ∧
          -m = ⌈((a - 1 : ℕ) : ℝ) * fifteenAngle⌉ ∧
          1 - fifteenAngle ≤ Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) ∧
          ((mat x).q : ℝ) / (mat x).b = 3 / 2 - Real.sqrt 15 / 2 * Real.tanh
            (Real.log (4 + Real.sqrt 15) *
              (1 - Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle)))) ∨
        ((7 : ℤ) ∣ (mat x).q - (mat x).b ∧
          (⟨2 * (mat x).q - 3 * (mat x).b, (mat x).b⟩ : ℤ√15) =
            (⟨8, -1⟩ : ℤ√15) ^ ((a - 1) / 2) * ⟨1, -1⟩ * (u : ℤ√15) ∧
          m = ⌊((a - 1 : ℕ) : ℝ) * fifteenAngle⌋ ∧
          Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) ≤ fifteenAngle ∧
          ((mat x).q : ℝ) / (mat x).b = 3 / 2 - Real.sqrt 15 / 2 * Real.tanh
            (Real.log (4 + Real.sqrt 15) * Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle)))) := by
  obtain ⟨μ, -, -, hB1, hBQ, hQ2, -, -, -⟩ := pair_two_three_window a ha x y hx hy hd h
  obtain ⟨μ', hμ', -, -, hn⟩ := pair_two_three_level_mu a ha x y hx hy hd h
  have hμ6 : μ' = -6 := by
    rcases hμ' with ⟨h6, -⟩ | ⟨-, ho⟩
    · exact h6
    · exact absurd he (Nat.not_even_iff_odd.mpr ho)
  subst hμ6
  have hQ3 : 2 * (mat x).q < 3 * (mat x).b := by
    rcases lt_or_eq_of_le hQ2 with hlt | heq
    · exact hlt
    · exfalso
      have h3 : (7 : ℤ) ^ (a - 1) % 3 = 1 := by
        have h7 : (7 : ℤ) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; norm_num
        have h7n := h7.pow (a - 1)
        rw [one_pow] at h7n
        unfold Int.ModEq at h7n
        rw [h7n]
        norm_num
      generalize (7 : ℤ) ^ (a - 1) = P at hn h3
      generalize (mat x).q = Q at hn heq
      generalize (mat x).b = B at hn heq
      have h6 : 6 * (2 * P) = 6 * (15 * B ^ 2) := by
        linear_combination (-2) * hn + (-6 * (2 * Q - 3 * B)) * heq
      generalize B ^ 2 = C at h6
      omega
  obtain ⟨m, u, g, c, hu, hg, hz⟩ := pair_two_three_root_form a ha x y hx hy hd h
  obtain ⟨hl0, hl1, hQB⟩ := two_three_window_tanh _ _ hB1 hBQ hQ3
  have hk1 : a - 1 = 2 * ((a - 1) / 2) + 1 := by
    obtain ⟨j, hj⟩ := he
    omega
  refine ⟨m, u, hu, ?_⟩
  unfold fifteenAngle
  generalize (mat x).q = Q at *
  generalize (mat x).b = B at *
  generalize a - 1 = n at *
  set s := Real.sqrt 15 with hs_def
  set r := ((B : ℝ) * s - (2 * Q - 3 * B)) / (B * s + (2 * Q - 3 * B)) with hr_def
  have hs2 : s * s = 15 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 15
  have hs1 : 3 < s := by nlinarith
  have hs4 : s < 4 := by nlinarith
  have hsq : s * s = ((15 : ℤ) : ℝ) := by rw [hs2]; norm_num
  have hsq' : -s * -s = ((15 : ℤ) : ℝ) := by rw [neg_mul_neg, hsq]
  set φ : ℤ√15 →+* ℝ := Zsqrtd.lift ⟨s, hsq⟩ with hφ_def
  set ψ : ℤ√15 →+* ℝ := Zsqrtd.lift ⟨-s, hsq'⟩ with hψ_def
  have hφ : ∀ w : ℤ√15, φ w = w.re + w.im * s := fun w => by
    rw [hφ_def, Zsqrtd.lift_apply_apply]
  have hψ : ∀ w : ℤ√15, ψ w = w.re - w.im * s := fun w => by
    rw [hψ_def, Zsqrtd.lift_apply_apply]
    change (w.re : ℝ) + w.im * (-s) = _
    ring
  have hnorm : ∀ w : ℤ√15, φ w * ψ w = (w.norm : ℝ) := fun w => by
    rw [hφ, hψ, Zsqrtd.norm_def]
    push_cast
    linear_combination (-(w.im : ℝ) ^ 2) * hs2
  let F : Pell.Solution₁ 15 →* ℝ :=
    { toFun := fun v => φ (v : ℤ√15)
      map_one' := map_one φ
      map_mul' := fun v w => map_mul φ (v : ℤ√15) w }
  have hFx : ∀ v : Pell.Solution₁ 15, F v = v.x + v.y * s := fun v => hφ (v : ℤ√15)
  have hFinv : ∀ v : Pell.Solution₁ 15, F v⁻¹ = (F v)⁻¹ := fun v =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  have hFneg : ∀ v : Pell.Solution₁ 15, F (-v) = -F v := fun v => by
    rw [hFx, hFx, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg]
    push_cast
    ring
  have hF4 : F fourOne = 4 + s := by
    rw [hFx]
    simp [fourOne]
  have hP2 : F u ^ 2 = ((4 + s) ^ m) ^ 2 := by
    rcases hu with rfl | rfl
    · rw [map_zpow' F hFinv, hF4]
    · rw [hFneg, map_zpow' F hFinv, hF4, neg_sq]
  have hun : (u : ℤ√15).norm = 1 := by
    rw [Zsqrtd.norm_def]
    have hp := u.prop
    change (u : ℤ√15).re ^ 2 - 15 * (u : ℤ√15).im ^ 2 = 1 at hp
    linear_combination hp
  have hFu : F u * ψ u = 1 := by
    have h1 := hnorm u
    rw [hun] at h1
    exact h1.trans (by norm_num)
  have hFu0 : F u ≠ 0 := left_ne_zero_of_mul_eq_one hFu
  have hψu : ψ u = (F u)⁻¹ := eq_inv_of_mul_eq_one_right hFu
  have hA : (2 * Q - 3 * B : ℝ) + B * s = φ g * φ c * F u := by
    change _ = φ g * φ c * φ (u : ℤ√15)
    rw [← map_mul, ← map_mul, ← hz, hφ]
    push_cast
    ring
  have hA' : (2 * Q - 3 * B : ℝ) - B * s = ψ g * ψ c * (F u)⁻¹ := by
    rw [← hψu, ← map_mul, ← map_mul, ← hz, hψ]
    push_cast
    ring
  have hLe : 0 < Real.log (4 + s) := Real.log_pos (by linarith)
  have hLr : 0 < Real.log ((8 + s) / 7) :=
    Real.log_pos (by rw [one_lt_div (by norm_num)]; linarith)
  have hlogP : Real.log ((F u ^ 2)⁻¹) = -(2 * m * Real.log (4 + s)) := by
    rw [Real.log_inv, hP2, Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hP0 : (F u ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hFu0)
  have hr_eq : ∀ (hg0 : φ g ≠ 0) (hc0 : φ c ≠ 0),
      r = (ψ g / φ g) * (-ψ c / φ c) * (F u ^ 2)⁻¹ := fun hg0 hc0 => by
    rw [hr_def, show (B : ℝ) * s - (2 * Q - 3 * B) = -(ψ g * ψ c * (F u)⁻¹) by linarith,
      show (B : ℝ) * s + (2 * Q - 3 * B) = φ g * φ c * F u by linarith]
    field_simp
  set θ := Real.log ((8 + s) / 7) / (2 * Real.log (4 + s)) with hθ_def
  have hθL : θ * (2 * Real.log (4 + s)) = Real.log ((8 + s) / 7) := by
    rw [hθ_def, div_mul_cancel₀ _ (by linarith)]
  have hθ0 : 0 < θ := div_pos hLr (by linarith)
  have hθ1 : θ < 1 / 2 := by
    have hlt : Real.log ((8 + s) / 7) < Real.log (4 + s) :=
      Real.log_lt_log (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; linarith)
    rw [hθ_def, div_lt_iff₀ (by linarith)]
    linarith
  set k := n / 2
  have hn' : (n : ℝ) = 2 * k + 1 := by exact_mod_cast hk1
  have hFl : 2 * Real.log (4 + s) * θ = Real.log ((8 + s) / 7) := by rw [← hθL]; ring
  have hmc : ((-m : ℤ) : ℝ) = -(m : ℝ) := by push_cast; ring
  have h8p : (0 : ℝ) < 8 + s := by linarith
  have h8m : (0 : ℝ) < 8 - s := by linarith
  have hρ2 : Real.log ((8 - s) / (8 + s)) = -(2 * Real.log ((8 + s) / 7)) := by
    have e : (8 - s) / (8 + s) = 49 / (8 + s) ^ 2 := by
      rw [div_eq_div_iff h8p.ne' (pow_pos h8p 2).ne']
      linear_combination (-(8 + s)) * hs2
    rw [e, Real.log_div (by norm_num : (49 : ℝ) ≠ 0) (pow_pos h8p 2).ne', Real.log_pow,
      Real.log_div h8p.ne' (by norm_num : (7 : ℝ) ≠ 0), show (49 : ℝ) = 7 ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  have h2L : 0 < 2 * Real.log (4 + s) := by linarith
  rcases hg with ⟨rfl, hb, ⟨-, rfl⟩ | ⟨ho, -⟩⟩ | ⟨rfl, hb, ⟨-, rfl⟩ | ⟨ho, -⟩⟩
  · have hφg : φ ((⟨8, 1⟩ : ℤ√15) ^ k) = (8 + s) ^ k := by
      rw [map_pow, hφ]; push_cast; ring
    have hψg : ψ ((⟨8, 1⟩ : ℤ√15) ^ k) = (8 - s) ^ k := by
      rw [map_pow, hψ]; push_cast; ring
    have hc1 : φ ⟨1, 1⟩ = 1 + s := by rw [hφ]; push_cast; ring
    have hc2 : ψ ⟨1, 1⟩ = 1 - s := by rw [hψ]; push_cast; ring
    have hg0 : φ ((⟨8, 1⟩ : ℤ√15) ^ k) ≠ 0 := by
      rw [hφg]; exact (pow_pos h8p k).ne'
    have hc0 : φ ⟨1, 1⟩ ≠ 0 := by
      rw [hc1]; exact (by linarith : (0 : ℝ) < 1 + s).ne'
    have hK : -ψ ⟨1, 1⟩ / φ ⟨1, 1⟩ = 7 / (8 + s) := by
      rw [hc1, hc2, div_eq_div_iff (by linarith : (0 : ℝ) < 1 + s).ne' h8p.ne']
      linear_combination hs2
    have hq0 : 0 < (8 - s) / (8 + s) := div_pos h8m h8p
    have hK0 : (0 : ℝ) < 7 / (8 + s) := div_pos (by norm_num) h8p
    have hlK : Real.log (7 / (8 + s)) = -Real.log ((8 + s) / 7) := by
      rw [Real.log_div (by norm_num : (7 : ℝ) ≠ 0) h8p.ne',
        Real.log_div h8p.ne' (by norm_num : (7 : ℝ) ≠ 0)]
      ring
    have hr2 : r = ((8 - s) / (8 + s)) ^ k * (7 / (8 + s)) * (F u ^ 2)⁻¹ := by
      rw [hr_eq hg0 hc0, hψg, hφg, hK, div_pow]
    have hw : Real.log r = 2 * Real.log (4 + s) * (((-m : ℤ) : ℝ) - n * θ) := by
      rw [hr2, Real.log_mul (mul_ne_zero (pow_pos hq0 k).ne' hK0.ne') hP0,
        Real.log_mul (pow_pos hq0 k).ne' hK0.ne', Real.log_pow, hρ2, hlK, hlogP, ← hFl, hn',
        hmc]
      ring
    have h0 : 0 < ((-m : ℤ) : ℝ) - n * θ := by
      have h' := hl0
      rw [hw] at h'
      exact pos_of_mul_pos_right h' h2L.le
    have h1 : ((-m : ℤ) : ℝ) - n * θ ≤ θ := by
      have h' : 2 * Real.log (4 + s) * (((-m : ℤ) : ℝ) - n * θ) ≤ 2 * Real.log (4 + s) * θ := by
        rw [← hw, hFl]
        exact hl1
      exact le_of_mul_le_mul_left h' h2L
    obtain ⟨hf1, hf2⟩ := fract_window_left (1 - θ) (n * θ) (-m) (by linarith) h0 (by linarith)
    refine Or.inl ⟨hb, hz, ?_, hf1, ?_⟩
    · exact (Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
    · rw [hQB, hf2, hw, show 2 * Real.log (4 + s) * (((-m : ℤ) : ℝ) - n * θ) / 2 =
        Real.log (4 + s) * (((-m : ℤ) : ℝ) - n * θ) by ring]
  · exact absurd he (Nat.not_even_iff_odd.mpr ho)
  · have hφg : φ ((⟨8, -1⟩ : ℤ√15) ^ k) = (8 - s) ^ k := by
      rw [map_pow, hφ]; push_cast; ring
    have hψg : ψ ((⟨8, -1⟩ : ℤ√15) ^ k) = (8 + s) ^ k := by
      rw [map_pow, hψ]; push_cast; ring
    have hc1 : φ ⟨1, -1⟩ = 1 - s := by rw [hφ]; push_cast; ring
    have hc2 : ψ ⟨1, -1⟩ = 1 + s := by rw [hψ]; push_cast; ring
    have hg0 : φ ((⟨8, -1⟩ : ℤ√15) ^ k) ≠ 0 := by
      rw [hφg]; exact (pow_pos h8m k).ne'
    have hc0 : φ ⟨1, -1⟩ ≠ 0 := by
      rw [hc1]; exact (by linarith : (1 : ℝ) - s < 0).ne
    have hK : -ψ ⟨1, -1⟩ / φ ⟨1, -1⟩ = (8 + s) / 7 := by
      rw [hc1, hc2, div_eq_div_iff (by linarith : (1 : ℝ) - s < 0).ne (by norm_num)]
      linear_combination hs2
    have hq1 : 0 < (8 + s) / (8 - s) := div_pos h8p h8m
    have hK0 : (0 : ℝ) < (8 + s) / 7 := div_pos h8p (by norm_num)
    have hρ2' : Real.log ((8 + s) / (8 - s)) = 2 * Real.log ((8 + s) / 7) := by
      have e : (8 + s) / (8 - s) = ((8 - s) / (8 + s))⁻¹ := (inv_div _ _).symm
      rw [e, Real.log_inv, hρ2]
      ring
    have hr2 : r = ((8 + s) / (8 - s)) ^ k * ((8 + s) / 7) * (F u ^ 2)⁻¹ := by
      rw [hr_eq hg0 hc0, hψg, hφg, hK, div_pow]
    have hw : Real.log r = 2 * Real.log (4 + s) * (n * θ + ((-m : ℤ) : ℝ)) := by
      rw [hr2, Real.log_mul (mul_ne_zero (pow_pos hq1 k).ne' hK0.ne') hP0,
        Real.log_mul (pow_pos hq1 k).ne' hK0.ne', Real.log_pow, hρ2', hlogP, ← hFl, hn', hmc]
      ring
    have h0 : 0 < n * θ + ((-m : ℤ) : ℝ) := by
      have h' := hl0
      rw [hw] at h'
      exact pos_of_mul_pos_right h' h2L.le
    have h1 : n * θ + ((-m : ℤ) : ℝ) ≤ θ := by
      have h' : 2 * Real.log (4 + s) * (n * θ + ((-m : ℤ) : ℝ)) ≤ 2 * Real.log (4 + s) * θ := by
        rw [← hw, hFl]
        exact hl1
      exact le_of_mul_le_mul_left h' h2L
    obtain ⟨hf1, hf2⟩ := fract_window_right (1 - θ) (n * θ) (-m) (by linarith) h0 (by linarith)
    refine Or.inr ⟨hb, hz, ?_, by linarith, ?_⟩
    · exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
    · rw [hQB, hf2, hw, show 2 * Real.log (4 + s) * (n * θ + ((-m : ℤ) : ℝ)) / 2 =
        Real.log (4 + s) * (n * θ + ((-m : ℤ) : ℝ)) by ring]
  · exact absurd he (Nat.not_even_iff_odd.mpr ho)

/-- The column of the pair `(1, 4)`: `q_y / a_y = (6 b - q) / (4 b - 2 q) = 1 / 2 + 1 / σ` with
`q / b = 2 - 2 σ`, `σ = √2 tanh (log (3 + 2 √2) t / 2)` and `t` as in `pair_one_four_letter_law`. -/
theorem pair_one_four_column_law (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    ((7 : ℤ) ∣ (mat x).q - (mat x).b ∧
        sevenAngle ≤ Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) ∧
        ((mat y).q : ℝ) / (mat y).a = 1 / 2 + 1 / (Real.sqrt 2 * Real.tanh
          (Real.log (3 + 2 * Real.sqrt 2) * (1 - Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle)) /
            2))) ∨
      ((7 : ℤ) ∣ (mat x).q - 3 * (mat x).b ∧
        Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) ≤ 1 - sevenAngle ∧
        ((mat y).q : ℝ) / (mat y).a = 1 / 2 + 1 / (Real.sqrt 2 * Real.tanh
          (Real.log (3 + 2 * Real.sqrt 2) * Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) / 2))) := by
  obtain ⟨μ, hμ, hB1, -, hQ2, hq, ha', -⟩ := pair_one_four_window a ha x y hx hy hd h
  have hμ0 : (0 : ℝ) < μ := by
    rcases hμ with rfl | rfl | rfl | rfl <;> norm_num
  have hB : (1 : ℝ) ≤ (mat x).b := by exact_mod_cast hB1
  have hQ2' : ((mat x).q : ℝ) < 2 * (mat x).b := by exact_mod_cast hQ2
  have hq' : (8 : ℝ) * (mat y).q = μ * (6 * (mat x).b - (mat x).q) := by exact_mod_cast hq
  have ha'' : (8 : ℝ) * (mat y).a = μ * (4 * (mat x).b - 2 * (mat x).q) := by exact_mod_cast ha'
  have key : ∀ σ : ℝ, ((mat x).q : ℝ) / (mat x).b = 2 - 2 * σ →
      ((mat y).q : ℝ) / (mat y).a = 1 / 2 + 1 / σ := by
    intro σ hσ
    have hB0 : ((mat x).b : ℝ) ≠ 0 := by positivity
    have hQσ : ((mat x).q : ℝ) = (2 - 2 * σ) * (mat x).b := by
      rw [← hσ, div_mul_cancel₀ _ hB0]
    have hσ0 : 0 < σ := by nlinarith
    have hσ0' : σ ≠ 0 := hσ0.ne'
    have hμ0' : (μ : ℝ) ≠ 0 := hμ0.ne'
    have hqy : ((mat y).q : ℝ) = μ * (2 + σ) * (mat x).b / 4 := by
      have e : (8 : ℝ) * (mat y).q = 8 * (μ * (2 + σ) * (mat x).b / 4) := by
        rw [hq', hQσ]; ring
      linarith
    have hay : ((mat y).a : ℝ) = μ * σ * (mat x).b / 2 := by
      have e : (8 : ℝ) * (mat y).a = 8 * (μ * σ * (mat x).b / 2) := by
        rw [ha'', hQσ]; ring
      linarith
    rw [hqy, hay]
    field_simp
    ring
  rcases pair_one_four_letter_law a ha x y hx hy hd h with ⟨hb, hf, hQB⟩ | ⟨hb, hf, hQB⟩
  · refine Or.inl ⟨hb, hf, key _ ?_⟩
    rw [hQB]
    ring
  · refine Or.inr ⟨hb, hf, key _ ?_⟩
    rw [hQB]
    ring

/-- The column of the pair `(2, 3)` at an even level:
`q_y / a_y = 2 - 2 q / (3 b) = 1 + (√15 / 3) τ`
with `q / b = 3 / 2 - (√15 / 2) τ` and `τ` as in `pair_two_three_letter_law`. -/
theorem pair_two_three_column_law (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ((7 : ℤ) ∣ (mat x).q - 2 * (mat x).b ∧
        1 - fifteenAngle ≤ Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) ∧
        ((mat y).q : ℝ) / (mat y).a = 1 + Real.sqrt 15 / 3 * Real.tanh
          (Real.log (4 + Real.sqrt 15) * (1 - Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle)))) ∨
      ((7 : ℤ) ∣ (mat x).q - (mat x).b ∧
        Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) ≤ fifteenAngle ∧
        ((mat y).q : ℝ) / (mat y).a = 1 + Real.sqrt 15 / 3 * Real.tanh
          (Real.log (4 + Real.sqrt 15) * Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle))) := by
  obtain ⟨μ, hμ, -, hB1, -, -, hq, ha', -⟩ := pair_two_three_window a ha x y hx hy hd h
  have key : ((mat y).q : ℝ) / (mat y).a = 2 - 2 / 3 * (((mat x).q : ℝ) / (mat x).b) := by
    have hq' : (3 : ℝ) * (mat y).q = μ * ((mat x).q - 3 * (mat x).b) := by exact_mod_cast hq
    have ha'' : (2 : ℝ) * (mat y).a = -(μ * (mat x).b) := by exact_mod_cast ha'
    have hμ' : (μ : ℝ) ≤ -1 := by exact_mod_cast hμ
    have hB : (1 : ℝ) ≤ (mat x).b := by exact_mod_cast hB1
    have hμ0 : (μ : ℝ) ≠ 0 := (by linarith : (μ : ℝ) < 0).ne
    have hB0 : ((mat x).b : ℝ) ≠ 0 := by positivity
    have hqy : ((mat y).q : ℝ) = μ * ((mat x).q - 3 * (mat x).b) / 3 := by linarith
    have hay : ((mat y).a : ℝ) = -(μ * (mat x).b) / 2 := by linarith
    rw [hqy, hay]
    field_simp
    ring
  obtain ⟨m, u, -, ⟨hb, -, -, hf, hQB⟩ | ⟨hb, -, -, hf, hQB⟩⟩ :=
    pair_two_three_letter_law a ha he x y hx hy hd h
  · refine Or.inl ⟨hb, hf, ?_⟩
    rw [key, hQB]
    ring
  · refine Or.inr ⟨hb, hf, ?_⟩
    rw [key, hQB]
    ring

/-- The class `(1, 4)` is empty at every level `a ≥ 2` with `1 - θ < {(a - 1) θ} < θ`, an interval
of positive length by `half_lt_sevenAngle`. -/
theorem pair_one_four_empty_window (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a)
    (h1 : 1 - sevenAngle < Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle))
    (h2 : Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) < sevenAngle) : False := by
  rcases pair_one_four_letter_law a ha x y hx hy hd h with ⟨-, hf, -⟩ | ⟨-, hf, -⟩ <;> linarith

/-- The class `(2, 3)` is empty at every even level `a ≥ 2` with `θ' < {(a - 1) θ'} < 1 - θ'`, an
interval of positive length by `fifteenAngle_lt_half`. -/
theorem pair_two_three_empty_window (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a)
    (h1 : fifteenAngle < Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle))
    (h2 : Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) < 1 - fifteenAngle) : False := by
  obtain ⟨m, u, -, ⟨-, -, -, hf, -⟩ | ⟨-, -, -, hf, -⟩⟩ :=
    pair_two_three_letter_law a ha he x y hx hy hd h <;> linarith

/-- The member `x = [1]`, `y = [1, 3]` of the class `(2, 3)` at `a = 2`
(`pair_insertion_witness_two`)
lies on the branch `q ≡ b` of the letter law: `{θ'} ≤ θ'` and
`1 = 3 / 2 - (√15 / 2) tanh (log (4 + √15) {θ'})`. -/
theorem pair_two_three_letter_witness :
    Int.fract fifteenAngle ≤ fifteenAngle ∧
      (1 : ℝ) = 3 / 2 - Real.sqrt 15 / 2 *
        Real.tanh (Real.log (4 + Real.sqrt 15) * Int.fract fifteenAngle) := by
  obtain ⟨hx, -, hy, -, -, hd, h⟩ := pair_insertion_witness_two
  have hq : (mat [1]).q = 1 := rfl
  have hb : (mat [1]).b = 1 := rfl
  have e : ((2 - 1 : ℕ) : ℝ) * fifteenAngle = fifteenAngle := by norm_num
  obtain ⟨m, u, -, ⟨h7, -, -, -, -⟩ | ⟨-, -, -, hf, hQB⟩⟩ :=
    pair_two_three_letter_law 2 le_rfl even_two [1] [1, 3] hx hy hd h
  · rw [hq, hb] at h7
    omega
  · rw [e] at hf hQB
    rw [hq, hb] at hQB
    refine ⟨hf, ?_⟩
    rw [← hQB]
    norm_num

end ZarembaSeven
