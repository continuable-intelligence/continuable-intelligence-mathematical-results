import ZarembaSeven.InsertionPairParity

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The root of the pair `(1, 4)` as a closed form in the level.

At a level `a ≥ 2`, `n = a - 1`, a member of the class `(1, 4)` with prefix row `(q, b)` gives the
element `z = (q - 2 b) + 2 b √2 = (q - 2 b) + b √8` of `ℤ√2`, of norm `q ^ 2 - 4 q b - 4 b ^ 2`.
Seven is `(3 + √2)(3 - √2)` (`three_add_mul_three_sub`). On the branch `q ≡ b` the factor `3 - √2`
does not divide `z` and `z = (3 + √2) ^ n w` (`descent_three_add`); on the branch `q ≡ 3 b` the
same holds with `3 - √2` (`descent_three_sub`). The norm of `w` is `-1` or `-8`; then
`w (1 + √2)`, resp. `w / (2 √2)` (`norm_neg_eight_eq`), solves `x ^ 2 - 2 y ^ 2 = 1` and is plus or
minus a power of `3 + 2 √2` (`isFundamental_three_two`, `norm_one_eq_zpow`). So
`z = (3 ± √2) ^ n c (± (3 + 2 √2) ^ m)` with `c ∈ {√2 - 1, 2 √2}` (`pair_one_four_root_form`).

No power `(3 + √2) ^ p`, `p ≥ 1`, is a unit times `(3 - √2) ^ p` (`three_add_pow_not_associated`):
the reduction modulo seven with `√2 ↦ 4` sends `3 + √2` to zero and `3 - √2` to a unit.

Decide sites: one, the fixed equalities `4 * 4 = 2`, `3 + 4 = 0`, `3 - 4 = 6`, `6 * 6 = 1` in
`ZMod 7`. -/

/-- Seven is the product of `3 + √2` and `3 - √2`. -/
theorem three_add_mul_three_sub : (⟨3, 1⟩ : ℤ√2) * ⟨3, -1⟩ = 7 := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- Division by `3 + √2`: if `3 - √2` does not divide `z` (seven does not divide
`re + 3 im`) and `7 ^ n` divides the norm, then `z = (3 + √2) ^ n w`. -/
theorem descent_three_add (n : ℕ) : ∀ z : ℤ√2, ¬ (7 : ℤ) ∣ z.re + 3 * z.im →
    (7 : ℤ) ^ n ∣ z.norm → ∃ w : ℤ√2, z = (⟨3, 1⟩ : ℤ√2) ^ n * w ∧ z.norm = 7 ^ n * w.norm := by
  induction n with
  | zero => exact fun z _ _ => ⟨z, by simp, by simp⟩
  | succ n ih =>
    intro z hz hN
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have h7N : (7 : ℤ) ∣ z.norm := (dvd_pow_self 7 (Nat.succ_ne_zero n)).trans hN
    have hb : (7 : ℤ) ∣ z.re - 3 * z.im := by
      have e : (z.re - 3 * z.im) * (z.re + 3 * z.im) = z.norm - 7 * z.im ^ 2 := by
        rw [Zsqrtd.norm_def]; ring
      have h' : (7 : ℤ) ∣ (z.re - 3 * z.im) * (z.re + 3 * z.im) := by
        rw [e]; exact dvd_sub h7N (dvd_mul_right 7 _)
      rcases hp.dvd_or_dvd h' with h | h
      · exact h
      · exact absurd h hz
    obtain ⟨t, ht⟩ := hb
    have hzz : z = (⟨3, 1⟩ : ℤ√2) * ⟨z.im + 3 * t, -t⟩ := by
      ext
      · simp only [Zsqrtd.re_mul]; linarith
      · simp only [Zsqrtd.im_mul]; ring
    have hnorm : z.norm = 7 * (⟨z.im + 3 * t, -t⟩ : ℤ√2).norm := by
      conv_lhs => rw [hzz]
      rw [Zsqrtd.norm_mul]
      congr 1
    have hz₁ : ¬ (7 : ℤ) ∣ (⟨z.im + 3 * t, -t⟩ : ℤ√2).re + 3 * (⟨z.im + 3 * t, -t⟩ : ℤ√2).im := by
      intro h
      apply hz
      have e1 : (⟨z.im + 3 * t, -t⟩ : ℤ√2).re + 3 * (⟨z.im + 3 * t, -t⟩ : ℤ√2).im = z.im := by
        simp only; ring
      rw [e1] at h
      have e2 : z.re + 3 * z.im = 6 * z.im + 7 * t := by linarith
      rw [e2]
      exact dvd_add (dvd_mul_of_dvd_right h 6) (dvd_mul_right 7 t)
    have hN₁ : (7 : ℤ) ^ n ∣ (⟨z.im + 3 * t, -t⟩ : ℤ√2).norm := by
      rw [hnorm, pow_succ'] at hN
      exact (mul_dvd_mul_iff_left (by norm_num : (7 : ℤ) ≠ 0)).mp hN
    obtain ⟨w, hw, hwn⟩ := ih _ hz₁ hN₁
    refine ⟨w, ?_, ?_⟩
    · rw [hzz, hw, pow_succ']; ring
    · rw [hnorm, hwn, pow_succ']; ring

/-- Division by `3 - √2`: if `3 + √2` does not divide `z` (seven does not divide
`re - 3 im`) and `7 ^ n` divides the norm, then `z = (3 - √2) ^ n w`. -/
theorem descent_three_sub (n : ℕ) : ∀ z : ℤ√2, ¬ (7 : ℤ) ∣ z.re - 3 * z.im →
    (7 : ℤ) ^ n ∣ z.norm → ∃ w : ℤ√2, z = (⟨3, -1⟩ : ℤ√2) ^ n * w ∧ z.norm = 7 ^ n * w.norm := by
  induction n with
  | zero => exact fun z _ _ => ⟨z, by simp, by simp⟩
  | succ n ih =>
    intro z hz hN
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have h7N : (7 : ℤ) ∣ z.norm := (dvd_pow_self 7 (Nat.succ_ne_zero n)).trans hN
    have hb : (7 : ℤ) ∣ z.re + 3 * z.im := by
      have e : (z.re - 3 * z.im) * (z.re + 3 * z.im) = z.norm - 7 * z.im ^ 2 := by
        rw [Zsqrtd.norm_def]; ring
      have h' : (7 : ℤ) ∣ (z.re - 3 * z.im) * (z.re + 3 * z.im) := by
        rw [e]; exact dvd_sub h7N (dvd_mul_right 7 _)
      rcases hp.dvd_or_dvd h' with h | h
      · exact absurd h hz
      · exact h
    obtain ⟨t, ht⟩ := hb
    have hzz : z = (⟨3, -1⟩ : ℤ√2) * ⟨-z.im + 3 * t, t⟩ := by
      ext
      · simp only [Zsqrtd.re_mul]; linarith
      · simp only [Zsqrtd.im_mul]; ring
    have hnorm : z.norm = 7 * (⟨-z.im + 3 * t, t⟩ : ℤ√2).norm := by
      conv_lhs => rw [hzz]
      rw [Zsqrtd.norm_mul]
      congr 1
    have hz₁ : ¬ (7 : ℤ) ∣ (⟨-z.im + 3 * t, t⟩ : ℤ√2).re - 3 * (⟨-z.im + 3 * t, t⟩ : ℤ√2).im := by
      intro h
      apply hz
      have e1 : (⟨-z.im + 3 * t, t⟩ : ℤ√2).re - 3 * (⟨-z.im + 3 * t, t⟩ : ℤ√2).im = -z.im := by
        simp only; ring
      rw [e1] at h
      have e2 : z.re - 3 * z.im = 6 * (-z.im) + 7 * t := by linarith
      rw [e2]
      exact dvd_add (dvd_mul_of_dvd_right h 6) (dvd_mul_right 7 t)
    have hN₁ : (7 : ℤ) ^ n ∣ (⟨-z.im + 3 * t, t⟩ : ℤ√2).norm := by
      rw [hnorm, pow_succ'] at hN
      exact (mul_dvd_mul_iff_left (by norm_num : (7 : ℤ) ≠ 0)).mp hN
    obtain ⟨w, hw, hwn⟩ := ih _ hz₁ hN₁
    refine ⟨w, ?_, ?_⟩
    · rw [hzz, hw, pow_succ']; ring
    · rw [hnorm, hwn, pow_succ']; ring

/-- The solution `3 + 2 √2` of `x ^ 2 - 2 y ^ 2 = 1`. -/
def threeTwo : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

/-- `3 + 2 √2` is the fundamental solution: `x = 2` would need `2 y ^ 2 = 3`. -/
theorem isFundamental_three_two : Pell.IsFundamental threeTwo := by
  refine ⟨by simp [threeTwo], by simp [threeTwo], fun {b} hb => ?_⟩
  simp only [threeTwo, Pell.Solution₁.x_mk]
  by_contra hlt
  have h2 : b.x = 2 := by omega
  have hp := b.prop
  rw [h2] at hp
  have h23 : (2 : ℤ) ∣ 3 := ⟨b.y ^ 2, by linarith⟩
  norm_num at h23

/-- An element of norm one of `ℤ√2` is plus or minus a power of `3 + 2 √2`. -/
theorem norm_one_eq_zpow (v : ℤ√2) (hv : v.norm = 1) :
    ∃ (m : ℤ) (u : Pell.Solution₁ 2), (u = threeTwo ^ m ∨ u = -threeTwo ^ m) ∧
      v = (u : ℤ√2) := by
  have hp : v.re ^ 2 - 2 * v.im ^ 2 = 1 := by rw [← hv, Zsqrtd.norm_def]; ring
  obtain ⟨m, hm⟩ := isFundamental_three_two.eq_zpow_or_neg_zpow (Pell.Solution₁.mk v.re v.im hp)
  exact ⟨m, _, hm, by rw [Pell.Solution₁.coe_mk]⟩

/-- An element of norm `-8` of `ℤ√2` is `2 √2` times an element of norm one. -/
theorem norm_neg_eight_eq (w : ℤ√2) (hw : w.norm = -8) :
    ∃ v : ℤ√2, v.norm = 1 ∧ w = ⟨0, 2⟩ * v := by
  obtain ⟨R, S⟩ := w
  have h : R ^ 2 - 2 * S ^ 2 = -8 := by rw [← hw, Zsqrtd.norm_def]; ring
  rcases Int.even_or_odd' R with ⟨r, rfl | rfl⟩
  swap
  · exfalso
    have h2 : (2 : ℤ) ∣ 1 := ⟨S ^ 2 - 2 * r ^ 2 - 2 * r - 4, by linear_combination h⟩
    norm_num at h2
  rcases Int.even_or_odd' S with ⟨s, rfl | rfl⟩
  swap
  · exfalso
    have h4 : (4 : ℤ) ∣ 6 := ⟨-r ^ 2 + 2 * s ^ 2 + 2 * s, by linear_combination h⟩
    norm_num at h4
  rcases Int.even_or_odd' r with ⟨k, rfl | rfl⟩
  swap
  · exfalso
    have h8 : (8 : ℤ) ∣ 12 := ⟨s ^ 2 - 2 * k ^ 2 - 2 * k, by linear_combination h⟩
    norm_num at h8
  refine ⟨⟨s, k⟩, ?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    exact mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination -h)
  · ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- `(1 + √2)(√2 - 1) = 1`. -/
theorem one_add_mul_neg_one_add : (⟨1, 1⟩ : ℤ√2) * ⟨-1, 1⟩ = 1 := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- The root of the pair `(1, 4)` at a level `a ≥ 2`: with `n = a - 1`,
`(q - 2 b) + 2 b √2 = g c u` where `g = (3 + √2) ^ n` on the branch `q ≡ b` and
`g = (3 - √2) ^ n` on the branch `q ≡ 3 b`, `c = √2 - 1` or `c = 2 √2`, and `u` is plus or minus
a power `m` of `3 + 2 √2`. -/
theorem pair_one_four_root_form (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    ∃ (m : ℤ) (u : Pell.Solution₁ 2) (g c : ℤ√2), (u = threeTwo ^ m ∨ u = -threeTwo ^ m) ∧
      ((g = (⟨3, 1⟩ : ℤ√2) ^ (a - 1) ∧ (7 : ℤ) ∣ (mat x).q - (mat x).b) ∨
        (g = (⟨3, -1⟩ : ℤ√2) ^ (a - 1) ∧ (7 : ℤ) ∣ (mat x).q - 3 * (mat x).b)) ∧
      (c = ⟨-1, 1⟩ ∨ c = ⟨0, 2⟩) ∧
      (⟨(mat x).q - 2 * (mat x).b, 2 * (mat x).b⟩ : ℤ√2) = g * c * (u : ℤ√2) := by
  obtain ⟨μ, hμ, -, -, -, hq, ha', hn⟩ := pair_one_four_window a ha x y hx hy hd h
  have hμ18 := (one_four_norm_parity (a - 1) μ _ _ _ _ hμ (isCoprime_mat_b_q x).symm hq ha' hn).1
  have hbr := pair_one_four_branch a ha x y hx hy hd h
  have hcop : IsCoprime (mat x).q (mat x).b := (isCoprime_mat_b_q x).symm
  generalize (mat x).q = Q at hn hbr hcop ⊢
  generalize (mat x).b = B at hn hbr hcop ⊢
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hzn : (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).norm = Q ^ 2 - 4 * Q * B - 4 * B ^ 2 := by
    rw [Zsqrtd.norm_def]; ring
  have hf : Q ^ 2 - 4 * Q * B - 4 * B ^ 2 = -(8 * 7 ^ (a - 1)) ∧ μ = 1 ∨
      Q ^ 2 - 4 * Q * B - 4 * B ^ 2 = -7 ^ (a - 1) ∧ μ = 8 := by
    rcases hμ18 with rfl | rfl
    · exact Or.inl ⟨by linear_combination hn, rfl⟩
    · exact Or.inr ⟨mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn), rfl⟩
  have hN : (7 : ℤ) ^ (a - 1) ∣ (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).norm := by
    rw [hzn]
    rcases hf with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨-8, by rw [e]; ring⟩
    · exact ⟨-1, by rw [e]; ring⟩
  have h7B : ¬ (7 : ℤ) ∣ B := by
    intro hB7
    have h7f : (7 : ℤ) ∣ Q ^ 2 - 4 * Q * B - 4 * B ^ 2 :=
      (dvd_pow_self 7 (by omega : a - 1 ≠ 0)).trans (hzn ▸ hN)
    have hQ2 : (7 : ℤ) ∣ Q ^ 2 := by
      have e : Q ^ 2 = (Q ^ 2 - 4 * Q * B - 4 * B ^ 2) + B * (4 * Q + 4 * B) := by ring
      rw [e]; exact dvd_add h7f (dvd_mul_of_dvd_left hB7 _)
    exact hp.not_isUnit (hcop.isUnit_of_dvd' (hp.dvd_of_dvd_pow hQ2) hB7)
  have h5B : ∀ E : ℤ, (7 : ℤ) ∣ E → (7 : ℤ) ∣ E + 5 * B ∨ (7 : ℤ) ∣ E - 5 * B → False := by
    intro E hE h'
    have h5 : (7 : ℤ) ∣ 5 * B := by
      rcases h' with h' | h'
      · have e : 5 * B = (E + 5 * B) - E := by ring
        rw [e]; exact dvd_sub h' hE
      · have e : 5 * B = E - (E - 5 * B) := by ring
        rw [e]; exact dvd_sub hE h'
    rcases hp.dvd_or_dvd h5 with h55 | h55
    · norm_num at h55
    · exact h7B h55
  have hunit : ∀ (g w : ℤ√2), (⟨Q - 2 * B, 2 * B⟩ : ℤ√2) = g * w →
      (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).norm = 7 ^ (a - 1) * w.norm →
      ∃ (m : ℤ) (u : Pell.Solution₁ 2) (c : ℤ√2), (u = threeTwo ^ m ∨ u = -threeTwo ^ m) ∧
        (c = ⟨-1, 1⟩ ∨ c = ⟨0, 2⟩) ∧ (⟨Q - 2 * B, 2 * B⟩ : ℤ√2) = g * c * (u : ℤ√2) := by
    intro g w hzw hnw
    have hN0 : (7 : ℤ) ^ (a - 1) ≠ 0 := by positivity
    rw [hzn] at hnw
    rcases hf with ⟨e, -⟩ | ⟨e, -⟩
    · have hw8 : w.norm = -8 :=
        mul_left_cancel₀ hN0 (by linear_combination hnw.symm.trans e)
      obtain ⟨v, hv, hwv⟩ := norm_neg_eight_eq w hw8
      obtain ⟨m, u, hu, hvu⟩ := norm_one_eq_zpow v hv
      exact ⟨m, u, ⟨0, 2⟩, hu, Or.inr rfl, by rw [hzw, hwv, hvu]; ring⟩
    · have hw1 : w.norm = -1 :=
        mul_left_cancel₀ hN0 (by linear_combination hnw.symm.trans e)
      have hv : (w * ⟨1, 1⟩).norm = 1 := by
        rw [Zsqrtd.norm_mul, hw1]
        simp [Zsqrtd.norm_def]
      obtain ⟨m, u, hu, hvu⟩ := norm_one_eq_zpow _ hv
      refine ⟨m, u, ⟨-1, 1⟩, hu, Or.inl rfl, ?_⟩
      have hw : w = w * ⟨1, 1⟩ * ⟨-1, 1⟩ := by
        rw [_root_.mul_assoc, one_add_mul_neg_one_add, mul_one]
      rw [hzw, hw, hvu]
      ring
  rcases hbr with hb | hb
  · have hz : ¬ (7 : ℤ) ∣ (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).re + 3 * (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).im := by
      intro h'
      apply h5B (Q - B) hb
      left
      have e : (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).re + 3 * (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).im
          = Q - B + 5 * B := by
        simp only; ring
      rwa [e] at h'
    obtain ⟨w, hzw, hnw⟩ := descent_three_add (a - 1) _ hz hN
    obtain ⟨m, u, c, hu, hc, hzc⟩ := hunit _ w hzw hnw
    exact ⟨m, u, _, c, hu, Or.inl ⟨rfl, hb⟩, hc, hzc⟩
  · have hz : ¬ (7 : ℤ) ∣ (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).re - 3 * (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).im := by
      intro h'
      apply h5B (Q - 3 * B) hb
      right
      have e : (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).re - 3 * (⟨Q - 2 * B, 2 * B⟩ : ℤ√2).im
          = Q - 3 * B - 5 * B := by
        simp only; ring
      rwa [e] at h'
    obtain ⟨w, hzw, hnw⟩ := descent_three_sub (a - 1) _ hz hN
    obtain ⟨m, u, c, hu, hc, hzc⟩ := hunit _ w hzw hnw
    exact ⟨m, u, _, c, hu, Or.inr ⟨rfl, hb⟩, hc, hzc⟩

/-- No power `(3 + √2) ^ p`, `p ≥ 1`, is a unit times `(3 - √2) ^ p`. Decide site: one, the fixed
equalities `4 * 4 = 2`, `3 + 4 = 0`, `3 - 4 = 6`, `6 * 6 = 1` in `ZMod 7`. -/
theorem three_add_pow_not_associated (p : ℕ) (hp : 1 ≤ p) (u : ℤ√2) (hu : IsUnit u) :
    (⟨3, 1⟩ : ℤ√2) ^ p ≠ u * (⟨3, -1⟩ : ℤ√2) ^ p := by
  intro h
  have : Fact (1 < 7) := ⟨by norm_num⟩
  have hr : (4 : ZMod 7) * 4 = ((2 : ℤ) : ZMod 7) ∧ (3 : ZMod 7) + 1 * 4 = 0 ∧
      (3 : ZMod 7) + -1 * 4 = 6 ∧ (6 : ZMod 7) * 6 = 1 := by decide
  let φ : ℤ√2 →+* ZMod 7 := Zsqrtd.lift ⟨4, hr.1⟩
  have h1 : φ ⟨3, 1⟩ = 0 := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    exact hr.2.1
  have h2 : φ ⟨3, -1⟩ = 6 := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    exact hr.2.2.1
  have h6 : IsUnit ((6 : ZMod 7) ^ p) := (show IsUnit (6 : ZMod 7) from
    ⟨⟨6, 6, hr.2.2.2, hr.2.2.2⟩, rfl⟩).pow p
  have hφ := congrArg φ h
  rw [map_pow, map_mul, map_pow, h1, h2, zero_pow (by omega)] at hφ
  exact ((hu.map φ).mul h6).ne_zero hφ.symm

end ZarembaSeven
