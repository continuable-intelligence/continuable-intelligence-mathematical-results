import ZarembaSeven.OddSideDepthTwoOdd

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The depth-two package of the gap row, odd half, class `L₁` even.

* `depth_two_odd_even_core` (class variables): the odd core `3 w M = F b` with the link laws
  `b ∣ 3 M`, `M ∣ 3 b`, `3 ∣ b M` and `w b ≤ 5` gives `b = 3`, `w = 1`, `F = M`,
  `M ∣ 9`, or `3 ∤ b`, `M = 3 b`, `F = 9 w`.
* `depth_two_odd_even_class` (class variables): the odd row with the gcd defect at a name `P`
  with `(s P, s A', s A) = (2, 2, 12)` (the gap half of the gap row `(1; 2, 3; 2, 12, 1, 4)`), in
  the class `L₁ = s (Y 1 A')` even, is one of `(4, 6, 16, 4)`, `(2 w, 4 b, 9 w, 3 b)` with
  `w`, `b` odd, `3 ∤ b`, `w b ∈ {1, 3, 5}`, `(2, 4, 18, 6)`, `(2, 12, 6, 6)`. From the
  equal `κ`, the defect law `12 ∣ L₁ L₂`, the link laws `L₁ ∣ 24 L₂`, `L₂ ∣ 24 L₁`, the odd
  windows `13 f₁ L₁ ≤ 588`, `15 ≤ f₂ L₂ ≤ 271`, the gcd-closed triples at `2`, `3`, `4`,
  `8`, `9` and the two-adic law at `A'` (`e = 0`) and at `A` (`e = 1`); classes by the
  parities of `f₁ / 2`, `L₁ / 2` and the `2`-adic class of `L₂` (odd, `2` mod `4`,
  `4 ∣ L₂`), each closed or forced by one law; no value of a variable is listed.
* `depth_two_odd_even_forced`: the same at every name `P` of a lettered binary carried system
  with `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` and `s (Y 1 (X 1 P))` even, through
  `odd_demand_defect` and `two_adic_child`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). `omega` acts on
single integers bounded by constants derived from the windows (`w b ≤ 5`, `M ≤ 4`, the quotient
`k ≤ 4` of `M k = 9`). -/

/-- An integer that `2` does not divide is odd. -/
theorem odd_of_not_dvd_two {a : ℤ} (h : ¬ (2 : ℤ) ∣ a) : Odd a :=
  Int.not_even_iff_odd.1 (fun he => h (even_iff_two_dvd.1 he))

/-- A product of two odd integers is odd. -/
theorem not_two_dvd_mul_of {a b : ℤ} (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    ¬ (2 : ℤ) ∣ a * b := fun h => (Int.prime_two.dvd_or_dvd h).elim ha hb

/-- (Odd core of the class `L₁` even) `3 w M = F b` with `b ∣ 3 M`, `M ∣ 3 b`, `3 ∣ b M` and
`w b ≤ 5` forces `b = 3`, `w = 1`, `F = M ∣ 9`, or `3 ∤ b`, `M = 3 b`, `F = 9 w`. -/
theorem depth_two_odd_even_core {w b F M : ℤ} (hw : 0 < w) (hb : 0 < b) (hM : 0 < M)
    (hk : 3 * w * M = F * b) (h3 : (3 : ℤ) ∣ b * M) (hbM : b ∣ 3 * M) (hMb : M ∣ 3 * b)
    (hwb : w * b ≤ 5) :
    (b = 3 ∧ w = 1 ∧ F = M ∧ M ∣ 9) ∨ (¬ (3 : ℤ) ∣ b ∧ M = 3 * b ∧ F = 9 * w) := by
  by_cases hb3 : (3 : ℤ) ∣ b
  · left
    obtain ⟨t, rfl⟩ := hb3
    have ht : 0 < t := by omega
    have hwt : 3 * (w * t) ≤ 5 := by linarith
    have hwt1 : w * t ≤ 1 := by
      generalize w * t = p at hwt ⊢
      omega
    have hw1 : w = 1 := by nlinarith
    subst hw1
    have ht1 : t = 1 := by linarith
    subst ht1
    refine ⟨by norm_num, rfl, by linarith, ?_⟩
    have e : (3 : ℤ) * (3 * 1) = 9 := by norm_num
    rwa [e] at hMb
  · right
    have h3M : (3 : ℤ) ∣ M := (Int.prime_three.dvd_or_dvd h3).resolve_left hb3
    obtain ⟨m, rfl⟩ := h3M
    have hm : 0 < m := by omega
    have hcb : IsCoprime b 9 := by
      have := ((isCoprime_three_of_not_dvd hb3).symm).pow_right (n := 2)
      norm_num at this
      exact this
    have hbm : b ∣ m := by
      have e : (3 : ℤ) * (3 * m) = 9 * m := by ring
      rw [e] at hbM
      exact hcb.dvd_of_dvd_mul_left hbM
    have hmb : m ∣ b := by
      obtain ⟨t, ht⟩ := hMb
      exact ⟨t, by linarith⟩
    have hmb' : m = b := Int.dvd_antisymm hm.le hb.le hmb hbm
    subst hmb'
    refine ⟨hb3, rfl, ?_⟩
    have h' : (F - 9 * w) * m = 0 := by linarith
    rcases mul_eq_zero.1 h' with h | h
    · linarith
    · omega

/-- (the law side, odd half, class `L₁` even) The odd row with the gcd defect at a name with
`(s P, s A', s A) = (2, 2, 12)` and `L₁` even is `(4, 6, 16, 4)`, `(2 w, 4 b, 9 w, 3 b)` with
`w`, `b` odd, `3 ∤ b`, `w b ∈ {1, 3, 5}`, `(2, 4, 18, 6)` or `(2, 12, 6, 6)`. Class
variables; `ta₁`, `ta₂` are the two-adic law at `A'` (`e = 0`) and at `A` (`e = 1`). -/
theorem depth_two_odd_even_class {f₁ L₁ f₂ L₂ : ℤ} (hf₁ : 0 < f₁) (hL₁ : 0 < L₁)
    (hf₂ : 0 < f₂) (hL₂ : 0 < L₂) (hk : 12 * f₁ * L₂ = 2 * f₂ * L₁)
    (hden : (2 : ℤ) * 12 ∣ 2 * (L₁ * L₂)) (hl₁ : L₁ ∣ 2 * 12 * L₂) (hl₂ : L₂ ∣ 2 * 12 * L₁)
    (lo₁ : 13 * (f₁ * L₁) ≤ 294 * 2) (hwin : 13 * (f₂ * L₂) ≤ 294 * 12)
    (up₂ : 294 * 12 ≤ 239 * (f₂ * L₂)) (g₁ : GcdClosed 2 f₁ L₁) (g₂ : GcdClosed 12 f₂ L₂)
    (ta₁ : ∀ u w : ℤ, Odd u → Odd w → f₁ = 2 * u → L₁ = 2 * w → False)
    (ta₂ : ∀ u w : ℤ, Odd u → Odd w → f₂ = 4 * u → L₂ = 4 * w → False)
    (heven : (2 : ℤ) ∣ L₁) :
    (f₁ = 4 ∧ L₁ = 6 ∧ f₂ = 16 ∧ L₂ = 4) ∨
      (∃ w b : ℤ, f₁ = 2 * w ∧ L₁ = 4 * b ∧ f₂ = 9 * w ∧ L₂ = 3 * b ∧ ¬ (2 : ℤ) ∣ w ∧
        ¬ (2 : ℤ) ∣ b ∧ ¬ (3 : ℤ) ∣ b ∧ (w * b = 1 ∨ w * b = 3 ∨ w * b = 5)) ∨
      (f₁ = 2 ∧ L₁ = 4 ∧ f₂ = 18 ∧ L₂ = 6) ∨
      (f₁ = 2 ∧ L₁ = 12 ∧ f₂ = 6 ∧ L₂ = 6) := by
  -- `f₁ = 2 f'`, `L₁ = 2 L'` (gcd-closed at `2`)
  have h2f : (2 : ℤ) ∣ f₁ := (g₁ 2).2.1 dvd_rfl heven
  obtain ⟨f', rfl⟩ := h2f
  obtain ⟨L', rfl⟩ := heven
  have hf' : 0 < f' := by omega
  have hL' : 0 < L' := by omega
  have hfL : f' * L' ≤ 11 := by
    have h : 52 * (f' * L') ≤ 588 := by linarith
    generalize f' * L' = p at h ⊢
    omega
  -- not both even (gcd-closed at `4`), not both odd (two-adic law at `A'`)
  have hne : ¬ ((2 : ℤ) ∣ f' ∧ (2 : ℤ) ∣ L') := by
    rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    have h := (g₁ 4).2.2 ⟨a, by rw [ha]; ring⟩ ⟨c, by rw [hc]; ring⟩
    norm_num at h
  have hno : ¬ (¬ (2 : ℤ) ∣ f' ∧ ¬ (2 : ℤ) ∣ L') := fun ⟨h1, h2⟩ =>
    ta₁ f' L' (odd_of_not_dvd_two h1) (odd_of_not_dvd_two h2) rfl rfl
  -- the laws in the halves `f'`, `L'`
  have hk' : 6 * f' * L₂ = f₂ * L' := by linarith
  have h6 : (6 : ℤ) ∣ L' * L₂ := by
    obtain ⟨t, ht⟩ := hden
    exact ⟨t, by linarith⟩
  have hlL : L' ∣ 12 * L₂ := by
    obtain ⟨t, ht⟩ := hl₁
    exact ⟨t, by linarith⟩
  have hl48 : L₂ ∣ 48 * L' := by
    have e : (2 : ℤ) * 12 * (2 * L') = 48 * L' := by ring
    rwa [e] at hl₂
  have hw2 : f₂ * L₂ ≤ 271 := by
    generalize f₂ * L₂ = p at hwin ⊢
    omega
  have hw1 : 15 ≤ f₂ * L₂ := by
    generalize f₂ * L₂ = p at up₂ ⊢
    omega
  by_cases hf'2 : (2 : ℤ) ∣ f'
  · -- class (i): `f'` even, `L'` odd: forced `(4, 6, 16, 4)`
    left
    have hL'o : ¬ (2 : ℤ) ∣ L' := fun h => hne ⟨hf'2, h⟩
    obtain ⟨f'', rfl⟩ := hf'2
    have hf'' : 0 < f'' := by omega
    have hcL := isCoprime_two_of_not_dvd hL'o
    have h4f : (4 : ℤ) ∣ f₂ := by
      have h : (4 : ℤ) ∣ f₂ * L' := ⟨3 * f'' * L₂, by linarith⟩
      have hc : IsCoprime ((2 : ℤ) ^ 2) L' := hcL.pow_left
      norm_num at hc
      exact hc.dvd_of_dvd_mul_right h
    have h4L : (4 : ℤ) ∣ L₂ := (g₂ 4).1 ⟨3, by norm_num⟩ h4f
    obtain ⟨M, rfl⟩ := h4L
    have hM : 0 < M := by omega
    have h16 : (16 : ℤ) ∣ f₂ := by
      have h : (16 : ℤ) ∣ f₂ * L' := ⟨3 * f'' * M, by linarith⟩
      have hc : IsCoprime ((2 : ℤ) ^ 4) L' := hcL.pow_left
      norm_num at hc
      exact hc.dvd_of_dvd_mul_right h
    obtain ⟨F, rfl⟩ := h16
    have hF : 0 < F := by omega
    have hk2 : 3 * f'' * M = F * L' := by linarith
    -- `M` odd (gcd-closed at `8`)
    have hMo : ¬ (2 : ℤ) ∣ M := by
      rintro ⟨m, rfl⟩
      have h := (g₂ 8).2.2 ⟨2 * F, by ring⟩ ⟨m, by ring⟩
      norm_num at h
    -- the window: `F M ≤ 4`
    have hFM : F * M ≤ 4 := by
      have h : 64 * (F * M) ≤ 271 := by linarith
      generalize F * M = p at h ⊢
      omega
    -- `3 ∤ M` (gcd-closed at `3` and `9 > 4`)
    have hM3 : ¬ (3 : ℤ) ∣ M := by
      intro h3
      have h3f := (g₂ 3).2.1 ⟨4, by norm_num⟩ (dvd_mul_of_dvd_right h3 4)
      have h3F : (3 : ℤ) ∣ F :=
        (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 16)).dvd_of_dvd_mul_left h3f
      obtain ⟨a, rfl⟩ := h3F
      obtain ⟨c, rfl⟩ := h3
      have hac : 0 < a * c := mul_pos (by omega) (by omega)
      linarith
    have hM4 : M ≤ 4 := by nlinarith
    have hM1 : M = 1 := by omega
    subst hM1
    -- `3 ∣ L'`
    have h3L' : (3 : ℤ) ∣ L' := by
      obtain ⟨t, ht⟩ := h6
      have h : (3 : ℤ) ∣ L' * 4 := ⟨2 * t, by linarith⟩
      exact (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 4)).dvd_of_dvd_mul_right h
    obtain ⟨L₃, rfl⟩ := h3L'
    have hL₃ : 0 < L₃ := by omega
    have hfF : f'' = F * L₃ := by linarith
    subst hfF
    have h6F : 6 * (F * L₃ * L₃) ≤ 11 := by linarith
    have h1 : F * L₃ * L₃ ≤ 1 := by
      generalize F * L₃ * L₃ = p at h6F ⊢
      omega
    have hFL : 0 < F * L₃ := mul_pos hF hL₃
    have hF1 : F = 1 := by nlinarith
    subst hF1
    have hL1 : L₃ = 1 := by nlinarith
    subst hL1
    norm_num
  · -- class (ii): `f'` odd, `L' = 2 b`
    have hL'2 : (2 : ℤ) ∣ L' := by
      by_contra h
      exact hno ⟨hf'2, h⟩
    obtain ⟨b, rfl⟩ := hL'2
    have hb : 0 < b := by omega
    have hwb : f' * b ≤ 5 := by
      have h : 2 * (f' * b) ≤ 11 := by linarith
      generalize f' * b = p at h ⊢
      omega
    have hk3 : 3 * f' * L₂ = f₂ * b := by linarith
    have h3 : (3 : ℤ) ∣ b * L₂ := by
      obtain ⟨t, ht⟩ := h6
      exact ⟨t, by linarith⟩
    have hb6 : b ∣ 6 * L₂ := by
      obtain ⟨t, ht⟩ := hlL
      exact ⟨t, by linarith⟩
    have hL96 : L₂ ∣ 96 * b := by
      have e : (48 : ℤ) * (2 * b) = 96 * b := by ring
      rwa [e] at hl48
    have h3o : ¬ (2 : ℤ) ∣ 3 * f' := not_two_dvd_mul_of (by norm_num) hf'2
    by_cases hL2 : (2 : ℤ) ∣ L₂
    · by_cases hL4 : (4 : ℤ) ∣ L₂
      · -- class (ii-c): `4 ∣ L₂`: empty
        exfalso
        have h4f : (4 : ℤ) ∣ f₂ := (g₂ 4).2.1 ⟨3, by norm_num⟩ hL4
        obtain ⟨F, rfl⟩ := h4f
        obtain ⟨M, rfl⟩ := hL4
        have hF : 0 < F := by omega
        have hM : 0 < M := by omega
        have hk5 : 3 * f' * M = F * b := by linarith
        by_cases hF2 : (2 : ℤ) ∣ F
        · by_cases hM2 : (2 : ℤ) ∣ M
          · obtain ⟨a, rfl⟩ := hF2
            obtain ⟨c, rfl⟩ := hM2
            have h := (g₂ 8).2.2 ⟨a, by ring⟩ ⟨c, by ring⟩
            norm_num at h
          · exact not_two_dvd_mul_of h3o hM2 (hk5 ▸ dvd_mul_of_dvd_left hF2 b)
        · by_cases hM2 : (2 : ℤ) ∣ M
          · -- `F` odd, `M` even: `b` even, then `3` closes it
            have h2b : (2 : ℤ) ∣ b :=
              (isCoprime_two_of_not_dvd hF2).dvd_of_dvd_mul_left
                (hk5 ▸ dvd_mul_of_dvd_right hM2 (3 * f'))
            obtain ⟨L₃, rfl⟩ := h2b
            have hL₃ : 0 < L₃ := by omega
            have h38 : (3 : ℤ) ∣ 8 * (L₃ * M) := by
              obtain ⟨t, ht⟩ := h3
              exact ⟨t, by linarith⟩
            have h3LM : (3 : ℤ) ∣ L₃ * M :=
              (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 8)).dvd_of_dvd_mul_left h38
            rcases Int.prime_three.dvd_or_dvd h3LM with h | h
            · obtain ⟨t, rfl⟩ := h
              have ht : 0 < f' * t := mul_pos hf' (by omega)
              linarith
            · have h3f := (g₂ 3).2.1 ⟨4, by norm_num⟩ (dvd_mul_of_dvd_right h 4)
              have h3F : (3 : ℤ) ∣ F :=
                (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 4)).dvd_of_dvd_mul_left h3f
              obtain ⟨c, rfl⟩ := hM2
              have h3c : (3 : ℤ) ∣ c :=
                (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 2)).dvd_of_dvd_mul_left h
              obtain ⟨a, rfl⟩ := h3F
              obtain ⟨d, rfl⟩ := h3c
              have had : 0 < a * d := mul_pos (by omega) (by omega)
              linarith
          · exact ta₂ F M (odd_of_not_dvd_two hF2) (odd_of_not_dvd_two hM2) rfl rfl
      · -- class (ii-b): `L₂ = 2 M`, `M` odd
        right; right
        obtain ⟨M, rfl⟩ := hL2
        have hM : 0 < M := by omega
        have hMo : ¬ (2 : ℤ) ∣ M := fun ⟨c, hc⟩ => hL4 ⟨c, by rw [hc]; ring⟩
        have h2f : (2 : ℤ) ∣ f₂ := (g₂ 2).2.1 ⟨6, by norm_num⟩ ⟨M, rfl⟩
        obtain ⟨F, rfl⟩ := h2f
        have hF : 0 < F := by omega
        have hk4 : 3 * f' * M = F * b := by linarith
        have hodd : ¬ (2 : ℤ) ∣ F * b := hk4 ▸ not_two_dvd_mul_of h3o hMo
        have hbo : ¬ (2 : ℤ) ∣ b := fun h => hodd (dvd_mul_of_dvd_right h F)
        have h3' : (3 : ℤ) ∣ b * M := by
          have h : (3 : ℤ) ∣ 2 * (b * M) := by
            obtain ⟨t, ht⟩ := h3
            exact ⟨t, by linarith⟩
          exact (isCoprime_three_of_not_dvd (by norm_num : ¬ (3 : ℤ) ∣ 2)).dvd_of_dvd_mul_left h
        have hbM : b ∣ 3 * M := by
          have h : b ∣ 4 * (3 * M) := by
            obtain ⟨t, ht⟩ := hb6
            exact ⟨t, by linarith⟩
          have hc : IsCoprime ((2 : ℤ) ^ 2) b := (isCoprime_two_of_not_dvd hbo).pow_left
          norm_num at hc
          exact hc.symm.dvd_of_dvd_mul_left h
        have hMb : M ∣ 3 * b := by
          have h : M ∣ 16 * (3 * b) := by
            obtain ⟨t, ht⟩ := hL96
            exact ⟨t, by linarith⟩
          have hc : IsCoprime ((2 : ℤ) ^ 4) M := (isCoprime_two_of_not_dvd hMo).pow_left
          norm_num at hc
          exact hc.symm.dvd_of_dvd_mul_left h
        have hwin4 : 4 * (F * M) ≤ 271 := by linarith
        have hwin4' : 15 ≤ 4 * (F * M) := by linarith
        rcases depth_two_odd_even_core hf' hb hM hk4 h3' hbM hMb hwb with
          ⟨rfl, rfl, rfl, k, hk9⟩ | ⟨-, rfl, rfl⟩
        · -- `b = 3`, `f' = 1`, `F = M ∣ 9`: the window gives `M = 3`
          right
          have hM2 : 2 ≤ F := by nlinarith
          have hM8 : F ≤ 8 := by nlinarith
          have hk1 : 1 ≤ k := by nlinarith
          have hk4' : k ≤ 4 := by nlinarith
          have hcase : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hcase with rfl | rfl | rfl | rfl
          · omega
          · omega
          · have hM3 : F = 3 := by omega
            subst hM3
            norm_num
          · omega
        · -- `M = 3 b`, `F = 9 f'`: the window gives `f' = b = 1`
          left
          have h108 : 108 * (f' * b) ≤ 271 := by linarith
          have hpo : ¬ (2 : ℤ) ∣ f' * b := not_two_dvd_mul_of hf'2 hbo
          have hp : 0 < f' * b := mul_pos hf' hb
          have h1 : f' * b = 1 := by
            generalize f' * b = p at h108 hpo hp ⊢
            omega
          have hf1 : f' = 1 := by nlinarith
          subst hf1
          have hb1 : b = 1 := by linarith
          subst hb1
          norm_num
    · -- class (ii-a): `L₂` odd
      right; left
      have hodd : ¬ (2 : ℤ) ∣ f₂ * b := hk3 ▸ not_two_dvd_mul_of h3o hL2
      have hbo : ¬ (2 : ℤ) ∣ b := fun h => hodd (dvd_mul_of_dvd_right h f₂)
      have hbM : b ∣ 3 * L₂ := by
        have h : b ∣ 2 * (3 * L₂) := by
          obtain ⟨t, ht⟩ := hb6
          exact ⟨t, by linarith⟩
        exact (isCoprime_two_of_not_dvd hbo).symm.dvd_of_dvd_mul_left h
      have hMb : L₂ ∣ 3 * b := by
        have h : L₂ ∣ 32 * (3 * b) := by
          obtain ⟨t, ht⟩ := hL96
          exact ⟨t, by linarith⟩
        have hc : IsCoprime ((2 : ℤ) ^ 5) L₂ := (isCoprime_two_of_not_dvd hL2).pow_left
        norm_num at hc
        exact hc.symm.dvd_of_dvd_mul_left h
      rcases depth_two_odd_even_core hf' hb hL₂ hk3 h3 hbM hMb hwb with
        ⟨rfl, rfl, rfl, k, hk9⟩ | ⟨h3b, rfl, rfl⟩
      · -- `b = 3`, `f' = 1`, `f₂ = L₂ ∣ 9`: the window and gcd-closed at `9` exclude it
        exfalso
        have hM4 : 4 ≤ f₂ := by nlinarith
        have hk1 : 1 ≤ k := by nlinarith
        have hk2 : k ≤ 2 := by nlinarith
        have hcase : k = 1 ∨ k = 2 := by omega
        rcases hcase with rfl | rfl
        · have h9 : f₂ = 9 := by omega
          subst h9
          have h := (g₂ 9).2.2 dvd_rfl dvd_rfl
          norm_num at h
        · omega
      · refine ⟨f', b, rfl, by ring, rfl, rfl, hf'2, hbo, h3b, ?_⟩
        have hpo : ¬ (2 : ℤ) ∣ f' * b := not_two_dvd_mul_of hf'2 hbo
        have hp : 0 < f' * b := mul_pos hf' hb
        generalize f' * b = p at hpo hp hwb ⊢
        omega

/-- (the law side, odd half, class `s (Y 1 A')` even) At a name `P` with
`(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 12)` of a lettered binary carried system, if
`s (Y 1 (X 1 P))` is even then the odd grandchildren
`(s (X 1 A'), s (Y 1 A'), s (X 1 A), s (Y 1 A))` (`A' = X 1 P`, `A = Y 1 P`) are one of
`(4, 6, 16, 4)`, `(2 w, 4 b, 9 w, 3 b)` with `w`, `b` odd, `3 ∤ b`, `w b ∈ {1, 3, 5}`,
`(2, 4, 18, 6)`, `(2, 12, 6, 6)`. -/
theorem depth_two_odd_even_forced {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (P : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hP : s P = 2) (hA' : s (X 1 P) = 2) (hA : s (Y 1 P) = 12)
    (heven : (2 : ℤ) ∣ s (Y 1 (X 1 P))) :
    (s (X 1 (X 1 P)) = 4 ∧ s (Y 1 (X 1 P)) = 6 ∧ s (X 1 (Y 1 P)) = 16 ∧
        s (Y 1 (Y 1 P)) = 4) ∨
      (∃ w b : ℤ, s (X 1 (X 1 P)) = 2 * w ∧ s (Y 1 (X 1 P)) = 4 * b ∧
        s (X 1 (Y 1 P)) = 9 * w ∧ s (Y 1 (Y 1 P)) = 3 * b ∧ ¬ (2 : ℤ) ∣ w ∧ ¬ (2 : ℤ) ∣ b ∧
        ¬ (3 : ℤ) ∣ b ∧ (w * b = 1 ∨ w * b = 3 ∨ w * b = 5)) ∨
      (s (X 1 (X 1 P)) = 2 ∧ s (Y 1 (X 1 P)) = 4 ∧ s (X 1 (Y 1 P)) = 18 ∧
        s (Y 1 (Y 1 P)) = 6) ∨
      (s (X 1 (X 1 P)) = 2 ∧ s (Y 1 (X 1 P)) = 12 ∧ s (X 1 (Y 1 P)) = 6 ∧
        s (Y 1 (Y 1 P)) = 6) := by
  obtain ⟨hk, hden, hl₁, hl₂, lo₁, hw, -, up₂, g₁, g₂⟩ :=
    odd_demand_defect N₀ s ε x X Y Λ W P hW hq hdet hs hε h7 hx hends hlam hprod hlink
  have ta₁ : ∀ u w : ℤ, Odd u → Odd w → s (X 1 (X 1 P)) = 2 * u →
      s (Y 1 (X 1 P)) = 2 * w → False := by
    intro u w hu hw h1 h2
    have h := two_adic_child N₀ s ε x X Y W hW hq hdet hε (X 1 P) 1 (by norm_num) u w 0 hu hw
      (by rw [h1]; norm_num) (by rw [h2]; norm_num)
    rw [hA'] at h
    norm_num at h
  have ta₂ : ∀ u w : ℤ, Odd u → Odd w → s (X 1 (Y 1 P)) = 4 * u →
      s (Y 1 (Y 1 P)) = 4 * w → False := by
    intro u w hu hw h1 h2
    have h := two_adic_child N₀ s ε x X Y W hW hq hdet hε (Y 1 P) 1 (by norm_num) u w 1 hu hw
      (by rw [h1]; norm_num) (by rw [h2]; norm_num)
    rw [hA] at h
    norm_num at h
  rw [hA'] at hk hden hl₁ hl₂ g₁ lo₁
  rw [hA] at hk hden hl₁ hl₂ g₂ hw up₂
  rw [hP] at hden
  exact depth_two_odd_even_class (hs _) (hs _) (hs _) (hs _) hk hden hl₁ hl₂ lo₁ hw up₂ g₁ g₂
    ta₁ ta₂ heven

end ZarembaSeven
