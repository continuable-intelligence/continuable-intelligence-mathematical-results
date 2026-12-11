import ExactUnbalanceEight.Base8
import ExactUnbalanceEight.Base10
import ExactUnbalanceEight.Base12
import ExactUnbalanceEight.Base14
import ExactUnbalanceEight.Base16
import ExactUnbalanceEight.Base18
import ExactUnbalanceEight.Base20
import ExactUnbalanceEight.Base22
import ExactUnbalanceEight.Base24
import ExactUnbalanceEight.Base26
import ExactUnbalanceEight.Base28
import ExactUnbalanceEight.Base30
import ExactUnbalanceEight.Base32

/-! # The infinite chain of subroutines for `d = 8` -/

set_option autoImplicit false

namespace ExactUnbalanceEight

variable {X ι : Type} [Fintype ι]

/-- The constants of the subroutines on `32 + 2 j` variables. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 0
  | j + 1 => next 8 (34 + 2 * j) (gam j)

theorem next_nonneg (d m : ℝ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : 0 ≤ next d m γ := by
  have : 0 ≤ γ / (1 - γ) := div_nonneg h0 (by linarith)
  unfold next
  positivity

theorem next_mono (d m : ℝ) {γ b : ℝ} (h : γ ≤ b) (hb : b < 1) : next d m γ ≤ next d m b := by
  have h1 : γ / (1 - γ) ≤ b / (1 - b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  unfold next
  gcongr

theorem gam_step {j : ℕ} {b c : ℝ} (h0 : 0 ≤ gam j) (h : gam j ≤ b) (hb : b < 1)
    (hc : next 8 (34 + 2 * j) b ≤ c) : 0 ≤ gam (j + 1) ∧ gam (j + 1) ≤ c :=
  ⟨next_nonneg _ _ h0 (h.trans_lt hb), (next_mono _ _ h hb).trans hc⟩

/-! ### Explicit upper bounds up to `32 + 2 · 49 = 130` variables

The first size from which the envelope `2 / (m + 53)` holds and its step polynomial has nonnegative
coefficients; the bounds are the values of the recursion rounded up to multiples of `10⁻⁹`. -/

theorem gb0 : 0 ≤ gam 0 ∧ gam 0 ≤ 0 := ⟨by norm_num [gam], le_of_eq (by norm_num [gam])⟩

theorem gb1 : 0 ≤ gam 1 ∧ gam 1 ≤ 686981 / 200000000 :=
  gam_step gb0.1 gb0.2 (by norm_num) (by norm_num [next])

theorem gb2 : 0 ≤ gam 2 ∧ gam 2 ≤ 6100727 / 1000000000 :=
  gam_step gb1.1 gb1.2 (by norm_num) (by norm_num [next])

theorem gb3 : 0 ≤ gam 3 ∧ gam 3 ≤ 8182697 / 1000000000 :=
  gam_step gb2.1 gb2.2 (by norm_num) (by norm_num [next])

theorem gb4 : 0 ≤ gam 4 ∧ gam 4 ≤ 9815333 / 1000000000 :=
  gam_step gb3.1 gb3.2 (by norm_num) (by norm_num [next])

theorem gb5 : 0 ≤ gam 5 ∧ gam 5 ≤ 693629 / 62500000 :=
  gam_step gb4.1 gb4.2 (by norm_num) (by norm_num [next])

theorem gb6 : 0 ≤ gam 6 ∧ gam 6 ≤ 12105521 / 1000000000 :=
  gam_step gb5.1 gb5.2 (by norm_num) (by norm_num [next])

theorem gb7 : 0 ≤ gam 7 ∧ gam 7 ≤ 1611811 / 125000000 :=
  gam_step gb6.1 gb6.2 (by norm_num) (by norm_num [next])

theorem gb8 : 0 ≤ gam 8 ∧ gam 8 ≤ 6754347 / 500000000 :=
  gam_step gb7.1 gb7.2 (by norm_num) (by norm_num [next])

theorem gb9 : 0 ≤ gam 9 ∧ gam 9 ≤ 6991089 / 500000000 :=
  gam_step gb8.1 gb8.2 (by norm_num) (by norm_num [next])

theorem gb10 : 0 ≤ gam 10 ∧ gam 10 ≤ 3585423 / 250000000 :=
  gam_step gb9.1 gb9.2 (by norm_num) (by norm_num [next])

theorem gb11 : 0 ≤ gam 11 ∧ gam 11 ≤ 3652111 / 250000000 :=
  gam_step gb10.1 gb10.2 (by norm_num) (by norm_num [next])

theorem gb12 : 0 ≤ gam 12 ∧ gam 12 ≤ 739969 / 50000000 :=
  gam_step gb11.1 gb11.2 (by norm_num) (by norm_num [next])

theorem gb13 : 0 ≤ gam 13 ∧ gam 13 ≤ 1866017 / 125000000 :=
  gam_step gb12.1 gb12.2 (by norm_num) (by norm_num [next])

theorem gb14 : 0 ≤ gam 14 ∧ gam 14 ≤ 3001151 / 200000000 :=
  gam_step gb13.1 gb13.2 (by norm_num) (by norm_num [next])

theorem gb15 : 0 ≤ gam 15 ∧ gam 15 ≤ 15041233 / 1000000000 :=
  gam_step gb14.1 gb14.2 (by norm_num) (by norm_num [next])

theorem gb16 : 0 ≤ gam 16 ∧ gam 16 ≤ 940121 / 62500000 :=
  gam_step gb15.1 gb15.2 (by norm_num) (by norm_num [next])

theorem gb17 : 0 ≤ gam 17 ∧ gam 17 ≤ 7506963 / 500000000 :=
  gam_step gb16.1 gb16.2 (by norm_num) (by norm_num [next])

theorem gb18 : 0 ≤ gam 18 ∧ gam 18 ≤ 14962213 / 1000000000 :=
  gam_step gb17.1 gb17.2 (by norm_num) (by norm_num [next])

theorem gb19 : 0 ≤ gam 19 ∧ gam 19 ≤ 7445477 / 500000000 :=
  gam_step gb18.1 gb18.2 (by norm_num) (by norm_num [next])

theorem gb20 : 0 ≤ gam 20 ∧ gam 20 ≤ 14803611 / 1000000000 :=
  gam_step gb19.1 gb19.2 (by norm_num) (by norm_num [next])

theorem gb21 : 0 ≤ gam 21 ∧ gam 21 ≤ 588123 / 40000000 :=
  gam_step gb20.1 gb20.2 (by norm_num) (by norm_num [next])

theorem gb22 : 0 ≤ gam 22 ∧ gam 22 ≤ 1823971 / 125000000 :=
  gam_step gb21.1 gb21.2 (by norm_num) (by norm_num [next])

theorem gb23 : 0 ≤ gam 23 ∧ gam 23 ≤ 3617931 / 250000000 :=
  gam_step gb22.1 gb22.2 (by norm_num) (by norm_num [next])

theorem gb24 : 0 ≤ gam 24 ∧ gam 24 ≤ 2868931 / 200000000 :=
  gam_step gb23.1 gb23.2 (by norm_num) (by norm_num [next])

theorem gb25 : 0 ≤ gam 25 ∧ gam 25 ≤ 2842401 / 200000000 :=
  gam_step gb24.1 gb24.2 (by norm_num) (by norm_num [next])

theorem gb26 : 0 ≤ gam 26 ∧ gam 26 ≤ 14074993 / 1000000000 :=
  gam_step gb25.1 gb25.2 (by norm_num) (by norm_num [next])

theorem gb27 : 0 ≤ gam 27 ∧ gam 27 ≤ 278693 / 20000000 :=
  gam_step gb26.1 gb26.2 (by norm_num) (by norm_num [next])

theorem gb28 : 0 ≤ gam 28 ∧ gam 28 ≤ 1723981 / 125000000 :=
  gam_step gb27.1 gb27.2 (by norm_num) (by norm_num [next])

theorem gb29 : 0 ≤ gam 29 ∧ gam 29 ≤ 545893 / 40000000 :=
  gam_step gb28.1 gb28.2 (by norm_num) (by norm_num [next])

theorem gb30 : 0 ≤ gam 30 ∧ gam 30 ≤ 13501707 / 1000000000 :=
  gam_step gb29.1 gb29.2 (by norm_num) (by norm_num [next])

theorem gb31 : 0 ≤ gam 31 ∧ gam 31 ≤ 13355523 / 1000000000 :=
  gam_step gb30.1 gb30.2 (by norm_num) (by norm_num [next])

theorem gb32 : 0 ≤ gam 32 ∧ gam 32 ≤ 660461 / 50000000 :=
  gam_step gb31.1 gb31.2 (by norm_num) (by norm_num [next])

theorem gb33 : 0 ≤ gam 33 ∧ gam 33 ≤ 1632897 / 125000000 :=
  gam_step gb32.1 gb32.2 (by norm_num) (by norm_num [next])

theorem gb34 : 0 ≤ gam 34 ∧ gam 34 ≤ 12917711 / 1000000000 :=
  gam_step gb33.1 gb33.2 (by norm_num) (by norm_num [next])

theorem gb35 : 0 ≤ gam 35 ∧ gam 35 ≤ 3193273 / 250000000 :=
  gam_step gb34.1 gb34.2 (by norm_num) (by norm_num [next])

theorem gb36 : 0 ≤ gam 36 ∧ gam 36 ≤ 1578693 / 125000000 :=
  gam_step gb35.1 gb35.2 (by norm_num) (by norm_num [next])

theorem gb37 : 0 ≤ gam 37 ∧ gam 37 ≤ 6243627 / 500000000 :=
  gam_step gb36.1 gb36.2 (by norm_num) (by norm_num [next])

theorem gb38 : 0 ≤ gam 38 ∧ gam 38 ≤ 12346379 / 1000000000 :=
  gam_step gb37.1 gb37.2 (by norm_num) (by norm_num [next])

theorem gb39 : 0 ≤ gam 39 ∧ gam 39 ≤ 6103523 / 500000000 :=
  gam_step gb38.1 gb38.2 (by norm_num) (by norm_num [next])

theorem gb40 : 0 ≤ gam 40 ∧ gam 40 ≤ 150867 / 12500000 :=
  gam_step gb39.1 gb39.2 (by norm_num) (by norm_num [next])

theorem gb41 : 0 ≤ gam 41 ∧ gam 41 ≤ 5966703 / 500000000 :=
  gam_step gb40.1 gb40.2 (by norm_num) (by norm_num [next])

theorem gb42 : 0 ≤ gam 42 ∧ gam 42 ≤ 11799251 / 1000000000 :=
  gam_step gb41.1 gb41.2 (by norm_num) (by norm_num [next])

theorem gb43 : 0 ≤ gam 43 ∧ gam 43 ≤ 2916737 / 250000000 :=
  gam_step gb42.1 gb42.2 (by norm_num) (by norm_num [next])

theorem gb44 : 0 ≤ gam 44 ∧ gam 44 ≤ 2307307 / 200000000 :=
  gam_step gb43.1 gb43.2 (by norm_num) (by norm_num [next])

theorem gb45 : 0 ≤ gam 45 ∧ gam 45 ≤ 11408041 / 1000000000 :=
  gam_step gb44.1 gb44.2 (by norm_num) (by norm_num [next])

theorem gb46 : 0 ≤ gam 46 ∧ gam 46 ≤ 2256297 / 200000000 :=
  gam_step gb45.1 gb45.2 (by norm_num) (by norm_num [next])

theorem gb47 : 0 ≤ gam 47 ∧ gam 47 ≤ 11156877 / 1000000000 :=
  gam_step gb46.1 gb46.2 (by norm_num) (by norm_num [next])

theorem gb48 : 0 ≤ gam 48 ∧ gam 48 ≤ 5517111 / 500000000 :=
  gam_step gb47.1 gb47.2 (by norm_num) (by norm_num [next])

theorem gb49 : 0 ≤ gam 49 ∧ gam 49 ≤ 2728379 / 250000000 :=
  gam_step gb48.1 gb48.2 (by norm_num) (by norm_num [next])

theorem gam_small_0 (j : ℕ) (h1 : 0 ≤ j) (h2 : j < 20) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb0.1, gb0.2.trans (by norm_num)⟩
  · exact ⟨gb1.1, gb1.2.trans (by norm_num)⟩
  · exact ⟨gb2.1, gb2.2.trans (by norm_num)⟩
  · exact ⟨gb3.1, gb3.2.trans (by norm_num)⟩
  · exact ⟨gb4.1, gb4.2.trans (by norm_num)⟩
  · exact ⟨gb5.1, gb5.2.trans (by norm_num)⟩
  · exact ⟨gb6.1, gb6.2.trans (by norm_num)⟩
  · exact ⟨gb7.1, gb7.2.trans (by norm_num)⟩
  · exact ⟨gb8.1, gb8.2.trans (by norm_num)⟩
  · exact ⟨gb9.1, gb9.2.trans (by norm_num)⟩
  · exact ⟨gb10.1, gb10.2.trans (by norm_num)⟩
  · exact ⟨gb11.1, gb11.2.trans (by norm_num)⟩
  · exact ⟨gb12.1, gb12.2.trans (by norm_num)⟩
  · exact ⟨gb13.1, gb13.2.trans (by norm_num)⟩
  · exact ⟨gb14.1, gb14.2.trans (by norm_num)⟩
  · exact ⟨gb15.1, gb15.2.trans (by norm_num)⟩
  · exact ⟨gb16.1, gb16.2.trans (by norm_num)⟩
  · exact ⟨gb17.1, gb17.2.trans (by norm_num)⟩
  · exact ⟨gb18.1, gb18.2.trans (by norm_num)⟩
  · exact ⟨gb19.1, gb19.2.trans (by norm_num)⟩

theorem gam_small_20 (j : ℕ) (h1 : 20 ≤ j) (h2 : j < 40) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb20.1, gb20.2.trans (by norm_num)⟩
  · exact ⟨gb21.1, gb21.2.trans (by norm_num)⟩
  · exact ⟨gb22.1, gb22.2.trans (by norm_num)⟩
  · exact ⟨gb23.1, gb23.2.trans (by norm_num)⟩
  · exact ⟨gb24.1, gb24.2.trans (by norm_num)⟩
  · exact ⟨gb25.1, gb25.2.trans (by norm_num)⟩
  · exact ⟨gb26.1, gb26.2.trans (by norm_num)⟩
  · exact ⟨gb27.1, gb27.2.trans (by norm_num)⟩
  · exact ⟨gb28.1, gb28.2.trans (by norm_num)⟩
  · exact ⟨gb29.1, gb29.2.trans (by norm_num)⟩
  · exact ⟨gb30.1, gb30.2.trans (by norm_num)⟩
  · exact ⟨gb31.1, gb31.2.trans (by norm_num)⟩
  · exact ⟨gb32.1, gb32.2.trans (by norm_num)⟩
  · exact ⟨gb33.1, gb33.2.trans (by norm_num)⟩
  · exact ⟨gb34.1, gb34.2.trans (by norm_num)⟩
  · exact ⟨gb35.1, gb35.2.trans (by norm_num)⟩
  · exact ⟨gb36.1, gb36.2.trans (by norm_num)⟩
  · exact ⟨gb37.1, gb37.2.trans (by norm_num)⟩
  · exact ⟨gb38.1, gb38.2.trans (by norm_num)⟩
  · exact ⟨gb39.1, gb39.2.trans (by norm_num)⟩

theorem gam_small_40 (j : ℕ) (h1 : 40 ≤ j) (h2 : j < 50) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb40.1, gb40.2.trans (by norm_num)⟩
  · exact ⟨gb41.1, gb41.2.trans (by norm_num)⟩
  · exact ⟨gb42.1, gb42.2.trans (by norm_num)⟩
  · exact ⟨gb43.1, gb43.2.trans (by norm_num)⟩
  · exact ⟨gb44.1, gb44.2.trans (by norm_num)⟩
  · exact ⟨gb45.1, gb45.2.trans (by norm_num)⟩
  · exact ⟨gb46.1, gb46.2.trans (by norm_num)⟩
  · exact ⟨gb47.1, gb47.2.trans (by norm_num)⟩
  · exact ⟨gb48.1, gb48.2.trans (by norm_num)⟩
  · exact ⟨gb49.1, gb49.2.trans (by norm_num)⟩

theorem gam_small : (∀ j, j ≤ 49 → 0 ≤ gam j ∧ gam j ≤ 1 / 25) ∧
    (0 ≤ gam 49 ∧ gam 49 ≤ 2 / 183) := by
  refine ⟨fun j hj => ?_, gb49.1, gb49.2.trans (by norm_num)⟩
  by_cases h0 : j < 20
  · exact gam_small_0 j (by omega) h0
  by_cases h20 : j < 40
  · exact gam_small_20 j (by omega) h20
  exact gam_small_40 j (by omega) (by omega)

/-- The envelope `γ_m ≤ 2 / (m + 53)`: `c = 2` is forced by the asymptotics of the recursion and
`53` has a positive coefficient `8 a - 264 = 160` of `m³` (`EnvelopeConstant.lean`; the least
such integer is `34`, and `53` shortens the list of explicit bounds). -/
theorem envelope (j : ℕ) (hj : 49 ≤ j) :
    next 8 (34 + 2 * j) (2 / (85 + 2 * (j : ℝ))) ≤ 2 / (87 + 2 * (j : ℝ)) := by
  have hj' : (49 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨t, ht, hjt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (j : ℝ) = 49 + t := ⟨j - 49, by linarith, by ring⟩
  have h1 : 2 / (85 + 2 * (j : ℝ)) / (1 - 2 / (85 + 2 * (j : ℝ))) = 2 / (83 + 2 * (j : ℝ)) := by
    have h85 : (85 + 2 * (j : ℝ)) ≠ 0 := by linarith
    rw [show (1 : ℝ) - 2 / (85 + 2 * (j : ℝ)) = (83 + 2 * (j : ℝ)) / (85 + 2 * (j : ℝ)) by
      field_simp
      ring, div_div_div_cancel_right₀ h85]
  have hpos : (0 : ℝ) < (34 + 2 * (j : ℝ)) ^ 2 - 8 ^ 2 := by nlinarith
  rw [next, h1, div_le_div_iff₀ (by positivity) (by linarith), mul_div_assoc', div_add' _ _ _
    (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith), hjt]
  have e : 2 * ((34 + 2 * (49 + t)) ^ 2 - 8 ^ 2) ^ 2 * (83 + 2 * (49 + t)) -
      ((34 + 2 * (49 + t)) ^ 2 * (34 + 2 * (49 + t) - 2) ^ 2 * 2 +
        8 ^ 4 * (83 + 2 * (49 + t))) * (87 + 2 * (49 + t)) =
      6368640 + 6898048 * t + 185184 * t ^ 2 + 1280 * t ^ 3 := by
    ring
  have : 0 ≤ 6368640 + 6898048 * t + 185184 * t ^ 2 + 1280 * t ^ 3 := by positivity
  nlinarith

theorem gam_bound (j : ℕ) : 0 ≤ gam j ∧ gam j < 1 := by
  by_cases hj : j ≤ 49
  · obtain ⟨h1, h2⟩ := gam_small.1 j hj
    exact ⟨h1, by linarith⟩
  · have key : ∀ j : ℕ, 49 ≤ j → 0 ≤ gam j ∧ gam j ≤ 2 / (85 + 2 * (j : ℝ)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        obtain ⟨h1, h2⟩ := gam_small.2
        refine ⟨h1, h2.trans (le_of_eq ?_)⟩
        norm_num
      | succ j hj ih =>
        have hj' : (49 : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : 2 / (85 + 2 * (j : ℝ)) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        have := gam_step ih.1 ih.2 h1 (envelope j hj)
        refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
        push_cast
        congr 1
        ring
    obtain ⟨h1, h2⟩ := key j (by omega)
    refine ⟨h1, h2.trans_lt ?_⟩
    have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [div_lt_one (by linarith)]
    linarith

theorem R_chain [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f 8) (j : ℕ) : R χ f (32 + 2 * j) (gam j) (18 + j) := by
  induction j with
  | zero => exact R_32 hχ hf
  | succ j ih =>
    have h := R_succ hχ hf (m := 32 + 2 * (j + 1)) (by omega) (by omega) (gam_bound j).1
      (gam_bound j).2 (T := 18 + j) (by
        rw [show 32 + 2 * (j + 1) - 2 = 32 + 2 * j by omega]
        exact ih)
    have e : next ((8 : ℕ) : ℝ) ((32 + 2 * (j + 1) : ℕ) : ℝ) (gam j) = gam (j + 1) := by
      rw [gam]
      push_cast
      ring_nf
    rw [e] at h
    exact h

theorem U_six {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) (T : ℕ) :
    U χ f 6 T :=
  U_mono (Nat.zero_le T) (U_zero hχ hf (by norm_num))

theorem U_eight {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 8 7 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_8 hχ hf) (U_six hχ hf 6)

theorem U_ten {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 10 8 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_10 hχ hf) (U_eight hχ hf)

theorem U_twelve {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 12 9 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_12 hχ hf) (U_ten hχ hf)

theorem U_fourteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 14 10 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_14 hχ hf) (U_twelve hχ hf)

theorem U_sixteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 16 11 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_16 hχ hf) (U_fourteen hχ hf)

theorem U_eighteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 18 12 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_18 hχ hf) (U_sixteen hχ hf)

theorem U_twenty {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 20 13 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_20 hχ hf) (U_eighteen hχ hf)

theorem U_twentytwo {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 22 14 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_22 hχ hf) (U_twenty hχ hf)

theorem U_twentyfour {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 24 15 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_24 hχ hf) (U_twentytwo hχ hf)

theorem U_twentysix {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 26 16 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_26 hχ hf) (U_twentyfour hχ hf)

theorem U_twentyeight {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 28 17 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_28 hχ hf) (U_twentysix hχ hf)

theorem U_thirty {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) :
    U χ f 30 18 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_30 hχ hf) (U_twentyeight hχ hf)

theorem U_chain {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) (j : ℕ) :
    U χ f (32 + 2 * j) (19 + j) := by
  classical
  induction j with
  | zero => exact U_succ hχ (by norm_num) (by norm_num) (R_32 hχ hf) (U_thirty hχ hf)
  | succ j ih =>
    have h := U_succ hχ (m := 32 + 2 * (j + 1)) (by omega) (gam_bound (j + 1)).2.le
      (T := 18 + (j + 1)) (by
        exact R_chain hχ hf (j + 1)) (by
        rw [show 32 + 2 * (j + 1) - 2 = 32 + 2 * j by omega]
        rw [show 18 + (j + 1) = 19 + j by omega]
        exact ih)
    rwa [show 18 + (j + 1) + 1 = 19 + (j + 1) by omega] at h

/-- The main routine on `2 p ≥ 8` variables needs `p + 3` queries. -/
theorem U_even {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 8) (p : ℕ)
    (hp : 4 ≤ p) : U χ f (2 * p) (p + 3) := by
  by_cases h4 : p = 4
  · subst h4; exact U_eight hχ hf
  by_cases h5 : p = 5
  · subst h5; exact U_ten hχ hf
  by_cases h6 : p = 6
  · subst h6; exact U_twelve hχ hf
  by_cases h7 : p = 7
  · subst h7; exact U_fourteen hχ hf
  by_cases h8 : p = 8
  · subst h8; exact U_sixteen hχ hf
  by_cases h9 : p = 9
  · subst h9; exact U_eighteen hχ hf
  by_cases h10 : p = 10
  · subst h10; exact U_twenty hχ hf
  by_cases h11 : p = 11
  · subst h11; exact U_twentytwo hχ hf
  by_cases h12 : p = 12
  · subst h12; exact U_twentyfour hχ hf
  by_cases h13 : p = 13
  · subst h13; exact U_twentysix hχ hf
  by_cases h14 : p = 14
  · subst h14; exact U_twentyeight hχ hf
  by_cases h15 : p = 15
  · subst h15; exact U_thirty hχ hf
  obtain ⟨j, rfl⟩ : ∃ j, p = 16 + j := ⟨p - 16, by omega⟩
  have := U_chain hχ hf j
  rwa [show 32 + 2 * j = 2 * (16 + j) by ring, show 19 + j = 16 + j + 3 by omega] at this

end ExactUnbalanceEight
