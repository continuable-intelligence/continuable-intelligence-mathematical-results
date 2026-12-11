import ExactUnbalanceSeven.Base7
import ExactUnbalanceSeven.Base9
import ExactUnbalanceSeven.Base11
import ExactUnbalanceSeven.Base13
import ExactUnbalanceSeven.Base15
import ExactUnbalanceSeven.Base17
import ExactUnbalanceSeven.Base19
import ExactUnbalanceSeven.Base21
import ExactUnbalanceSeven.Base23
import ExactUnbalanceSeven.Base25

/-! # The infinite chain of subroutines for `d = 7` -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

variable {X ι : Type} [Fintype ι]

/-- The constants of the subroutines on `25 + 2 j` variables. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 1 / 400
  | j + 1 => next 7 (27 + 2 * j) (gam j)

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
    (hc : next 7 (27 + 2 * j) b ≤ c) : 0 ≤ gam (j + 1) ∧ gam (j + 1) ≤ c :=
  ⟨next_nonneg _ _ h0 (h.trans_lt hb), (next_mono _ _ h hb).trans hc⟩

/-! ### Explicit upper bounds up to `25 + 2 · 74 = 173` variables

The first size from which the envelope `2 / (m + 32)` holds and its step polynomial has nonnegative
coefficients; the bounds are the values of the recursion rounded up to multiples of `10⁻⁹`. -/

theorem gb0 : 0 ≤ gam 0 ∧ gam 0 ≤ 1 / 400 := ⟨by norm_num [gam], le_of_eq (by norm_num [gam])⟩

theorem gb1 : 0 ≤ gam 1 ∧ gam 1 ≤ 7662019 / 1000000000 :=
  gam_step gb0.1 gb0.2 (by norm_num) (by norm_num [next])

theorem gb2 : 0 ≤ gam 2 ∧ gam 2 ≤ 11374429 / 1000000000 :=
  gam_step gb1.1 gb1.2 (by norm_num) (by norm_num [next])

theorem gb3 : 0 ≤ gam 3 ∧ gam 3 ≤ 14066337 / 1000000000 :=
  gam_step gb2.1 gb2.2 (by norm_num) (by norm_num [next])

theorem gb4 : 0 ≤ gam 4 ∧ gam 4 ≤ 1001517 / 62500000 :=
  gam_step gb3.1 gb3.2 (by norm_num) (by norm_num [next])

theorem gb5 : 0 ≤ gam 5 ∧ gam 5 ≤ 436123 / 25000000 :=
  gam_step gb4.1 gb4.2 (by norm_num) (by norm_num [next])

theorem gb6 : 0 ≤ gam 6 ∧ gam 6 ≤ 18466477 / 1000000000 :=
  gam_step gb5.1 gb5.2 (by norm_num) (by norm_num [next])

theorem gb7 : 0 ≤ gam 7 ∧ gam 7 ≤ 19187991 / 1000000000 :=
  gam_step gb6.1 gb6.2 (by norm_num) (by norm_num [next])

theorem gb8 : 0 ≤ gam 8 ∧ gam 8 ≤ 9840839 / 500000000 :=
  gam_step gb7.1 gb7.2 (by norm_num) (by norm_num [next])

theorem gb9 : 0 ≤ gam 9 ∧ gam 9 ≤ 1250061 / 62500000 :=
  gam_step gb8.1 gb8.2 (by norm_num) (by norm_num [next])

theorem gb10 : 0 ≤ gam 10 ∧ gam 10 ≤ 10092973 / 500000000 :=
  gam_step gb9.1 gb9.2 (by norm_num) (by norm_num [next])

theorem gb11 : 0 ≤ gam 11 ∧ gam 11 ≤ 5066741 / 250000000 :=
  gam_step gb10.1 gb10.2 (by norm_num) (by norm_num [next])

theorem gb12 : 0 ≤ gam 12 ∧ gam 12 ≤ 5066823 / 250000000 :=
  gam_step gb11.1 gb11.2 (by norm_num) (by norm_num [next])

theorem gb13 : 0 ≤ gam 13 ∧ gam 13 ≤ 10102451 / 500000000 :=
  gam_step gb12.1 gb12.2 (by norm_num) (by norm_num [next])

theorem gb14 : 0 ≤ gam 14 ∧ gam 14 ≤ 10046893 / 500000000 :=
  gam_step gb13.1 gb13.2 (by norm_num) (by norm_num [next])

theorem gb15 : 0 ≤ gam 15 ∧ gam 15 ≤ 19944911 / 1000000000 :=
  gam_step gb14.1 gb14.2 (by norm_num) (by norm_num [next])

theorem gb16 : 0 ≤ gam 16 ∧ gam 16 ≤ 4941731 / 250000000 :=
  gam_step gb15.1 gb15.2 (by norm_num) (by norm_num [next])

theorem gb17 : 0 ≤ gam 17 ∧ gam 17 ≤ 9783339 / 500000000 :=
  gam_step gb16.1 gb16.2 (by norm_num) (by norm_num [next])

theorem gb18 : 0 ≤ gam 18 ∧ gam 18 ≤ 9674813 / 500000000 :=
  gam_step gb17.1 gb17.2 (by norm_num) (by norm_num [next])

theorem gb19 : 0 ≤ gam 19 ∧ gam 19 ≤ 9560061 / 500000000 :=
  gam_step gb18.1 gb18.2 (by norm_num) (by norm_num [next])

theorem gb20 : 0 ≤ gam 20 ∧ gam 20 ≤ 9440827 / 500000000 :=
  gam_step gb19.1 gb19.2 (by norm_num) (by norm_num [next])

theorem gb21 : 0 ≤ gam 21 ∧ gam 21 ≤ 18637021 / 1000000000 :=
  gam_step gb20.1 gb20.2 (by norm_num) (by norm_num [next])

theorem gb22 : 0 ≤ gam 22 ∧ gam 22 ≤ 1838847 / 100000000 :=
  gam_step gb21.1 gb21.2 (by norm_num) (by norm_num [next])

theorem gb23 : 0 ≤ gam 23 ∧ gam 23 ≤ 1133613 / 62500000 :=
  gam_step gb22.1 gb22.2 (by norm_num) (by norm_num [next])

theorem gb24 : 0 ≤ gam 24 ∧ gam 24 ≤ 17886487 / 1000000000 :=
  gam_step gb23.1 gb23.2 (by norm_num) (by norm_num [next])

theorem gb25 : 0 ≤ gam 25 ∧ gam 25 ≤ 1763567 / 100000000 :=
  gam_step gb24.1 gb24.2 (by norm_num) (by norm_num [next])

theorem gb26 : 0 ≤ gam 26 ∧ gam 26 ≤ 17386287 / 1000000000 :=
  gam_step gb25.1 gb25.2 (by norm_num) (by norm_num [next])

theorem gb27 : 0 ≤ gam 27 ∧ gam 27 ≤ 428477 / 25000000 :=
  gam_step gb26.1 gb26.2 (by norm_num) (by norm_num [next])

theorem gb28 : 0 ≤ gam 28 ∧ gam 28 ≤ 8447317 / 500000000 :=
  gam_step gb27.1 gb27.2 (by norm_num) (by norm_num [next])

theorem gb29 : 0 ≤ gam 29 ∧ gam 29 ≤ 16653409 / 1000000000 :=
  gam_step gb28.1 gb28.2 (by norm_num) (by norm_num [next])

theorem gb30 : 0 ≤ gam 30 ∧ gam 30 ≤ 16415761 / 1000000000 :=
  gam_step gb29.1 gb29.2 (by norm_num) (by norm_num [next])

theorem gb31 : 0 ≤ gam 31 ∧ gam 31 ≤ 404549 / 25000000 :=
  gam_step gb30.1 gb30.2 (by norm_num) (by norm_num [next])

theorem gb32 : 0 ≤ gam 32 ∧ gam 32 ≤ 15952209 / 1000000000 :=
  gam_step gb31.1 gb31.2 (by norm_num) (by norm_num [next])

theorem gb33 : 0 ≤ gam 33 ∧ gam 33 ≤ 15726651 / 1000000000 :=
  gam_step gb32.1 gb32.2 (by norm_num) (by norm_num [next])

theorem gb34 : 0 ≤ gam 34 ∧ gam 34 ≤ 3101077 / 200000000 :=
  gam_step gb33.1 gb33.2 (by norm_num) (by norm_num [next])

theorem gb35 : 0 ≤ gam 35 ∧ gam 35 ≤ 15288469 / 1000000000 :=
  gam_step gb34.1 gb34.2 (by norm_num) (by norm_num [next])

theorem gb36 : 0 ≤ gam 36 ∧ gam 36 ≤ 3768983 / 250000000 :=
  gam_step gb35.1 gb35.2 (by norm_num) (by norm_num [next])

theorem gb37 : 0 ≤ gam 37 ∧ gam 37 ≤ 232309 / 15625000 :=
  gam_step gb36.1 gb36.2 (by norm_num) (by norm_num [next])

theorem gb38 : 0 ≤ gam 38 ∧ gam 38 ≤ 7331991 / 500000000 :=
  gam_step gb37.1 gb37.2 (by norm_num) (by norm_num [next])

theorem gb39 : 0 ≤ gam 39 ∧ gam 39 ≤ 2892903 / 200000000 :=
  gam_step gb38.1 gb38.2 (by norm_num) (by norm_num [next])

theorem gb40 : 0 ≤ gam 40 ∧ gam 40 ≤ 14269327 / 1000000000 :=
  gam_step gb39.1 gb39.2 (by norm_num) (by norm_num [next])

theorem gb41 : 0 ≤ gam 41 ∧ gam 41 ≤ 14078357 / 1000000000 :=
  gam_step gb40.1 gb40.2 (by norm_num) (by norm_num [next])

theorem gb42 : 0 ≤ gam 42 ∧ gam 42 ≤ 6945769 / 500000000 :=
  gam_step gb41.1 gb41.2 (by norm_num) (by norm_num [next])

theorem gb43 : 0 ≤ gam 43 ∧ gam 43 ≤ 2741759 / 200000000 :=
  gam_step gb42.1 gb42.2 (by norm_num) (by norm_num [next])

theorem gb44 : 0 ≤ gam 44 ∧ gam 44 ≤ 211407 / 15625000 :=
  gam_step gb43.1 gb43.2 (by norm_num) (by norm_num [next])

theorem gb45 : 0 ≤ gam 45 ∧ gam 45 ≤ 6677607 / 500000000 :=
  gam_step gb44.1 gb44.2 (by norm_num) (by norm_num [next])

theorem gb46 : 0 ≤ gam 46 ∧ gam 46 ≤ 13184207 / 1000000000 :=
  gam_step gb45.1 gb45.2 (by norm_num) (by norm_num [next])

theorem gb47 : 0 ≤ gam 47 ∧ gam 47 ≤ 13016939 / 1000000000 :=
  gam_step gb46.1 gb46.2 (by norm_num) (by norm_num [next])

theorem gb48 : 0 ≤ gam 48 ∧ gam 48 ≤ 6426661 / 500000000 :=
  gam_step gb47.1 gb47.2 (by norm_num) (by norm_num [next])

theorem gb49 : 0 ≤ gam 49 ∧ gam 49 ≤ 6346633 / 500000000 :=
  gam_step gb48.1 gb48.2 (by norm_num) (by norm_num [next])

theorem gb50 : 0 ≤ gam 50 ∧ gam 50 ≤ 12536683 / 1000000000 :=
  gam_step gb49.1 gb49.2 (by norm_num) (by norm_num [next])

theorem gb51 : 0 ≤ gam 51 ∧ gam 51 ≤ 3095871 / 250000000 :=
  gam_step gb50.1 gb50.2 (by norm_num) (by norm_num [next])

theorem gb52 : 0 ≤ gam 52 ∧ gam 52 ≤ 6116791 / 500000000 :=
  gam_step gb51.1 gb51.2 (by norm_num) (by norm_num [next])

theorem gb53 : 0 ≤ gam 53 ∧ gam 53 ≤ 1208689 / 100000000 :=
  gam_step gb52.1 gb52.2 (by norm_num) (by norm_num [next])

theorem gb54 : 0 ≤ gam 54 ∧ gam 54 ≤ 2985831 / 250000000 :=
  gam_step gb53.1 gb53.2 (by norm_num) (by norm_num [next])

theorem gb55 : 0 ≤ gam 55 ∧ gam 55 ≤ 11802801 / 1000000000 :=
  gam_step gb54.1 gb54.2 (by norm_num) (by norm_num [next])

theorem gb56 : 0 ≤ gam 56 ∧ gam 56 ≤ 5832619 / 500000000 :=
  gam_step gb55.1 gb55.2 (by norm_num) (by norm_num [next])

theorem gb57 : 0 ≤ gam 57 ∧ gam 57 ≤ 2882639 / 250000000 :=
  gam_step gb56.1 gb56.2 (by norm_num) (by norm_num [next])

theorem gb58 : 0 ≤ gam 58 ∧ gam 58 ≤ 5699339 / 500000000 :=
  gam_step gb57.1 gb57.2 (by norm_num) (by norm_num [next])

theorem gb59 : 0 ≤ gam 59 ∧ gam 59 ≤ 11269527 / 1000000000 :=
  gam_step gb58.1 gb58.2 (by norm_num) (by norm_num [next])

theorem gb60 : 0 ≤ gam 60 ∧ gam 60 ≤ 11143029 / 1000000000 :=
  gam_step gb59.1 gb59.2 (by norm_num) (by norm_num [next])

theorem gb61 : 0 ≤ gam 61 ∧ gam 61 ≤ 1377389 / 125000000 :=
  gam_step gb60.1 gb60.2 (by norm_num) (by norm_num [next])

theorem gb62 : 0 ≤ gam 62 ∧ gam 62 ≤ 5448853 / 500000000 :=
  gam_step gb61.1 gb61.2 (by norm_num) (by norm_num [next])

theorem gb63 : 0 ≤ gam 63 ∧ gam 63 ≤ 5389371 / 500000000 :=
  gam_step gb62.1 gb62.2 (by norm_num) (by norm_num [next])

theorem gb64 : 0 ≤ gam 64 ∧ gam 64 ≤ 2132431 / 200000000 :=
  gam_step gb63.1 gb63.2 (by norm_num) (by norm_num [next])

theorem gb65 : 0 ≤ gam 65 ∧ gam 65 ≤ 263697 / 25000000 :=
  gam_step gb64.1 gb64.2 (by norm_num) (by norm_num [next])

theorem gb66 : 0 ≤ gam 66 ∧ gam 66 ≤ 2087171 / 200000000 :=
  gam_step gb65.1 gb65.2 (by norm_num) (by norm_num [next])

theorem gb67 : 0 ≤ gam 67 ∧ gam 67 ≤ 516301 / 50000000 :=
  gam_step gb66.1 gb66.2 (by norm_num) (by norm_num [next])

theorem gb68 : 0 ≤ gam 68 ∧ gam 68 ≤ 2043663 / 200000000 :=
  gam_step gb67.1 gb67.2 (by norm_num) (by norm_num [next])

theorem gb69 : 0 ≤ gam 69 ∧ gam 69 ≤ 2528171 / 250000000 :=
  gam_step gb68.1 gb68.2 (by norm_num) (by norm_num [next])

theorem gb70 : 0 ≤ gam 70 ∧ gam 70 ≤ 625567 / 62500000 :=
  gam_step gb69.1 gb69.2 (by norm_num) (by norm_num [next])

theorem gb71 : 0 ≤ gam 71 ∧ gam 71 ≤ 396297 / 40000000 :=
  gam_step gb70.1 gb70.2 (by norm_num) (by norm_num [next])

theorem gb72 : 0 ≤ gam 72 ∧ gam 72 ≤ 2451923 / 250000000 :=
  gam_step gb71.1 gb71.2 (by norm_num) (by norm_num [next])

theorem gb73 : 0 ≤ gam 73 ∧ gam 73 ≤ 4854911 / 500000000 :=
  gam_step gb72.1 gb72.2 (by norm_num) (by norm_num [next])

theorem gb74 : 0 ≤ gam 74 ∧ gam 74 ≤ 4806883 / 500000000 :=
  gam_step gb73.1 gb73.2 (by norm_num) (by norm_num [next])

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

theorem gam_small_40 (j : ℕ) (h1 : 40 ≤ j) (h2 : j < 60) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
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
  · exact ⟨gb50.1, gb50.2.trans (by norm_num)⟩
  · exact ⟨gb51.1, gb51.2.trans (by norm_num)⟩
  · exact ⟨gb52.1, gb52.2.trans (by norm_num)⟩
  · exact ⟨gb53.1, gb53.2.trans (by norm_num)⟩
  · exact ⟨gb54.1, gb54.2.trans (by norm_num)⟩
  · exact ⟨gb55.1, gb55.2.trans (by norm_num)⟩
  · exact ⟨gb56.1, gb56.2.trans (by norm_num)⟩
  · exact ⟨gb57.1, gb57.2.trans (by norm_num)⟩
  · exact ⟨gb58.1, gb58.2.trans (by norm_num)⟩
  · exact ⟨gb59.1, gb59.2.trans (by norm_num)⟩

theorem gam_small_60 (j : ℕ) (h1 : 60 ≤ j) (h2 : j < 75) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb60.1, gb60.2.trans (by norm_num)⟩
  · exact ⟨gb61.1, gb61.2.trans (by norm_num)⟩
  · exact ⟨gb62.1, gb62.2.trans (by norm_num)⟩
  · exact ⟨gb63.1, gb63.2.trans (by norm_num)⟩
  · exact ⟨gb64.1, gb64.2.trans (by norm_num)⟩
  · exact ⟨gb65.1, gb65.2.trans (by norm_num)⟩
  · exact ⟨gb66.1, gb66.2.trans (by norm_num)⟩
  · exact ⟨gb67.1, gb67.2.trans (by norm_num)⟩
  · exact ⟨gb68.1, gb68.2.trans (by norm_num)⟩
  · exact ⟨gb69.1, gb69.2.trans (by norm_num)⟩
  · exact ⟨gb70.1, gb70.2.trans (by norm_num)⟩
  · exact ⟨gb71.1, gb71.2.trans (by norm_num)⟩
  · exact ⟨gb72.1, gb72.2.trans (by norm_num)⟩
  · exact ⟨gb73.1, gb73.2.trans (by norm_num)⟩
  · exact ⟨gb74.1, gb74.2.trans (by norm_num)⟩

theorem gam_small : (∀ j, j ≤ 74 → 0 ≤ gam j ∧ gam j ≤ 1 / 25) ∧
    (0 ≤ gam 74 ∧ gam 74 ≤ 2 / 205) := by
  refine ⟨fun j hj => ?_, gb74.1, gb74.2.trans (by norm_num)⟩
  by_cases h0 : j < 20
  · exact gam_small_0 j (by omega) h0
  by_cases h20 : j < 40
  · exact gam_small_20 j (by omega) h20
  by_cases h40 : j < 60
  · exact gam_small_40 j (by omega) h40
  exact gam_small_60 j (by omega) (by omega)

/-- The envelope `γ_m ≤ 2 / (m + 32)`: `c = 2` is forced by the asymptotics of the recursion and
`32` has a positive coefficient `8 a - 204 = 52` of `m³` (`EnvelopeConstant.lean`; the least
such integer is `26`, and `32` shortens the list of explicit bounds). -/
theorem envelope (j : ℕ) (hj : 74 ≤ j) :
    next 7 (27 + 2 * j) (2 / (57 + 2 * (j : ℝ))) ≤ 2 / (59 + 2 * (j : ℝ)) := by
  have hj' : (74 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨t, ht, hjt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (j : ℝ) = 74 + t := ⟨j - 74, by linarith, by ring⟩
  have h1 : 2 / (57 + 2 * (j : ℝ)) / (1 - 2 / (57 + 2 * (j : ℝ))) = 2 / (55 + 2 * (j : ℝ)) := by
    have h57 : (57 + 2 * (j : ℝ)) ≠ 0 := by linarith
    rw [show (1 : ℝ) - 2 / (57 + 2 * (j : ℝ)) = (55 + 2 * (j : ℝ)) / (57 + 2 * (j : ℝ)) by
      field_simp
      ring, div_div_div_cancel_right₀ h57]
  have hpos : (0 : ℝ) < (27 + 2 * (j : ℝ)) ^ 2 - 7 ^ 2 := by nlinarith
  rw [next, h1, div_le_div_iff₀ (by positivity) (by linarith), mul_div_assoc', div_add' _ _ _
    (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith), hjt]
  have e : 2 * ((27 + 2 * (74 + t)) ^ 2 - 7 ^ 2) ^ 2 * (55 + 2 * (74 + t)) -
      ((27 + 2 * (74 + t)) ^ 2 * (27 + 2 * (74 + t) - 2) ^ 2 * 2 +
        7 ^ 4 * (55 + 2 * (74 + t))) * (59 + 2 * (74 + t)) =
      2859885 + 3574984 * t + 76620 * t ^ 2 + 416 * t ^ 3 := by
    ring
  have : 0 ≤ 2859885 + 3574984 * t + 76620 * t ^ 2 + 416 * t ^ 3 := by positivity
  nlinarith

theorem gam_bound (j : ℕ) : 0 ≤ gam j ∧ gam j < 1 := by
  by_cases hj : j ≤ 74
  · obtain ⟨h1, h2⟩ := gam_small.1 j hj
    exact ⟨h1, by linarith⟩
  · have key : ∀ j : ℕ, 74 ≤ j → 0 ≤ gam j ∧ gam j ≤ 2 / (57 + 2 * (j : ℝ)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        obtain ⟨h1, h2⟩ := gam_small.2
        refine ⟨h1, h2.trans (le_of_eq ?_)⟩
        norm_num
      | succ j hj ih =>
        have hj' : (74 : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : 2 / (57 + 2 * (j : ℝ)) < 1 := by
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
    (hf : IsUnb χ f 7) (j : ℕ) : R χ f (25 + 2 * j) (gam j) (14 + j) := by
  induction j with
  | zero => exact R_25 hχ hf
  | succ j ih =>
    have h := R_succ hχ hf (m := 25 + 2 * (j + 1)) (by omega) (by omega) (gam_bound j).1
      (gam_bound j).2 (T := 14 + j) (by
        rw [show 25 + 2 * (j + 1) - 2 = 25 + 2 * j by omega]
        exact ih)
    have e : next ((7 : ℕ) : ℝ) ((25 + 2 * (j + 1) : ℕ) : ℝ) (gam j) = gam (j + 1) := by
      rw [gam]
      push_cast
      ring_nf
    rw [e] at h
    exact h

theorem U_five {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) (T : ℕ) :
    U χ f 5 T :=
  U_mono (Nat.zero_le T) (U_zero hχ hf (by norm_num))

theorem U_seven {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 7 6 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_7 hχ hf) (U_five hχ hf 5)

theorem U_nine {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 9 7 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_9 hχ hf) (U_seven hχ hf)

theorem U_eleven {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 11 8 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_11 hχ hf) (U_nine hχ hf)

theorem U_thirteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 13 9 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_13 hχ hf) (U_eleven hχ hf)

theorem U_fifteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 15 10 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_15 hχ hf) (U_thirteen hχ hf)

theorem U_seventeen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 17 11 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_17 hχ hf) (U_fifteen hχ hf)

theorem U_nineteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 19 12 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_19 hχ hf) (U_seventeen hχ hf)

theorem U_twentyone {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 21 13 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_21 hχ hf) (U_nineteen hχ hf)

theorem U_twentythree {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) :
    U χ f 23 14 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_23 hχ hf) (U_twentyone hχ hf)

theorem U_chain {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) (j : ℕ) :
    U χ f (25 + 2 * j) (15 + j) := by
  classical
  induction j with
  | zero => exact U_succ hχ (by norm_num) (by norm_num) (R_25 hχ hf) (U_twentythree hχ hf)
  | succ j ih =>
    have h := U_succ hχ (m := 25 + 2 * (j + 1)) (by omega) (gam_bound (j + 1)).2.le
      (T := 14 + (j + 1)) (by
        exact R_chain hχ hf (j + 1)) (by
        rw [show 25 + 2 * (j + 1) - 2 = 25 + 2 * j by omega]
        rw [show 14 + (j + 1) = 15 + j by omega]
        exact ih)
    rwa [show 14 + (j + 1) + 1 = 15 + (j + 1) by omega] at h

/-- The main routine on `2 p + 1 ≥ 7` variables needs `p + 3` queries. -/
theorem U_odd {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 7) (p : ℕ)
    (hp : 3 ≤ p) : U χ f (2 * p + 1) (p + 3) := by
  by_cases h3 : p = 3
  · subst h3; exact U_seven hχ hf
  by_cases h4 : p = 4
  · subst h4; exact U_nine hχ hf
  by_cases h5 : p = 5
  · subst h5; exact U_eleven hχ hf
  by_cases h6 : p = 6
  · subst h6; exact U_thirteen hχ hf
  by_cases h7 : p = 7
  · subst h7; exact U_fifteen hχ hf
  by_cases h8 : p = 8
  · subst h8; exact U_seventeen hχ hf
  by_cases h9 : p = 9
  · subst h9; exact U_nineteen hχ hf
  by_cases h10 : p = 10
  · subst h10; exact U_twentyone hχ hf
  by_cases h11 : p = 11
  · subst h11; exact U_twentythree hχ hf
  obtain ⟨j, rfl⟩ : ∃ j, p = 12 + j := ⟨p - 12, by omega⟩
  have := U_chain hχ hf j
  rwa [show 25 + 2 * j = 2 * (12 + j) + 1 by ring, show 15 + j = 12 + j + 3 by omega] at this

end ExactUnbalanceSeven
