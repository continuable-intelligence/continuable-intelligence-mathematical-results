import ExactUnbalanceSix.Base6
import ExactUnbalanceSix.Base8
import ExactUnbalanceSix.Base10
import ExactUnbalanceSix.Base12
import ExactUnbalanceSix.Base14
import ExactUnbalanceSix.Base16
import ExactUnbalanceSix.Base18

/-! # The infinite chain of subroutines for `d = 6` -/

set_option autoImplicit false

namespace ExactUnbalanceSix

variable {X ι : Type} [Fintype ι]

/-- The constants of the subroutines on `18 + 2 j` variables. -/
noncomputable def gam : ℕ → ℝ
  | 0 => 1 / 500
  | j + 1 => next 6 (20 + 2 * j) (gam j)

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
    (hc : next 6 (20 + 2 * j) b ≤ c) : 0 ≤ gam (j + 1) ∧ gam (j + 1) ≤ c :=
  ⟨next_nonneg _ _ h0 (h.trans_lt hb), (next_mono _ _ h hb).trans hc⟩

/-! ### Explicit upper bounds up to `18 + 2 · 231 = 480` variables

The first size from which the envelope `2 / (m + 20)` holds and its step polynomial has nonnegative
coefficients; the bounds are the values of the recursion rounded up to multiples of `10⁻⁹`. -/

theorem gb0 : 0 ≤ gam 0 ∧ gam 0 ≤ 1 / 500 := ⟨by norm_num [gam], le_of_eq (by norm_num [gam])⟩

theorem gb1 : 0 ≤ gam 1 ∧ gam 1 ≤ 5870817 / 500000000 :=
  gam_step gb0.1 gb0.2 (by norm_num) (by norm_num [next])

theorem gb2 : 0 ≤ gam 2 ∧ gam 2 ≤ 17917871 / 1000000000 :=
  gam_step gb1.1 gb1.2 (by norm_num) (by norm_num [next])

theorem gb3 : 0 ≤ gam 3 ∧ gam 3 ≤ 10943677 / 500000000 :=
  gam_step gb2.1 gb2.2 (by norm_num) (by norm_num [next])

theorem gb4 : 0 ≤ gam 4 ∧ gam 4 ≤ 12218161 / 500000000 :=
  gam_step gb3.1 gb3.2 (by norm_num) (by norm_num [next])

theorem gb5 : 0 ≤ gam 5 ∧ gam 5 ≤ 26043171 / 1000000000 :=
  gam_step gb4.1 gb4.2 (by norm_num) (by norm_num [next])

theorem gb6 : 0 ≤ gam 6 ∧ gam 6 ≤ 27010767 / 1000000000 :=
  gam_step gb5.1 gb5.2 (by norm_num) (by norm_num [next])

theorem gb7 : 0 ≤ gam 7 ∧ gam 7 ≤ 3442137 / 125000000 :=
  gam_step gb6.1 gb6.2 (by norm_num) (by norm_num [next])

theorem gb8 : 0 ≤ gam 8 ∧ gam 8 ≤ 27755033 / 1000000000 :=
  gam_step gb7.1 gb7.2 (by norm_num) (by norm_num [next])

theorem gb9 : 0 ≤ gam 9 ∧ gam 9 ≤ 27755719 / 1000000000 :=
  gam_step gb8.1 gb8.2 (by norm_num) (by norm_num [next])

theorem gb10 : 0 ≤ gam 10 ∧ gam 10 ≤ 13801407 / 500000000 :=
  gam_step gb9.1 gb9.2 (by norm_num) (by norm_num [next])

theorem gb11 : 0 ≤ gam 11 ∧ gam 11 ≤ 13670731 / 500000000 :=
  gam_step gb10.1 gb10.2 (by norm_num) (by norm_num [next])

theorem gb12 : 0 ≤ gam 12 ∧ gam 12 ≤ 27004081 / 1000000000 :=
  gam_step gb11.1 gb11.2 (by norm_num) (by norm_num [next])

theorem gb13 : 0 ≤ gam 13 ∧ gam 13 ≤ 2661419 / 100000000 :=
  gam_step gb12.1 gb12.2 (by norm_num) (by norm_num [next])

theorem gb14 : 0 ≤ gam 14 ∧ gam 14 ≤ 26188993 / 1000000000 :=
  gam_step gb13.1 gb13.2 (by norm_num) (by norm_num [next])

theorem gb15 : 0 ≤ gam 15 ∧ gam 15 ≤ 514823 / 20000000 :=
  gam_step gb14.1 gb14.2 (by norm_num) (by norm_num [next])

theorem gb16 : 0 ≤ gam 16 ∧ gam 16 ≤ 1264001 / 50000000 :=
  gam_step gb15.1 gb15.2 (by norm_num) (by norm_num [next])

theorem gb17 : 0 ≤ gam 17 ∧ gam 17 ≤ 6203133 / 250000000 :=
  gam_step gb16.1 gb16.2 (by norm_num) (by norm_num [next])

theorem gb18 : 0 ≤ gam 18 ∧ gam 18 ≤ 24343819 / 1000000000 :=
  gam_step gb17.1 gb17.2 (by norm_num) (by norm_num [next])

theorem gb19 : 0 ≤ gam 19 ∧ gam 19 ≤ 23877669 / 1000000000 :=
  gam_step gb18.1 gb18.2 (by norm_num) (by norm_num [next])

theorem gb20 : 0 ≤ gam 20 ∧ gam 20 ≤ 11708431 / 500000000 :=
  gam_step gb19.1 gb19.2 (by norm_num) (by norm_num [next])

theorem gb21 : 0 ≤ gam 21 ∧ gam 21 ≤ 11481709 / 500000000 :=
  gam_step gb20.1 gb20.2 (by norm_num) (by norm_num [next])

theorem gb22 : 0 ≤ gam 22 ∧ gam 22 ≤ 22518777 / 1000000000 :=
  gam_step gb21.1 gb21.2 (by norm_num) (by norm_num [next])

theorem gb23 : 0 ≤ gam 23 ∧ gam 23 ≤ 22083941 / 1000000000 :=
  gam_step gb22.1 gb22.2 (by norm_num) (by norm_num [next])

theorem gb24 : 0 ≤ gam 24 ∧ gam 24 ≤ 10829789 / 500000000 :=
  gam_step gb23.1 gb23.2 (by norm_num) (by norm_num [next])

theorem gb25 : 0 ≤ gam 25 ∧ gam 25 ≤ 21246101 / 1000000000 :=
  gam_step gb24.1 gb24.2 (by norm_num) (by norm_num [next])

theorem gb26 : 0 ≤ gam 26 ∧ gam 26 ≤ 1302733 / 62500000 :=
  gam_step gb25.1 gb25.2 (by norm_num) (by norm_num [next])

theorem gb27 : 0 ≤ gam 27 ∧ gam 27 ≤ 2045253 / 100000000 :=
  gam_step gb26.1 gb26.2 (by norm_num) (by norm_num [next])

theorem gb28 : 0 ≤ gam 28 ∧ gam 28 ≤ 20072467 / 1000000000 :=
  gam_step gb27.1 gb27.2 (by norm_num) (by norm_num [next])

theorem gb29 : 0 ≤ gam 29 ∧ gam 29 ≤ 2462927 / 125000000 :=
  gam_step gb28.1 gb28.2 (by norm_num) (by norm_num [next])

theorem gb30 : 0 ≤ gam 30 ∧ gam 30 ≤ 19345191 / 1000000000 :=
  gam_step gb29.1 gb29.2 (by norm_num) (by norm_num [next])

theorem gb31 : 0 ≤ gam 31 ∧ gam 31 ≤ 18997561 / 1000000000 :=
  gam_step gb30.1 gb30.2 (by norm_num) (by norm_num [next])

theorem gb32 : 0 ≤ gam 32 ∧ gam 32 ≤ 2332533 / 125000000 :=
  gam_step gb31.1 gb31.2 (by norm_num) (by norm_num [next])

theorem gb33 : 0 ≤ gam 33 ∧ gam 33 ≤ 3666603 / 200000000 :=
  gam_step gb32.1 gb32.2 (by norm_num) (by norm_num [next])

theorem gb34 : 0 ≤ gam 34 ∧ gam 34 ≤ 4503879 / 250000000 :=
  gam_step gb33.1 gb33.2 (by norm_num) (by norm_num [next])

theorem gb35 : 0 ≤ gam 35 ∧ gam 35 ≤ 17707459 / 1000000000 :=
  gam_step gb34.1 gb34.2 (by norm_num) (by norm_num [next])

theorem gb36 : 0 ≤ gam 36 ∧ gam 36 ≤ 3481707 / 200000000 :=
  gam_step gb35.1 gb35.2 (by norm_num) (by norm_num [next])

theorem gb37 : 0 ≤ gam 37 ∧ gam 37 ≤ 17118433 / 1000000000 :=
  gam_step gb36.1 gb36.2 (by norm_num) (by norm_num [next])

theorem gb38 : 0 ≤ gam 38 ∧ gam 38 ≤ 8418423 / 500000000 :=
  gam_step gb37.1 gb37.2 (by norm_num) (by norm_num [next])

theorem gb39 : 0 ≤ gam 39 ∧ gam 39 ≤ 1035217 / 62500000 :=
  gam_step gb38.1 gb38.2 (by norm_num) (by norm_num [next])

theorem gb40 : 0 ≤ gam 40 ∧ gam 40 ≤ 509313 / 31250000 :=
  gam_step gb39.1 gb39.2 (by norm_num) (by norm_num [next])

theorem gb41 : 0 ≤ gam 41 ∧ gam 41 ≤ 1604019 / 100000000 :=
  gam_step gb40.1 gb40.2 (by norm_num) (by norm_num [next])

theorem gb42 : 0 ≤ gam 42 ∧ gam 42 ≤ 7894857 / 500000000 :=
  gam_step gb41.1 gb41.2 (by norm_num) (by norm_num [next])

theorem gb43 : 0 ≤ gam 43 ∧ gam 43 ≤ 7773159 / 500000000 :=
  gam_step gb42.1 gb42.2 (by norm_num) (by norm_num [next])

theorem gb44 : 0 ≤ gam 44 ∧ gam 44 ≤ 765487 / 50000000 :=
  gam_step gb43.1 gb43.2 (by norm_num) (by norm_num [next])

theorem gb45 : 0 ≤ gam 45 ∧ gam 45 ≤ 942483 / 62500000 :=
  gam_step gb44.1 gb44.2 (by norm_num) (by norm_num [next])

theorem gb46 : 0 ≤ gam 46 ∧ gam 46 ≤ 371401 / 25000000 :=
  gam_step gb45.1 gb45.2 (by norm_num) (by norm_num [next])

theorem gb47 : 0 ≤ gam 47 ∧ gam 47 ≤ 14638443 / 1000000000 :=
  gam_step gb46.1 gb46.2 (by norm_num) (by norm_num [next])

theorem gb48 : 0 ≤ gam 48 ∧ gam 48 ≤ 1803339 / 125000000 :=
  gam_step gb47.1 gb47.2 (by norm_num) (by norm_num [next])

theorem gb49 : 0 ≤ gam 49 ∧ gam 49 ≤ 14220633 / 1000000000 :=
  gam_step gb48.1 gb48.2 (by norm_num) (by norm_num [next])

theorem gb50 : 0 ≤ gam 50 ∧ gam 50 ≤ 14019999 / 1000000000 :=
  gam_step gb49.1 gb49.2 (by norm_num) (by norm_num [next])

theorem gb51 : 0 ≤ gam 51 ∧ gam 51 ≤ 13824613 / 1000000000 :=
  gam_step gb50.1 gb50.2 (by norm_num) (by norm_num [next])

theorem gb52 : 0 ≤ gam 52 ∧ gam 52 ≤ 2726857 / 200000000 :=
  gam_step gb51.1 gb51.2 (by norm_num) (by norm_num [next])

theorem gb53 : 0 ≤ gam 53 ∧ gam 53 ≤ 13448833 / 1000000000 :=
  gam_step gb52.1 gb52.2 (by norm_num) (by norm_num [next])

theorem gb54 : 0 ≤ gam 54 ∧ gam 54 ≤ 3317021 / 250000000 :=
  gam_step gb53.1 gb53.2 (by norm_num) (by norm_num [next])

theorem gb55 : 0 ≤ gam 55 ∧ gam 55 ≤ 13091871 / 1000000000 :=
  gam_step gb54.1 gb54.2 (by norm_num) (by norm_num [next])

theorem gb56 : 0 ≤ gam 56 ∧ gam 56 ≤ 6460017 / 500000000 :=
  gam_step gb55.1 gb55.2 (by norm_num) (by norm_num [next])

theorem gb57 : 0 ≤ gam 57 ∧ gam 57 ≤ 12752421 / 1000000000 :=
  gam_step gb56.1 gb56.2 (by norm_num) (by norm_num [next])

theorem gb58 : 0 ≤ gam 58 ∧ gam 58 ≤ 2517777 / 200000000 :=
  gam_step gb57.1 gb57.2 (by norm_num) (by norm_num [next])

theorem gb59 : 0 ≤ gam 59 ∧ gam 59 ≤ 6214643 / 500000000 :=
  gam_step gb58.1 gb58.2 (by norm_num) (by norm_num [next])

theorem gb60 : 0 ≤ gam 60 ∧ gam 60 ≤ 1227349 / 100000000 :=
  gam_step gb59.1 gb59.2 (by norm_num) (by norm_num [next])

theorem gb61 : 0 ≤ gam 61 ∧ gam 61 ≤ 1515171 / 125000000 :=
  gam_step gb60.1 gb60.2 (by norm_num) (by norm_num [next])

theorem gb62 : 0 ≤ gam 62 ∧ gam 62 ≤ 11972797 / 1000000000 :=
  gam_step gb61.1 gb61.2 (by norm_num) (by norm_num [next])

theorem gb63 : 0 ≤ gam 63 ∧ gam 63 ≤ 11827659 / 1000000000 :=
  gam_step gb62.1 gb62.2 (by norm_num) (by norm_num [next])

theorem gb64 : 0 ≤ gam 64 ∧ gam 64 ≤ 146073 / 12500000 :=
  gam_step gb63.1 gb63.2 (by norm_num) (by norm_num [next])

theorem gb65 : 0 ≤ gam 65 ∧ gam 65 ≤ 360851 / 31250000 :=
  gam_step gb64.1 gb64.2 (by norm_num) (by norm_num [next])

theorem gb66 : 0 ≤ gam 66 ∧ gam 66 ≤ 1141173 / 100000000 :=
  gam_step gb65.1 gb65.2 (by norm_num) (by norm_num [next])

theorem gb67 : 0 ≤ gam 67 ∧ gam 67 ≤ 2255847 / 200000000 :=
  gam_step gb66.1 gb66.2 (by norm_num) (by norm_num [next])

theorem gb68 : 0 ≤ gam 68 ∧ gam 68 ≤ 11149651 / 1000000000 :=
  gam_step gb67.1 gb67.2 (by norm_num) (by norm_num [next])

theorem gb69 : 0 ≤ gam 69 ∧ gam 69 ≤ 2204577 / 200000000 :=
  gam_step gb68.1 gb68.2 (by norm_num) (by norm_num [next])

theorem gb70 : 0 ≤ gam 70 ∧ gam 70 ≤ 217977 / 20000000 :=
  gam_step gb69.1 gb69.2 (by norm_num) (by norm_num [next])

theorem gb71 : 0 ≤ gam 71 ∧ gam 71 ≤ 538873 / 50000000 :=
  gam_step gb70.1 gb70.2 (by norm_num) (by norm_num [next])

theorem gb72 : 0 ≤ gam 72 ∧ gam 72 ≤ 5329317 / 500000000 :=
  gam_step gb71.1 gb71.2 (by norm_num) (by norm_num [next])

theorem gb73 : 0 ≤ gam 73 ∧ gam 73 ≤ 5271147 / 500000000 :=
  gam_step gb72.1 gb72.2 (by norm_num) (by norm_num [next])

theorem gb74 : 0 ≤ gam 74 ∧ gam 74 ≤ 2607091 / 250000000 :=
  gam_step gb73.1 gb73.2 (by norm_num) (by norm_num [next])

theorem gb75 : 0 ≤ gam 75 ∧ gam 75 ≤ 2579193 / 250000000 :=
  gam_step gb74.1 gb74.2 (by norm_num) (by norm_num [next])

theorem gb76 : 0 ≤ gam 76 ∧ gam 76 ≤ 10207449 / 1000000000 :=
  gam_step gb75.1 gb75.2 (by norm_num) (by norm_num [next])

theorem gb77 : 0 ≤ gam 77 ∧ gam 77 ≤ 10100327 / 1000000000 :=
  gam_step gb76.1 gb76.2 (by norm_num) (by norm_num [next])

theorem gb78 : 0 ≤ gam 78 ∧ gam 78 ≤ 4997671 / 500000000 :=
  gam_step gb77.1 gb77.2 (by norm_num) (by norm_num [next])

theorem gb79 : 0 ≤ gam 79 ∧ gam 79 ≤ 618277 / 62500000 :=
  gam_step gb78.1 gb78.2 (by norm_num) (by norm_num [next])

theorem gb80 : 0 ≤ gam 80 ∧ gam 80 ≤ 4895769 / 500000000 :=
  gam_step gb79.1 gb79.2 (by norm_num) (by norm_num [next])

theorem gb81 : 0 ≤ gam 81 ∧ gam 81 ≤ 4846301 / 500000000 :=
  gam_step gb80.1 gb80.2 (by norm_num) (by norm_num [next])

theorem gb82 : 0 ≤ gam 82 ∧ gam 82 ≤ 9595569 / 1000000000 :=
  gam_step gb81.1 gb81.2 (by norm_num) (by norm_num [next])

theorem gb83 : 0 ≤ gam 83 ∧ gam 83 ≤ 1900077 / 200000000 :=
  gam_step gb82.1 gb82.2 (by norm_num) (by norm_num [next])

theorem gb84 : 0 ≤ gam 84 ∧ gam 84 ≤ 9406999 / 1000000000 :=
  gam_step gb83.1 gb83.2 (by norm_num) (by norm_num [next])

theorem gb85 : 0 ≤ gam 85 ∧ gam 85 ≤ 9315361 / 1000000000 :=
  gam_step gb84.1 gb84.2 (by norm_num) (by norm_num [next])

theorem gb86 : 0 ≤ gam 86 ∧ gam 86 ≤ 9225423 / 1000000000 :=
  gam_step gb85.1 gb85.2 (by norm_num) (by norm_num [next])

theorem gb87 : 0 ≤ gam 87 ∧ gam 87 ≤ 456857 / 50000000 :=
  gam_step gb86.1 gb86.2 (by norm_num) (by norm_num [next])

theorem gb88 : 0 ≤ gam 88 ∧ gam 88 ≤ 9050467 / 1000000000 :=
  gam_step gb87.1 gb87.2 (by norm_num) (by norm_num [next])

theorem gb89 : 0 ≤ gam 89 ∧ gam 89 ≤ 8965361 / 1000000000 :=
  gam_step gb88.1 gb88.2 (by norm_num) (by norm_num [next])

theorem gb90 : 0 ≤ gam 90 ∧ gam 90 ≤ 444089 / 50000000 :=
  gam_step gb89.1 gb89.2 (by norm_num) (by norm_num [next])

theorem gb91 : 0 ≤ gam 91 ∧ gam 91 ≤ 2199921 / 250000000 :=
  gam_step gb90.1 gb90.2 (by norm_num) (by norm_num [next])

theorem gb92 : 0 ≤ gam 92 ∧ gam 92 ≤ 1743807 / 200000000 :=
  gam_step gb91.1 gb91.2 (by norm_num) (by norm_num [next])

theorem gb93 : 0 ≤ gam 93 ∧ gam 93 ≤ 2159949 / 250000000 :=
  gam_step gb92.1 gb92.2 (by norm_num) (by norm_num [next])

theorem gb94 : 0 ≤ gam 94 ∧ gam 94 ≤ 856193 / 100000000 :=
  gam_step gb93.1 gb93.2 (by norm_num) (by norm_num [next])

theorem gb95 : 0 ≤ gam 95 ∧ gam 95 ≤ 4242701 / 500000000 :=
  gam_step gb94.1 gb94.2 (by norm_num) (by norm_num [next])

theorem gb96 : 0 ≤ gam 96 ∧ gam 96 ≤ 8410179 / 1000000000 :=
  gam_step gb95.1 gb95.2 (by norm_num) (by norm_num [next])

theorem gb97 : 0 ≤ gam 97 ∧ gam 97 ≤ 2084057 / 250000000 :=
  gam_step gb96.1 gb96.2 (by norm_num) (by norm_num [next])

theorem gb98 : 0 ≤ gam 98 ∧ gam 98 ≤ 8263517 / 1000000000 :=
  gam_step gb97.1 gb97.2 (by norm_num) (by norm_num [next])

theorem gb99 : 0 ≤ gam 99 ∧ gam 99 ≤ 512001 / 62500000 :=
  gam_step gb98.1 gb98.2 (by norm_num) (by norm_num [next])

theorem gb100 : 0 ≤ gam 100 ∧ gam 100 ≤ 1624339 / 200000000 :=
  gam_step gb99.1 gb99.2 (by norm_num) (by norm_num [next])

theorem gb101 : 0 ≤ gam 101 ∧ gam 101 ≤ 4026263 / 500000000 :=
  gam_step gb100.1 gb100.2 (by norm_num) (by norm_num [next])

theorem gb102 : 0 ≤ gam 102 ∧ gam 102 ≤ 7984481 / 1000000000 :=
  gam_step gb101.1 gb101.2 (by norm_num) (by norm_num [next])

theorem gb103 : 0 ≤ gam 103 ∧ gam 103 ≤ 7917533 / 1000000000 :=
  gam_step gb102.1 gb102.2 (by norm_num) (by norm_num [next])

theorem gb104 : 0 ≤ gam 104 ∧ gam 104 ≤ 981457 / 125000000 :=
  gam_step gb103.1 gb103.2 (by norm_num) (by norm_num [next])

theorem gb105 : 0 ≤ gam 105 ∧ gam 105 ≤ 973353 / 125000000 :=
  gam_step gb104.1 gb104.2 (by norm_num) (by norm_num [next])

theorem gb106 : 0 ≤ gam 106 ∧ gam 106 ≤ 3861507 / 500000000 :=
  gam_step gb105.1 gb105.2 (by norm_num) (by norm_num [next])

theorem gb107 : 0 ≤ gam 107 ∧ gam 107 ≤ 7660201 / 1000000000 :=
  gam_step gb106.1 gb106.2 (by norm_num) (by norm_num [next])

theorem gb108 : 0 ≤ gam 108 ∧ gam 108 ≤ 7598363 / 1000000000 :=
  gam_step gb107.1 gb107.2 (by norm_num) (by norm_num [next])

theorem gb109 : 0 ≤ gam 109 ∧ gam 109 ≤ 7537477 / 1000000000 :=
  gam_step gb108.1 gb108.2 (by norm_num) (by norm_num [next])

theorem gb110 : 0 ≤ gam 110 ∧ gam 110 ≤ 3738761 / 500000000 :=
  gam_step gb109.1 gb109.2 (by norm_num) (by norm_num [next])

theorem gb111 : 0 ≤ gam 111 ∧ gam 111 ≤ 7418477 / 1000000000 :=
  gam_step gb110.1 gb110.2 (by norm_num) (by norm_num [next])

theorem gb112 : 0 ≤ gam 112 ∧ gam 112 ≤ 7360321 / 1000000000 :=
  gam_step gb111.1 gb111.2 (by norm_num) (by norm_num [next])

theorem gb113 : 0 ≤ gam 113 ∧ gam 113 ≤ 1460607 / 200000000 :=
  gam_step gb112.1 gb112.2 (by norm_num) (by norm_num [next])

theorem gb114 : 0 ≤ gam 114 ∧ gam 114 ≤ 7246599 / 1000000000 :=
  gam_step gb113.1 gb113.2 (by norm_num) (by norm_num [next])

theorem gb115 : 0 ≤ gam 115 ∧ gam 115 ≤ 1438199 / 200000000 :=
  gam_step gb114.1 gb114.2 (by norm_num) (by norm_num [next])

theorem gb116 : 0 ≤ gam 116 ∧ gam 116 ≤ 1427241 / 200000000 :=
  gam_step gb115.1 gb115.2 (by norm_num) (by norm_num [next])

theorem gb117 : 0 ≤ gam 117 ∧ gam 117 ≤ 7082211 / 1000000000 :=
  gam_step gb116.1 gb116.2 (by norm_num) (by norm_num [next])

theorem gb118 : 0 ≤ gam 118 ∧ gam 118 ≤ 1757249 / 250000000 :=
  gam_step gb117.1 gb117.2 (by norm_num) (by norm_num [next])

theorem gb119 : 0 ≤ gam 119 ∧ gam 119 ≤ 218017 / 31250000 :=
  gam_step gb118.1 gb118.2 (by norm_num) (by norm_num [next])

theorem gb120 : 0 ≤ gam 120 ∧ gam 120 ≤ 3462419 / 500000000 :=
  gam_step gb119.1 gb119.2 (by norm_num) (by norm_num [next])

theorem gb121 : 0 ≤ gam 121 ∧ gam 121 ≤ 6873863 / 1000000000 :=
  gam_step gb120.1 gb120.2 (by norm_num) (by norm_num [next])

theorem gb122 : 0 ≤ gam 122 ∧ gam 122 ≤ 6823603 / 1000000000 :=
  gam_step gb121.1 gb121.2 (by norm_num) (by norm_num [next])

theorem gb123 : 0 ≤ gam 123 ∧ gam 123 ≤ 1693511 / 250000000 :=
  gam_step gb122.1 gb122.2 (by norm_num) (by norm_num [next])

theorem gb124 : 0 ≤ gam 124 ∧ gam 124 ≤ 6725171 / 1000000000 :=
  gam_step gb123.1 gb123.2 (by norm_num) (by norm_num [next])

theorem gb125 : 0 ≤ gam 125 ∧ gam 125 ≤ 667697 / 100000000 :=
  gam_step gb124.1 gb124.2 (by norm_num) (by norm_num [next])

theorem gb126 : 0 ≤ gam 126 ∧ gam 126 ≤ 1657357 / 250000000 :=
  gam_step gb125.1 gb125.2 (by norm_num) (by norm_num [next])

theorem gb127 : 0 ≤ gam 127 ∧ gam 127 ≤ 6582531 / 1000000000 :=
  gam_step gb126.1 gb126.2 (by norm_num) (by norm_num [next])

theorem gb128 : 0 ≤ gam 128 ∧ gam 128 ≤ 3268133 / 500000000 :=
  gam_step gb127.1 gb127.2 (by norm_num) (by norm_num [next])

theorem gb129 : 0 ≤ gam 129 ∧ gam 129 ≤ 6490621 / 1000000000 :=
  gam_step gb128.1 gb128.2 (by norm_num) (by norm_num [next])

theorem gb130 : 0 ≤ gam 130 ∧ gam 130 ≤ 6445583 / 1000000000 :=
  gam_step gb129.1 gb129.2 (by norm_num) (by norm_num [next])

theorem gb131 : 0 ≤ gam 131 ∧ gam 131 ≤ 6401141 / 1000000000 :=
  gam_step gb130.1 gb130.2 (by norm_num) (by norm_num [next])

theorem gb132 : 0 ≤ gam 132 ∧ gam 132 ≤ 3178641 / 500000000 :=
  gam_step gb131.1 gb131.2 (by norm_num) (by norm_num [next])

theorem gb133 : 0 ≤ gam 133 ∧ gam 133 ≤ 1578499 / 250000000 :=
  gam_step gb132.1 gb132.2 (by norm_num) (by norm_num [next])

theorem gb134 : 0 ≤ gam 134 ∧ gam 134 ≤ 6271271 / 1000000000 :=
  gam_step gb133.1 gb133.2 (by norm_num) (by norm_num [next])

theorem gb135 : 0 ≤ gam 135 ∧ gam 135 ≤ 6229097 / 1000000000 :=
  gam_step gb134.1 gb134.2 (by norm_num) (by norm_num [next])

theorem gb136 : 0 ≤ gam 136 ∧ gam 136 ≤ 6187463 / 1000000000 :=
  gam_step gb135.1 gb135.2 (by norm_num) (by norm_num [next])

theorem gb137 : 0 ≤ gam 137 ∧ gam 137 ≤ 6146359 / 1000000000 :=
  gam_step gb136.1 gb136.2 (by norm_num) (by norm_num [next])

theorem gb138 : 0 ≤ gam 138 ∧ gam 138 ≤ 3052887 / 500000000 :=
  gam_step gb137.1 gb137.2 (by norm_num) (by norm_num [next])

theorem gb139 : 0 ≤ gam 139 ∧ gam 139 ≤ 60657 / 10000000 :=
  gam_step gb138.1 gb138.2 (by norm_num) (by norm_num [next])

theorem gb140 : 0 ≤ gam 140 ∧ gam 140 ≤ 3013063 / 500000000 :=
  gam_step gb139.1 gb139.2 (by norm_num) (by norm_num [next])

theorem gb141 : 0 ≤ gam 141 ∧ gam 141 ≤ 1496761 / 250000000 :=
  gam_step gb140.1 gb140.2 (by norm_num) (by norm_num [next])

theorem gb142 : 0 ≤ gam 142 ∧ gam 142 ≤ 1487111 / 250000000 :=
  gam_step gb141.1 gb141.2 (by norm_num) (by norm_num [next])

theorem gb143 : 0 ≤ gam 143 ∧ gam 143 ≤ 5910317 / 1000000000 :=
  gam_step gb142.1 gb142.2 (by norm_num) (by norm_num [next])

theorem gb144 : 0 ≤ gam 144 ∧ gam 144 ≤ 1174531 / 200000000 :=
  gam_step gb143.1 gb143.2 (by norm_num) (by norm_num [next])

theorem gb145 : 0 ≤ gam 145 ∧ gam 145 ≤ 116709 / 20000000 :=
  gam_step gb144.1 gb144.2 (by norm_num) (by norm_num [next])

theorem gb146 : 0 ≤ gam 146 ∧ gam 146 ≤ 5798693 / 1000000000 :=
  gam_step gb145.1 gb145.2 (by norm_num) (by norm_num [next])

theorem gb147 : 0 ≤ gam 147 ∧ gam 147 ≤ 720297 / 125000000 :=
  gam_step gb146.1 gb146.2 (by norm_num) (by norm_num [next])

theorem gb148 : 0 ≤ gam 148 ∧ gam 148 ≤ 1431623 / 250000000 :=
  gam_step gb147.1 gb147.2 (by norm_num) (by norm_num [next])

theorem gb149 : 0 ≤ gam 149 ∧ gam 149 ≤ 5691033 / 1000000000 :=
  gam_step gb148.1 gb148.2 (by norm_num) (by norm_num [next])

theorem gb150 : 0 ≤ gam 150 ∧ gam 150 ≤ 5655991 / 1000000000 :=
  gam_step gb149.1 gb149.2 (by norm_num) (by norm_num [next])

theorem gb151 : 0 ≤ gam 151 ∧ gam 151 ≤ 5621359 / 1000000000 :=
  gam_step gb150.1 gb150.2 (by norm_num) (by norm_num [next])

theorem gb152 : 0 ≤ gam 152 ∧ gam 152 ≤ 558713 / 100000000 :=
  gam_step gb151.1 gb151.2 (by norm_num) (by norm_num [next])

theorem gb153 : 0 ≤ gam 153 ∧ gam 153 ≤ 5553297 / 1000000000 :=
  gam_step gb152.1 gb152.2 (by norm_num) (by norm_num [next])

theorem gb154 : 0 ≤ gam 154 ∧ gam 154 ≤ 2759927 / 500000000 :=
  gam_step gb153.1 gb153.2 (by norm_num) (by norm_num [next])

theorem gb155 : 0 ≤ gam 155 ∧ gam 155 ≤ 5486793 / 1000000000 :=
  gam_step gb154.1 gb154.2 (by norm_num) (by norm_num [next])

theorem gb156 : 0 ≤ gam 156 ∧ gam 156 ≤ 1363527 / 250000000 :=
  gam_step gb155.1 gb155.2 (by norm_num) (by norm_num [next])

theorem gb157 : 0 ≤ gam 157 ∧ gam 157 ≤ 5421793 / 1000000000 :=
  gam_step gb156.1 gb156.2 (by norm_num) (by norm_num [next])

theorem gb158 : 0 ≤ gam 158 ∧ gam 158 ≤ 2694921 / 500000000 :=
  gam_step gb157.1 gb157.2 (by norm_num) (by norm_num [next])

theorem gb159 : 0 ≤ gam 159 ∧ gam 159 ≤ 669781 / 125000000 :=
  gam_step gb158.1 gb158.2 (by norm_num) (by norm_num [next])

theorem gb160 : 0 ≤ gam 160 ∧ gam 160 ≤ 2663503 / 500000000 :=
  gam_step gb159.1 gb159.2 (by norm_num) (by norm_num [next])

theorem gb161 : 0 ≤ gam 161 ∧ gam 161 ≤ 529611 / 100000000 :=
  gam_step gb160.1 gb160.2 (by norm_num) (by norm_num [next])

theorem gb162 : 0 ≤ gam 162 ∧ gam 162 ≤ 2632777 / 500000000 :=
  gam_step gb161.1 gb161.2 (by norm_num) (by norm_num [next])

theorem gb163 : 0 ≤ gam 163 ∧ gam 163 ≤ 1308833 / 250000000 :=
  gam_step gb162.1 gb162.2 (by norm_num) (by norm_num [next])

theorem gb164 : 0 ≤ gam 164 ∧ gam 164 ≤ 5205439 / 1000000000 :=
  gam_step gb163.1 gb163.2 (by norm_num) (by norm_num [next])

theorem gb165 : 0 ≤ gam 165 ∧ gam 165 ≤ 517587 / 100000000 :=
  gam_step gb164.1 gb164.2 (by norm_num) (by norm_num [next])

theorem gb166 : 0 ≤ gam 166 ∧ gam 166 ≤ 257331 / 50000000 :=
  gam_step gb165.1 gb165.2 (by norm_num) (by norm_num [next])

theorem gb167 : 0 ≤ gam 167 ∧ gam 167 ≤ 5117683 / 1000000000 :=
  gam_step gb166.1 gb166.2 (by norm_num) (by norm_num [next])

theorem gb168 : 0 ≤ gam 168 ∧ gam 168 ≤ 1017811 / 200000000 :=
  gam_step gb167.1 gb167.2 (by norm_num) (by norm_num [next])

theorem gb169 : 0 ≤ gam 169 ∧ gam 169 ≤ 506073 / 100000000 :=
  gam_step gb168.1 gb168.2 (by norm_num) (by norm_num [next])

theorem gb170 : 0 ≤ gam 170 ∧ gam 170 ≤ 19659 / 3906250 :=
  gam_step gb169.1 gb169.2 (by norm_num) (by norm_num [next])

theorem gb171 : 0 ≤ gam 171 ∧ gam 171 ≤ 1251243 / 250000000 :=
  gam_step gb170.1 gb170.2 (by norm_num) (by norm_num [next])

theorem gb172 : 0 ≤ gam 172 ∧ gam 172 ≤ 497753 / 100000000 :=
  gam_step gb171.1 gb171.2 (by norm_num) (by norm_num [next])

theorem gb173 : 0 ≤ gam 173 ∧ gam 173 ≤ 4950373 / 1000000000 :=
  gam_step gb172.1 gb172.2 (by norm_num) (by norm_num [next])

theorem gb174 : 0 ≤ gam 174 ∧ gam 174 ≤ 4923497 / 1000000000 :=
  gam_step gb173.1 gb173.2 (by norm_num) (by norm_num [next])

theorem gb175 : 0 ≤ gam 175 ∧ gam 175 ≤ 4896897 / 1000000000 :=
  gam_step gb174.1 gb174.2 (by norm_num) (by norm_num [next])

theorem gb176 : 0 ≤ gam 176 ∧ gam 176 ≤ 4870569 / 1000000000 :=
  gam_step gb175.1 gb175.2 (by norm_num) (by norm_num [next])

theorem gb177 : 0 ≤ gam 177 ∧ gam 177 ≤ 4844509 / 1000000000 :=
  gam_step gb176.1 gb176.2 (by norm_num) (by norm_num [next])

theorem gb178 : 0 ≤ gam 178 ∧ gam 178 ≤ 4818713 / 1000000000 :=
  gam_step gb177.1 gb177.2 (by norm_num) (by norm_num [next])

theorem gb179 : 0 ≤ gam 179 ∧ gam 179 ≤ 4793177 / 1000000000 :=
  gam_step gb178.1 gb178.2 (by norm_num) (by norm_num [next])

theorem gb180 : 0 ≤ gam 180 ∧ gam 180 ≤ 2383949 / 500000000 :=
  gam_step gb179.1 gb179.2 (by norm_num) (by norm_num [next])

theorem gb181 : 0 ≤ gam 181 ∧ gam 181 ≤ 4742871 / 1000000000 :=
  gam_step gb180.1 gb180.2 (by norm_num) (by norm_num [next])

theorem gb182 : 0 ≤ gam 182 ∧ gam 182 ≤ 1179523 / 250000000 :=
  gam_step gb181.1 gb181.2 (by norm_num) (by norm_num [next])

theorem gb183 : 0 ≤ gam 183 ∧ gam 183 ≤ 2346779 / 500000000 :=
  gam_step gb182.1 gb182.2 (by norm_num) (by norm_num [next])

theorem gb184 : 0 ≤ gam 184 ∧ gam 184 ≤ 2334633 / 500000000 :=
  gam_step gb183.1 gb183.2 (by norm_num) (by norm_num [next])

theorem gb185 : 0 ≤ gam 185 ∧ gam 185 ≤ 4645211 / 1000000000 :=
  gam_step gb184.1 gb184.2 (by norm_num) (by norm_num [next])

theorem gb186 : 0 ≤ gam 186 ∧ gam 186 ≤ 4621391 / 1000000000 :=
  gam_step gb185.1 gb185.2 (by norm_num) (by norm_num [next])

theorem gb187 : 0 ≤ gam 187 ∧ gam 187 ≤ 2298901 / 500000000 :=
  gam_step gb186.1 gb186.2 (by norm_num) (by norm_num [next])

theorem gb188 : 0 ≤ gam 188 ∧ gam 188 ≤ 114361 / 25000000 :=
  gam_step gb187.1 gb187.2 (by norm_num) (by norm_num [next])

theorem gb189 : 0 ≤ gam 189 ∧ gam 189 ≤ 4551303 / 1000000000 :=
  gam_step gb188.1 gb188.2 (by norm_num) (by norm_num [next])

theorem gb190 : 0 ≤ gam 190 ∧ gam 190 ≤ 4528387 / 1000000000 :=
  gam_step gb189.1 gb189.2 (by norm_num) (by norm_num [next])

theorem gb191 : 0 ≤ gam 191 ∧ gam 191 ≤ 4505689 / 1000000000 :=
  gam_step gb190.1 gb190.2 (by norm_num) (by norm_num [next])

theorem gb192 : 0 ≤ gam 192 ∧ gam 192 ≤ 2241603 / 500000000 :=
  gam_step gb191.1 gb191.2 (by norm_num) (by norm_num [next])

theorem gb193 : 0 ≤ gam 193 ∧ gam 193 ≤ 892187 / 200000000 :=
  gam_step gb192.1 gb192.2 (by norm_num) (by norm_num [next])

theorem gb194 : 0 ≤ gam 194 ∧ gam 194 ≤ 4438873 / 1000000000 :=
  gam_step gb193.1 gb193.2 (by norm_num) (by norm_num [next])

theorem gb195 : 0 ≤ gam 195 ∧ gam 195 ≤ 4417017 / 1000000000 :=
  gam_step gb194.1 gb194.2 (by norm_num) (by norm_num [next])

theorem gb196 : 0 ≤ gam 196 ∧ gam 196 ≤ 1098841 / 250000000 :=
  gam_step gb195.1 gb195.2 (by norm_num) (by norm_num [next])

theorem gb197 : 0 ≤ gam 197 ∧ gam 197 ≤ 4373911 / 1000000000 :=
  gam_step gb196.1 gb196.2 (by norm_num) (by norm_num [next])

theorem gb198 : 0 ≤ gam 198 ∧ gam 198 ≤ 272041 / 62500000 :=
  gam_step gb197.1 gb197.2 (by norm_num) (by norm_num [next])

theorem gb199 : 0 ≤ gam 199 ∧ gam 199 ≤ 1082899 / 250000000 :=
  gam_step gb198.1 gb198.2 (by norm_num) (by norm_num [next])

theorem gb200 : 0 ≤ gam 200 ∧ gam 200 ≤ 538841 / 125000000 :=
  gam_step gb199.1 gb199.2 (by norm_num) (by norm_num [next])

theorem gb201 : 0 ≤ gam 201 ∧ gam 201 ≤ 85801 / 20000000 :=
  gam_step gb200.1 gb200.2 (by norm_num) (by norm_num [next])

theorem gb202 : 0 ≤ gam 202 ∧ gam 202 ≤ 4269559 / 1000000000 :=
  gam_step gb201.1 gb201.2 (by norm_num) (by norm_num [next])

theorem gb203 : 0 ≤ gam 203 ∧ gam 203 ≤ 1062313 / 250000000 :=
  gam_step gb202.1 gb202.2 (by norm_num) (by norm_num [next])

theorem gb204 : 0 ≤ gam 204 ∧ gam 204 ≤ 4229127 / 1000000000 :=
  gam_step gb203.1 gb203.2 (by norm_num) (by norm_num [next])

theorem gb205 : 0 ≤ gam 205 ∧ gam 205 ≤ 2104591 / 500000000 :=
  gam_step gb204.1 gb204.2 (by norm_num) (by norm_num [next])

theorem gb206 : 0 ≤ gam 206 ∧ gam 206 ≤ 2094707 / 500000000 :=
  gam_step gb205.1 gb205.2 (by norm_num) (by norm_num [next])

theorem gb207 : 0 ≤ gam 207 ∧ gam 207 ≤ 4169821 / 1000000000 :=
  gam_step gb206.1 gb206.2 (by norm_num) (by norm_num [next])

theorem gb208 : 0 ≤ gam 208 ∧ gam 208 ≤ 4150401 / 1000000000 :=
  gam_step gb207.1 gb207.2 (by norm_num) (by norm_num [next])

theorem gb209 : 0 ≤ gam 209 ∧ gam 209 ≤ 4131151 / 1000000000 :=
  gam_step gb208.1 gb208.2 (by norm_num) (by norm_num [next])

theorem gb210 : 0 ≤ gam 210 ∧ gam 210 ≤ 411207 / 100000000 :=
  gam_step gb209.1 gb209.2 (by norm_num) (by norm_num [next])

theorem gb211 : 0 ≤ gam 211 ∧ gam 211 ≤ 818631 / 200000000 :=
  gam_step gb210.1 gb210.2 (by norm_num) (by norm_num [next])

theorem gb212 : 0 ≤ gam 212 ∧ gam 212 ≤ 4074403 / 1000000000 :=
  gam_step gb211.1 gb211.2 (by norm_num) (by norm_num [next])

theorem gb213 : 0 ≤ gam 213 ∧ gam 213 ≤ 4055813 / 1000000000 :=
  gam_step gb212.1 gb212.2 (by norm_num) (by norm_num [next])

theorem gb214 : 0 ≤ gam 214 ∧ gam 214 ≤ 4037383 / 1000000000 :=
  gam_step gb213.1 gb213.2 (by norm_num) (by norm_num [next])

theorem gb215 : 0 ≤ gam 215 ∧ gam 215 ≤ 401911 / 100000000 :=
  gam_step gb214.1 gb214.2 (by norm_num) (by norm_num [next])

theorem gb216 : 0 ≤ gam 216 ∧ gam 216 ≤ 4000993 / 1000000000 :=
  gam_step gb215.1 gb215.2 (by norm_num) (by norm_num [next])

theorem gb217 : 0 ≤ gam 217 ∧ gam 217 ≤ 398303 / 100000000 :=
  gam_step gb216.1 gb216.2 (by norm_num) (by norm_num [next])

theorem gb218 : 0 ≤ gam 218 ∧ gam 218 ≤ 1982609 / 500000000 :=
  gam_step gb217.1 gb217.2 (by norm_num) (by norm_num [next])

theorem gb219 : 0 ≤ gam 219 ∧ gam 219 ≤ 986889 / 250000000 :=
  gam_step gb218.1 gb218.2 (by norm_num) (by norm_num [next])

theorem gb220 : 0 ≤ gam 220 ∧ gam 220 ≤ 1965021 / 500000000 :=
  gam_step gb219.1 gb219.2 (by norm_num) (by norm_num [next])

theorem gb221 : 0 ≤ gam 221 ∧ gam 221 ≤ 1956337 / 500000000 :=
  gam_step gb220.1 gb220.2 (by norm_num) (by norm_num [next])

theorem gb222 : 0 ≤ gam 222 ∧ gam 222 ≤ 3895451 / 1000000000 :=
  gam_step gb221.1 gb221.2 (by norm_num) (by norm_num [next])

theorem gb223 : 0 ≤ gam 223 ∧ gam 223 ≤ 387837 / 100000000 :=
  gam_step gb222.1 gb222.2 (by norm_num) (by norm_num [next])

theorem gb224 : 0 ≤ gam 224 ∧ gam 224 ≤ 386143 / 100000000 :=
  gam_step gb223.1 gb223.2 (by norm_num) (by norm_num [next])

theorem gb225 : 0 ≤ gam 225 ∧ gam 225 ≤ 3844629 / 1000000000 :=
  gam_step gb224.1 gb224.2 (by norm_num) (by norm_num [next])

theorem gb226 : 0 ≤ gam 226 ∧ gam 226 ≤ 765593 / 200000000 :=
  gam_step gb225.1 gb225.2 (by norm_num) (by norm_num [next])

theorem gb227 : 0 ≤ gam 227 ∧ gam 227 ≤ 3811437 / 1000000000 :=
  gam_step gb226.1 gb226.2 (by norm_num) (by norm_num [next])

theorem gb228 : 0 ≤ gam 228 ∧ gam 228 ≤ 3795043 / 1000000000 :=
  gam_step gb227.1 gb227.2 (by norm_num) (by norm_num [next])

theorem gb229 : 0 ≤ gam 229 ∧ gam 229 ≤ 3778781 / 1000000000 :=
  gam_step gb228.1 gb228.2 (by norm_num) (by norm_num [next])

theorem gb230 : 0 ≤ gam 230 ∧ gam 230 ≤ 75253 / 20000000 :=
  gam_step gb229.1 gb229.2 (by norm_num) (by norm_num [next])

theorem gb231 : 0 ≤ gam 231 ∧ gam 231 ≤ 468331 / 125000000 :=
  gam_step gb230.1 gb230.2 (by norm_num) (by norm_num [next])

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

theorem gam_small_60 (j : ℕ) (h1 : 60 ≤ j) (h2 : j < 80) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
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
  · exact ⟨gb75.1, gb75.2.trans (by norm_num)⟩
  · exact ⟨gb76.1, gb76.2.trans (by norm_num)⟩
  · exact ⟨gb77.1, gb77.2.trans (by norm_num)⟩
  · exact ⟨gb78.1, gb78.2.trans (by norm_num)⟩
  · exact ⟨gb79.1, gb79.2.trans (by norm_num)⟩

theorem gam_small_80 (j : ℕ) (h1 : 80 ≤ j) (h2 : j < 100) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb80.1, gb80.2.trans (by norm_num)⟩
  · exact ⟨gb81.1, gb81.2.trans (by norm_num)⟩
  · exact ⟨gb82.1, gb82.2.trans (by norm_num)⟩
  · exact ⟨gb83.1, gb83.2.trans (by norm_num)⟩
  · exact ⟨gb84.1, gb84.2.trans (by norm_num)⟩
  · exact ⟨gb85.1, gb85.2.trans (by norm_num)⟩
  · exact ⟨gb86.1, gb86.2.trans (by norm_num)⟩
  · exact ⟨gb87.1, gb87.2.trans (by norm_num)⟩
  · exact ⟨gb88.1, gb88.2.trans (by norm_num)⟩
  · exact ⟨gb89.1, gb89.2.trans (by norm_num)⟩
  · exact ⟨gb90.1, gb90.2.trans (by norm_num)⟩
  · exact ⟨gb91.1, gb91.2.trans (by norm_num)⟩
  · exact ⟨gb92.1, gb92.2.trans (by norm_num)⟩
  · exact ⟨gb93.1, gb93.2.trans (by norm_num)⟩
  · exact ⟨gb94.1, gb94.2.trans (by norm_num)⟩
  · exact ⟨gb95.1, gb95.2.trans (by norm_num)⟩
  · exact ⟨gb96.1, gb96.2.trans (by norm_num)⟩
  · exact ⟨gb97.1, gb97.2.trans (by norm_num)⟩
  · exact ⟨gb98.1, gb98.2.trans (by norm_num)⟩
  · exact ⟨gb99.1, gb99.2.trans (by norm_num)⟩

theorem gam_small_100 (j : ℕ) (h1 : 100 ≤ j) (h2 : j < 120) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb100.1, gb100.2.trans (by norm_num)⟩
  · exact ⟨gb101.1, gb101.2.trans (by norm_num)⟩
  · exact ⟨gb102.1, gb102.2.trans (by norm_num)⟩
  · exact ⟨gb103.1, gb103.2.trans (by norm_num)⟩
  · exact ⟨gb104.1, gb104.2.trans (by norm_num)⟩
  · exact ⟨gb105.1, gb105.2.trans (by norm_num)⟩
  · exact ⟨gb106.1, gb106.2.trans (by norm_num)⟩
  · exact ⟨gb107.1, gb107.2.trans (by norm_num)⟩
  · exact ⟨gb108.1, gb108.2.trans (by norm_num)⟩
  · exact ⟨gb109.1, gb109.2.trans (by norm_num)⟩
  · exact ⟨gb110.1, gb110.2.trans (by norm_num)⟩
  · exact ⟨gb111.1, gb111.2.trans (by norm_num)⟩
  · exact ⟨gb112.1, gb112.2.trans (by norm_num)⟩
  · exact ⟨gb113.1, gb113.2.trans (by norm_num)⟩
  · exact ⟨gb114.1, gb114.2.trans (by norm_num)⟩
  · exact ⟨gb115.1, gb115.2.trans (by norm_num)⟩
  · exact ⟨gb116.1, gb116.2.trans (by norm_num)⟩
  · exact ⟨gb117.1, gb117.2.trans (by norm_num)⟩
  · exact ⟨gb118.1, gb118.2.trans (by norm_num)⟩
  · exact ⟨gb119.1, gb119.2.trans (by norm_num)⟩

theorem gam_small_120 (j : ℕ) (h1 : 120 ≤ j) (h2 : j < 140) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb120.1, gb120.2.trans (by norm_num)⟩
  · exact ⟨gb121.1, gb121.2.trans (by norm_num)⟩
  · exact ⟨gb122.1, gb122.2.trans (by norm_num)⟩
  · exact ⟨gb123.1, gb123.2.trans (by norm_num)⟩
  · exact ⟨gb124.1, gb124.2.trans (by norm_num)⟩
  · exact ⟨gb125.1, gb125.2.trans (by norm_num)⟩
  · exact ⟨gb126.1, gb126.2.trans (by norm_num)⟩
  · exact ⟨gb127.1, gb127.2.trans (by norm_num)⟩
  · exact ⟨gb128.1, gb128.2.trans (by norm_num)⟩
  · exact ⟨gb129.1, gb129.2.trans (by norm_num)⟩
  · exact ⟨gb130.1, gb130.2.trans (by norm_num)⟩
  · exact ⟨gb131.1, gb131.2.trans (by norm_num)⟩
  · exact ⟨gb132.1, gb132.2.trans (by norm_num)⟩
  · exact ⟨gb133.1, gb133.2.trans (by norm_num)⟩
  · exact ⟨gb134.1, gb134.2.trans (by norm_num)⟩
  · exact ⟨gb135.1, gb135.2.trans (by norm_num)⟩
  · exact ⟨gb136.1, gb136.2.trans (by norm_num)⟩
  · exact ⟨gb137.1, gb137.2.trans (by norm_num)⟩
  · exact ⟨gb138.1, gb138.2.trans (by norm_num)⟩
  · exact ⟨gb139.1, gb139.2.trans (by norm_num)⟩

theorem gam_small_140 (j : ℕ) (h1 : 140 ≤ j) (h2 : j < 160) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb140.1, gb140.2.trans (by norm_num)⟩
  · exact ⟨gb141.1, gb141.2.trans (by norm_num)⟩
  · exact ⟨gb142.1, gb142.2.trans (by norm_num)⟩
  · exact ⟨gb143.1, gb143.2.trans (by norm_num)⟩
  · exact ⟨gb144.1, gb144.2.trans (by norm_num)⟩
  · exact ⟨gb145.1, gb145.2.trans (by norm_num)⟩
  · exact ⟨gb146.1, gb146.2.trans (by norm_num)⟩
  · exact ⟨gb147.1, gb147.2.trans (by norm_num)⟩
  · exact ⟨gb148.1, gb148.2.trans (by norm_num)⟩
  · exact ⟨gb149.1, gb149.2.trans (by norm_num)⟩
  · exact ⟨gb150.1, gb150.2.trans (by norm_num)⟩
  · exact ⟨gb151.1, gb151.2.trans (by norm_num)⟩
  · exact ⟨gb152.1, gb152.2.trans (by norm_num)⟩
  · exact ⟨gb153.1, gb153.2.trans (by norm_num)⟩
  · exact ⟨gb154.1, gb154.2.trans (by norm_num)⟩
  · exact ⟨gb155.1, gb155.2.trans (by norm_num)⟩
  · exact ⟨gb156.1, gb156.2.trans (by norm_num)⟩
  · exact ⟨gb157.1, gb157.2.trans (by norm_num)⟩
  · exact ⟨gb158.1, gb158.2.trans (by norm_num)⟩
  · exact ⟨gb159.1, gb159.2.trans (by norm_num)⟩

theorem gam_small_160 (j : ℕ) (h1 : 160 ≤ j) (h2 : j < 180) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb160.1, gb160.2.trans (by norm_num)⟩
  · exact ⟨gb161.1, gb161.2.trans (by norm_num)⟩
  · exact ⟨gb162.1, gb162.2.trans (by norm_num)⟩
  · exact ⟨gb163.1, gb163.2.trans (by norm_num)⟩
  · exact ⟨gb164.1, gb164.2.trans (by norm_num)⟩
  · exact ⟨gb165.1, gb165.2.trans (by norm_num)⟩
  · exact ⟨gb166.1, gb166.2.trans (by norm_num)⟩
  · exact ⟨gb167.1, gb167.2.trans (by norm_num)⟩
  · exact ⟨gb168.1, gb168.2.trans (by norm_num)⟩
  · exact ⟨gb169.1, gb169.2.trans (by norm_num)⟩
  · exact ⟨gb170.1, gb170.2.trans (by norm_num)⟩
  · exact ⟨gb171.1, gb171.2.trans (by norm_num)⟩
  · exact ⟨gb172.1, gb172.2.trans (by norm_num)⟩
  · exact ⟨gb173.1, gb173.2.trans (by norm_num)⟩
  · exact ⟨gb174.1, gb174.2.trans (by norm_num)⟩
  · exact ⟨gb175.1, gb175.2.trans (by norm_num)⟩
  · exact ⟨gb176.1, gb176.2.trans (by norm_num)⟩
  · exact ⟨gb177.1, gb177.2.trans (by norm_num)⟩
  · exact ⟨gb178.1, gb178.2.trans (by norm_num)⟩
  · exact ⟨gb179.1, gb179.2.trans (by norm_num)⟩

theorem gam_small_180 (j : ℕ) (h1 : 180 ≤ j) (h2 : j < 200) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb180.1, gb180.2.trans (by norm_num)⟩
  · exact ⟨gb181.1, gb181.2.trans (by norm_num)⟩
  · exact ⟨gb182.1, gb182.2.trans (by norm_num)⟩
  · exact ⟨gb183.1, gb183.2.trans (by norm_num)⟩
  · exact ⟨gb184.1, gb184.2.trans (by norm_num)⟩
  · exact ⟨gb185.1, gb185.2.trans (by norm_num)⟩
  · exact ⟨gb186.1, gb186.2.trans (by norm_num)⟩
  · exact ⟨gb187.1, gb187.2.trans (by norm_num)⟩
  · exact ⟨gb188.1, gb188.2.trans (by norm_num)⟩
  · exact ⟨gb189.1, gb189.2.trans (by norm_num)⟩
  · exact ⟨gb190.1, gb190.2.trans (by norm_num)⟩
  · exact ⟨gb191.1, gb191.2.trans (by norm_num)⟩
  · exact ⟨gb192.1, gb192.2.trans (by norm_num)⟩
  · exact ⟨gb193.1, gb193.2.trans (by norm_num)⟩
  · exact ⟨gb194.1, gb194.2.trans (by norm_num)⟩
  · exact ⟨gb195.1, gb195.2.trans (by norm_num)⟩
  · exact ⟨gb196.1, gb196.2.trans (by norm_num)⟩
  · exact ⟨gb197.1, gb197.2.trans (by norm_num)⟩
  · exact ⟨gb198.1, gb198.2.trans (by norm_num)⟩
  · exact ⟨gb199.1, gb199.2.trans (by norm_num)⟩

theorem gam_small_200 (j : ℕ) (h1 : 200 ≤ j) (h2 : j < 220) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb200.1, gb200.2.trans (by norm_num)⟩
  · exact ⟨gb201.1, gb201.2.trans (by norm_num)⟩
  · exact ⟨gb202.1, gb202.2.trans (by norm_num)⟩
  · exact ⟨gb203.1, gb203.2.trans (by norm_num)⟩
  · exact ⟨gb204.1, gb204.2.trans (by norm_num)⟩
  · exact ⟨gb205.1, gb205.2.trans (by norm_num)⟩
  · exact ⟨gb206.1, gb206.2.trans (by norm_num)⟩
  · exact ⟨gb207.1, gb207.2.trans (by norm_num)⟩
  · exact ⟨gb208.1, gb208.2.trans (by norm_num)⟩
  · exact ⟨gb209.1, gb209.2.trans (by norm_num)⟩
  · exact ⟨gb210.1, gb210.2.trans (by norm_num)⟩
  · exact ⟨gb211.1, gb211.2.trans (by norm_num)⟩
  · exact ⟨gb212.1, gb212.2.trans (by norm_num)⟩
  · exact ⟨gb213.1, gb213.2.trans (by norm_num)⟩
  · exact ⟨gb214.1, gb214.2.trans (by norm_num)⟩
  · exact ⟨gb215.1, gb215.2.trans (by norm_num)⟩
  · exact ⟨gb216.1, gb216.2.trans (by norm_num)⟩
  · exact ⟨gb217.1, gb217.2.trans (by norm_num)⟩
  · exact ⟨gb218.1, gb218.2.trans (by norm_num)⟩
  · exact ⟨gb219.1, gb219.2.trans (by norm_num)⟩

theorem gam_small_220 (j : ℕ) (h1 : 220 ≤ j) (h2 : j < 232) : 0 ≤ gam j ∧ gam j ≤ 1 / 25 := by
  interval_cases j
  · exact ⟨gb220.1, gb220.2.trans (by norm_num)⟩
  · exact ⟨gb221.1, gb221.2.trans (by norm_num)⟩
  · exact ⟨gb222.1, gb222.2.trans (by norm_num)⟩
  · exact ⟨gb223.1, gb223.2.trans (by norm_num)⟩
  · exact ⟨gb224.1, gb224.2.trans (by norm_num)⟩
  · exact ⟨gb225.1, gb225.2.trans (by norm_num)⟩
  · exact ⟨gb226.1, gb226.2.trans (by norm_num)⟩
  · exact ⟨gb227.1, gb227.2.trans (by norm_num)⟩
  · exact ⟨gb228.1, gb228.2.trans (by norm_num)⟩
  · exact ⟨gb229.1, gb229.2.trans (by norm_num)⟩
  · exact ⟨gb230.1, gb230.2.trans (by norm_num)⟩
  · exact ⟨gb231.1, gb231.2.trans (by norm_num)⟩

theorem gam_small : (∀ j, j ≤ 231 → 0 ≤ gam j ∧ gam j ≤ 1 / 25) ∧
    (0 ≤ gam 231 ∧ gam 231 ≤ 2 / 500) := by
  refine ⟨fun j hj => ?_, gb231.1, gb231.2.trans (by norm_num)⟩
  by_cases h0 : j < 20
  · exact gam_small_0 j (by omega) h0
  by_cases h20 : j < 40
  · exact gam_small_20 j (by omega) h20
  by_cases h40 : j < 60
  · exact gam_small_40 j (by omega) h40
  by_cases h60 : j < 80
  · exact gam_small_60 j (by omega) h60
  by_cases h80 : j < 100
  · exact gam_small_80 j (by omega) h80
  by_cases h100 : j < 120
  · exact gam_small_100 j (by omega) h100
  by_cases h120 : j < 140
  · exact gam_small_120 j (by omega) h120
  by_cases h140 : j < 160
  · exact gam_small_140 j (by omega) h140
  by_cases h160 : j < 180
  · exact gam_small_160 j (by omega) h160
  by_cases h180 : j < 200
  · exact gam_small_180 j (by omega) h180
  by_cases h200 : j < 220
  · exact gam_small_200 j (by omega) h200
  exact gam_small_220 j (by omega) (by omega)

/-- The envelope `γ_m ≤ 2 / (m + 20)`: `c = 2` is forced by the asymptotics of the recursion and
`20` is the least integer `a` with a positive coefficient `8 a - 152` of `m³`
(`EnvelopeConstant.lean`). -/
theorem envelope (j : ℕ) (hj : 231 ≤ j) :
    next 6 (20 + 2 * j) (2 / (38 + 2 * (j : ℝ))) ≤ 2 / (40 + 2 * (j : ℝ)) := by
  have hj' : (231 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨t, ht, hjt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (j : ℝ) = 231 + t := ⟨j - 231, by linarith, by ring⟩
  have h1 : 2 / (38 + 2 * (j : ℝ)) / (1 - 2 / (38 + 2 * (j : ℝ))) = 2 / (36 + 2 * (j : ℝ)) := by
    have h38 : (38 + 2 * (j : ℝ)) ≠ 0 := by linarith
    rw [show (1 : ℝ) - 2 / (38 + 2 * (j : ℝ)) = (36 + 2 * (j : ℝ)) / (38 + 2 * (j : ℝ)) by
      field_simp
      ring, div_div_div_cancel_right₀ h38]
  have hpos : (0 : ℝ) < (20 + 2 * (j : ℝ)) ^ 2 - 6 ^ 2 := by nlinarith
  rw [next, h1, div_le_div_iff₀ (by positivity) (by linarith), mul_div_assoc', div_add' _ _ _
    (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith), hjt]
  have e : 2 * ((20 + 2 * (231 + t)) ^ 2 - 6 ^ 2) ^ 2 * (36 + 2 * (231 + t)) -
      ((20 + 2 * (231 + t)) ^ 2 * (20 + 2 * (231 + t) - 2) ^ 2 * 2 +
        6 ^ 4 * (36 + 2 * (231 + t))) * (40 + 2 * (231 + t)) =
      691008 + 3814144 * t + 31232 * t ^ 2 + 64 * t ^ 3 := by
    ring
  have : 0 ≤ 691008 + 3814144 * t + 31232 * t ^ 2 + 64 * t ^ 3 := by positivity
  nlinarith

theorem gam_bound (j : ℕ) : 0 ≤ gam j ∧ gam j < 1 := by
  by_cases hj : j ≤ 231
  · obtain ⟨h1, h2⟩ := gam_small.1 j hj
    exact ⟨h1, by linarith⟩
  · have key : ∀ j : ℕ, 231 ≤ j → 0 ≤ gam j ∧ gam j ≤ 2 / (38 + 2 * (j : ℝ)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        obtain ⟨h1, h2⟩ := gam_small.2
        refine ⟨h1, h2.trans (le_of_eq ?_)⟩
        norm_num
      | succ j hj ih =>
        have hj' : (231 : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : 2 / (38 + 2 * (j : ℝ)) < 1 := by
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
    (hf : IsUnb χ f 6) (j : ℕ) : R χ f (18 + 2 * j) (gam j) (10 + j) := by
  induction j with
  | zero => exact R_18 hχ hf
  | succ j ih =>
    have h := R_succ hχ hf (m := 18 + 2 * (j + 1)) (by omega) (by omega) (gam_bound j).1
      (gam_bound j).2 (T := 10 + j) (by
        rw [show 18 + 2 * (j + 1) - 2 = 18 + 2 * j by omega]
        exact ih)
    have e : next ((6 : ℕ) : ℝ) ((18 + 2 * (j + 1) : ℕ) : ℝ) (gam j) = gam (j + 1) := by
      rw [gam]
      push_cast
      ring_nf
    rw [e] at h
    exact h

theorem U_four {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) (T : ℕ) :
    U χ f 4 T :=
  U_mono (Nat.zero_le T) (U_zero hχ hf (by norm_num))

theorem U_six {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) :
    U χ f 6 5 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_6 hχ hf) (U_four hχ hf 4)

theorem U_eight {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) :
    U χ f 8 6 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_8 hχ hf) (U_six hχ hf)

theorem U_ten {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) :
    U χ f 10 7 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_10 hχ hf) (U_eight hχ hf)

theorem U_twelve {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) :
    U χ f 12 8 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_12 hχ hf) (U_ten hχ hf)

theorem U_fourteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) :
    U χ f 14 9 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_14 hχ hf) (U_twelve hχ hf)

theorem U_sixteen {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) :
    U χ f 16 10 := by
  classical
  exact U_succ hχ (by norm_num) (by norm_num) (R_16 hχ hf) (U_fourteen hχ hf)

theorem U_chain {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) (j : ℕ) :
    U χ f (18 + 2 * j) (11 + j) := by
  classical
  induction j with
  | zero => exact U_succ hχ (by norm_num) (by norm_num) (R_18 hχ hf) (U_sixteen hχ hf)
  | succ j ih =>
    have h := U_succ hχ (m := 18 + 2 * (j + 1)) (by omega) (gam_bound (j + 1)).2.le
      (T := 10 + (j + 1)) (by
        exact R_chain hχ hf (j + 1)) (by
        rw [show 18 + 2 * (j + 1) - 2 = 18 + 2 * j by omega]
        rw [show 10 + (j + 1) = 11 + j by omega]
        exact ih)
    rwa [show 10 + (j + 1) + 1 = 11 + (j + 1) by omega] at h

/-- The main routine on `2 p ≥ 6` variables needs `p + 2` queries. -/
theorem U_even {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} (hf : IsUnb χ f 6) (p : ℕ)
    (hp : 3 ≤ p) : U χ f (2 * p) (p + 2) := by
  by_cases h3 : p = 3
  · subst h3; exact U_six hχ hf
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
  obtain ⟨j, rfl⟩ : ∃ j, p = 9 + j := ⟨p - 9, by omega⟩
  have := U_chain hχ hf j
  rwa [show 18 + 2 * j = 2 * (9 + j) by ring, show 11 + j = 9 + j + 2 by omega] at this

end ExactUnbalanceSix
