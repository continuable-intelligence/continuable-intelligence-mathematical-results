import DualMeanValueTwo.Reduction

set_option autoImplicit false

/-!
# The rows `(2, 2)` and `(2, 3)`, and every pair with a multiplicity at most `2`

In the crescent `Re ν < 0`, `|q| < 1` (`ν = v - 1 = -s + i b`, `M = m + 1`) the inequality `|q| < 1`
gives `M(M+1) s + (M+1) s² < b²` and `b² < M` (`crescent_bounds_small`, valid for every `M ≥ 1`).
For `m = 2, 3` the bound `|η|^m ≤ |η|²` (`η = ν/v`, `|η| ≤ 1`) and `|ν| ≤ ρ` reduce
`Re fejer2_m(η) ≥ 0` to the polynomial inequality `2ρ |ν|⁴ ≤ Re(m(m+1)ν - 2mν² + 2ν³) |v|²`
(`poly_two`, `poly_three`). With `key_one`, `key_two` and `key_swap` this closes the key inequality
for every pair `(k, m)` with `min(k, m) ≤ 2` (`key_of_min_le_two`).
-/

namespace DualMeanValueTwo

open Finset Complex

/-- `|q| < 1` in real coordinates, any `M ≥ 1`. -/
lemma crescent_bounds_small (M s b : ℝ) (hM : 1 ≤ M) (hs : 0 < s)
    (h : (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) ^ 2 + (2 * b * (M + 2 * s)) ^ 2
      < (M * (M + 1)) ^ 2) :
    M * (M + 1) * s + (M + 1) * s ^ 2 < b ^ 2 ∧ b ^ 2 < M := by
  have hMpos : 0 < M := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = b ^ 2 - M * s - s ^ 2 := ⟨_, rfl⟩
  have E : u ^ 2 + b ^ 2 * (M + 2 * s) ^ 2 < M * (M + 1) * u := by
    have e : (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) ^ 2 + (2 * b * (M + 2 * s)) ^ 2
        - (M * (M + 1)) ^ 2 = 4 * (u ^ 2 + b ^ 2 * (M + 2 * s) ^ 2 - M * (M + 1) * u) := by
      rw [hu]; ring
    linarith
  have hMs : M ^ 2 ≤ (M + 2 * s) ^ 2 := by
    have : 0 ≤ s * (M + s) := by positivity
    linarith
  have hb2 : b ^ 2 * M ^ 2 ≤ b ^ 2 * (M + 2 * s) ^ 2 :=
    mul_le_mul_of_nonneg_left hMs (sq_nonneg b)
  have F : u ^ 2 + b ^ 2 * M ^ 2 < M * (M + 1) * u := by linarith
  have hu_le : u ≤ b ^ 2 := by
    have : 0 ≤ M * s := by positivity
    rw [hu]; linarith [sq_nonneg s]
  have G : b ^ 2 * M < (M + 1) * u := by
    have h1 : M * (b ^ 2 * M) < M * ((M + 1) * u) := by linarith [sq_nonneg u]
    exact lt_of_mul_lt_mul_left h1 hMpos.le
  refine ⟨by rw [hu] at G; nlinarith, ?_⟩
  have hb0 : 0 ≤ b ^ 2 * M ^ 2 := by positivity
  have hupos : 0 < u := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have : M * (M + 1) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    nlinarith [sq_nonneg u]
  have huM : u < M := by
    have h1 : M ^ 2 * u ≤ M ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left hu_le (sq_nonneg M)
    have h2 : u * u < u * M := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hupos.le
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have h3 : 0 < (M - u) * (M ^ 2 - u) := mul_pos (by linarith) (by linarith)
  have h4 : M ^ 2 * b ^ 2 < M ^ 2 * M := by nlinarith
  exact lt_of_mul_lt_mul_left h4 (sq_nonneg M)

/-- The row `(2, 2)` in real coordinates (`B = b²`). -/
lemma poly_two (s B : ℝ) (hs : 0 < s) (h1 : 12 * s + 4 * s ^ 2 < B) (h2 : B < 3) :
    s ^ 2 + B ≤ (7 / 4) ^ 2 ∧
      2 * (7 / 4) * (s ^ 2 + B) ^ 2
        ≤ (4 * B + 6 * s * B - 6 * s - 4 * s ^ 2 - 2 * s ^ 3) * ((1 - s) ^ 2 + B) := by
  have hs4 : s ≤ 1 / 4 := by nlinarith [sq_nonneg s]
  have hsB : 12 * s ≤ B := by nlinarith [sq_nonneg s]
  have hss : s ^ 2 ≤ s / 4 := by nlinarith
  have hs3 : s ^ 3 ≤ s / 16 := by
    have : s ^ 3 = s * s ^ 2 := by ring
    rw [this]; nlinarith
  have hsb : 0 ≤ s * B := by nlinarith
  have hB : 0 < B := by nlinarith
  have hcub : 10 / 3 * B ≤ 4 * B + 6 * s * B - 6 * s - 4 * s ^ 2 - 2 * s ^ 3 := by linarith
  have hvv : 9 / 16 + B ≤ (1 - s) ^ 2 + B := by nlinarith
  have hL : 10 / 3 * B * (9 / 16 + B)
      ≤ (4 * B + 6 * s * B - 6 * s - 4 * s ^ 2 - 2 * s ^ 3) * ((1 - s) ^ 2 + B) :=
    mul_le_mul hcub hvv (by positivity) (by linarith)
  have hr : s ^ 2 + B ≤ 49 / 48 * B := by linarith
  have hR : (s ^ 2 + B) ^ 2 ≤ (49 / 48 * B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr 2
  have hBB : B ^ 2 ≤ 3 * B := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  nlinarith

/-- The row `(2, 3)` in real coordinates (`B = b²`). -/
lemma poly_three (s B : ℝ) (hs : 0 < s) (h1 : 20 * s + 5 * s ^ 2 < B) (h2 : B < 4) :
    s ^ 2 + B ≤ (203 / 100) ^ 2 ∧
      2 * (203 / 100) * (s ^ 2 + B) ^ 2
        ≤ (6 * B + 6 * s * B - 12 * s - 6 * s ^ 2 - 2 * s ^ 3) * ((1 - s) ^ 2 + B) := by
  have hs5 : s ≤ 1 / 5 := by nlinarith [sq_nonneg s]
  have hsB : 20 * s ≤ B := by nlinarith [sq_nonneg s]
  have hss : s ^ 2 ≤ s / 5 := by nlinarith
  have hs3 : s ^ 3 ≤ s / 25 := by
    have : s ^ 3 = s * s ^ 2 := by ring
    rw [this]; nlinarith
  have hsb : 0 ≤ s * B := by nlinarith
  have hB : 0 < B := by nlinarith
  have hcub : 5 * B ≤ 6 * B + 6 * s * B - 12 * s - 6 * s ^ 2 - 2 * s ^ 3 := by linarith
  have hvv : B ≤ (1 - s) ^ 2 + B := by nlinarith
  have hL : 5 * B * B
      ≤ (6 * B + 6 * s * B - 12 * s - 6 * s ^ 2 - 2 * s ^ 3) * ((1 - s) ^ 2 + B) :=
    mul_le_mul hcub hvv hB.le (by linarith)
  have hr : s ^ 2 + B ≤ 101 / 100 * B := by linarith
  have hR : (s ^ 2 + B) ^ 2 ≤ (101 / 100 * B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr 2
  refine ⟨by nlinarith, ?_⟩
  nlinarith

/-- `|q| < 1` for `q = 1 + S_{m,2}(1 - v)`, in the coordinates `s = 1 - Re v`, `b = Im v`. -/
lemma crescent_of_norm_lt (m : ℕ) (v : ℂ) (hq : ‖1 + shiftedS m 2 (1 - v)‖ < 1) :
    (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)
        + 2 * (((m : ℝ) + 1) * (1 - v.re) + (1 - v.re) ^ 2 - v.im ^ 2)) ^ 2
      + (2 * v.im * (((m : ℝ) + 1) + 2 * (1 - v.re))) ^ 2
      < (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) ^ 2 := by
  set s := 1 - v.re with hsdef
  set b := v.im with hbdef
  set M : ℝ := (m : ℝ) + 1 with hMdef
  have hMpos : 0 < M := by positivity
  have hqre : (1 + shiftedS m 2 (1 - v)).re
      = (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) / (M * (M + 1)) := by
    rw [shiftedS_two]
    have e1 : 2 / ((m : ℂ) + 2) = ((2 / ((m : ℝ) + 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : 2 / (((m : ℂ) + 2) * ((m : ℂ) + 1))
        = ((2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      pow_two, Complex.mul_re, Complex.one_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    rw [hMdef, hsdef, hbdef]
    field_simp
    ring
  have hqim : (1 + shiftedS m 2 (1 - v)).im = -(2 * b * (M + 2 * s)) / (M * (M + 1)) := by
    rw [shiftedS_two]
    have e1 : 2 / ((m : ℂ) + 2) = ((2 / ((m : ℝ) + 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : 2 / (((m : ℂ) + 2) * ((m : ℂ) + 1))
        = ((2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      pow_two, Complex.mul_im, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    rw [hMdef, hsdef, hbdef]
    field_simp
    ring
  have hNpos : 0 < M * (M + 1) := by positivity
  have h1 : Complex.normSq (1 + shiftedS m 2 (1 - v)) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_nonneg (1 + shiftedS m 2 (1 - v))
    nlinarith
  rw [Complex.normSq_apply, hqre, hqim] at h1
  have key : ∀ A B D : ℝ, 0 < D → A / D * (A / D) + B / D * (B / D) < 1 →
      A ^ 2 + B ^ 2 < D ^ 2 := by
    intro A B D hD hh
    have e : A / D * (A / D) + B / D * (B / D) = (A ^ 2 + B ^ 2) / D ^ 2 := by
      field_simp
    rw [e, div_lt_one (by positivity)] at hh
    exact hh
  have := key _ _ _ hNpos h1
  rw [neg_sq] at this
  exact this

/-- `Re fejer2_m(1 - 1/v) ≥ 0` from a bound `|ν| ≤ ρ`, `|ν| ≤ |v|` and the polynomial inequality
`2ρ |ν|⁴ ≤ Re(m(m+1)ν - 2mν² + 2ν³) |v|²`, for `m ≥ 2`. -/
lemma re_fejer2_of_bound (m : ℕ) (hm : 2 ≤ m) (v : ℂ) (hv : v ≠ 0) (ρ : ℝ)
    (hρ : ‖v - 1‖ ≤ ρ) (hη : ‖v - 1‖ ≤ ‖v‖)
    (hmain : 2 * ρ * ‖v - 1‖ ^ 4
      ≤ ((m : ℂ) * (m + 1) * (v - 1) - 2 * m * (v - 1) ^ 2 + 2 * (v - 1) ^ 3).re * ‖v‖ ^ 2) :
    0 ≤ (fejer2 m (1 - v⁻¹)).re := by
  set ν := v - 1 with hνdef
  set η := 1 - v⁻¹ with hηdef
  have hη1 : η ≠ 1 := by
    rw [hηdef]; intro h
    have : v⁻¹ = 0 := by linear_combination -h
    exact hv (inv_eq_zero.mp this)
  have hην : η / (1 - η) = ν := by
    rw [hηdef, hνdef]
    have : (1 : ℂ) - (1 - v⁻¹) = v⁻¹ := by ring
    rw [this]
    field_simp
  have hηe : η = ν / v := by rw [hηdef, hνdef]; field_simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hηn : ‖η‖ = ‖ν‖ / ‖v‖ := by rw [hηe, norm_div]
  have hηle : ‖η‖ ≤ 1 := by rw [hηn, div_le_one hvpos]; exact hη
  rw [fejer2_nu m η hη1, hην]
  have split : (m : ℂ) * (m + 1) * ν - 2 * m * ν ^ 2 + 2 * ν ^ 3 * (1 - η ^ m)
      = ((m : ℂ) * (m + 1) * ν - 2 * m * ν ^ 2 + 2 * ν ^ 3) - 2 * (ν ^ 3 * η ^ m) := by ring
  rw [split, Complex.sub_re]
  have hre2 : (2 * (ν ^ 3 * η ^ m)).re ≤ 2 * ‖ν‖ ^ 3 * ‖η‖ ^ 2 := by
    have e : (2 * (ν ^ 3 * η ^ m)).re = 2 * (ν ^ 3 * η ^ m).re := by simp [Complex.mul_re]
    rw [e]
    have h1 := Complex.re_le_norm (ν ^ 3 * η ^ m)
    rw [norm_mul, norm_pow, norm_pow] at h1
    have h2 : ‖η‖ ^ m ≤ ‖η‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hηle hm
    have h3 : ‖ν‖ ^ 3 * ‖η‖ ^ m ≤ ‖ν‖ ^ 3 * ‖η‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hb : 2 * ‖ν‖ ^ 3 * ‖η‖ ^ 2 ≤ 2 * ρ * ‖ν‖ ^ 4 / ‖v‖ ^ 2 := by
    rw [hηn, div_pow]
    have e : 2 * ‖ν‖ ^ 3 * (‖ν‖ ^ 2 / ‖v‖ ^ 2) = (2 * ‖ν‖ * ‖ν‖ ^ 4) / ‖v‖ ^ 2 := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ ‖ν‖ ^ 4 := by positivity
    nlinarith
  have hc : 2 * ρ * ‖ν‖ ^ 4 / ‖v‖ ^ 2
      ≤ ((m : ℂ) * (m + 1) * ν - 2 * m * ν ^ 2 + 2 * ν ^ 3).re := by
    rw [div_le_iff₀ (by positivity)]; exact hmain
  linarith

/-- The rows `(2, 2)` and `(2, 3)`. -/
theorem key_two_small (m : ℕ) (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (v : ℂ) : KeyAt 2 m v := by
  refine key_of_crescent 2 m (by norm_num) v fun hre hq => ?_
  have hcres := crescent_of_norm_lt m v hq
  set s := 1 - v.re with hsdef
  set b := v.im with hbdef
  have hs : 0 < s := by rw [hsdef]; linarith
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  obtain ⟨H1, H2⟩ := crescent_bounds_small ((m : ℝ) + 1) s b hM hs hcres
  have hv : v ≠ 0 := by
    intro h
    have h1 : s = 1 := by rw [hsdef, h]; simp
    rw [h1] at H1
    nlinarith
  have hνn : ‖v - 1‖ ^ 2 = s ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hsdef, hbdef]; ring
  have hvn : ‖v‖ ^ 2 = (1 - s) ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hsdef, hbdef]; ring
  have hcub : ((m : ℂ) * (m + 1) * (v - 1) - 2 * m * (v - 1) ^ 2 + 2 * (v - 1) ^ 3).re
      = 2 * m * b ^ 2 - m * (m + 1) * s - 2 * m * s ^ 2 - 2 * s ^ 3 + 6 * s * b ^ 2 := by
    rw [re_cubic]
    have e1 : (v - 1).re = -s := by rw [hsdef]; simp
    have e2 : (v - 1).im = b := by rw [hbdef]; simp
    rw [e1, e2]; ring
  -- `‖ν‖ ≤ ‖v‖` from `s ≤ 1/2`
  have hηgen : s ≤ 1 / 2 → ‖v - 1‖ ≤ ‖v‖ := by
    intro hs2
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hνn, hvn]
    nlinarith
  have hρgen : ∀ ρ : ℝ, 0 ≤ ρ → s ^ 2 + b ^ 2 ≤ ρ ^ 2 → ‖v - 1‖ ≤ ρ := by
    intro ρ hρ h
    rw [← sq_le_sq₀ (norm_nonneg _) hρ, hνn]; exact h
  have h4 : ‖v - 1‖ ^ 4 = (s ^ 2 + b ^ 2) ^ 2 := by rw [← hνn]; ring
  apply one_le_norm_of_re_nonneg
  apply re_shiftedS_two_left_nonneg
  interval_cases m
  · obtain ⟨hr, hp⟩ := poly_two s (b ^ 2) hs (by have := H1; norm_num at this; linarith)
      (by have := H2; norm_num at this; linarith)
    have hs4 : s ≤ 1 / 4 := by
      have h1 := H1; have h2 := H2; norm_num at h1 h2; nlinarith [sq_nonneg s]
    refine re_fejer2_of_bound 2 le_rfl v hv (7 / 4) (hρgen _ (by norm_num) hr)
      (hηgen (by linarith)) ?_
    rw [h4, hvn, hcub]
    refine hp.trans (le_of_eq ?_)
    push_cast; ring
  · obtain ⟨hr, hp⟩ := poly_three s (b ^ 2) hs (by have := H1; norm_num at this; linarith)
      (by have := H2; norm_num at this; linarith)
    have hs5 : s ≤ 1 / 5 := by
      have h1 := H1; have h2 := H2; norm_num at h1 h2; nlinarith [sq_nonneg s]
    refine re_fejer2_of_bound 3 (by norm_num) v hv (203 / 100) (hρgen _ (by norm_num) hr)
      (hηgen (by linarith)) ?_
    rw [h4, hvn, hcub]
    refine hp.trans (le_of_eq ?_)
    push_cast; ring

/-- The key inequality for every pair with a multiplicity at most `2`. -/
theorem key_of_min_le_two (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : k ≤ 2 ∨ m ≤ 2) (v : ℂ) :
    KeyAt k m v := by
  have row : ∀ a b : ℕ, 1 ≤ b → a ≤ 2 → 1 ≤ a → ∀ w : ℂ, KeyAt a b w := by
    intro a b hb ha2 ha1 w
    interval_cases a
    · exact key_one b w
    · rcases (show b = 1 ∨ (2 ≤ b ∧ b ≤ 3) ∨ 4 ≤ b by omega) with h1 | h23 | h4
      · subst h1; exact key_swap 2 1 w (key_one 2 w⁻¹)
      · exact key_two_small b h23.1 h23.2 w
      · exact key_two b h4 w
  rcases h with h | h
  · exact row k m hm h hk v
  · exact key_swap k m v (row m k hk h hm v⁻¹)

/-- The dual mean value conjecture for every polynomial with exactly two distinct critical points
one of which has multiplicity at most `2` (all degrees `n`, the other multiplicity arbitrary). -/
theorem statement_of_mult_le_two (n : ℕ) (f : Polynomial ℂ) (hf : InPn n f)
    (h2 : TwoCriticalValues f)
    (hmult : ∃ z ∈ (Polynomial.derivative f).roots,
      (Polynomial.derivative f).roots.count z ≤ 2) :
    ∃ ζ ∈ (Polynomial.derivative f).roots, (1 : ℝ) / n ≤ ‖f.eval ζ / ζ‖ := by
  refine statement_of_key_on (fun k m => k ≤ 2 ∨ m ≤ 2)
    (fun k m hk hm h v _ _ => key_of_min_le_two k m hk hm h v) n f hf h2 ?_
  intro u v _ hS
  obtain ⟨z, hz, hc⟩ := hmult
  have hz' : z ∈ ({u, v} : Finset ℂ) := by rw [← hS]; exact Multiset.mem_toFinset.mpr hz
  rcases Finset.mem_insert.mp hz' with h | h
  · left; rw [← h]; exact hc
  · right; rw [Finset.mem_singleton.mp h] at hc; exact hc

end DualMeanValueTwo
