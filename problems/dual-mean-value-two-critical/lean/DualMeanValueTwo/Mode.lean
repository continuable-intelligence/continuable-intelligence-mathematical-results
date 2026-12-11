import DualMeanValueTwo.Split

set_option autoImplicit false

/-!
# The symmetric split at the mode

Split the `v`-plane by the disk tangent to `Re v = 1` at `v = 1` with diameter `D = (k+m)/k` in
`x = 1 - v`. Then `D/(D-1) = (k+m)/m`, so the complementary condition on `ζ = 1 - 1/v` is the same
kind of disk for the swapped pair. With `ModeBound K M`: `|1 + S_{M,K}(x)| ≥ 1` on the closed disk
with diameter `[0, (K+M)/K]` (in `u = 1/x`: the half-plane right of the mode `K/(K+M)` of the
Beta weight `s^K (1-s)^M`), the key inequality at `(k, m)` follows from `ModeBound k m` and
`ModeBound m k` (`key_of_mode`), and `Statement` from the mode bound on the open pairs
(`statement_of_mode`). No convexity condition enters.
-/

namespace DualMeanValueTwo

open Complex

/-- The modulus bound at the mode for the pair `(K, M)`: `|1 + S_{M,K}(x)| ≥ 1` on the closed disk
with diameter `[0, (K+M)/K]`. -/
def ModeBound (K M : ℕ) : Prop :=
  ∀ x : ℂ, Complex.normSq x ≤ (((K : ℝ) + M) / K) * x.re → 1 ≤ ‖1 + shiftedS M K x‖

/-- Outside the disk with diameter `[0, D]` in `x = 1 - v` (`D > 1`), the point `ζ = 1 - 1/v` lies
in the disk with diameter `[0, D/(D-1)]`. -/
lemma zeta_mem_of_not_mem (D : ℝ) (hD : 1 < D) (v : ℂ)
    (hd : ¬ Complex.normSq (1 - v) ≤ D * (1 - v).re) :
    Complex.normSq (1 - v⁻¹) ≤ D / (D - 1) * (1 - v⁻¹).re := by
  rw [not_le] at hd
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hd
    linarith
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  have hn' : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
  have hd' : D * (1 - v.re) < Complex.normSq v - 2 * v.re + 1 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at hd
    rw [hn']; nlinarith
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im,
    Complex.one_re, Complex.one_im]
  set n := Complex.normSq v
  have e : (1 - v.re / n) * (1 - v.re / n) + (0 - -v.im / n) * (0 - -v.im / n)
      = 1 - 2 * (v.re / n) + (v.re * v.re + v.im * v.im) / (n * n) := by ring
  have e2 : (v.re * v.re + v.im * v.im) / (n * n) = 1 / n := by
    rw [← hn']; field_simp
  rw [e, e2]
  have hm1 : (0 : ℝ) < D - 1 := by linarith
  have key : D / (D - 1) * (1 - v.re / n) - (1 - 2 * (v.re / n) + 1 / n)
      = ((n - 2 * v.re + 1) - D * (1 - v.re)) / ((D - 1) * n) := by
    field_simp; ring
  have : 0 ≤ ((n - 2 * v.re + 1) - D * (1 - v.re)) / ((D - 1) * n) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- `ModeBound` is satisfiable: the pair `(1, M)` (`q = 1 + x/(M+1)`, `Re x ≥ 0` on the disk). -/
theorem modeBound_one (M : ℕ) : ModeBound 1 M := by
  intro x hx
  rw [shiftedS_one_right]
  apply one_le_norm_of_re_nonneg
  have hpos : (0 : ℝ) < ((1 : ℕ) : ℝ) + M := by positivity
  have hre : 0 ≤ x.re := by
    have h0 := Complex.normSq_nonneg x
    have : 0 ≤ (((1 : ℕ) : ℝ) + M) / ((1 : ℕ) : ℝ) * x.re := le_trans h0 hx
    rw [Nat.cast_one, div_one] at this
    have hM : (0 : ℝ) < 1 + (M : ℝ) := by positivity
    exact (mul_nonneg_iff_of_pos_left hM).mp this
  have e : x / ((M : ℂ) + 1) = ((1 / ((M : ℝ) + 1) : ℝ) : ℂ) * x := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  positivity

/-- The symmetric split: the mode bounds of `(k, m)` and of `(m, k)` give the key inequality at
every `v`. -/
theorem key_of_mode (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : ModeBound k m)
    (hp : ModeBound m k) (v : ℂ) : KeyAt k m v := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 1 < ((k : ℝ) + m) / k := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  unfold KeyAt
  by_cases hd : Complex.normSq (1 - v) ≤ ((k : ℝ) + m) / k * (1 - v).re
  · exact Or.inr (hq (1 - v) hd)
  · left
    have hζ := zeta_mem_of_not_mem _ hD v hd
    have hR : ((k : ℝ) + m) / k / (((k : ℝ) + m) / k - 1) = ((m : ℝ) + k) / m := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [show ((k : ℝ) + m) / k - 1 = (m : ℝ) / k by field_simp; ring]
      field_simp
      ring
    rw [hR] at hζ
    exact hp _ hζ

/-- The reduction of `Statement` to the mode bound on the open pairs: for `k ≥ 4`, `m ≥ k + 2`,
the mode bounds of `(k, m)` and of `(m, k)`. -/
theorem statement_of_mode
    (H : ∀ k m : ℕ, 4 ≤ k → k + 2 ≤ m → ModeBound k m ∧ ModeBound m k) : Statement := by
  refine statement_of_key fun k m hk hm v _ _ => (?_ : KeyAt k m v)
  by_cases h3 : k ≤ 3 ∨ m ≤ 3
  · rcases h3 with h | h
    · by_cases h2 : k ≤ 2
      · exact key_of_min_le_two k m hk hm (Or.inl h2) v
      · by_cases hm2 : m ≤ 2
        · exact key_of_min_le_two k m hk hm (Or.inr hm2) v
        · obtain rfl : k = 3 := by omega
          exact key_three m (by omega) v
    · by_cases h2 : m ≤ 2
      · exact key_of_min_le_two k m hk hm (Or.inr h2) v
      · by_cases hk2 : k ≤ 2
        · exact key_of_min_le_two k m hk hm (Or.inl hk2) v
        · obtain rfl : m = 3 := by omega
          exact key_swap k 3 v (key_three k (by omega) v⁻¹)
  by_cases hc : k ≤ m + 1 ∧ m ≤ k + 1
  · exact key_of_close k m hc.1 hc.2 v
  rcases Nat.lt_or_ge (k + 1) m with hkm | hkm
  · obtain ⟨hq, hp⟩ := H k m (by omega) hkm
    exact key_of_mode k m hk hm hq hp v
  · obtain ⟨hq, hp⟩ := H m k (by omega) (by omega)
    exact key_swap k m v (key_of_mode m k hm hk hq hp v⁻¹)

end DualMeanValueTwo
