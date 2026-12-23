import PairMortalityFinite.Invariant

/-!
# The real place: immortality for `|ρ| ≥ archBound H`

With `a, b, c, d = |h₁₁|, |h₁₂|, |h₂₁|, |h₂₂|` (all positive), `K = max(a/c, 2b/d)`
(`ratioBound`) and `κ = min(a/c, b/(2d))` (`lowBound`), the cone
`ArchGood H u : u₂ ≠ 0, κ |u₂| ≤ |u₁| ≤ K |u₂|` contains `H e₁ = (h₁₁, h₂₁)` and is kept by every
step `u ↦ H (u₁, t u₂)`:

* `t = 0` (the member `k = 0`): the image is `u₁ (h₁₁, h₂₁)`;
* `|t| = |1 - ρᵏ| ≥ |ρ| - 1 ≥ 2K(a + Kc)/b` (`one_sub_pow_abs`): the terms `h₁₂ t u₂`, `h₂₂ t u₂`
  dominate by the triangle inequality, and the two scalar inequalities of `arch_core`
  (`b s + aK ≤ K(d s - cK)` and `κ(d s + cK) ≤ b s - aK` for `s b ≥ 2K(a + Kc)`) close the cone.

`archBound H = 1 + 2K(a + Kc)/b` is the threshold this computation needs; no case is checked by
search.
-/

set_option autoImplicit false

namespace PairMortalityFinite

open Matrix PairMortalityThree PairMortalityOrbit

theorem arch_core (a b c d K κ s Y : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hκ0 : 0 < κ) (hκK : κ ≤ K) (hκd : 2 * d * κ ≤ b) (hKd : 2 * b ≤ K * d)
    (hs : 2 * K * (a + K * c) ≤ s * b) (hY : 0 < Y) :
    0 < d * s * Y - c * K * Y ∧ b * s * Y + a * K * Y ≤ K * (d * s * Y - c * K * Y) ∧
      κ * (d * s * Y + c * K * Y) ≤ b * s * Y - a * K * Y := by
  have hK : 0 < K := lt_of_lt_of_le hκ0 hκK
  have hA : 0 < a + K * c := by positivity
  have hsb : 0 < s * b := lt_of_lt_of_le (by positivity) hs
  have hs0 : 0 < s := pos_of_mul_pos_left hsb hb.le
  have hU : b * s * Y + a * K * Y ≤ K * (d * s * Y - c * K * Y) := by
    have h1 : 2 * b * (s * Y) ≤ K * d * (s * Y) := mul_le_mul_of_nonneg_right hKd (by positivity)
    have h2 : 2 * K * (a + K * c) * Y ≤ s * b * Y := mul_le_mul_of_nonneg_right hs hY.le
    nlinarith [mul_pos hK hA, mul_pos (mul_pos hK hA) hY]
  refine ⟨?_, hU, ?_⟩
  · have : 0 < K * (d * s * Y - c * K * Y) := lt_of_lt_of_le (by positivity) hU
    exact pos_of_mul_pos_right this hK.le
  · have h1 : 2 * d * κ * (s * Y) ≤ b * (s * Y) := mul_le_mul_of_nonneg_right hκd (by positivity)
    have h2 : 2 * K * (a + K * c) * Y ≤ s * b * Y := mul_le_mul_of_nonneg_right hs hY.le
    have h3 : κ * c * K * Y ≤ K * c * K * Y := by
      have := mul_le_mul_of_nonneg_right hκK (show 0 ≤ c * K * Y by positivity)
      linarith
    nlinarith

theorem abs_add_lower (x y : ℚ) : |y| - |x| ≤ |x + y| := by
  have h := abs_sub_abs_le_abs_sub y (-x)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h
  exact h

/-- `κ(H) = min(|h₁₁ / h₂₁|, |h₁₂| / (2 |h₂₂|))`. -/
def lowBound (H : Matrix (Fin 2) (Fin 2) ℚ) : ℚ :=
  min (|H 0 0| / |H 1 0|) (|H 0 1| / (2 * |H 1 1|))

/-- The real invariant set. -/
def ArchGood (H : Matrix (Fin 2) (Fin 2) ℚ) (u : Fin 2 → ℚ) : Prop :=
  u 1 ≠ 0 ∧ lowBound H * |u 1| ≤ |u 0| ∧ |u 0| ≤ ratioBound H * |u 1|

theorem one_sub_pow_abs (ρ : ℚ) (hρ : 1 ≤ |ρ|) (k : ℕ) (hk : k ≠ 0) :
    |ρ| - 1 ≤ |1 - ρ ^ k| := by
  have h := abs_sub_abs_le_abs_sub (ρ ^ k) 1
  rw [abs_one, abs_sub_comm, abs_pow] at h
  have := le_self_pow₀ hρ hk
  linarith

theorem not_mortal_of_large (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : ∀ i j, H i j ≠ 0)
    (hρ : archBound H ≤ |ρ|) :
    ¬ Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  have ha : 0 < |H 0 0| := abs_pos.2 (hH 0 0)
  have hb : 0 < |H 0 1| := abs_pos.2 (hH 0 1)
  have hc : 0 < |H 1 0| := abs_pos.2 (hH 1 0)
  have hd : 0 < |H 1 1| := abs_pos.2 (hH 1 1)
  set K := ratioBound H with hKdef
  set κ := lowBound H with hκdef
  have hκ0 : 0 < κ := lt_min (div_pos ha hc) (div_pos hb (by positivity))
  have hκac : κ ≤ |H 0 0| / |H 1 0| := min_le_left _ _
  have hKac : |H 0 0| / |H 1 0| ≤ K := le_max_left _ _
  have hκK : κ ≤ K := hκac.trans hKac
  have hκd : 2 * |H 1 1| * κ ≤ |H 0 1| := by
    have h' : κ ≤ |H 0 1| / (2 * |H 1 1|) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  have hKd : 2 * |H 0 1| ≤ K * |H 1 1| := by
    have := le_max_right (|H 0 0| / |H 1 0|) (2 * |H 0 1| / |H 1 1|)
    rw [div_le_iff₀ hd] at this
    exact this
  have hκc : κ * |H 1 0| ≤ |H 0 0| := (le_div_iff₀ hc).1 hκac
  have hKc : |H 0 0| ≤ K * |H 1 0| := (div_le_iff₀ hc).1 hKac
  have hK0 : 0 < K := lt_of_lt_of_le hκ0 hκK
  have hT : 2 * K * (|H 0 0| + K * |H 1 0|) / |H 0 1| ≤ |ρ| - 1 := by
    have : archBound H = 1 + 2 * K * (|H 0 0| + K * |H 1 0|) / |H 0 1| := rfl
    linarith
  have hρ1 : 1 ≤ |ρ| := by
    have : 0 ≤ 2 * K * (|H 0 0| + K * |H 1 0|) / |H 0 1| := by positivity
    linarith
  refine not_mortal_of_invariant ρ H (ArchGood H) ?_ ?_ ?_
  · exact ⟨by simp [vec_one, hH 1 0], by simpa [vec_zero, vec_one] using hκc,
      by simpa [vec_zero, vec_one] using hKc⟩
  · rintro k u ⟨hu1, hlo, hhi⟩
    have hu0 : u 0 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlo
      have : 0 < κ * |u 1| := mul_pos hκ0 (abs_pos.2 hu1)
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, sub_self, zero_mul]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [vec_zero, vec_one] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, abs_mul]
      · exact mul_ne_zero (hH 1 0) hu0
      · nlinarith [abs_pos.2 hu0]
      · nlinarith [abs_pos.2 hu0]
    · set t := 1 - ρ ^ k with ht
      have hts : |ρ| - 1 ≤ |t| := one_sub_pow_abs ρ hρ1 k hk.ne'
      have hs : 2 * K * (|H 0 0| + K * |H 1 0|) ≤ |t| * |H 0 1| := by
        rw [← div_le_iff₀ hb]
        linarith
      obtain ⟨hpos, hU, hL⟩ := arch_core |H 0 0| |H 0 1| |H 1 0| |H 1 1| K κ |t| |u 1|
        ha hb hc hκ0 hκK hκd hKd hs (abs_pos.2 hu1)
      have l0 := abs_add_lower (H 0 0 * u 0) (H 0 1 * (t * u 1))
      have l1 := abs_add_lower (H 1 0 * u 0) (H 1 1 * (t * u 1))
      have u0' := abs_add_le (H 0 0 * u 0) (H 0 1 * (t * u 1))
      have u1' := abs_add_le (H 1 0 * u 0) (H 1 1 * (t * u 1))
      simp only [abs_mul] at l0 l1 u0' u1'
      have e1 : |H 0 0| * |u 0| ≤ |H 0 0| * (K * |u 1|) := mul_le_mul_of_nonneg_left hhi ha.le
      have e2 : |H 1 0| * |u 0| ≤ |H 1 0| * (K * |u 1|) := mul_le_mul_of_nonneg_left hhi hc.le
      have hY := abs_pos.2 hu1
      have lo1 : |H 1 1| * |t| * |u 1| - |H 1 0| * K * |u 1| ≤
          |H 1 0 * u 0 + H 1 1 * (t * u 1)| := by nlinarith
      have hi1 : |H 1 0 * u 0 + H 1 1 * (t * u 1)| ≤
          |H 1 1| * |t| * |u 1| + |H 1 0| * K * |u 1| := by nlinarith
      have lo0 : |H 0 1| * |t| * |u 1| - |H 0 0| * K * |u 1| ≤
          |H 0 0 * u 0 + H 0 1 * (t * u 1)| := by nlinarith
      have hi0 : |H 0 0 * u 0 + H 0 1 * (t * u 1)| ≤
          |H 0 1| * |t| * |u 1| + |H 0 0| * K * |u 1| := by nlinarith
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [vec_zero, vec_one, Matrix.cons_val_zero, Matrix.cons_val_one, ← hκdef, ← hKdef]
      · intro h0
        rw [h0, abs_zero] at lo1
        linarith
      · have := mul_le_mul_of_nonneg_left hi1 hκ0.le
        linarith
      · have := mul_le_mul_of_nonneg_left lo1 hK0.le
        linarith
  · exact fun u hu h0 => by
      obtain ⟨hu1, hlo, -⟩ := hu
      rw [h0, abs_zero] at hlo
      have : 0 < κ * |u 1| := mul_pos hκ0 (abs_pos.2 hu1)
      linarith

end PairMortalityFinite
