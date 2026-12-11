import SwitchedLyapunovPieces.Key

set_option autoImplicit false

/-!
# The lower bound for one form and the three theorems
-/

namespace SwitchedLyapunovPieces

open Matrix

/-- **The key lemma.** For `κ < k ≤ min m n` there is a system with a certificate with `m` pieces of
rate `a` such that every form `P` is violated with the factor `κ` by some transition whose duration
lies in a prescribed interval. -/
theorem exists_system {n m N k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (hkm : k ≤ m) (hN : 2 ≤ N) (a : ℝ)
    {κ : ℝ} (hκ : κ < k) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ < τ₁) :
    ∃ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a ∧
      ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef → ∃ t Φ x, Transition A t Φ ∧ τ₀ ≤ t ∧ t ≤ τ₁ ∧
        κ * (Real.exp (-2 * a * t) * quad P x) < quad P (Φ *ᵥ x) := by
  obtain ⟨A, hA, hmax⟩ := exists_system_max (m' := 1) hk0 hk hkm le_rfl hN hk0 (by omega) a hκ hτ₀
    hτ
  refine ⟨A, hA, fun P hP => ?_⟩
  obtain ⟨t, Φ, x, hΦ, h0, h1, hx⟩ := hmax (fun _ => P) fun _ => hP
  have hone : ∀ x : Fin n → ℝ, maxQuad (fun _ : Fin 1 => P) x = quad P x := fun x => ciSup_unique
  rw [hone, hone] at hx
  exact ⟨t, Φ, x, hΦ, h0, h1, hx⟩

/-- With `m` pieces the factor `min m n` suffices. -/
theorem HasMaxQuad.hasQuad_min {n m N : ℕ} (hm : 1 ≤ m) {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {a : ℝ} (h : HasMaxQuad A m a) : HasQuad A (min m n : ℕ) a := by
  rcases le_total m n with hmn | hmn
  · rw [min_eq_left hmn]
    exact h.hasQuad hm
  · rw [min_eq_right hmn]
    exact (h.expBounded hm).hasQuad

/-- **The ratio.** -/
theorem ratio_main : RatioStatement := by
  intro n m N hn hm hN a
  refine ⟨fun A hA => hA.hasQuad_min hm, fun κ hκ => ?_⟩
  by_contra hlt
  obtain ⟨A, hA, hP⟩ := exists_system (k := min m n) (by omega) (min_le_right _ _)
    (min_le_left _ _) hN a (not_le.1 hlt) zero_le_one one_lt_two
  obtain ⟨P, hPpos, hPdecay⟩ := hκ A hA
  obtain ⟨t, Φ, x, hΦ, -, -, hx⟩ := hP P hPpos
  exact absurd (hPdecay t Φ hΦ x) (not_le.2 hx)

/-- **The time span.** -/
theorem dwell_main : DwellStatement := by
  intro n m N hn hm hN a ha
  have hk0 : 0 < min m n := by omega
  have hkR : (0 : ℝ) < (min m n : ℕ) := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ (min m n : ℕ) := by exact_mod_cast hk0
  refine ⟨⟨div_nonneg (Real.log_nonneg hk1) (by linarith), fun A hA => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨P, hP, hdecay⟩ := hA.hasQuad_min hm
    refine ⟨P, hP, fun t Φ hΦ ht x => (hdecay t Φ hΦ x).trans ?_⟩
    rw [div_le_iff₀ (by linarith)] at ht
    have h1 : (min m n : ℕ) * Real.exp (-2 * a * t) ≤ 1 := by
      rw [← Real.exp_log hkR, ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 (quad_nonneg hP.posSemidef x)).trans (one_mul _).le
  · obtain ⟨hτ0, hτA⟩ := hτ
    by_contra hlt
    obtain ⟨τ₁, h1, h2⟩ := exists_between (not_le.1 hlt)
    have hκ : Real.exp (2 * a * τ₁) < (min m n : ℕ) := by
      rw [← Real.lt_log_iff_exp_lt hkR]
      rw [lt_div_iff₀ (by linarith)] at h2
      linarith
    obtain ⟨A, hA, hP⟩ := exists_system hk0 (min_le_right _ _) (min_le_left _ _) hN a hκ hτ0 h1
    obtain ⟨P, hPpos, hPdecay⟩ := hτA A hA
    obtain ⟨t, Φ, x, hΦ, ht0, ht1, hx⟩ := hP P hPpos
    refine absurd (hPdecay t Φ hΦ ht0 x) (not_le.2 (lt_of_le_of_lt ?_ hx))
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (quad_nonneg hPpos.posSemidef x) (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ 2 * a)
    linarith

/-- **Bounded solutions.** -/
theorem stable_main : StableStatement := by
  intro n N hn hN a
  refine ⟨fun A hA => hA.hasQuad, fun κ hκ => ?_⟩
  by_contra hlt
  obtain ⟨A, hA, hP⟩ := exists_system (m := n) hn le_rfl le_rfl hN a (not_le.1 hlt) zero_le_one
    one_lt_two
  obtain ⟨P, hPpos, hPdecay⟩ := hκ A (hA.expBounded hn)
  obtain ⟨t, Φ, x, hΦ, -, -, hx⟩ := hP P hPpos
  exact absurd (hPdecay t Φ hΦ x) (not_le.2 hx)

end SwitchedLyapunovPieces
