import BorceaDegreeFour.CertL
import BorceaDegreeFour.CertU

set_option autoImplicit false

/-!
# `CornerSplit` and the main statement (Proposition 18 and Theorem 1 of the note)

In `CornerSplit`, `b = s - t y`, `d = s + (1 - t) y`; with `u = t y`, `v = (1 - t) y` (real
coordinates `u₁ = t Re y`, `u₂ = t Im y`, `v₁ = (1 - t) Re y`, `v₂ = (1 - t) Im y`, `N = ‖y‖`) the
hypotheses of `CornerSplit` give the constraint inequalities of the certificates
(`u·v = t(1 - t)N²`, `Im y = u₂ + v₂`, `E₁ = E₂ = 0`, `16‖b‖‖d‖ ≤ 8(‖b‖² + ‖d‖²)`, and the
ball), so `pieceL_real` and `pieceU_real` (generated modules `CertL.lean`, `CertU.lean`) give the
two slice inequalities
(`sliceIneq_of_sliceQ`). Hence `cornerSplit : CornerSplit`, and with the reduction chain of
Proposition 9 and Lemmas 14-17 of the note (`statement_of_cornerSplit`) the main statement
`main : Statement`.
-/

namespace BorceaDegreeFour

/-- Real coordinates of the normal form. -/
lemma normal_coords (s t : ℝ) (y : ℂ) :
    (s : ℂ) - (t : ℂ) * y = ⟨s - t * y.re, -(t * y.im)⟩ ∧
      (s : ℂ) + (1 - (t : ℂ)) * y = ⟨s + (1 - t) * y.re, (1 - t) * y.im⟩ := by
  constructor <;> apply Complex.ext <;> simp

/-- The two pieces of `CornerSplit` hold. -/
theorem cornerSplit : CornerSplit := by
  intro s t y b d hb hd hs0 hs1 ht0 ht1 hy g1 g2 g3 hP _
  obtain ⟨cb, cd⟩ := normal_coords s t y
  rw [← hb] at cb
  rw [← hd] at cd
  have nb : ‖b‖ ^ 2 = (s - t * y.re) ^ 2 + (t * y.im) ^ 2 := by
    rw [cb, Complex.sq_norm, Complex.normSq_mk]; ring
  have nd : ‖d‖ ^ 2 = (s + (1 - t) * y.re) ^ 2 + ((1 - t) * y.im) ^ 2 := by
    rw [cd, Complex.sq_norm, Complex.normSq_mk]; ring
  have ny : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hN0 := norm_nonneg y
  have h1t : 0 ≤ 1 - t := by linarith
  have hB : 0 ≤ 8 * ((s - t * y.re) ^ 2 + (t * y.im) ^ 2) - (1 + ‖y‖) ^ 2 := by
    rw [← nb]; linarith
  have hD : 0 ≤ 8 * ((s + (1 - t) * y.re) ^ 2 + ((1 - t) * y.im) ^ 2) - (1 + ‖y‖) ^ 2 := by
    rw [← nd]; linarith
  have hP3 : 0 ≤ 8 * ((s - t * y.re) ^ 2 + (t * y.im) ^ 2 +
      ((s + (1 - t) * y.re) ^ 2 + ((1 - t) * y.im) ^ 2)) - (1 + ‖y‖) ^ 3 := by
    rw [← nb, ← nd]; linarith [two_mul_le_add_sq ‖b‖ ‖d‖]
  have hC : 0 ≤ 8 - (1 + ‖y‖) ^ 2 := by linarith
  have hI : 0 ≤ t * y.re * ((1 - t) * y.re) + t * y.im * ((1 - t) * y.im) := by
    have e : t * y.re * ((1 - t) * y.re) + t * y.im * ((1 - t) * y.im) =
        t * (1 - t) * (y.re ^ 2 + y.im ^ 2) := by ring
    rw [e]; exact mul_nonneg (mul_nonneg ht0 h1t) (by positivity)
  have hY : 0 ≤ t * y.im + (1 - t) * y.im := by
    have e : t * y.im + (1 - t) * y.im = y.im := by ring
    rw [e]; exact hy
  have hE1 : t * y.re * ((1 - t) * y.im) - t * y.im * ((1 - t) * y.re) = 0 := by ring
  have hE2 : ‖y‖ ^ 2 - ((t * y.re + (1 - t) * y.re) ^ 2 + (t * y.im + (1 - t) * y.im) ^ 2) = 0 := by
    rw [ny]; ring
  have hball : s ^ 2 + (t * y.re) ^ 2 + (t * y.im) ^ 2 + ((1 - t) * y.re) ^ 2 +
      ((1 - t) * y.im) ^ 2 + ‖y‖ ^ 2 ≤ s ^ 2 + 2 * ‖y‖ ^ 2 := by
    have e : (t * y.re) ^ 2 + (t * y.im) ^ 2 + ((1 - t) * y.re) ^ 2 + ((1 - t) * y.im) ^ 2 =
        ‖y‖ ^ 2 - 2 * (t * (1 - t) * ‖y‖ ^ 2) := by rw [ny]; ring
    linarith [mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg ‖y‖)]
  constructor
  · intro h5 h7
    have hBL : 0 ≤ 1 - (s ^ 2 + (t * y.re) ^ 2 + (t * y.im) ^ 2 + ((1 - t) * y.re) ^ 2 +
        ((1 - t) * y.im) ^ 2 + ‖y‖ ^ 2) := by
      have hs2 : s ^ 2 ≤ 49 / 100 := by
        have := mul_le_mul h7 h7 hs0 (by norm_num); linarith [sq s]
      have hy2 : ‖y‖ ^ 2 ≤ 1 / 25 := by
        have := mul_le_mul h5 h5 hN0 (by norm_num); linarith [sq ‖y‖]
      linarith
    have hq := pieceL_real s (t * y.re) (t * y.im) ((1 - t) * y.re) ((1 - t) * y.im) ‖y‖
      hB hD hP3 hC hs0 (by linarith) (by linarith) hN0 hI hY hBL hE1 hE2
    have h := sliceIneq_of_sliceQ (3 / 16) s (t * y.re) (t * y.im) ((1 - t) * y.re)
      ((1 - t) * y.im) ‖y‖ b d cb cd (by linarith)
    have e : (((3 / 16 : ℝ)) : ℂ) = 3 / 16 := by push_cast; ring
    rwa [e] at h
  · intro h5 h7
    have hN1 : 1 + ‖y‖ < 57 / 20 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
    have hBU : 0 ≤ 8 - (s ^ 2 + (t * y.re) ^ 2 + (t * y.im) ^ 2 + ((1 - t) * y.re) ^ 2 +
        ((1 - t) * y.im) ^ 2 + ‖y‖ ^ 2) := by
      have hs2 : s ^ 2 ≤ 1 := by
        have := mul_le_mul hs1 hs1 hs0 (by norm_num); linarith [sq s]
      have hy2 : ‖y‖ ^ 2 ≤ (37 / 20) ^ 2 := by
        have h' : ‖y‖ ≤ 37 / 20 := by linarith
        have := mul_le_mul h' h' hN0 (by norm_num); linarith [sq ‖y‖]
      linarith
    have hq := pieceU_real s (t * y.re) (t * y.im) ((1 - t) * y.re) ((1 - t) * y.im) ‖y‖
      hB hD hP3 hC hs0 (by linarith) (by linarith) (by linarith) hI hY hBU hE1 hE2
    have hB' : 0 < 8 * ((s - t * y.re) ^ 2 + (t * y.im) ^ 2) - (1 + ‖y‖) ^ 2 := by
      rw [← nb]; linarith
    have h := sliceIneq_of_sliceQ (1 / 4) s (t * y.re) (t * y.im) ((1 - t) * y.re)
      ((1 - t) * y.im) ‖y‖ b d cb cd (by linarith)
    have e : (((1 / 4 : ℝ)) : ℂ) = 1 / 4 := by push_cast; ring
    rwa [e] at h

/-- Borcea's conjecture at `p = 1` in degree four (the main statement). -/
theorem main : Statement := statement_of_cornerSplit cornerSplit

/-- The hypotheses of `main` are satisfiable, in the telescope form of the gate (`(z - 1)^4`). -/
theorem main_telescope :
    ∃ F : Polynomial ℂ, ∃ (_ : F.natDegree = 4), ∃ a : ℂ, ∃ (_ : a ∈ F.roots), True := by
  obtain ⟨F, hF, a, ha⟩ := degreeFour_witness
  exact ⟨F, hF, a, ha, trivial⟩

end BorceaDegreeFour
