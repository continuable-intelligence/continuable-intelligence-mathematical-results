import CirculantCopositiveSix.ArcMaster

/-!
# The arc lemma: `T(t) ∈ K_6^(2)` for every `t ∈ (1/2, 1)`

The T-arc `T(t) = circ(1, -t, 2t² - 1, 3t - 4t³, 2t² - 1, -t)` (module `YesArc`) lies in
Parrilo's cone `K_6^(2)` for every `t` strictly between `1/2` and `1`:
`(∑ xᵢ²)² · ∑ T(t)ᵢⱼ xᵢ² xⱼ²` is a sum of squares, by one certificate whose Gram entries are
polynomials in `s = 2t - 1` (module `ArcPos`).

* `isSumSq_G`, `isSumSq_H`, `isSumSq_K`, `isSumSq_QI`, `isSumSq_QII`, `isSumSq_QR`: for
  `0 < s < 1` every block form is a sum of squares; the pivots of `ArcPos` times the forced
  factors `(1 - s) / 2` and `s` are its leading minors.
* `rhs_isSumSq`: the right side of the certificate at `yᵢ = Xᵢ²` is a sum of squares.
* `arc_identity`: `(∑ Xᵢ²)² · biquadratic (T(t)) = rhsA (2t - 1) (X₀², …, X₅²)` in
  `MvPolynomial (Fin 6) ℝ`.
* `arc_isSumSq`, `arcT_mem_parrilo`: the arc lemma.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

namespace ArcSOS

open YesK0 YesArc

theorem isSumSq_G (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (E D : MvPolynomial (Fin 6) ℝ) :
    IsSumSq (q2 (u_g1 s) (u_g2 s) (u_g3 s) E D) := by
  have hu : 0 < (1 - s) / 2 := by linarith
  have p1 := c_g1_pos s h0.le h1.le
  have p2 := c_pG_pos s h0.le h1.le
  simp only [c_g1, c_pG] at p1 p2
  refine isSumSq_q2 p1 ?_ E D
  rw [u_g2_eq, u_g3_eq]
  have := mul_pos hu p2
  linarith

theorem isSumSq_H (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (Z1 Z2 Z3 : MvPolynomial (Fin 6) ℝ) :
    IsSumSq (q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) Z1 Z2 Z3) := by
  have hu : 0 < (1 - s) / 2 := by linarith
  have p1 := c_h1_pos s h0.le h1.le
  have p2 := c_Ha_pos s h0.le h1.le
  have p3 := c_pH_pos s h0.le h1.le
  simp only [c_h1, c_Ha, c_pH] at p1 p2 p3
  refine isSumSq_q3 p1 ?_ ?_ Z1 Z2 Z3
  · rw [u_h2_eq, u_h4_eq]
    have := mul_pos hu p2
    linarith
  · rw [u_h2_eq, u_h3_eq, u_h4_eq, u_h5_eq, u_h6_eq]
    have := mul_pos (mul_pos (pow_pos hu 2) h0) p3
    linarith

theorem isSumSq_K (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (E D : MvPolynomial (Fin 6) ℝ) :
    IsSumSq (q2 (u_k1 s) (u_k2 s) (u_k3 s) E D) := by
  have hu : 0 < (1 - s) / 2 := by linarith
  have p1 := c_K1_pos s h0.le h1.le
  have p2 := c_pK_pos s h0.le h1.le
  simp only [c_K1, c_pK] at p1 p2
  refine isSumSq_q2 ?_ ?_ E D
  · rw [u_k1_eq]
    exact mul_pos h0 p1
  · rw [u_k1_eq, u_k2_eq, u_k3_eq]
    have := mul_pos (mul_pos hu h0) p2
    linarith

theorem isSumSq_QI (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (E D : MvPolynomial (Fin 6) ℝ) :
    IsSumSq (q2 (u_qi1 s) (u_qi2 s) (u_qi3 s) E D) := by
  have hu : 0 < (1 - s) / 2 := by linarith
  have p1 := c_qi1_pos s h0.le h1.le
  have p2 := c_pQ_pos s h0.le h1.le
  simp only [c_qi1, c_pQ] at p1 p2
  refine isSumSq_q2 p1 ?_ E D
  rw [u_qi2_eq, u_qi3_eq]
  have := mul_pos (mul_pos hu h0) p2
  linarith

theorem isSumSq_QII (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (Z1 Z2 Z3 Z4 : MvPolynomial (Fin 6) ℝ) :
    IsSumSq (q4 (2 * u_n11 s) (u_n11 s) (u_m0 s - u_m1 s / 2) ((u_m0 s + u_m1 s) / 2) (2 * u_n11 s)
        (u_m0 s / 2 - u_m1 s) (u_m0 s - u_m1 s / 2) (2 * u_n22 s) (u_n22 s) (2 * u_n22 s) Z1 Z2 Z3
        Z4) := by
  have hu : 0 < (1 - s) / 2 := by linarith
  have p1 := c_n11_pos s h0.le h1.le
  have p2 := c_Z11_pos s h0.le h1.le
  have p3 := c_dZ_pos s h0.le h1.le
  simp only [c_n11, c_Z11, c_dZ, zz11, zz12, zz22, crA, crB, crC, crD] at p1 p2 p3
  refine isSumSq_q4 (by linarith) (isSumSq_q3 ?_ ?_ ?_ _ _ _)
  · have := pow_pos p1 2
    linarith
  · rw [u_m0_eq, u_m1_eq, u_n22_eq]
    have := mul_pos (mul_pos (pow_pos p1 2) hu) p2
    linarith
  · rw [u_m0_eq, u_m1_eq, u_n22_eq]
    have := mul_pos (mul_pos (pow_pos p1 4) (pow_pos hu 2)) p3
    linarith

theorem isSumSq_QR (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (Z1 Z2 Z3 : MvPolynomial (Fin 6) ℝ) :
    IsSumSq (q3 (u_r0 s) (u_r1 s / 2) (-u_r1 s / 2) (u_r0 s) (u_r1 s / 2) (u_r0 s) Z1 Z2 Z3) := by
  have p1 := c_R3_pos s h0.le h1.le
  have p2 := c_R1_pos s h0.le h1.le
  simp only [c_R3, c_R1] at p1 p2
  have hr : 0 < u_r0 s := by linarith
  have hm : 0 < 2 * u_r0 s - u_r1 s := by linarith
  refine isSumSq_q3 hr ?_ ?_ Z1 Z2 Z3
  · have := mul_pos hm p2
    linarith
  · have := mul_nonneg (mul_nonneg hr.le p1.le) (sq_nonneg (2 * u_r0 s + u_r1 s))
    linarith

theorem rhs_isSumSq (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    IsSumSq (rhsA s (X 0 ^ 2) (X 1 ^ 2) (X 2 ^ 2) (X 3 ^ 2) (X 4 ^ 2) (X 5 ^ 2) : MvPolynomial (Fin
        6) ℝ) := by
  have hu : 0 < (1 - s) / 2 := by linarith
  have hcA : 0 < u_cA s := by
    have p := c_CA_pos s h0.le h1.le
    rw [u_cA_eq]
    exact mul_pos (mul_pos hu h0) p
  have hcB : 0 < u_cB s := by
    have p := c_CB_pos s h0.le h1.le
    rw [u_cB_eq]
    exact mul_pos (mul_pos hu h0) p
  have hG := isSumSq_G s h0 h1
  have hH := isSumSq_H s h0 h1
  have hK := isSumSq_K s h0 h1
  have hQI := isSumSq_QI s h0 h1
  have hQII := isSumSq_QII s h0 h1
  have hQR := isSumSq_QR s h0 h1
  have sq : ∀ k : Fin 6, IsSumSq ((X k : MvPolynomial (Fin 6) ℝ) ^ 2) := fun k => isSumSq_sq _
  unfold rhsA blkG blkH blkK blkQ blkC
  exact ((((((((((((sq 0).mul (sq 1)).mul (hG _ _)).add (((sq 1).mul (sq 2)).mul (hG _ _))).add
      (((sq 2).mul (sq 3)).mul (hG _ _))).add (((sq 3).mul (sq 4)).mul (hG _ _))).add (((sq 4).mul
      (sq 5)).mul (hG _ _))).add (((sq 5).mul (sq 0)).mul (hG _ _))).add ((((((((sq 0).mul (sq
      2)).mul (hH _ _ _)).add (((sq 1).mul (sq 3)).mul (hH _ _ _))).add (((sq 2).mul (sq 4)).mul (hH
      _ _ _))).add (((sq 3).mul (sq 5)).mul (hH _ _ _))).add (((sq 4).mul (sq 0)).mul (hH _ _
      _))).add (((sq 5).mul (sq 1)).mul (hH _ _ _)))).add (((((sq 0).mul (sq 3)).mul (hK _ _)).add
      (((sq 1).mul (sq 4)).mul (hK _ _))).add (((sq 2).mul (sq 5)).mul (hK _ _)))).add (((hQI _
      _).add (hQII _ _ _ _)).add (hQR _ _ _))).add (((isSumSq_algebraMap hcA.le).mul ((((((((((sq
      0)).mul (sq 1)).mul (sq 2)).mul (sq 4)).add (((((sq 0)).mul (sq 1)).mul (sq 3)).mul (sq
      5))).add (((((sq 0)).mul (sq 2)).mul (sq 3)).mul (sq 4))).add (((((sq 0)).mul (sq 2)).mul (sq
      4)).mul (sq 5))).add (((((sq 1)).mul (sq 2)).mul (sq 3)).mul (sq 5))).add (((((sq 1)).mul (sq
      3)).mul (sq 4)).mul (sq 5)))).add ((isSumSq_algebraMap hcB.le).mul (((((((sq 0)).mul (sq
      1)).mul (sq 3)).mul (sq 4)).add (((((sq 0)).mul (sq 2)).mul (sq 3)).mul (sq 5))).add (((((sq
      1)).mul (sq 2)).mul (sq 4)).mul (sq 5))))))

theorem eval_rhsA (x : Fin 6 → ℝ) (s : ℝ) (p0 p1 p2 p3 p4 p5 : MvPolynomial (Fin 6) ℝ) :
    eval x (rhsA s p0 p1 p2 p3 p4 p5) =
      rhsA s (eval x p0) (eval x p1) (eval x p2) (eval x p3) (eval x p4) (eval x p5) :=
  map_rhsA (aeval x) s p0 p1 p2 p3 p4 p5

/-- **The certificate identity in the polynomial ring.** -/
theorem arc_identity (t : ℝ) :
    sqNorm 6 ^ 2 * biquadratic (arcT t) = rhsA (2 * t - 1) (X 0 ^ 2) (X 1 ^ 2) (X 2 ^ 2) (X 3 ^ 2)
        (X 4 ^ 2) (X 5 ^ 2) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_rhsA]
  simp only [map_pow, eval_X]
  rw [← master]
  simp only [sqNorm, biquadratic, arcT, circ6_eq, Fin.sum_univ_six, map_add, map_mul, map_sub,
    map_pow, eval_C, eval_X, map_ofNat, map_neg, of_apply, cons_val', cons_val, cons_val_fin_one,
    cons_val_zero, cons_val_one, empty_val', fT]
  ring

/-- **The arc lemma, sum-of-squares form.** -/
theorem arc_isSumSq (t : ℝ) (h₁ : 1 / 2 < t) (h₂ : t < 1) :
    IsSumSq (sqNorm 6 ^ 2 * biquadratic (arcT t)) := by
  rw [arc_identity]
  exact rhs_isSumSq (2 * t - 1) (by linarith) (by linarith)

/-- **The arc lemma.** For every `t ∈ (1/2, 1)` the T-arc matrix lies in `K_6^(2)`. -/
theorem arcT_mem_parrilo (t : ℝ) (h₁ : 1 / 2 < t) (h₂ : t < 1) : arcT t ∈ parrilo 6 2 :=
  ⟨isSymm_circ6 _ _ _, arc_isSumSq t h₁ h₂⟩

end ArcSOS

end CirculantCopositiveSix
