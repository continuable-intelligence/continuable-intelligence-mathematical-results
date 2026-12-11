import Mathlib

set_option autoImplicit false

/-!
# Nonnegative polynomials that are quadratic in one variable

`A + B t + C t ^ 2 ≥ 0` with real polynomials `A, B, C` in one variable is a sum of squares of
polynomials `a + c t`.
-/

namespace TernaryCones

open Polynomial Filter Topology

/-- `A + B t + C t ^ 2` is a sum of squares of polynomials `a + c t`. -/
def IsSOS (A B C : ℝ[X]) : Prop :=
  ∃ (s : ℕ) (a c : Fin s → ℝ[X]),
    A = ∑ k, a k ^ 2 ∧ B = ∑ k, 2 * a k * c k ∧ C = ∑ k, c k ^ 2

theorem IsSOS.add {A B C A' B' C' : ℝ[X]} (h : IsSOS A B C) (h' : IsSOS A' B' C') :
    IsSOS (A + A') (B + B') (C + C') := by
  obtain ⟨s, a, c, rfl, rfl, rfl⟩ := h
  obtain ⟨s', a', c', rfl, rfl, rfl⟩ := h'
  exact ⟨s + s', Fin.append a a', Fin.append c c', by simp [Fin.sum_univ_add],
    by simp [Fin.sum_univ_add], by simp [Fin.sum_univ_add]⟩

theorem isSOS_sq (a c : ℝ[X]) : IsSOS (a ^ 2) (2 * a * c) (c ^ 2) :=
  ⟨1, fun _ => a, fun _ => c, by simp, by simp, by simp⟩

theorem isSOS_zero : IsSOS 0 0 0 := ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, by simp⟩

theorem IsSOS.swap {A B C : ℝ[X]} (h : IsSOS A B C) : IsSOS C B A := by
  obtain ⟨s, a, c, rfl, rfl, rfl⟩ := h
  exact ⟨s, c, a, rfl, Finset.sum_congr rfl fun k _ => by ring, rfl⟩

/-- Substitution of `t + r` for `t`. -/
theorem IsSOS.shear {A B C : ℝ[X]} (h : IsSOS A B C) (r : ℝ[X]) :
    IsSOS (A + B * r + C * r ^ 2) (B + 2 * C * r) C := by
  obtain ⟨s, a, c, rfl, rfl, rfl⟩ := h
  refine ⟨s, fun k => a k + c k * r, c, ?_, ?_, rfl⟩
  · rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem IsSOS.scale {A B C : ℝ[X]} (h : IsSOS A B C) (l : ℝ[X]) :
    IsSOS (l ^ 2 * A) (l * B) C := by
  obtain ⟨s, a, c, rfl, rfl, rfl⟩ := h
  refine ⟨s, fun k => l * a k, c, ?_, ?_, rfl⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem IsSOS.scale' {A B C : ℝ[X]} (h : IsSOS A B C) (l : ℝ[X]) :
    IsSOS A (l * B) (l ^ 2 * C) := (h.swap.scale l).swap

/-- Pointwise positivity of `A + B t + C t ^ 2`. -/
def Psd (A B C : ℝ[X]) : Prop :=
  ∀ y, 0 ≤ A.eval y ∧ 0 ≤ C.eval y ∧ B.eval y ^ 2 ≤ 4 * A.eval y * C.eval y

theorem Psd.swap {A B C : ℝ[X]} (h : Psd A B C) : Psd C B A := fun y =>
  ⟨(h y).2.1, (h y).1, by linarith [(h y).2.2, mul_right_comm 4 (A.eval y) (C.eval y)]⟩

theorem psd_of_nonneg {A B C : ℝ[X]}
    (h : ∀ y t, 0 ≤ A.eval y + B.eval y * t + C.eval y * t ^ 2) : Psd A B C := by
  intro y
  have hd : B.eval y ^ 2 ≤ 4 * A.eval y * C.eval y := by
    have := discrim_le_zero (a := C.eval y) (b := B.eval y) (c := A.eval y) fun x => by
      have := h y x
      nlinarith
    unfold discrim at this
    linarith [mul_right_comm 4 (C.eval y) (A.eval y)]
  have hA : 0 ≤ A.eval y := by simpa using h y 0
  refine ⟨hA, ?_, hd⟩
  by_contra hC
  push Not at hC
  have hB : B.eval y = 0 := by
    have : B.eval y ^ 2 ≤ 0 := hd.trans (by nlinarith)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have h1 := h y (1 + A.eval y / (-C.eval y))
  set q := A.eval y / (-C.eval y) with hq
  have hC' : 0 < -C.eval y := by linarith
  have hq0 : 0 ≤ q := div_nonneg hA hC'.le
  have hq1 : C.eval y * q = -A.eval y := by
    have : C.eval y ≠ 0 := hC.ne
    rw [hq]
    field_simp
  rw [hB] at h1
  nlinarith [mul_nonneg hq0 hA]

theorem eval_le_of_ne {P : ℝ[X]} {y₀ : ℝ} (h : ∀ y, y ≠ y₀ → 0 ≤ P.eval y) (y : ℝ) :
    0 ≤ P.eval y := by
  by_cases hy : y = y₀
  · subst hy
    have ht : Tendsto (fun x => P.eval x) (𝓝[≠] y) (𝓝 (P.eval y)) :=
      P.continuous.continuousAt.continuousWithinAt
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h x hx
  · exact h y hy

theorem nonneg_of_mul {P : ℝ[X]} {y₀ : ℝ} (h : ∀ y, 0 ≤ ((X - C y₀) ^ 2 * P).eval y) (y : ℝ) :
    0 ≤ P.eval y := by
  refine eval_le_of_ne (y₀ := y₀) (fun y hy => ?_) y
  have h1 := h y
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
  exact nonneg_of_mul_nonneg_right h1 (by have := sub_ne_zero.2 hy; positivity)

/-- A zero of a nonnegative polynomial is double. -/
theorem exists_double {P : ℝ[X]} (h : ∀ y, 0 ≤ P.eval y) {y₀ : ℝ} (h0 : P.eval y₀ = 0) :
    ∃ Q : ℝ[X], P = (X - C y₀) ^ 2 * Q ∧ ∀ y, 0 ≤ Q.eval y := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP], by simp⟩
  have hd : P.derivative.eval y₀ = 0 := by
    have hmin : IsLocalMin (fun x => P.eval x) y₀ := by
      refine Filter.Eventually.of_forall fun x => ?_
      change P.eval y₀ ≤ P.eval x
      rw [h0]
      exact h x
    have := hmin.deriv_eq_zero
    rwa [Polynomial.deriv] at this
  have h1 : 1 < P.rootMultiplicity y₀ := (one_lt_rootMultiplicity_iff_isRoot hP).2 ⟨h0, hd⟩
  obtain ⟨Q, hQ⟩ := (le_rootMultiplicity_iff hP).1 (Nat.succ_le_of_lt h1)
  refine ⟨Q, hQ, fun y => nonneg_of_mul (y₀ := y₀) (fun y => ?_) y⟩
  rw [← hQ]
  exact h y

theorem natDegree_double {Q : ℝ[X]} (hQ : Q ≠ 0) (y₀ : ℝ) :
    ((X - C y₀) ^ 2 * Q).natDegree = Q.natDegree + 2 := by
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero y₀)) hQ, natDegree_pow, natDegree_X_sub_C]
  ring

/-- A nonnegative quotient of polynomials with a numerator of larger degree attains its least
value. -/
theorem exists_min {P Q : ℝ[X]} (hQ : ∀ y, 0 < Q.eval y) (hP : ∀ y, 0 ≤ P.eval y)
    (hdeg : Q.natDegree < P.natDegree) :
    ∃ y₀, ∀ y, P.eval y₀ / Q.eval y₀ ≤ P.eval y / Q.eval y := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simpa using hQ 0
  have habs : ∀ y, |P.eval y / Q.eval y| = P.eval y / Q.eval y := fun y =>
    abs_of_nonneg (div_nonneg (hP y) (hQ y).le)
  have htop : Tendsto (fun y => P.eval y / Q.eval y) atTop atTop :=
    (abs_div_tendsto_atTop_atTop_of_degree_gt P Q (degree_lt_degree hdeg) hQ0).congr habs
  have hbot : Tendsto (fun y => P.eval y / Q.eval y) atBot atTop :=
    (abs_div_tendsto_atBot_atTop_of_degree_gt P Q (degree_lt_degree hdeg) hQ0).congr habs
  have hc : Continuous fun y => P.eval y / Q.eval y :=
    P.continuous.div Q.continuous fun y => (hQ y).ne'
  refine hc.exists_forall_le ?_
  rw [cocompact_eq_atBot_atTop]
  exact hbot.sup htop

/-- A nonnegative polynomial in one variable is a sum of squares. -/
theorem isSOS_univariate : ∀ (n : ℕ) (A : ℝ[X]), A.natDegree ≤ n → (∀ y, 0 ≤ A.eval y) →
    IsSOS A 0 0 := by
  intro n
  induction n with
  | zero =>
    intro A hA h
    rw [eq_C_of_natDegree_le_zero hA] at h ⊢
    have h0 : 0 ≤ A.coeff 0 := by simpa using h 0
    have := isSOS_sq (C (Real.sqrt (A.coeff 0))) 0
    rwa [← C_pow, Real.sq_sqrt h0, mul_zero, zero_pow two_ne_zero] at this
  | succ n ih =>
    intro A hA h
    by_cases hd : A.natDegree ≤ n
    · exact ih A hd h
    obtain ⟨y₀, hy₀⟩ := exists_min (P := A) (Q := 1) (by simp) h (by simp; omega)
    simp only [eval_one, div_one] at hy₀
    set κ := A.eval y₀ with hκ
    have hA1 : ∀ y, 0 ≤ (A - C κ).eval y := fun y => by
      simp only [eval_sub, eval_C]
      linarith [hy₀ y]
    obtain ⟨Q, hQ, hQ0⟩ := exists_double hA1 (y₀ := y₀) (by simp [hκ])
    have hdeg : (A - C κ).natDegree = A.natDegree := natDegree_sub_C
    have hQne : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      rw [hQ, natDegree_zero] at hdeg
      omega
    have hQd : Q.natDegree ≤ n := by
      rw [hQ, natDegree_double hQne] at hdeg
      omega
    have h1 := (ih Q hQd hQ0).scale (X - C y₀)
    rw [mul_zero, ← hQ] at h1
    have h2 := isSOS_sq (C (Real.sqrt κ)) 0
    rw [← C_pow, Real.sq_sqrt (h y₀), mul_zero, zero_pow two_ne_zero] at h2
    have h3 := h1.add h2
    rwa [sub_add_cancel, add_zero] at h3

theorem isSOS_of_nonneg {A : ℝ[X]} (h : ∀ y, 0 ≤ A.eval y) : IsSOS A 0 0 :=
  isSOS_univariate _ A le_rfl h

theorem eq_zero_of_sq_le {B : ℝ[X]} (h : ∀ y, B.eval y ^ 2 ≤ 0) : B = 0 :=
  Polynomial.funext fun y => by
    rw [eval_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h y) (sq_nonneg _))

/-- The discriminant. -/
noncomputable def disc (A B C : ℝ[X]) : ℝ[X] := 4 * A * C - B ^ 2

theorem eval_disc (A B C : ℝ[X]) (y : ℝ) :
    (disc A B C).eval y = 4 * A.eval y * C.eval y - B.eval y ^ 2 := by
  simp [disc]

theorem disc_nonneg {A B C : ℝ[X]} (h : Psd A B C) (y : ℝ) : 0 ≤ (disc A B C).eval y := by
  rw [eval_disc]
  linarith [(h y).2.2]

/-- A real zero of the discriminant, the last coefficient being positive. -/
theorem step_root {A B D : ℝ[X]} (h : Psd A B D) (hD : ∀ y, 0 < D.eval y) {y₀ : ℝ}
    (h0 : (disc A B D).eval y₀ = 0)
    (ih : ∀ A' B' : ℝ[X], Psd A' B' D → disc A B D = (X - C y₀) ^ 2 * disc A' B' D →
      IsSOS A' B' D) : IsSOS A B D := by
  set t₀ : ℝ := -(B.eval y₀) / (2 * D.eval y₀) with ht
  have hD0 := hD y₀
  set A₁ := A + B * C t₀ + D * C t₀ ^ 2 with hA₁
  set B₁ := B + 2 * D * C t₀ with hB₁
  have hdisc : disc A₁ B₁ D = disc A B D := by
    simp only [disc, hA₁, hB₁]
    ring
  have hB0 : B₁.eval y₀ = 0 := by
    simp only [hB₁, eval_add, eval_mul, eval_C, eval_ofNat, ht]
    field_simp
    ring
  have hA1 : ∀ y, 0 ≤ A₁.eval y := fun y => by
    have h1 := disc_nonneg h y
    rw [← hdisc, eval_disc] at h1
    by_contra hcon
    push Not at hcon
    nlinarith [hD y, sq_nonneg (B₁.eval y), mul_pos_of_neg_of_neg hcon (neg_neg_of_pos (hD y))]
  have hA0 : A₁.eval y₀ = 0 := by
    have h1 := h0
    rw [← hdisc, eval_disc, hB0] at h1
    have h2 : A₁.eval y₀ * D.eval y₀ = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right hD0.ne'
  obtain ⟨A₂, hA₂, hA₂0⟩ := exists_double hA1 hA0
  obtain ⟨B₂, hB₂⟩ := dvd_iff_isRoot.2 hB0
  have hdisc2 : disc A B D = (X - C y₀) ^ 2 * disc A₂ B₂ D := by
    rw [← hdisc]
    simp only [disc]
    rw [hA₂, hB₂]
    ring
  have hpsd : Psd A₂ B₂ D := fun y => by
    refine ⟨hA₂0 y, (hD y).le, ?_⟩
    have := nonneg_of_mul (y₀ := y₀) (fun y => by rw [← hdisc2]; exact disc_nonneg h y) y
    rw [eval_disc] at this
    linarith
  have h3 := ((ih A₂ B₂ hpsd hdisc2).scale (X - C y₀)).shear (C (-t₀))
  rw [← hA₂, ← hB₂] at h3
  convert h3 using 1
  · simp only [hA₁, hB₁, C_neg]
    ring
  · simp only [hB₁, C_neg]
    ring

/-- A positive semidefinite quadratic polynomial in `t` over `ℝ[y]` is a sum of squares. -/
theorem isSOS_of_psd : ∀ (n : ℕ) (A B D : ℝ[X]), D.natDegree + (disc A B D).natDegree ≤ n →
    Psd A B D → IsSOS A B D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro A B D hn h
    by_cases hD0 : D = 0
    · have hB : B = 0 := eq_zero_of_sq_le fun y => by
        have := (h y).2.2
        rwa [hD0, eval_zero, mul_zero] at this
      rw [hB, hD0]
      exact isSOS_of_nonneg fun y => (h y).1
    by_cases hA0 : A = 0
    · have hB : B = 0 := eq_zero_of_sq_le fun y => by
        have := (h y).2.2
        rwa [hA0, eval_zero, mul_zero, zero_mul] at this
      rw [hB, hA0]
      exact (isSOS_of_nonneg fun y => (h y).2.1).swap
    by_cases hroot : ∃ y₀, D.eval y₀ = 0
    · obtain ⟨y₀, hy₀⟩ := hroot
      obtain ⟨D', hD', hD'0⟩ := exists_double (fun y => (h y).2.1) hy₀
      have hB0 : B.eval y₀ = 0 := by
        have := (h y₀).2.2
        rw [hy₀, mul_zero] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      obtain ⟨B', hB'⟩ := dvd_iff_isRoot.2 hB0
      have hD'ne : D' ≠ 0 := by
        rintro rfl
        exact hD0 (by rw [hD', mul_zero])
      have hdisc : disc A B D = (X - C y₀) ^ 2 * disc A B' D' := by
        simp only [disc]
        rw [hD', hB']
        ring
      have hpsd : Psd A B' D' := fun y => by
        refine ⟨(h y).1, hD'0 y, ?_⟩
        have := nonneg_of_mul (y₀ := y₀) (fun y => by rw [← hdisc]; exact disc_nonneg h y) y
        rw [eval_disc] at this
        linarith
      have hd1 : D.natDegree = D'.natDegree + 2 := by rw [hD', natDegree_double hD'ne]
      have hd2 : (disc A B' D').natDegree ≤ (disc A B D).natDegree := by
        by_cases hz : disc A B' D' = 0
        · simp [hz]
        · rw [hdisc, natDegree_double hz]
          omega
      have h1 := (IH (D'.natDegree + (disc A B' D').natDegree) (by omega) A B' D' le_rfl
        hpsd).scale' (X - C y₀)
      rwa [← hD', ← hB'] at h1
    push Not at hroot
    have hDpos : ∀ y, 0 < D.eval y := fun y => lt_of_le_of_ne (h y).2.1 (hroot y).symm
    by_cases hcase : (disc A B D).natDegree ≤ D.natDegree
    · by_cases hconst : D.natDegree = 0
      · -- constant last coefficient
        obtain ⟨c, hc⟩ : ∃ c, D = C c := ⟨_, eq_C_of_natDegree_eq_zero hconst⟩
        have hc0 : 0 < c := by simpa [hc] using hDpos 0
        have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
        have h1 := isSOS_sq (C (2 * Real.sqrt c)⁻¹ * B) (C (Real.sqrt c))
        have h2 := isSOS_of_nonneg (A := C (4 * c)⁻¹ * disc A B D) fun y => by
          rw [eval_mul, eval_C]
          exact mul_nonneg (by positivity) (disc_nonneg h y)
        have h3 := h1.add h2
        have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
        have e1 : (C (2 * Real.sqrt c)⁻¹ * B) ^ 2 + C (4 * c)⁻¹ * disc A B D = A := by
          have e : (C ((2 * Real.sqrt c)⁻¹) : ℝ[X]) ^ 2 = C (4 * c)⁻¹ := by
            rw [← C_pow, inv_pow, mul_pow, hsq]
            norm_num
          have e' : (C (4 * c)⁻¹ : ℝ[X]) * (4 * C c) = 1 := by
            rw [← C_ofNat, ← C_mul, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]
          rw [mul_pow, e, disc, hc]
          linear_combination A * e'
        have e2 : 2 * (C (2 * Real.sqrt c)⁻¹ * B) * C (Real.sqrt c) + 0 = B := by
          have e : (2 : ℝ[X]) * (C (2 * Real.sqrt c)⁻¹ * C (Real.sqrt c)) = 1 := by
            rw [← C_ofNat, ← C_mul, ← C_mul, ← C_1]
            congr 1
            field_simp
          linear_combination B * e
        have e3 : C (Real.sqrt c) ^ 2 + 0 = D := by rw [← C_pow, hsq, add_zero, hc]
        rwa [e1, e2, e3] at h3
      · -- shear, then the roles of the coefficients are exchanged
        set r : ℝ[X] := C (1 / 2) * (B / D) with hr
        set A₁ := A + B * (-r) + D * (-r) ^ 2 with hA₁
        set B₁ := B + 2 * D * (-r) with hB₁
        have hB₁' : B₁ = B % D := by
          have h1 := EuclideanDomain.div_add_mod B D
          have h2 : (2 : ℝ[X]) * C (1 / 2) = 1 := by
            rw [← C_ofNat, ← C_mul, ← C_1]
            norm_num
          rw [hB₁, hr]
          linear_combination (-1 : ℝ[X]) * h1 - D * (B / D) * h2
        have hdeg : B₁.degree < D.degree := by
          rw [hB₁']
          exact EuclideanDomain.mod_lt B hD0
        have hdisc : disc A₁ B₁ D = disc A B D := by
          simp only [disc, hA₁, hB₁]
          ring
        have hA1 : ∀ y, 0 ≤ A₁.eval y := fun y => by
          have h1 := disc_nonneg h y
          rw [← hdisc, eval_disc] at h1
          by_contra hcon
          push Not at hcon
          nlinarith [hDpos y, sq_nonneg (B₁.eval y),
            mul_pos_of_neg_of_neg hcon (neg_neg_of_pos (hDpos y))]
        have hpsd : Psd A₁ B₁ D := fun y => by
          refine ⟨hA1 y, (hDpos y).le, ?_⟩
          have h1 := disc_nonneg h y
          rw [← hdisc, eval_disc] at h1
          linarith
        have hfin : IsSOS A₁ B₁ D := by
          by_cases hz : A₁ = 0
          · have hB : B₁ = 0 := eq_zero_of_sq_le fun y => by
              have := (hpsd y).2.2
              rwa [hz, eval_zero, mul_zero, zero_mul] at this
            rw [hB, hz]
            exact (isSOS_of_nonneg fun y => (hDpos y).le).swap
          · have hB1d : B₁.natDegree < D.natDegree := by
              by_cases hBz : B₁ = 0
              · rw [hBz, natDegree_zero]
                omega
              · exact natDegree_lt_natDegree hBz hdeg
            have e1 : C 4 * (A₁ * D) = disc A B D + B₁ ^ 2 := by
              rw [← hdisc, disc, C_ofNat]
              ring
            have e2 : A₁.natDegree + D.natDegree = (disc A B D + B₁ ^ 2).natDegree := by
              rw [← e1, natDegree_C_mul (by norm_num), natDegree_mul hz hD0]
            have e3 : (disc A B D + B₁ ^ 2).natDegree ≤
                max (disc A B D).natDegree (2 * B₁.natDegree) := by
              refine (natDegree_add_le _ _).trans (max_le_max le_rfl ?_)
              rw [natDegree_pow]
            have e4 : A₁.natDegree < D.natDegree := by
              rcases le_max_iff.1 (e2.trans_le e3) with h1 | h1 <;> omega
            have e5 : disc D B₁ A₁ = disc A B D := by
              rw [← hdisc, disc, disc]
              ring
            exact (IH (A₁.natDegree + (disc D B₁ A₁).natDegree) (by rw [e5]; omega) D B₁ A₁ le_rfl
              hpsd.swap).swap
        have h3 := hfin.shear r
        convert h3 using 1
        · simp only [hA₁, hB₁]
          ring
        · simp only [hB₁]
          ring
    · push Not at hcase
      -- the discriminant has larger degree: subtract a constant to reach a zero
      obtain ⟨y₀, hy₀⟩ := exists_min hDpos (disc_nonneg h) hcase
      set κ : ℝ := (disc A B D).eval y₀ / D.eval y₀ / 4 with hκ
      have hκ0 : 0 ≤ κ := by
        have := div_nonneg (disc_nonneg h y₀) (hDpos y₀).le
        positivity
      have hdisc : disc (A - C κ) B D = disc A B D - C (4 * κ) * D := by
        simp only [disc, C_mul, C_ofNat]
        ring
      have hnn : ∀ y, 0 ≤ (disc (A - C κ) B D).eval y := fun y => by
        have h1 := hy₀ y
        rw [le_div_iff₀ (hDpos y)] at h1
        rw [hdisc, eval_sub, eval_mul, eval_C]
        have : 4 * κ = (disc A B D).eval y₀ / D.eval y₀ := by rw [hκ]; ring
        rw [this]
        linarith
      have hzero : (disc (A - C κ) B D).eval y₀ = 0 := by
        rw [hdisc, eval_sub, eval_mul, eval_C]
        have : 4 * κ = (disc A B D).eval y₀ / D.eval y₀ := by rw [hκ]; ring
        rw [this, div_mul_cancel₀ _ (hDpos y₀).ne', sub_self]
      have hpsd : Psd (A - C κ) B D := fun y => by
        have h1 := hnn y
        rw [eval_disc] at h1
        refine ⟨?_, (hDpos y).le, by linarith⟩
        by_contra hcon
        push Not at hcon
        nlinarith [hDpos y, sq_nonneg (B.eval y),
          mul_pos_of_neg_of_neg hcon (neg_neg_of_pos (hDpos y))]
      have hdeg : (disc (A - C κ) B D).natDegree = (disc A B D).natDegree := by
        rw [hdisc]
        refine natDegree_sub_eq_left_of_natDegree_lt ?_
        exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hcase
      have hsos : IsSOS (A - C κ) B D := by
        refine step_root hpsd hDpos hzero fun A' B' hpsd' hdisc' => ?_
        have hne : disc A' B' D ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hdisc'
          rw [hdisc', natDegree_zero] at hdeg
          omega
        have h1 : (disc A B D).natDegree = (disc A' B' D).natDegree + 2 := by
          rw [← hdeg, hdisc', natDegree_double hne]
        exact IH _ (by omega) A' B' D le_rfl hpsd'
      have h2 := isSOS_sq (C (Real.sqrt κ)) 0
      rw [← C_pow, Real.sq_sqrt hκ0, mul_zero, zero_pow two_ne_zero] at h2
      have h3 := hsos.add h2
      rwa [sub_add_cancel, add_zero, add_zero] at h3

/-- Nonnegative polynomials that are quadratic in `t` are sums of squares. -/
theorem isSOS_of_forall_nonneg {A B D : ℝ[X]}
    (h : ∀ y t, 0 ≤ A.eval y + B.eval y * t + D.eval y * t ^ 2) : IsSOS A B D :=
  isSOS_of_psd _ A B D le_rfl (psd_of_nonneg h)

end TernaryCones
