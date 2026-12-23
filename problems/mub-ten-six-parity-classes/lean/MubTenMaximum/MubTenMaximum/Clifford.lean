import Mathlib

set_option autoImplicit false

/-!
# Four pairwise anticommuting involutions force `4 ∣ d`

* `trace_eq_zero_of_anticomm`: a matrix anticommuting with an involution has trace zero.
* `trace_idempotent_eq_nat`: the trace of an idempotent complex matrix is a natural number, the
  dimension of its range (`LinearMap.IsProj.trace`).
* `four_dvd_of_anticomm_sq`: four pairwise anticommuting matrices with square `1` in
  `Matrix (Fin d) (Fin d) ℂ` force `4 ∣ d`. With `T = s₀ s₁` and `A = i T` (an involution commuting
  with `s₂`), `Q = ¼ (1 + A)(1 + s₂)` is idempotent with trace `d / 4`: the traces of `T`, `s₂` and
  `T s₂` vanish, as `T` anticommutes with `s₀` and `s₂`, `T s₂` anticommute with `s₃`.
* `four_dvd_of_anticomm`: the form with Hermitian involutions (the Hermitian hypothesis is not
  needed by the proof).
-/

namespace MubTenMaximum

open Matrix

theorem mul_comm_of_anti_anti {R : Type*} [Ring R] {a b c : R} (hab : a * b = -(b * a))
    (hac : a * c = -(c * a)) : a * (b * c) = b * c * a := by
  rw [← mul_assoc, hab, neg_mul, mul_assoc, hac, mul_neg, neg_neg, ← mul_assoc]

theorem mul_anti_of_comm_anti {R : Type*} [Ring R] {a b c : R} (hab : a * b = b * a)
    (hac : a * c = -(c * a)) : a * (b * c) = -(b * c * a) := by
  rw [← mul_assoc, hab, mul_assoc, hac, mul_neg, ← mul_assoc]

theorem trace_eq_zero_of_anticomm {d : ℕ} {S X : Matrix (Fin d) (Fin d) ℂ} (hS : S * S = 1)
    (h : S * X = -(X * S)) : X.trace = 0 := by
  have h1 : X.trace = -X.trace :=
    calc X.trace = (S * (S * X)).trace := by rw [← mul_assoc, hS, one_mul]
      _ = (S * X * S).trace := trace_mul_comm _ _
      _ = -(X * (S * S)).trace := by rw [h, neg_mul, trace_neg, mul_assoc]
      _ = -X.trace := by rw [hS, mul_one]
  have h2 : (2 : ℂ) * X.trace = 0 := by linear_combination h1
  simpa using h2

theorem trace_idempotent_eq_nat {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsIdempotentElem Q) :
    ∃ r : ℕ, Q.trace = r := by
  have h : IsIdempotentElem (Matrix.toLin' Q) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hQ.eq]
  exact ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)), by
    rw [← Matrix.trace_toLin'_eq,
      LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ h)]⟩

theorem four_dvd_of_anticomm_sq {d : ℕ} (s : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hsq : ∀ i, s i * s i = 1) (hanti : ∀ i j, i ≠ j → s i * s j = -(s j * s i)) : 4 ∣ d := by
  have a10 := hanti 1 0 (by simp)
  have a20 := hanti 2 0 (by simp [Fin.ext_iff])
  have a21 := hanti 2 1 (by simp [Fin.ext_iff])
  have a30 := hanti 3 0 (by simp [Fin.ext_iff])
  have a31 := hanti 3 1 (by simp [Fin.ext_iff])
  have a32 := hanti 3 2 (by simp [Fin.ext_iff])
  have a01 := hanti 0 1 (by simp)
  set T := s 0 * s 1 with hTdef
  have hTT : T * T = -1 :=
    calc T * T = s 0 * ((s 1 * s 0) * s 1) := by simp only [T, mul_assoc]
      _ = -1 := by rw [a10, neg_mul, mul_assoc, hsq 1, mul_one, mul_neg, hsq 0]
  have hT0 : s 0 * T = -(T * s 0) := mul_anti_of_comm_anti rfl a01
  have hT2 : s 2 * T = T * s 2 := mul_comm_of_anti_anti a20 a21
  have hT3 : s 3 * T = T * s 3 := mul_comm_of_anti_anti a30 a31
  have hTs3 : s 3 * (T * s 2) = -(T * s 2 * s 3) := mul_anti_of_comm_anti hT3 a32
  have trT : T.trace = 0 := trace_eq_zero_of_anticomm (hsq 0) hT0
  have tr2 : (s 2).trace = 0 := trace_eq_zero_of_anticomm (hsq 3) a32
  have trT2 : (T * s 2).trace = 0 := trace_eq_zero_of_anticomm (hsq 3) hTs3
  set A : Matrix (Fin d) (Fin d) ℂ := Complex.I • T with hAdef
  have hAA : A * A = 1 := by
    rw [hAdef, smul_mul_smul_comm, hTT, Complex.I_mul_I, smul_neg, neg_smul, one_smul, neg_neg]
  have hA2 : A * s 2 = s 2 * A := by
    rw [hAdef, smul_mul_assoc, mul_smul_comm, hT2]
  set E : Matrix (Fin d) (Fin d) ℂ := 1 + A with hEdef
  set F : Matrix (Fin d) (Fin d) ℂ := 1 + s 2 with hFdef
  have hEE : E * E = (2 : ℂ) • E := by
    rw [hEdef, add_mul, mul_add, mul_add, hAA, one_mul, mul_one, one_mul]
    module
  have hFF : F * F = (2 : ℂ) • F := by
    rw [hFdef, add_mul, mul_add, mul_add, hsq 2, one_mul, mul_one, one_mul]
    module
  have hFE : F * E = E * F := by
    rw [hEdef, hFdef, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hA2]
    simp only [one_mul, mul_one]
    abel
  set Q : Matrix (Fin d) (Fin d) ℂ := (4 : ℂ)⁻¹ • (E * F) with hQdef
  have hQ : IsIdempotentElem Q := by
    have hEF : E * F * (E * F) = (4 : ℂ) • (E * F) :=
      calc E * F * (E * F) = E * (F * E) * F := by simp only [mul_assoc]
        _ = E * E * (F * F) := by rw [hFE]; simp only [mul_assoc]
        _ = (4 : ℂ) • (E * F) := by
          rw [hEE, hFF, smul_mul_smul_comm]; norm_num
    change Q * Q = Q
    rw [hQdef, smul_mul_smul_comm, hEF, smul_smul]
    norm_num
  have htr : Q.trace = (d : ℂ) / 4 := by
    have hexp : E * F = 1 + s 2 + Complex.I • T + Complex.I • (T * s 2) := by
      rw [hEdef, hFdef, hAdef, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
        smul_mul_assoc]
      abel
    rw [hQdef, trace_smul, hexp, trace_add, trace_add, trace_add, trace_smul, trace_smul, trT,
      tr2, trT2, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  obtain ⟨r, hr⟩ := trace_idempotent_eq_nat hQ
  have hdr : (d : ℂ) = ((4 * r : ℕ) : ℂ) := by
    push_cast
    linear_combination 4 * (htr.symm.trans hr)
  exact ⟨r, by exact_mod_cast hdr⟩

/-- Four pairwise anticommuting Hermitian
involutions on `ℂ^d` force `4 ∣ d`. -/
theorem four_dvd_of_anticomm {d : ℕ} (s : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (_hH : ∀ i, (s i).IsHermitian) (hsq : ∀ i, s i * s i = 1)
    (hanti : ∀ i j, i ≠ j → s i * s j = -(s j * s i)) : 4 ∣ d :=
  four_dvd_of_anticomm_sq s hsq hanti

end MubTenMaximum
