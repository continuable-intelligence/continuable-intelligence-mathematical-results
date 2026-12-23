import BorceaDegreeFour.Anchored

set_option autoImplicit false

/-!
# The centred anchored quadratic (J-form) and the concentrated-triple test

Rouché in degree two (`exists_root_of_rouche_two`, Lemma 6(a) of the note; RQ below): if
`‖A‖R² + ‖C‖ < ‖B‖R`, the quadratic `A k² + B k + C` has a zero in the open disk of radius `R`
(Vieta and `(‖k₁‖ - R)(‖k₂‖ - R) ≥ 0`).

The J-form (Lemma 10(b) of the note). Centre the anchored quadratic of the test HP4
(`Anchored.lean`) at its pole: with `X = p - a`,
`u = q - p`, `v = s - p` and `k = X/4 + J/4`,
`16 (hpA k² + hpB k + hpC) = jfA J² + jfB J - jfC` (`hp_jform`), where
`jfA = -3(2X + u + v)`, `jfB = 18X² + 20X(u + v) + 16uv`, `jfC = 9X²(u + v) + 24Xuv`.
A zero `J` with `‖J‖ ≤ ‖u‖ + ‖v‖` gives the conclusion of K4t for any labelled quartic, with no
triangle condition (`exists_critical_of_jform`).

The concentrated-triple test (`jform_of_near`, Lemma 10(b) of the note): if
`4 (‖q - p‖ + ‖s - p‖) ≤ ‖a - p‖`, RQ with norm bounds alone gives such a zero
(`7N² + 32‖X‖N - 9‖X‖² < 0` for `N = ‖u‖ + ‖v‖ ≤ ‖X‖/4`).

Partition of K4t (`k4t_of_ineqJ`): GH at `p`, `q` or `s`, the concentrated-triple test, RQ at the
centre of the J-form (`jform_of_rq`), or `IneqJ` (definition): on the rest the J-form has a zero
`J` with `‖J‖ ≤ ‖u‖ + ‖v‖`. `IneqJ` involves neither the triangle condition nor Laguerre's disk
test; it is a reduction step, not a hypothesis of `main`, and `main` does not use it.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Lemma 6(a) of the note (Rouché in degree two): if `‖A‖ R² + ‖C‖ < ‖B‖ R`, the quadratic
`A k² + B k + C` has a zero `k` with `‖k‖ < R`. -/
theorem exists_root_of_rouche_two (A B C : ℂ) (R : ℝ)
    (h : ‖A‖ * R ^ 2 + ‖C‖ < ‖B‖ * R) :
    ∃ k : ℂ, A * k ^ 2 + B * k + C = 0 ∧ ‖k‖ < R := by
  have hR : 0 < R := by
    by_contra hR
    push Not at hR
    have h1 : ‖B‖ * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg B) hR
    have h2 : 0 ≤ ‖A‖ * R ^ 2 := by positivity
    linarith [norm_nonneg C]
  by_cases hA : A = 0
  · subst hA
    have hB : B ≠ 0 := by
      rintro rfl
      simp only [norm_zero, zero_mul, zero_add] at h
      linarith [norm_nonneg C]
    refine ⟨-C / B, by field_simp; ring, ?_⟩
    rw [norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hB)]
    simp only [norm_zero, zero_mul, zero_add] at h
    linarith
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (B ^ 2 - 4 * A * C)
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℂ, k = (-B + δ) / (2 * A) := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k : ℂ, k = (-B - δ) / (2 * A) := ⟨_, rfl⟩
  have h2A : (2 : ℂ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have e1 : 2 * A * k₁ = -B + δ := by rw [hk₁]; field_simp
  have e2 : 2 * A * k₂ = -B - δ := by rw [hk₂]; field_simp
  have hB : B = -A * (k₁ + k₂) := by linear_combination (1 / 2) * e1 + (1 / 2) * e2
  have hC : C = A * (k₁ * k₂) := by
    have h4A : (4 : ℂ) * A ≠ 0 := mul_ne_zero (by norm_num) hA
    refine mul_left_cancel₀ h4A ?_
    linear_combination (-1) * hδ + (B + δ) * e1 + (-2 * A * k₁) * e2
  have root : ∀ k : ℂ, k = k₁ ∨ k = k₂ → A * k ^ 2 + B * k + C = 0 := by
    rintro k (rfl | rfl)
    · rw [hB, hC]; ring
    · rw [hB, hC]; ring
  by_contra hno
  push Not at hno
  have l₁ : R ≤ ‖k₁‖ := hno k₁ (root k₁ (Or.inl rfl))
  have l₂ : R ≤ ‖k₂‖ := hno k₂ (root k₂ (Or.inr rfl))
  have hBn : ‖B‖ ≤ ‖A‖ * (‖k₁‖ + ‖k₂‖) := by
    rw [hB, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg A)
  have hCn : ‖C‖ = ‖A‖ * (‖k₁‖ * ‖k₂‖) := by rw [hC, norm_mul, norm_mul]
  have hkey : R * (‖k₁‖ + ‖k₂‖) ≤ R ^ 2 + ‖k₁‖ * ‖k₂‖ := by nlinarith
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
  have : ‖B‖ * R ≤ ‖A‖ * R ^ 2 + ‖C‖ := by
    rw [hCn]
    calc ‖B‖ * R ≤ ‖A‖ * (‖k₁‖ + ‖k₂‖) * R := mul_le_mul_of_nonneg_right hBn hR.le
      _ = ‖A‖ * (R * (‖k₁‖ + ‖k₂‖)) := by ring
      _ ≤ ‖A‖ * (R ^ 2 + ‖k₁‖ * ‖k₂‖) := mul_le_mul_of_nonneg_left hkey hA0
      _ = ‖A‖ * R ^ 2 + ‖A‖ * (‖k₁‖ * ‖k₂‖) := by ring
  linarith

/-- Leading coefficient of the J-form (`X = p - a`, `u = q - p`, `v = s - p`). -/
def jfA (X u v : ℂ) : ℂ := -3 * (2 * X + u + v)

/-- Middle coefficient of the J-form. -/
def jfB (X u v : ℂ) : ℂ := 18 * X ^ 2 + 20 * X * (u + v) + 16 * (u * v)

/-- Constant coefficient of the J-form (the J-form is `jfA J² + jfB J - jfC`). -/
def jfC (X u v : ℂ) : ℂ := 9 * X ^ 2 * (u + v) + 24 * X * (u * v)

/-- The anchored quadratic of HP4, centred at its pole: `k = X/4 + J/4`. -/
lemma hp_jform (X u v J : ℂ) :
    16 * (hpA X (X + u) (X + v) * (X / 4 + J / 4) ^ 2 + hpB X (X + u) (X + v) * (X / 4 + J / 4)
      + hpC X (X + u) (X + v)) = jfA X u v * J ^ 2 + jfB X u v * J - jfC X u v := by
  unfold hpA hpB hpC jfA jfB jfC; ring

/-- Satisfiability witness: at the (1,3) equality object (`X = 1`, `u = v = 0`) the J-form
vanishes at `J = 0`, the critical point `1/4`. -/
lemma jform_equality : jfA 1 0 0 * 0 ^ 2 + jfB 1 0 0 * 0 - jfC 1 0 0 = 0 := by
  unfold jfA jfB jfC; norm_num

/-- Lemma 10(b) of the note: a zero `J` of the J-form with `‖J‖ ≤ ‖q - p‖ + ‖s - p‖` gives a
critical point `ζ` with `4 ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖` (no condition on the position
of `p`). -/
theorem exists_critical_of_jform (F : ℂ[X]) (hF : F.natDegree = 4) (a p q s : ℂ)
    (hr : F.roots = a ::ₘ p ::ₘ q ::ₘ {s}) (J : ℂ)
    (hJ : jfA (p - a) (q - p) (s - p) * J ^ 2 + jfB (p - a) (q - p) (s - p) * J
      - jfC (p - a) (q - p) (s - p) = 0)
    (hJN : ‖J‖ ≤ ‖q - p‖ + ‖s - p‖) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by
  have hq : q - a = (p - a) + (q - p) := by ring
  have hs : s - a = (p - a) + (s - p) := by ring
  have hk : hpA (p - a) (q - a) (s - a) * ((p - a) / 4 + J / 4) ^ 2
      + hpB (p - a) (q - a) (s - a) * ((p - a) / 4 + J / 4) + hpC (p - a) (q - a) (s - a) = 0 := by
    have e := hp_jform (p - a) (q - p) (s - p) J
    rw [← hq, ← hs, hJ] at e
    have h16 : (16 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp e).resolve_left h16
  refine k4t_of_hp4 F hF a p q s hr _ hk ?_
  have e4 : 4 * ‖(p - a) / 4 + J / 4‖ = ‖(p - a) + J‖ := by
    rw [show (p - a) / 4 + J / 4 = ((p - a) + J) / 4 by ring, norm_div]
    simp only [Complex.norm_ofNat]
    ring
  rw [e4, norm_sub_rev a p]
  linarith [norm_add_le (p - a) J]

/-- The J-form for a concentrated triple: if `4 (‖u‖ + ‖v‖) ≤ ‖X‖`, the J-form has a zero `J` with
`‖J‖ ≤ ‖u‖ + ‖v‖` (RQ with norm bounds only). -/
theorem jform_of_near (X u v : ℂ) (h : 4 * (‖u‖ + ‖v‖) ≤ ‖X‖) :
    ∃ J : ℂ, jfA X u v * J ^ 2 + jfB X u v * J - jfC X u v = 0 ∧ ‖J‖ ≤ ‖u‖ + ‖v‖ := by
  set N := ‖u‖ + ‖v‖ with hN
  set x := ‖X‖ with hx
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  rcases (eq_or_lt_of_le (add_nonneg hu0 hv0) : 0 = N ∨ 0 < N) with hN0 | hN0
  · have hu : u = 0 := norm_eq_zero.mp (by linarith)
    have hv : v = 0 := norm_eq_zero.mp (by linarith)
    refine ⟨0, ?_, by rw [norm_zero]; linarith⟩
    rw [hu, hv]; unfold jfA jfB jfC; ring
  have hx0 : 0 < x := by linarith
  have huv : ‖u‖ * ‖v‖ ≤ N ^ 2 / 4 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hAn : ‖jfA X u v‖ ≤ 3 * (2 * x + N) := by
    unfold jfA
    rw [norm_mul, norm_neg, Complex.norm_ofNat]
    have : ‖2 * X + u + v‖ ≤ 2 * x + N := by
      calc ‖2 * X + u + v‖ ≤ ‖2 * X + u‖ + ‖v‖ := norm_add_le _ _
        _ ≤ ‖2 * X‖ + ‖u‖ + ‖v‖ := by linarith [norm_add_le (2 * X) u]
        _ = 2 * x + N := by rw [norm_mul, Complex.norm_ofNat]; ring
    linarith
  have hCn : ‖-jfC X u v‖ ≤ 9 * x ^ 2 * N + 6 * x * N ^ 2 := by
    unfold jfC
    rw [norm_neg]
    have t1 : ‖9 * X ^ 2 * (u + v)‖ ≤ 9 * x ^ 2 * N := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_add_le u v) (by positivity)
    have t2 : ‖24 * X * (u * v)‖ ≤ 6 * x * N ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith
    linarith [norm_add_le (9 * X ^ 2 * (u + v)) (24 * X * (u * v))]
  have hBn : 18 * x ^ 2 - 20 * x * N - 4 * N ^ 2 ≤ ‖jfB X u v‖ := by
    unfold jfB
    have t0 : ‖(18 : ℂ) * X ^ 2‖ = 18 * x ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have t1 : ‖20 * X * (u + v)‖ ≤ 20 * x * N := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_add_le u v) (by positivity)
    have t2 : ‖16 * (u * v)‖ ≤ 4 * N ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith
    set Bv : ℂ := 18 * X ^ 2 + 20 * X * (u + v) + 16 * (u * v) with hBv
    have e : (18 : ℂ) * X ^ 2 = (Bv - 20 * X * (u + v)) - 16 * (u * v) := by rw [hBv]; ring
    have n1 : ‖(18 : ℂ) * X ^ 2‖ ≤ ‖Bv - 20 * X * (u + v)‖ + ‖16 * (u * v)‖ := by
      rw [e]; exact norm_sub_le _ _
    have n2 : ‖Bv - 20 * X * (u + v)‖ ≤ ‖Bv‖ + ‖20 * X * (u + v)‖ := norm_sub_le _ _
    linarith
  have hpoly : 3 * (2 * x + N) * N ^ 2 + (9 * x ^ 2 * N + 6 * x * N ^ 2) <
      (18 * x ^ 2 - 20 * x * N - 4 * N ^ 2) * N := by
    have h1 : 7 * N ^ 2 + 32 * x * N - 9 * x ^ 2 < 0 := by nlinarith
    nlinarith
  have hRQ : ‖jfA X u v‖ * N ^ 2 + ‖-jfC X u v‖ < ‖jfB X u v‖ * N := by
    have a1 : ‖jfA X u v‖ * N ^ 2 ≤ 3 * (2 * x + N) * N ^ 2 :=
      mul_le_mul_of_nonneg_right hAn (by positivity)
    have a2 : (18 * x ^ 2 - 20 * x * N - 4 * N ^ 2) * N ≤ ‖jfB X u v‖ * N :=
      mul_le_mul_of_nonneg_right hBn hN0.le
    linarith
  obtain ⟨J, hJ, hJN⟩ := exists_root_of_rouche_two _ _ _ N hRQ
  exact ⟨J, by rw [← hJ]; ring, hJN.le⟩

/-- RQ at the centre for the J-form: if `‖jfA‖ N² + ‖jfC‖ < ‖jfB‖ N` with `N = ‖u‖ + ‖v‖`, the
J-form has a zero `J` with `‖J‖ ≤ N`. -/
theorem jform_of_rq (X u v : ℂ)
    (h : ‖jfA X u v‖ * (‖u‖ + ‖v‖) ^ 2 + ‖jfC X u v‖ < ‖jfB X u v‖ * (‖u‖ + ‖v‖)) :
    ∃ J : ℂ, jfA X u v * J ^ 2 + jfB X u v * J - jfC X u v = 0 ∧ ‖J‖ ≤ ‖u‖ + ‖v‖ := by
  rw [← norm_neg (jfC X u v)] at h
  obtain ⟨J, hJ, hJN⟩ := exists_root_of_rouche_two _ _ _ _ h
  exact ⟨J, by rw [← hJ]; ring, hJN.le⟩

/-- The concentrated-triple test (Lemma 10(b) of the note): for a quartic with listed zeros
`a, p, q, s`, if `4 (‖q - p‖ + ‖s - p‖) ≤ ‖a - p‖`, some critical point `ζ` has
`4 ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖`. -/
theorem exists_critical_of_near_cluster (F : ℂ[X]) (hF : F.natDegree = 4) (a p q s : ℂ)
    (hr : F.roots = a ::ₘ p ::ₘ q ::ₘ {s}) (h : 4 * (‖q - p‖ + ‖s - p‖) ≤ ‖a - p‖) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by
  rw [norm_sub_rev a p] at h
  obtain ⟨J, hJ, hJN⟩ := jform_of_near (p - a) (q - p) (s - p) h
  exact exists_critical_of_jform F hF a p q s hr J hJ hJN

/-- A remaining formula of K4t (reduction step, not a hypothesis of `main`): outside
GH (`T² < 8‖X‖²`, `T² < 8‖X + u‖²`, `T² < 8‖X + v‖²`, `T = ‖X‖ + ‖u‖ + ‖v‖`), outside the
concentrated region (`‖X‖ < 4(‖u‖ + ‖v‖)`) and where RQ at the centre fails, the J-form has a zero
`J` with `‖J‖ ≤ ‖u‖ + ‖v‖`. No triangle condition and no disk test. -/
def IneqJ : Prop :=
  ∀ X u v : ℂ,
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + u‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + v‖ ^ 2 →
    ‖X‖ < 4 * (‖u‖ + ‖v‖) →
    ‖jfB X u v‖ * (‖u‖ + ‖v‖) ≤ ‖jfA X u v‖ * (‖u‖ + ‖v‖) ^ 2 + ‖jfC X u v‖ →
    ∃ J : ℂ, jfA X u v * J ^ 2 + jfB X u v * J - jfC X u v = 0 ∧ ‖J‖ ≤ ‖u‖ + ‖v‖

/-- Partition of K4t: GH at `p`, `q` or `s`, the concentrated-triple test, RQ at the centre of the
J-form, or `IneqJ`. -/
theorem k4t_of_ineqJ (h : IneqJ) : K4t := by
  intro F hF a p q s hr _ _ _ _ _ _ _ _ _ _ _ _ _ _
  set T := ‖a - p‖ + ‖q - p‖ + ‖s - p‖ with hT
  by_cases gp : 8 * ‖a - p‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr p (Or.inl rfl) gp
  by_cases gq : 8 * ‖a - q‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr q (Or.inr (Or.inl rfl)) gq
  by_cases gs : 8 * ‖a - s‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr s (Or.inr (Or.inr rfl)) gs
  by_cases nc : 4 * (‖q - p‖ + ‖s - p‖) ≤ ‖a - p‖
  · exact exists_critical_of_near_cluster F hF a p q s hr nc
  push Not at gp gq gs nc
  by_cases rq : ‖jfA (p - a) (q - p) (s - p)‖ * (‖q - p‖ + ‖s - p‖) ^ 2 +
      ‖jfC (p - a) (q - p) (s - p)‖ < ‖jfB (p - a) (q - p) (s - p)‖ * (‖q - p‖ + ‖s - p‖)
  · obtain ⟨J, hJ, hJN⟩ := jform_of_rq _ _ _ rq
    exact exists_critical_of_jform F hF a p q s hr J hJ hJN
  push Not at rq
  have eX : ‖p - a‖ = ‖a - p‖ := norm_sub_rev p a
  have eq' : ‖(p - a) + (q - p)‖ = ‖a - q‖ := by
    rw [show (p - a) + (q - p) = q - a by ring, norm_sub_rev]
  have es' : ‖(p - a) + (s - p)‖ = ‖a - s‖ := by
    rw [show (p - a) + (s - p) = s - a by ring, norm_sub_rev]
  obtain ⟨J, hJ, hJN⟩ := h (p - a) (q - p) (s - p) (by rw [eX]; exact gp)
    (by rw [eX, eq']; exact gq) (by rw [eX, es']; exact gs) (by rw [eX]; exact nc) rq
  exact exists_critical_of_jform F hF a p q s hr J hJ hJN

end BorceaDegreeFour
