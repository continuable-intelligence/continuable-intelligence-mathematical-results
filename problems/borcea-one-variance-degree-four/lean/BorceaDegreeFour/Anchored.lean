import BorceaDegreeFour.Cluster

set_option autoImplicit false

/-!
# Anchored apolar triples for the triangle case K4t

Two closed-form instances of the apolar reduction `critical_of_apolar` (Lemma 4 of the note):

* Grace-Heawood in degree four (`exists_critical_grace_heawood`, Lemma 10(a) of the note; the
  test GH below). For two zeros `a, x` of a quartic the triple `a + d/2`, `a + d(1 + i)/2`,
  `a + d(1 - i)/2` with `d = x - a` (the zeros of `((t - a)^4 - (t - x)^4)/(x - a)`) is apolar
  to `F'`; its points lie within `|d|/√2` of `a`. So some critical point has
  `2 |a - ζ|^2 ≤ |a - x|^2`.
* The anchored polar quadratic (the test HP4 below). The triple `(h, k, k)` is apolar to `F'`
  iff `k` is a zero of the polar derivative `3F'(t) + (h - t)F''(t)`, a quadratic. At the pole
  `h = a + (p - a)/4` its coefficients in the shifted zeros `X = p - a`, `Y = q - a`, `Z = s - a`
  are `hpA = -3(Y + Z)`, `hpB = 4e₂ - (3/2)e₁X`, `hpC = e₂X/2 - 3e₃` (`apolarForm_hp`); a zero `k`
  of it with `4|k| ≤ T` gives the conclusion of K4t (`k4t_of_hp4`). At the (1,3) equality object
  `z(z - 1)^3` the zeros of the quadratic are `1/4` and `1`, so the pole and the double point
  coincide with the critical point `1/4`.

Schur-Cohn in degree two (`exists_root_norm_le_of_not_schur`): a complex quadratic with both zeros
outside the closed disk of radius `R` satisfies two explicit strict inequalities in its
coefficients; so their failure gives a zero in the disk, a root-free test.

Partition of K4t (`k4t_of_ineqHP4`): GH at one of `p, q, s`, or Laguerre's disk test with centre
`p` (`Cluster.lean`), or HP4. `IneqHP4` (definition) is the remaining formula: on the triangle
case outside GH and the disk test, the quadratic of HP4 has a zero `k` with `4|k| ≤ T`; it is a
reduction step, not a hypothesis of `main`, and `main` does not use it.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Lemma 10(a) of the note (Grace-Heawood in degree four): for two zeros `a, x` of a quartic
with four distinct listed zeros, some critical point `ζ` has `2 ‖a - ζ‖^2 ≤ ‖a - x‖^2`. -/
theorem exists_critical_grace_heawood (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) :
    ∃ ζ ∈ (derivative F).roots, 2 * ‖a - ζ‖ ^ 2 ≤ ‖a - x‖ ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set d := x - a with hd
  set R : ℝ := Real.sqrt 2 / 2 * ‖d‖ with hR
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (norm_nonneg d)
  have hRsq : R ^ 2 = ‖d‖ ^ 2 / 2 := by rw [hR, mul_pow, div_pow, hs2]; ring
  have hI1 : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_im]; simp; norm_num
  have hI2 : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_im]; simp; norm_num
  have le_of_sq : ∀ w : ℂ, ‖w‖ ^ 2 ≤ R ^ 2 → ‖w‖ ≤ R := by
    intro w hw
    nlinarith [norm_nonneg w]
  have n₁ : ‖(a + d / 2) - a‖ ≤ R := by
    apply le_of_sq
    rw [add_sub_cancel_left, norm_div, div_pow, hRsq]
    simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg d]
  have n₂ : ‖(a + d * (1 + Complex.I) / 2) - a‖ ≤ R := by
    apply le_of_sq
    rw [add_sub_cancel_left, norm_div, norm_mul, div_pow, mul_pow, hI1, hRsq]
    simp only [Complex.norm_ofNat]
    ring_nf
    exact le_refl _
  have n₃ : ‖(a + d * (1 - Complex.I) / 2) - a‖ ≤ R := by
    apply le_of_sq
    rw [add_sub_cancel_left, norm_div, norm_mul, div_pow, mul_pow, hI2, hRsq]
    simp only [Complex.norm_ofNat]
    ring_nf
    exact le_refl _
  have hΦ : apolarForm (x - a) (y - a) (z - a) ((a + d / 2) - a)
      ((a + d * (1 + Complex.I) / 2) - a) ((a + d * (1 - Complex.I) / 2) - a) = 0 := by
    simp only [add_sub_cancel_left]
    unfold apolarForm
    rw [← hd]
    linear_combination (-(3 / 2) * d ^ 3 + (3 / 4) * (d + (y - a) + (z - a)) * d ^ 2) *
      Complex.I_sq
  obtain ⟨ζ, hζ, hle⟩ := critical_of_apolar F hF a x y z hr R _ _ _ hΦ n₁ n₂ n₃
  refine ⟨ζ, hζ, ?_⟩
  have h1 : ‖a - ζ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hRsq, hd, norm_sub_rev x a] at h1
  linarith

/-- The test GH in the triangle case (Lemma 10(a) of the note): if `8 ‖a - v‖^2 ≤ T^2` for one
of the zeros `v ∈ {p, q, s}`, `T = ‖a - p‖ + ‖q - p‖ + ‖s - p‖`, the conclusion of K4t holds. -/
theorem k4t_of_grace_heawood (F : ℂ[X]) (hF : F.natDegree = 4) (a p q s : ℂ)
    (hr : F.roots = a ::ₘ p ::ₘ q ::ₘ {s}) (v : ℂ) (hv : v = p ∨ v = q ∨ v = s)
    (hT : 8 * ‖a - v‖ ^ 2 ≤ (‖a - p‖ + ‖q - p‖ + ‖s - p‖) ^ 2) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by
  have hgh : ∃ ζ ∈ (derivative F).roots, 2 * ‖a - ζ‖ ^ 2 ≤ ‖a - v‖ ^ 2 := by
    rcases hv with rfl | rfl | rfl
    · exact exists_critical_grace_heawood F hF a v q s hr
    · exact exists_critical_grace_heawood F hF a v p s (roots_swap₂₃ F a p v s hr)
    · exact exists_critical_grace_heawood F hF a v p q
        (roots_swap₂₃ F a p v q (roots_swap₃₄ F a p q v hr))
  obtain ⟨ζ, hζ, hle⟩ := hgh
  refine ⟨ζ, hζ, ?_⟩
  have hT0 : 0 ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by positivity
  nlinarith [norm_nonneg (a - ζ)]

/-- Schur-Cohn in degree two: if no zero of `A k^2 + B k + C` (`A ≠ 0`) lies in the closed disk
of radius `R ≥ 0`, then `‖A‖ R^2 < ‖C‖` and
`R ‖C̄ B - A B̄ R^2‖ < ‖C‖^2 - ‖A‖^2 R^4`. Contrapositive form: the failure of either inequality
gives a zero in the disk. -/
theorem exists_root_norm_le_of_not_schur (A B C : ℂ) (hA : A ≠ 0) (R : ℝ) (hR : 0 ≤ R)
    (h : ¬ (‖A‖ * R ^ 2 < ‖C‖ ∧
      R * ‖(starRingEnd ℂ) C * B - A * (starRingEnd ℂ) B * (R : ℂ) ^ 2‖ <
        ‖C‖ ^ 2 - ‖A‖ ^ 2 * R ^ 4)) :
    ∃ k : ℂ, A * k ^ 2 + B * k + C = 0 ∧ ‖k‖ ≤ R := by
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
  have l₁ : R < ‖k₁‖ := hno k₁ (root k₁ (Or.inl rfl))
  have l₂ : R < ‖k₂‖ := hno k₂ (root k₂ (Or.inr rfl))
  apply h
  set x := ‖k₁‖ with hx
  set y := ‖k₂‖ with hy
  have hA0 : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hxy : R ^ 2 < x * y := by nlinarith
  have hCn : ‖C‖ = ‖A‖ * (x * y) := by rw [hC, norm_mul, norm_mul]
  refine ⟨by rw [hCn]; nlinarith, ?_⟩
  set u : ℝ := x ^ 2 - R ^ 2 with hu
  set w : ℝ := y ^ 2 - R ^ 2 with hw
  have hu0 : 0 ≤ u := by nlinarith
  have hw0 : 0 ≤ w := by nlinarith
  have hW : (starRingEnd ℂ) C * B - A * (starRingEnd ℂ) B * (R : ℂ) ^ 2 =
      -(A * (starRingEnd ℂ) A) *
        ((starRingEnd ℂ) k₂ * (u : ℂ) + (starRingEnd ℂ) k₁ * (w : ℂ)) := by
    have c₁ : (starRingEnd ℂ) k₁ * k₁ = ((x ^ 2 : ℝ) : ℂ) := by
      rw [hx, Complex.conj_mul']; push_cast; ring
    have c₂ : (starRingEnd ℂ) k₂ * k₂ = ((y ^ 2 : ℝ) : ℂ) := by
      rw [hy, Complex.conj_mul']; push_cast; ring
    rw [hB, hC, hu, hw]
    simp only [map_mul, map_neg, map_add]
    push_cast
    push_cast at c₁ c₂
    linear_combination (-(A * (starRingEnd ℂ) A)) * ((starRingEnd ℂ) k₂ * c₁ +
      (starRingEnd ℂ) k₁ * c₂)
  have hWn : ‖(starRingEnd ℂ) C * B - A * (starRingEnd ℂ) B * (R : ℂ) ^ 2‖ ≤
      ‖A‖ ^ 2 * (y * u + x * w) := by
    rw [hW, norm_mul, norm_neg, norm_mul, Complex.norm_conj]
    have hn : ‖(starRingEnd ℂ) k₂ * (u : ℂ) + (starRingEnd ℂ) k₁ * (w : ℂ)‖ ≤ y * u + x * w := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hu0, Real.norm_of_nonneg hw0]
    rw [← sq]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have key : R * (y * u + x * w) < x ^ 2 * y ^ 2 - R ^ 4 := by
    have e1 : y * u + x * w = (x + y) * (x * y - R ^ 2) := by rw [hu, hw]; ring
    rw [e1]
    have hp : 0 < x * y - R ^ 2 := by linarith
    have hq : R * (x + y) < x * y + R ^ 2 := by nlinarith
    nlinarith
  rw [hCn]
  calc R * ‖(starRingEnd ℂ) C * B - A * (starRingEnd ℂ) B * (R : ℂ) ^ 2‖
      ≤ R * (‖A‖ ^ 2 * (y * u + x * w)) := mul_le_mul_of_nonneg_left hWn hR
    _ = ‖A‖ ^ 2 * (R * (y * u + x * w)) := by ring
    _ < ‖A‖ ^ 2 * (x ^ 2 * y ^ 2 - R ^ 4) := mul_lt_mul_of_pos_left key (by positivity)
    _ = (‖A‖ * (x * y)) ^ 2 - ‖A‖ ^ 2 * R ^ 4 := by ring

/-- Leading coefficient of the anchored polar quadratic at the pole `a + (p - a)/4`, in the
shifted zeros `X = p - a`, `Y = q - a`, `Z = s - a`. -/
def hpA (_X Y Z : ℂ) : ℂ := -3 * (Y + Z)

/-- Middle coefficient of the anchored polar quadratic (`4e₂ - (3/2)e₁X`). -/
noncomputable def hpB (X Y Z : ℂ) : ℂ := 4 * (X * Y + X * Z + Y * Z) - 3 / 2 * (X + Y + Z) * X

/-- Constant coefficient of the anchored polar quadratic (`e₂X/2 - 3e₃`). -/
noncomputable def hpC (X Y Z : ℂ) : ℂ := (X * Y + X * Z + Y * Z) * X / 2 - 3 * (X * Y * Z)

/-- The triple `(X/4, u, u)` is apolar to `F'` iff `u` is a zero of the anchored quadratic. -/
lemma apolarForm_hp (X Y Z u : ℂ) :
    apolarForm X Y Z (X / 4) u u = hpA X Y Z * u ^ 2 + hpB X Y Z * u + hpC X Y Z := by
  unfold apolarForm hpA hpB hpC; ring

/-- Satisfiability witness: at the (1,3) equality object (`X = Y = Z = 1`) the anchored quadratic
vanishes at `1/4`, the critical point. -/
lemma hp_equality : hpA 1 1 1 * (1 / 4) ^ 2 + hpB 1 1 1 * (1 / 4) + hpC 1 1 1 = 0 := by
  unfold hpA hpB hpC; norm_num

/-- The test HP4 in the triangle case: a zero `k` of the anchored quadratic with
`4 ‖k‖ ≤ T = ‖a - p‖ + ‖q - p‖ + ‖s - p‖` gives the conclusion of K4t (triple
`a + (p - a)/4, a + k, a + k`). -/
theorem k4t_of_hp4 (F : ℂ[X]) (hF : F.natDegree = 4) (a p q s : ℂ)
    (hr : F.roots = a ::ₘ p ::ₘ q ::ₘ {s}) (k : ℂ)
    (hk : hpA (p - a) (q - a) (s - a) * k ^ 2 + hpB (p - a) (q - a) (s - a) * k
      + hpC (p - a) (q - a) (s - a) = 0)
    (hkT : 4 * ‖k‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by
  set T := ‖a - p‖ + ‖q - p‖ + ‖s - p‖ with hT
  have hΦ : apolarForm (p - a) (q - a) (s - a) ((a + (p - a) / 4) - a) ((a + k) - a)
      ((a + k) - a) = 0 := by
    simp only [add_sub_cancel_left]
    rw [apolarForm_hp]; exact hk
  have n₁ : ‖(a + (p - a) / 4) - a‖ ≤ T / 4 := by
    rw [add_sub_cancel_left, norm_div, norm_sub_rev p a]
    simp only [Complex.norm_ofNat]
    have := norm_nonneg (q - p)
    have := norm_nonneg (s - p)
    linarith
  have n₂ : ‖(a + k) - a‖ ≤ T / 4 := by
    rw [add_sub_cancel_left]; linarith
  obtain ⟨ζ, hζ, hle⟩ := critical_of_apolar F hF a p q s hr (T / 4) _ _ _ hΦ n₁ n₂ n₂
  exact ⟨ζ, hζ, by linarith⟩

/-- A remaining formula of K4t (a reduction step, not a hypothesis of `main`): on the triangle
case, outside GH (`T^2 < 8 ‖a - v‖^2` for `v = p, q, s`) and outside the disk test with centre `p`,
the anchored quadratic has a zero `k` with `4 ‖k‖ ≤ T`. -/
def IneqHP4 : Prop :=
  ∀ a p q s : ℂ, a ≠ p → a ≠ q → a ≠ s → p ≠ q → p ≠ s → q ≠ s →
    ∀ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ → l₁ + l₂ + l₃ = 1 →
    p = (l₁ : ℂ) * a + (l₂ : ℂ) * q + (l₃ : ℂ) * s →
    (‖a - p‖ + ‖q - p‖ + ‖s - p‖) ^ 2 < 8 * ‖a - p‖ ^ 2 →
    (‖a - p‖ + ‖q - p‖ + ‖s - p‖) ^ 2 < 8 * ‖a - q‖ ^ 2 →
    (‖a - p‖ + ‖q - p‖ + ‖s - p‖) ^ 2 < 8 * ‖a - s‖ ^ 2 →
    ¬ (max ‖q - p‖ ‖s - p‖ < ‖a - p‖ ∧
      ‖a - p‖ * ‖a - q‖ * ‖a - s‖ < 4 * (‖a - p‖ - max ‖q - p‖ ‖s - p‖) ^ 3) →
    ∃ k : ℂ, hpA (p - a) (q - a) (s - a) * k ^ 2 + hpB (p - a) (q - a) (s - a) * k
      + hpC (p - a) (q - a) (s - a) = 0 ∧ 4 * ‖k‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖

/-- Partition of K4t: GH at `p`, `q` or `s`, the disk test with centre `p`, or HP4 (`IneqHP4`). -/
theorem k4t_of_ineqHP4 (h : IneqHP4) : K4t := by
  intro F hF a p q s hr hap haq has hpq hps hqs l₁ l₂ l₃ h₁ h₂ h₃ hl hp
  set T := ‖a - p‖ + ‖q - p‖ + ‖s - p‖ with hT
  by_cases gp : 8 * ‖a - p‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr p (Or.inl rfl) gp
  by_cases gq : 8 * ‖a - q‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr q (Or.inr (Or.inl rfl)) gq
  by_cases gs : 8 * ‖a - s‖ ^ 2 ≤ T ^ 2
  · exact k4t_of_grace_heawood F hF a p q s hr s (Or.inr (Or.inr rfl)) gs
  push Not at gp gq gs
  by_cases cl : max ‖q - p‖ ‖s - p‖ < ‖a - p‖ ∧
      ‖a - p‖ * ‖a - q‖ * ‖a - s‖ < 4 * (‖a - p‖ - max ‖q - p‖ ‖s - p‖) ^ 3
  · exact k4t_of_cluster F hF a p q s hr cl.1 cl.2
  obtain ⟨k, hk, hkT⟩ := h a p q s hap haq has hpq hps hqs l₁ l₂ l₃ h₁ h₂ h₃ hl hp gp gq gs cl
  exact k4t_of_hp4 F hF a p q s hr k hk hkT

end BorceaDegreeFour
