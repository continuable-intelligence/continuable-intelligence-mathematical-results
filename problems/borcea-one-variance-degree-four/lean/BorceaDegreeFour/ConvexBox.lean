import BorceaDegreeFour.Anchored
import BorceaDegreeFour.Convex

set_option autoImplicit false

/-!
# The convex case K4c in a normal form with the critical points as variables

Normal form of a convex quadrilateral of zeros (Lemma 14 of the note): translate the vertex `a` to
`0` and send the opposite vertex `c` to `1`. The diagonals meet at the real point
`O = s ∈ [0, 1]`, and with `y = (d - b)/(c - a)` the other two zeros are `b' = s - t y`,
`d' = s + (1 - t) y` (`t ∈ [0, 1]`). Then `σ_1 = (1 + ‖y‖) ‖c - a‖ / 4` (Lemma 5 of the note), so
the bound of K4c is the polynomial-norm expression `1 + ‖y‖`, with no modulus left inside it.

The critical points enter as variables `w₁, w₂, w₃` tied to the zeros by Vieta's relations
(`CritVieta`: `F' = 4 ∏ (t - w_j)` for `F = t (t - 1)(t - b)(t - d)`). The Grace-Heawood test GH
(Lemma 10(a) of the note) at `b`, `c`, `d` removes the configurations where
`8 ‖v‖^2 ≤ (1 + ‖y‖)^2` for a zero `v`, in particular every `‖y‖ ≥ 2√2 - 1`; what is left is
the compact semialgebraic statement `K4cBox`, and `k4c_of_k4cBox : K4cBox → K4c`.

Walsh's coincidence theorem in this normal form (`box_of_apolar`), and its double-point family
(`box_of_double`): for every `H`, the triple `(H, H, h)` with `h F''(H) = H F''(H) - 3 F'(H)`
is apolar to `F'`. At a critical point `H` the family returns `h = H`, so the family is complete;
near the regular 4-gon the choices `H = m` (the centroid), `H = m ± √(-p)` and `H = m + q^{1/3}`
(`F(m + τ) = τ^4 + 2pτ^2 - 4qτ + const`) are the three root types of `F'`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Vieta's relations for the critical points of `t (t - 1)(t - b)(t - d)`:
`F' = 4 t^3 - 3 e₁ t^2 + 2 e₂ t - e₃ = 4 (t - w₁)(t - w₂)(t - w₃)` with `e₁ = 1 + b + d`,
`e₂ = b + d + b d`, `e₃ = b d`. -/
def CritVieta (b d w₁ w₂ w₃ : ℂ) : Prop :=
  4 * (w₁ + w₂ + w₃) = 3 * (1 + b + d) ∧
    2 * (w₁ * w₂ + w₁ * w₃ + w₂ * w₃) = b + d + b * d ∧
    4 * (w₁ * w₂ * w₃) = b * d

/-- The convex case in the normal form `a = 0`, `c = 1`, `O = s`, `b = s - t y`,
`d = s + (1 - t) y`, outside the test GH at `c`, `b`, `d`: some critical point `w` has
`4 ‖w‖ ≤ 1 + ‖y‖`. -/
def K4cBox : Prop :=
  ∀ (s t : ℝ) (y w₁ w₂ w₃ : ℂ), 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    CritVieta ((s : ℂ) - (t : ℂ) * y) ((s : ℂ) + (1 - (t : ℂ)) * y) w₁ w₂ w₃ →
    (1 + ‖y‖) ^ 2 < 8 →
    (1 + ‖y‖) ^ 2 < 8 * ‖(s : ℂ) - (t : ℂ) * y‖ ^ 2 →
    (1 + ‖y‖) ^ 2 < 8 * ‖(s : ℂ) + (1 - (t : ℂ)) * y‖ ^ 2 →
    4 * ‖w₁‖ ≤ 1 + ‖y‖ ∨ 4 * ‖w₂‖ ≤ 1 + ‖y‖ ∨ 4 * ‖w₃‖ ≤ 1 + ‖y‖

/-- Satisfiability witness for the hypotheses of `K4cBox` at the regular 4-gon: `s = t = 1/2`,
`y = i` (zeros `0, 1, (1 ∓ i)/2`), triple critical point `1/2`; the conclusion is an equality
there, `4 ‖1/2‖ = 1 + ‖i‖`. -/
lemma critVieta_square :
    CritVieta (((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I)
      (((1 / 2 : ℝ) : ℂ) + (1 - ((1 / 2 : ℝ) : ℂ)) * Complex.I) (1 / 2) (1 / 2) (1 / 2) ∧
      4 * ‖(1 / 2 : ℂ)‖ = 1 + ‖Complex.I‖ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · push_cast; ring
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [Complex.norm_I, norm_div, norm_one, Complex.norm_ofNat]; norm_num

/-- The test GH as a closing test for K4c: if `8 ‖a - v‖^2 ≤ T^2` and some critical point has
`2 ‖a - ζ‖^2 ≤ ‖a - v‖^2`, then `4 ‖a - ζ‖ ≤ T` (`0 ≤ T`). -/
lemma four_le_of_gh (a v ζ : ℂ) (T : ℝ) (hT0 : 0 ≤ T) (hT : 8 * ‖a - v‖ ^ 2 ≤ T ^ 2)
    (hle : 2 * ‖a - ζ‖ ^ 2 ≤ ‖a - v‖ ^ 2) : 4 * ‖a - ζ‖ ≤ T := by
  nlinarith [norm_nonneg (a - ζ)]

/-- Reduction of K4c to the normal form `K4cBox` (Lemma 14 of the note): GH at `c`, `b`, `d`
first, then the affine change `z ↦ (z - a)/(c - a)` on the zeros and on the critical points. -/
theorem k4c_of_k4cBox (hB : K4cBox) : K4c := by
  intro F hF a b c d hr _ hac _ _ _ _ s t hs0 hs1 ht0 ht1 hO
  set T := ‖a - c‖ + ‖b - d‖ with hT
  have hT0 : 0 ≤ T := by positivity
  -- the Grace-Heawood test at `c`, `b`, `d` (Lemma 10(a) of the note)
  by_cases gc : 8 * ‖a - c‖ ^ 2 ≤ T ^ 2
  · obtain ⟨ζ, hζ, hle⟩ := exists_critical_grace_heawood F hF a c b d (roots_swap₂₃ F a b c d hr)
    exact ⟨ζ, hζ, four_le_of_gh a c ζ T hT0 gc hle⟩
  by_cases gb : 8 * ‖a - b‖ ^ 2 ≤ T ^ 2
  · obtain ⟨ζ, hζ, hle⟩ := exists_critical_grace_heawood F hF a b c d hr
    exact ⟨ζ, hζ, four_le_of_gh a b ζ T hT0 gb hle⟩
  by_cases gd : 8 * ‖a - d‖ ^ 2 ≤ T ^ 2
  · obtain ⟨ζ, hζ, hle⟩ := exists_critical_grace_heawood F hF a d b c
      (roots_swap₂₃ F a b d c (roots_swap₃₄ F a b c d hr))
    exact ⟨ζ, hζ, four_le_of_gh a d ζ T hT0 gd hle⟩
  push Not at gc gb gd
  -- the critical points and the normal form
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hid⟩ := critical_triple F hF a b c d hr
  set L := c - a with hL
  have hL0 : L ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  set y := (d - b) / L with hy
  set u₁ := (w₁ - a) / L
  set u₂ := (w₂ - a) / L
  set u₃ := (w₃ - a) / L
  have ew₁ : w₁ = a + L * u₁ := by simp only [u₁]; field_simp; ring
  have ew₂ : w₂ = a + L * u₂ := by simp only [u₂]; field_simp; ring
  have ew₃ : w₃ = a + L * u₃ := by simp only [u₃]; field_simp; ring
  have ec : c = a + L * 1 := by rw [hL]; ring
  have eb : b = a + L * ((s : ℂ) - (t : ℂ) * y) := by
    simp only [hy]; field_simp; linear_combination -hO
  have ed : d = a + L * ((s : ℂ) + (1 - (t : ℂ)) * y) := by
    simp only [hy]; field_simp; linear_combination -hO
  set b' : ℂ := (s : ℂ) - (t : ℂ) * y with hb'
  set d' : ℂ := (s : ℂ) + (1 - (t : ℂ)) * y with hd'
  -- Vieta in the normal form: the identity at `a`, `a + L`, `a - L`
  have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL0
  have key : ∀ τ : ℂ, L ^ 3 * (4 * ((τ - u₁) * (τ - u₂) * (τ - u₃))) = L ^ 3 *
      ((τ - b') * (τ - 1) * (τ - d') +
        τ * ((τ - 1) * (τ - d') + (τ - b') * (τ - d') + (τ - b') * (τ - 1))) := by
    intro τ
    have h := hid (a + L * τ)
    rw [ew₁, ew₂, ew₃, eb, ec, ed] at h
    linear_combination h
  have k0 := mul_left_cancel₀ hL3 (key 0)
  have k1 := mul_left_cancel₀ hL3 (key 1)
  have k2 := mul_left_cancel₀ hL3 (key (-1))
  have hV : CritVieta b' d' u₁ u₂ u₃ := by
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-1 / 2 : ℂ) * k1 + (-1 / 2 : ℂ) * k2 + k0
    · linear_combination (1 / 4 : ℂ) * k1 + (-1 / 4 : ℂ) * k2
    · linear_combination -k0
  -- the norms
  have nc : ‖a - c‖ = ‖L‖ := by rw [hL, norm_sub_rev]
  have nbd : ‖b - d‖ = ‖L‖ * ‖y‖ := by
    rw [norm_sub_rev, hy, norm_div]; field_simp
  have nab : ‖a - b‖ = ‖L‖ * ‖b'‖ := by
    rw [eb, show a - (a + L * b') = -(L * b') by ring, norm_neg, norm_mul]
  have nad : ‖a - d‖ = ‖L‖ * ‖d'‖ := by
    rw [ed, show a - (a + L * d') = -(L * d') by ring, norm_neg, norm_mul]
  have nw : ∀ u : ℂ, ‖a - (a + L * u)‖ = ‖L‖ * ‖u‖ := by
    intro u
    rw [show a - (a + L * u) = -(L * u) by ring, norm_neg, norm_mul]
  have eT : T = ‖L‖ * (1 + ‖y‖) := by rw [hT, nc, nbd]; ring
  have hL2 : 0 < ‖L‖ ^ 2 := by positivity
  have g1 : (1 + ‖y‖) ^ 2 < 8 := by
    rw [eT, nc, mul_pow] at gc
    nlinarith
  have g2 : (1 + ‖y‖) ^ 2 < 8 * ‖b'‖ ^ 2 := by
    rw [eT, nab, mul_pow, mul_pow] at gb
    nlinarith
  have g3 : (1 + ‖y‖) ^ 2 < 8 * ‖d'‖ ^ 2 := by
    rw [eT, nad, mul_pow, mul_pow] at gd
    nlinarith
  have fin : ∀ u w : ℂ, w = a + L * u → 4 * ‖u‖ ≤ 1 + ‖y‖ → 4 * ‖a - w‖ ≤ T := by
    intro u w hw hu
    rw [hw, nw, eT]
    nlinarith
  rcases hB s t y u₁ u₂ u₃ hs0 hs1 ht0 ht1 hV g1 g2 g3 with h | h | h
  · exact ⟨w₁, hw₁, fin u₁ w₁ ew₁ h⟩
  · exact ⟨w₂, hw₂, fin u₂ w₂ ew₂ h⟩
  · exact ⟨w₃, hw₃, fin u₃ w₃ ew₃ h⟩

/-- With K4t proved, the normal form alone gives `Statement` (reduction step). -/
theorem statement_of_k4cBox (hB : K4cBox) : Statement := statement_of_k4c (k4c_of_k4cBox hB)

/-- Walsh's coincidence theorem in the normal form: a triple in the closed disk of radius `R`
about `0` that is apolar to `F'` (`F = t (t - 1)(t - b)(t - d)`) gives a critical point within `R`
of `0`. -/
theorem box_of_apolar (b d w₁ w₂ w₃ h₁ h₂ h₃ : ℂ) (R : ℝ) (hV : CritVieta b d w₁ w₂ w₃)
    (hΦ : apolarForm 1 b d h₁ h₂ h₃ = 0) (h₁R : ‖h₁‖ ≤ R) (h₂R : ‖h₂‖ ≤ R) (h₃R : ‖h₃‖ ≤ R) :
    ‖w₁‖ ≤ R ∨ ‖w₂‖ ≤ R ∨ ‖w₃‖ ≤ R := by
  obtain ⟨v₁, v₂, v₃⟩ := hV
  apply walsh_three w₁ w₂ w₃ h₁ h₂ h₃ R _ h₁R h₂R h₃R
  have key : 4 * polar3 w₁ w₂ w₃ h₁ h₂ h₃ = apolarForm 1 b d h₁ h₂ h₃ := by
    unfold polar3 apolarForm
    linear_combination (-(h₁ * h₂ + h₁ * h₃ + h₂ * h₃)) * v₁
      + (2 * (h₁ + h₂ + h₃)) * v₂ + (-3 : ℂ) * v₃
  rw [hΦ] at key
  linear_combination key / 4

/-- The double-point family of Walsh triples in the normal form: for every `H`, a point `h` with
`h F''(H) = H F''(H) - 3 F'(H)` (written out: `h (12H^2 - 6e₁H + 2e₂) = 3e₁H^2 - 4e₂H + 3e₃`)
makes `(H, H, h)` apolar to `F'`; if both `H` and `h` lie within `R` of `0`, some critical point
does. -/
theorem box_of_double (b d w₁ w₂ w₃ H h : ℂ) (R : ℝ) (hV : CritVieta b d w₁ w₂ w₃)
    (hh : h * (12 * H ^ 2 - 6 * (1 + b + d) * H + 2 * (b + d + b * d)) =
      3 * (1 + b + d) * H ^ 2 - 4 * (b + d + b * d) * H + 3 * (b * d))
    (hHR : ‖H‖ ≤ R) (hhR : ‖h‖ ≤ R) : ‖w₁‖ ≤ R ∨ ‖w₂‖ ≤ R ∨ ‖w₃‖ ≤ R := by
  refine box_of_apolar b d w₁ w₂ w₃ H H h R hV ?_ hHR hHR hhR
  unfold apolarForm
  linear_combination hh

/-- Satisfiability witness for `box_of_double` at the regular 4-gon: `H = h = 1/2` (the centre,
`F''(1/2) = 0` there, so `h` is free) satisfies the relation for `b, d = (1 ∓ i)/2`. -/
lemma double_square :
    (1 / 2 : ℂ) * (12 * (1 / 2) ^ 2 - 6 * (1 + (1 / 2 - 1 / 2 * Complex.I)
      + (1 / 2 + 1 / 2 * Complex.I)) * (1 / 2) + 2 * ((1 / 2 - 1 / 2 * Complex.I)
      + (1 / 2 + 1 / 2 * Complex.I) + (1 / 2 - 1 / 2 * Complex.I) * (1 / 2 + 1 / 2 * Complex.I)))
      = 3 * (1 + (1 / 2 - 1 / 2 * Complex.I) + (1 / 2 + 1 / 2 * Complex.I)) * (1 / 2) ^ 2
        - 4 * ((1 / 2 - 1 / 2 * Complex.I) + (1 / 2 + 1 / 2 * Complex.I)
          + (1 / 2 - 1 / 2 * Complex.I) * (1 / 2 + 1 / 2 * Complex.I)) * (1 / 2)
        + 3 * ((1 / 2 - 1 / 2 * Complex.I) * (1 / 2 + 1 / 2 * Complex.I)) := by
  ring

end BorceaDegreeFour
