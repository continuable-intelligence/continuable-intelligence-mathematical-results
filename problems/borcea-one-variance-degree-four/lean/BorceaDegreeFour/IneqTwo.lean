import BorceaDegreeFour.IneqI
import BorceaDegreeFour.GForm

set_option autoImplicit false

/-!
# The far part of K4t through the root test GQ and the phase tracker `B²` (Proposition 12)

`IneqIIp` asks, outside GH at `p`, `q`, `s` and with `‖X‖ < N` (`N = ‖u‖ + ‖v‖`), for the
hypothesis of the test GQ (`exists_root_of_gform`, Lemma 6(b) of the note) on the J-form
`A J² + B J - C` (`A = jfA`, `B = jfB`, `C = jfC`):
`‖A‖²N⁴ + ‖C‖² ≤ N²(‖B‖² + ‖B² + 4AC‖)/2`.

Write `L = ‖A‖²N⁴ + ‖C‖² - N²‖B‖²/2` and `D = B² + 4AC`; the inequality is `2L ≤ N²‖D‖`.
The modulus `‖D‖` is bounded below through the phase of `B²`: `‖D‖‖B‖² ≥ Re(D conj(B)²)`. So the
strict polynomial inequality `2L‖B‖² < N² Re(D conj(B)²)` (no modulus, no case split on the sign
of `L`) gives `2L < N²‖D‖` (`gform_of_tracker`). That inequality is `TrackerOne` after the
normalisation `X = 1` and the symmetry `u ↔ v` (`ineqIIp_of_trackerOne`); it is a statement with
real coefficients on the torus `u = r x`, `v = s y`, proved by a Gram certificate in
`TrackerCert.lean`.

`k4t_of_ineqIIp`: K4t from `IneqIIp`, the split of `k4t_of_ineqI_II` with the test GQ in place
of the test RN (`jfA ≠ 0` outside GH at `p`: `jfA_ne_zero_of_gh`); Theorem 13 of the note.
-/

namespace BorceaDegreeFour

open ComplexConjugate

/-- The far part of K4t in the GQ form (reduction step, proved in `TrackerCert.lean`). -/
def IneqIIp : Prop :=
  ∀ X u v : ℂ,
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + u‖ ^ 2 →
    (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + v‖ ^ 2 →
    ‖X‖ < ‖u‖ + ‖v‖ →
    ‖jfA X u v‖ ^ 2 * (‖u‖ + ‖v‖) ^ 4 + ‖jfC X u v‖ ^ 2 ≤
      (‖u‖ + ‖v‖) ^ 2 * (‖jfB X u v‖ ^ 2 + ‖jfB X u v ^ 2 + 4 * jfA X u v * jfC X u v‖) / 2

/-- The phase-tracker inequality at `X = 1` on the closed box `‖u‖ ≤ ‖v‖`,
`1 ≤ ‖u‖ + ‖v‖ ≤ 183/100`, `(1 + N)² ≤ 8‖1 + u‖²`, `(1 + N)² ≤ 8‖1 + v‖²` (reduction step,
proved in `TrackerCert.lean`). -/
def TrackerOne : Prop :=
  ∀ u v : ℂ, ‖u‖ ≤ ‖v‖ → 1 ≤ ‖u‖ + ‖v‖ → ‖u‖ + ‖v‖ ≤ 183 / 100 →
    (1 + ‖u‖ + ‖v‖) ^ 2 ≤ 8 * ‖1 + u‖ ^ 2 → (1 + ‖u‖ + ‖v‖) ^ 2 ≤ 8 * ‖1 + v‖ ^ 2 →
    2 * (‖jfA 1 u v‖ ^ 2 * (‖u‖ + ‖v‖) ^ 4 + ‖jfC 1 u v‖ ^ 2
        - (‖u‖ + ‖v‖) ^ 2 * ‖jfB 1 u v‖ ^ 2 / 2) * ‖jfB 1 u v‖ ^ 2 <
      (‖u‖ + ‖v‖) ^ 2 *
        ((jfB 1 u v ^ 2 + 4 * jfA 1 u v * jfC 1 u v) * conj (jfB 1 u v) ^ 2).re

/-- Outside GH at `p` the leading coefficient of the J-form does not vanish:
`jfA = 0` forces `u + v = -2X`, so `2‖X‖ ≤ N` and `(‖X‖ + N)² ≥ 9‖X‖² ≥ 8‖X‖²`. -/
lemma jfA_ne_zero_of_gh (X u v : ℂ) (hp : (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X‖ ^ 2) :
    jfA X u v ≠ 0 := by
  intro h
  have huv : u + v = -(2 * X) := by
    unfold jfA at h; linear_combination (-1 / 3 : ℂ) * h
  have h2 : 2 * ‖X‖ ≤ ‖u‖ + ‖v‖ := by
    have := norm_add_le u v
    rw [huv, norm_neg, norm_mul, Complex.norm_two] at this
    exact this
  nlinarith [norm_nonneg X]

/-- The phase tracker: `2L‖B‖² < N² Re(D conj(B)²)` gives the GQ inequality
`‖A‖²N⁴ + ‖C‖² ≤ N²(‖B‖² + ‖D‖)/2` (`D = B² + 4AC`), since `Re(D conj(B)²) ≤ ‖D‖‖B‖²`. -/
lemma gform_of_tracker (A B C : ℂ) (N : ℝ)
    (h : 2 * (‖A‖ ^ 2 * N ^ 4 + ‖C‖ ^ 2 - N ^ 2 * ‖B‖ ^ 2 / 2) * ‖B‖ ^ 2 <
      N ^ 2 * ((B ^ 2 + 4 * A * C) * conj B ^ 2).re) :
    ‖A‖ ^ 2 * N ^ 4 + ‖C‖ ^ 2 ≤ N ^ 2 * (‖B‖ ^ 2 + ‖B ^ 2 + 4 * A * C‖) / 2 := by
  set D := B ^ 2 + 4 * A * C
  have hre : (D * conj B ^ 2).re ≤ ‖D‖ * ‖B‖ ^ 2 := by
    calc (D * conj B ^ 2).re ≤ ‖D * conj B ^ 2‖ := Complex.re_le_norm _
      _ = ‖D‖ * ‖B‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_conj]
  have hN : 0 ≤ N ^ 2 := sq_nonneg N
  have key : 2 * (‖A‖ ^ 2 * N ^ 4 + ‖C‖ ^ 2 - N ^ 2 * ‖B‖ ^ 2 / 2) * ‖B‖ ^ 2 <
      N ^ 2 * ‖D‖ * ‖B‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hre hN
    linarith
  have hB : 0 < ‖B‖ ^ 2 := by
    rcases (sq_nonneg ‖B‖).lt_or_eq with hb | hb
    · exact hb
    · rw [← hb] at key; simp at key
  have : 2 * (‖A‖ ^ 2 * N ^ 4 + ‖C‖ ^ 2 - N ^ 2 * ‖B‖ ^ 2 / 2) < N ^ 2 * ‖D‖ :=
    lt_of_mul_lt_mul_right (by linarith) hB.le
  linarith

/-- The J-form coefficients are symmetric in `u`, `v`. -/
lemma jf_swap (X u v : ℂ) :
    jfA X v u = jfA X u v ∧ jfB X v u = jfB X u v ∧ jfC X v u = jfC X u v := by
  refine ⟨?_, ?_, ?_⟩
  · unfold jfA; ring
  · unfold jfB; ring
  · unfold jfC; ring

/-- `IneqIIp` from the phase-tracker inequality at `X = 1` (homogeneity, rotation, `u ↔ v`). -/
theorem ineqIIp_of_trackerOne (hT : TrackerOne) : IneqIIp := by
  -- symmetric core: the statement for `‖u‖ ≤ ‖v‖`
  have core : ∀ X u v : ℂ, ‖u‖ ≤ ‖v‖ →
      (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X‖ ^ 2 →
      (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + u‖ ^ 2 →
      (‖X‖ + ‖u‖ + ‖v‖) ^ 2 < 8 * ‖X + v‖ ^ 2 →
      ‖X‖ < ‖u‖ + ‖v‖ →
      ‖jfA X u v‖ ^ 2 * (‖u‖ + ‖v‖) ^ 4 + ‖jfC X u v‖ ^ 2 ≤
        (‖u‖ + ‖v‖) ^ 2 * (‖jfB X u v‖ ^ 2 + ‖jfB X u v ^ 2 + 4 * jfA X u v * jfC X u v‖) / 2 := by
    intro X u v huv hp hq hs hN
    have hX : X ≠ 0 := by
      rintro rfl
      simp only [norm_zero, zero_add] at hp
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hXn : 0 < ‖X‖ := norm_pos_iff.mpr hX
    set u' := u / X with hu'
    set v' := v / X with hv'
    have nu : ‖u'‖ = ‖u‖ / ‖X‖ := norm_div u X
    have nv : ‖v'‖ = ‖v‖ / ‖X‖ := norm_div v X
    have eu : u = X * u' := by rw [hu']; field_simp
    have ev : v = X * v' := by rw [hv']; field_simp
    have eN : ‖u‖ + ‖v‖ = ‖X‖ * (‖u'‖ + ‖v'‖) := by rw [nu, nv]; field_simp
    have eT : ‖X‖ + ‖u‖ + ‖v‖ = ‖X‖ * (1 + ‖u'‖ + ‖v'‖) := by rw [nu, nv]; field_simp
    have e1u : ‖X + u‖ = ‖X‖ * ‖1 + u'‖ := by
      rw [eu, show X + X * u' = X * (1 + u') by ring, norm_mul]
    have e1v : ‖X + v‖ = ‖X‖ * ‖1 + v'‖ := by
      rw [ev, show X + X * v' = X * (1 + v') by ring, norm_mul]
    have hX2 : 0 < ‖X‖ ^ 2 := by positivity
    have k0 : ‖u'‖ ≤ ‖v'‖ := by rw [nu, nv]; exact div_le_div_of_nonneg_right huv hXn.le
    have kp : (1 + ‖u'‖ + ‖v'‖) ^ 2 < 8 := by
      rw [eT, mul_pow] at hp; nlinarith
    have kq : (1 + ‖u'‖ + ‖v'‖) ^ 2 ≤ 8 * ‖1 + u'‖ ^ 2 := by
      rw [eT, e1u, mul_pow, mul_pow] at hq; nlinarith
    have ks : (1 + ‖u'‖ + ‖v'‖) ^ 2 ≤ 8 * ‖1 + v'‖ ^ 2 := by
      rw [eT, e1v, mul_pow, mul_pow] at hs; nlinarith
    have kN : 1 ≤ ‖u'‖ + ‖v'‖ := by
      rw [eN] at hN; nlinarith
    have kN' : ‖u'‖ + ‖v'‖ ≤ 183 / 100 := by
      nlinarith [norm_nonneg u', norm_nonneg v']
    have ht := gform_of_tracker _ _ _ _ (hT u' v' k0 kN kN' kq ks)
    have eA : jfA X u v = X * jfA 1 u' v' := by rw [eu, ev]; unfold jfA; ring
    have eB : jfB X u v = X ^ 2 * jfB 1 u' v' := by rw [eu, ev]; unfold jfB; ring
    have eC : jfC X u v = X ^ 3 * jfC 1 u' v' := by rw [eu, ev]; unfold jfC; ring
    have eD : jfB X u v ^ 2 + 4 * jfA X u v * jfC X u v =
        X ^ 4 * (jfB 1 u' v' ^ 2 + 4 * jfA 1 u' v' * jfC 1 u' v') := by
      rw [eA, eB, eC]; ring
    rw [eD, eA, eC, eB, eN]
    simp only [norm_mul, norm_pow]
    set x := ‖X‖
    set n := ‖u'‖ + ‖v'‖
    have hx6 : 0 ≤ x ^ 6 := by positivity
    have := mul_le_mul_of_nonneg_left ht hx6
    nlinarith [this]
  intro X u v hp hq hs hN
  rcases le_total ‖u‖ ‖v‖ with huv | hvu
  · exact core X u v huv hp hq hs hN
  · obtain ⟨sA, sB, sC⟩ := jf_swap X u v
    have h := core X v u hvu (by linarith) (by linarith) (by linarith) (by linarith)
    rw [sA, sB, sC, add_comm ‖v‖ ‖u‖] at h
    exact h

/-- Split of K4t with the test GQ for the far part: GH at `p`, `q` or `s`, the concentrated-triple
test, `IneqI` (proved) when `‖q - p‖ + ‖s - p‖ ≤ ‖a - p‖`, and `IneqIIp` (the test GQ)
otherwise. -/
theorem k4t_of_ineqIIp (hII : IneqIIp) : K4t := by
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
  have eX : ‖p - a‖ = ‖a - p‖ := norm_sub_rev p a
  by_cases hN : ‖q - p‖ + ‖s - p‖ ≤ ‖a - p‖
  · rcases le_total ‖q - p‖ ‖s - p‖ with huv | hvu
    · have hd := ineqI (p - a) (q - p) (s - p) huv (by rw [eX]; exact nc) (by rw [eX]; exact hN)
      rw [eX] at hd
      exact exists_critical_of_double_type F hF a p q s hr hd
    · have hd := ineqI (p - a) (s - p) (q - p) hvu (by rw [eX]; linarith) (by rw [eX]; linarith)
      rw [eX] at hd
      obtain ⟨ζ, hζ, hle⟩ := exists_critical_of_double_type F hF a p s q
        (roots_swap₃₄ F a p q s hr) hd
      exact ⟨ζ, hζ, by linarith⟩
  · push Not at hN
    have eq' : ‖(p - a) + (q - p)‖ = ‖a - q‖ := by
      rw [show (p - a) + (q - p) = q - a by ring, norm_sub_rev]
    have es' : ‖(p - a) + (s - p)‖ = ‖a - s‖ := by
      rw [show (p - a) + (s - p) = s - a by ring, norm_sub_rev]
    have gp' : (‖p - a‖ + ‖q - p‖ + ‖s - p‖) ^ 2 < 8 * ‖p - a‖ ^ 2 := by rw [eX]; exact gp
    have h := hII (p - a) (q - p) (s - p) gp' (by rw [eX, eq']; exact gq)
      (by rw [eX, es']; exact gs) (by rw [eX]; exact hN)
    have hA := jfA_ne_zero_of_gh (p - a) (q - p) (s - p) gp'
    obtain ⟨J, hJ, hJN⟩ := exists_root_of_gform _ _ _ hA (‖q - p‖ + ‖s - p‖) (by positivity) h
    exact exists_critical_of_jform F hF a p q s hr J hJ hJN

end BorceaDegreeFour
