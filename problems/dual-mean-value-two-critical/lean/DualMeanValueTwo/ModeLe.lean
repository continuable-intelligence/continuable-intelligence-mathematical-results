import DualMeanValueTwo.Boundary
import DualMeanValueTwo.MinPrinciple

set_option autoImplicit false

/-!
# The mode bound in the orientation `K ≤ M`

For `1 ≤ K ≤ M`, `Re S_{M,K}(x) ≥ 0` on the closed disk with diameter `[0, (K+M)/K]`, hence
`ModeBound K M`. Proof: take a point `x₀` of the circle where `Re S` is least; by the minimum
principle it is least on the whole disk. Every direction `d` pointing into the disk gives
`Re(S'(x₀) d) ≥ 0`, so `A = S'(x₀)(c - x₀)` (`c` the centre) is real and `≥ 0`. The relation
`q_ode` at `x₀` reads `(c - x₀)(n + 1 - K x₀) S(x₀) = x₀(1 - x₀) A + K x₀ (c - x₀)` (`n = K + M`),
and with `x₀ = a + ib` on the circle (`a² + b² = D a`, `D = n/K`) the real part of
`S(x₀) |den|²` equals `K |c - x₀|² a + A a ((M - K) n (D - a) + D M)/(2K) ≥ 0` when `K ≤ M`.
-/

namespace DualMeanValueTwo

open Finset Metric Filter Topology

/-- The derivative of `S_{M,K}`. -/
noncomputable def shiftedSDeriv (M K : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Icc 1 K, ((K.choose j : ℂ) / ((M + K).choose j : ℂ)) * ((j : ℂ) * x ^ (j - 1))

lemma hasDerivAt_shiftedS (M K : ℕ) (x : ℂ) :
    HasDerivAt (shiftedS M K) (shiftedSDeriv M K x) x := by
  have h : HasDerivAt (fun y => ∑ j ∈ Icc 1 K,
      ((K.choose j : ℂ) / ((M + K).choose j : ℂ)) * y ^ j) (shiftedSDeriv M K x) x :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j x).const_mul _
  exact h

lemma x_mul_shiftedSDeriv (M K : ℕ) (x : ℂ) :
    x * shiftedSDeriv M K x = ∑ j ∈ range (K + 1), (j : ℂ) * (qc K M j * x ^ j) := by
  unfold shiftedSDeriv
  rw [Finset.mul_sum, Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr (by simp) fun j _ => ?_
  unfold qc
  rw [show 1 + j - 1 = j by omega, show 1 + j = j + 1 by omega]
  push_cast
  ring

/-- One-sided first-order condition: a real function with a derivative at `0` that is not below
its value at `0` on some `(0, ε)` has a nonnegative derivative. -/
lemma deriv_nonneg_of_min (g : ℝ → ℝ) (L ε : ℝ) (hε : 0 < ε) (hg : HasDerivAt g L 0)
    (hmin : ∀ t ∈ Set.Ioo 0 ε, g 0 ≤ g t) : 0 ≤ L := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne')
  have hlim := hs.mono_left hle
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmin t ht)) (by linarith [ht.1])
  exact ge_of_tendsto hlim hev

/-- The polynomial identity behind the boundary step (real coordinates, `m = K D - K`). -/
lemma boundary_poly (K D a b α m : ℝ) (hm : m = K * D - K) (hb2 : b ^ 2 = D * a - a ^ 2) :
    2 * K * (((D / 2 - a) * (m + K + 1 - K * a) - K * b ^ 2)
        * (α * (a - a ^ 2 + b ^ 2) + K * (a * D / 2 - a ^ 2 + b ^ 2))
      - b ^ 2 * ((D / 2 - a) * K + (m + K + 1 - K * a)) * (α * (1 - 2 * a) + K * (D / 2 - 2 * a)))
      = 2 * K * K * ((D / 2 - a) ^ 2 + b ^ 2) * a
        + α * a * ((m - K) * (K + m) * (D - a) + D * m) := by
  rw [hb2, hm]
  ring

/-- The real algebra at a boundary minimum, in coordinates. -/
lemma boundary_real (K D a b α m u v : ℝ) (hK0 : 0 < K) (hKm : K ≤ m) (hm : m = K * D - K)
    (hcirc : a ^ 2 + b ^ 2 = D * a) (hα : 0 ≤ α)
    (e1 : ((D / 2 - a) * (m + K + 1 - K * a) - K * b ^ 2) * u
      + (b * ((D / 2 - a) * K + (m + K + 1 - K * a))) * v
      = α * (a - a ^ 2 + b ^ 2) + K * (a * D / 2 - a ^ 2 + b ^ 2))
    (e2 : ((D / 2 - a) * (m + K + 1 - K * a) - K * b ^ 2) * v
      - (b * ((D / 2 - a) * K + (m + K + 1 - K * a))) * u
      = b * (α * (1 - 2 * a) + K * (D / 2 - 2 * a))) : 0 ≤ u := by
  set Dr := (D / 2 - a) * (m + K + 1 - K * a) - K * b ^ 2 with hDr
  set X := (D / 2 - a) * K + (m + K + 1 - K * a) with hX
  set Y := α * (1 - 2 * a) + K * (D / 2 - 2 * a) with hY
  set Nr := α * (a - a ^ 2 + b ^ 2) + K * (a * D / 2 - a ^ 2 + b ^ 2) with hNr
  have hD : 0 < D := by nlinarith
  have hb2 : b ^ 2 = D * a - a ^ 2 := by linarith
  have ha0 : 0 ≤ a := by
    have h0 : 0 ≤ D * a := by rw [← hcirc]; positivity
    exact (mul_nonneg_iff_of_pos_left hD).mp h0
  have haD : a ≤ D := by nlinarith [sq_nonneg b]
  have hKa : K * a ≤ m + K := by
    have := mul_le_mul_of_nonneg_left haD hK0.le
    linarith
  have e3 : u * (Dr ^ 2 + (b * X) ^ 2) = Dr * Nr - b ^ 2 * X * Y := by
    linear_combination Dr * e1 - (b * X) * e2
  have e4 := boundary_poly K D a b α m hm hb2
  have hrhs : 0 ≤ 2 * K * K * ((D / 2 - a) ^ 2 + b ^ 2) * a
      + α * a * ((m - K) * (K + m) * (D - a) + D * m) := by
    have h1 : 0 ≤ (m - K) * (K + m) * (D - a) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h1' : 0 ≤ D * m := mul_nonneg hD.le (by linarith)
    have h2 : 0 ≤ α * a * ((m - K) * (K + m) * (D - a) + D * m) :=
      mul_nonneg (mul_nonneg hα ha0) (by linarith)
    have h3 : 0 ≤ 2 * K * K * ((D / 2 - a) ^ 2 + b ^ 2) * a :=
      mul_nonneg (by positivity) ha0
    linarith
  have hfac : Dr ^ 2 + (b * X) ^ 2
      = ((D / 2 - a) ^ 2 + b ^ 2) * ((m + K + 1 - K * a) ^ 2 + K ^ 2 * b ^ 2) := by
    rw [hDr, hX]; ring
  have hc : (D / 2 - a) ^ 2 + b ^ 2 = D ^ 2 / 4 := by linear_combination hcirc
  have hden : 0 < Dr ^ 2 + (b * X) ^ 2 := by
    rw [hfac, hc]
    have h1 : 1 ≤ m + K + 1 - K * a := by linarith
    have h2 : 0 < (m + K + 1 - K * a) ^ 2 + K ^ 2 * b ^ 2 := by positivity
    positivity
  have h6 : 0 ≤ 2 * K * (u * (Dr ^ 2 + (b * X) ^ 2)) := by
    rw [e3, e4]; exact hrhs
  have h7 : 0 ≤ u * (Dr ^ 2 + (b * X) ^ 2) := by
    by_contra h8
    rw [not_le] at h8
    have : 2 * K * (u * (Dr ^ 2 + (b * X) ^ 2)) < 0 := mul_neg_of_pos_of_neg (by positivity) h8
    linarith
  by_contra hu
  rw [not_le] at hu
  have := mul_neg_of_neg_of_pos hu hden
  linarith

/-- For `1 ≤ K ≤ M`, `Re S_{M,K} ≥ 0` on the closed disk with diameter
`[0, (K+M)/K]`. -/
theorem re_shiftedS_nonneg_mode (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) (x : ℂ)
    (hx : Complex.normSq x ≤ (((K : ℝ) + M) / K) * x.re) : 0 ≤ (shiftedS M K x).re := by
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  have hr : 0 < D / 2 := by positivity
  set c : ℂ := ((D / 2 : ℝ) : ℂ) with hc
  suffices hs : ∀ y ∈ sphere c (D / 2), 0 ≤ (shiftedS M K y).re from
    re_nonneg_of_sphere (shiftedS M K) (differentiable_shiftedS M K) c (D / 2) hr hs x
      ((mem_closedBall_iff D hD x).mpr hx)
  obtain ⟨x₀, hx₀s, hmin⟩ := (isCompact_sphere c (D / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (Complex.continuous_re.comp (continuous_shiftedS M K)).continuousOn
  have hmin' : ∀ y ∈ sphere c (D / 2), (shiftedS M K x₀).re ≤ (shiftedS M K y).re :=
    fun y hy => isMinOn_iff.mp hmin y hy
  by_contra hneg
  simp only [not_forall, not_le] at hneg
  obtain ⟨y, hy, hy0⟩ := hneg
  have hx₀neg : (shiftedS M K x₀).re < 0 := lt_of_le_of_lt (hmin' y hy) hy0
  -- x₀ minimizes on the closed disk
  have hdisk : ∀ y ∈ closedBall c (D / 2), (shiftedS M K x₀).re ≤ (shiftedS M K y).re := by
    have h := re_nonneg_of_sphere (fun y => shiftedS M K y - shiftedS M K x₀)
      ((differentiable_shiftedS M K).sub_const _) c (D / 2) hr (fun y hy => by
        simp only [Complex.sub_re]; linarith [hmin' y hy])
    intro y hy
    have := h y hy
    simp only [Complex.sub_re] at this
    linarith
  have hcirc : Complex.normSq x₀ = D * x₀.re := (mem_sphere_iff D hD x₀).mp hx₀s
  set S' := shiftedSDeriv M K x₀ with hS'
  -- inward directions
  have hdir : ∀ d : ℂ, 0 < (d * (starRingEnd ℂ) (c - x₀)).re → 0 ≤ (S' * d).re := by
    intro d hd
    set ρ := (d * (starRingEnd ℂ) (c - x₀)).re with hρ
    have hdn : 0 < Complex.normSq d := by
      rcases (Complex.normSq_nonneg d).lt_or_eq with h | h
      · exact h
      · have hd0 : d = 0 := Complex.normSq_eq_zero.mp h.symm
        have : ρ = 0 := by rw [hρ, hd0, zero_mul, Complex.zero_re]
        linarith
    have hg : HasDerivAt (fun t : ℝ => (shiftedS M K (x₀ + (t : ℂ) * d)).re) (S' * d).re 0 := by
      have hl : HasDerivAt (fun w : ℂ => x₀ + w * d) d ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const d).const_add x₀
      have hS : HasDerivAt (shiftedS M K) S' ((fun w : ℂ => x₀ + w * d) ((0 : ℝ) : ℂ)) := by
        simpa using hasDerivAt_shiftedS M K x₀
      exact (HasDerivAt.comp ((0 : ℝ) : ℂ) (h₂ := shiftedS M K)
        (h := fun w : ℂ => x₀ + w * d) hS hl).real_of_complex
    refine deriv_nonneg_of_min _ _ (2 * ρ / Complex.normSq d) (by positivity) hg ?_
    intro t ht
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    apply hdisk
    rw [mem_closedBall_iff D hD]
    have ht1 : t * Complex.normSq d < 2 * ρ := by
      have := ht.2
      rwa [lt_div_iff₀ hdn] at this
    have hρ' : ρ = d.re * (D / 2 - x₀.re) - d.im * x₀.im := by
      rw [hρ, hc, map_sub, Complex.conj_ofReal]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.normSq_apply] at hcirc hdn ht1 ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    nlinarith [mul_lt_mul_of_pos_left ht1 ht.1]
  -- A = S' (c - x₀) is real and ≥ 0
  set A := S' * (c - x₀) with hA
  have hcx : 0 < Complex.normSq (c - x₀) := by
    have : Complex.normSq (c - x₀) = (D / 2) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← dist_eq_norm]
      rw [mem_sphere] at hx₀s
      rw [hx₀s]
    rw [this]; positivity
  have hAδ : ∀ δ : ℝ, 0 < δ → A.im ≤ δ * A.re ∧ -A.im ≤ δ * A.re := by
    intro δ hδ
    have hconj : ∀ w : ℂ, ((c - x₀) * w * (starRingEnd ℂ) (c - x₀)).re
        = Complex.normSq (c - x₀) * w.re := by
      intro w
      rw [mul_comm (c - x₀) w, mul_assoc, Complex.mul_conj]
      simp [Complex.mul_re, mul_comm]
    have h1 := hdir ((c - x₀) * (δ + Complex.I)) (by
      rw [hconj]; simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
      positivity)
    have h2 := hdir ((c - x₀) * (δ - Complex.I)) (by
      rw [hconj]; simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero]
      positivity)
    have e1 : S' * ((c - x₀) * (δ + Complex.I)) = A * (δ + Complex.I) := by rw [hA]; ring
    have e2 : S' * ((c - x₀) * (δ - Complex.I)) = A * (δ - Complex.I) := by rw [hA]; ring
    rw [e1] at h1
    rw [e2] at h2
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
    constructor <;> nlinarith
  have hAre : 0 ≤ A.re := by
    have := hAδ 1 one_pos
    linarith [this.1, this.2]
  have hAim : A.im = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hAδ (-A.im / (2 * (A.re + 1))) (by
        apply div_pos (by linarith); linarith)).2
      have h3 : -A.im / (2 * (A.re + 1)) * A.re < -A.im := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · have := (hAδ (A.im / (2 * (A.re + 1))) (by
        apply div_pos h; linarith)).1
      have h3 : A.im / (2 * (A.re + 1)) * A.re < A.im := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
  -- the relation at x₀
  have hode := q_ode K M x₀
  rw [← x_mul_shiftedSDeriv, ← hS'] at hode
  have heq : (c - x₀) * ((M : ℂ) + K + 1 - K * x₀) * shiftedS M K x₀
      = x₀ * (1 - x₀) * A + K * x₀ * (c - x₀) := by
    rw [hA]
    linear_combination (c - x₀) * hode
  -- coordinates
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  have hAc : A = ((A.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hAim])
  rw [hAc] at hre him
  simp only [hc, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_re, Complex.one_im] at hre him
  have hKD : (M : ℝ) = K * D - K := by rw [hDdef]; field_simp; ring
  have hcirc' : x₀.re ^ 2 + x₀.im ^ 2 = D * x₀.re := by
    rw [Complex.normSq_apply] at hcirc; linarith
  have hKM' : (K : ℝ) ≤ M := by exact_mod_cast hKM
  have key := boundary_real K D x₀.re x₀.im A.re M (shiftedS M K x₀).re (shiftedS M K x₀).im
    hK0 hKM' hKD hcirc' hAre (by linear_combination hre) (by linear_combination him)
  linarith

/-- `ModeBound K M` for `1 ≤ K ≤ M` (the q-side of the mode split). -/
theorem modeBound_of_le (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) : ModeBound K M := by
  intro x hx
  have h := re_shiftedS_nonneg_mode K M hK hKM x hx
  apply one_le_norm_of_re_nonneg
  exact h

/-- The reduction of `Statement` to the mode bound in the orientation `K > M` only: for
`k ≥ 4`, `m ≥ k + 2`, the bound `ModeBound m k` (the p-side, degree `m` in `ζ`). The q-side
`ModeBound k m` is `modeBound_of_le`. -/
theorem statement_of_modeBound_far
    (H : ∀ k m : ℕ, 4 ≤ k → k + 2 ≤ m → ModeBound m k) : Statement :=
  statement_of_mode fun k m hk hkm =>
    ⟨modeBound_of_le k m (by omega) (by omega), H k m hk hkm⟩

end DualMeanValueTwo
