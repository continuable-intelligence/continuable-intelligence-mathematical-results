import BorceaDegreeFour.Median
import BorceaDegreeFour.RBound

set_option autoImplicit false

open Polynomial

/-!
# `σ_1` in closed form when a zero lies in the triangle of the others (Lemma 5(b) of the note)

If a zero `p` of a quartic lies in the closed triangle of the other three zeros `q, s, u`, then
`p` is a geometric median of the zeros and `σ_1(F) = (|q - p| + |s - p| + |u - p|)/4`
(`pVariance_eq_triangle`). The dual certificate puts the unit vectors `e_v = (v - p)/|v - p|` at
`v = q, s, u` and `-(e_q + e_s + e_u)` at `p`; the last has norm at most one because the origin is
a nonnegative combination of the three unit vectors (`unit_sum_norm_le`; with the Gram entries
`g_{ij}` and the weights `m_v = l_v |v - p|`, `2 m₁ m₂ m₃ (g₁₂ + g₁₃ + g₂₃ + 1)` is minus the
product of the three triangle defects of `m₁, m₂, m₃`).

With Lemma 5(a) of the note (`Diagonal.lean`) this gives `σ_1` without an infimum on the whole
stratum of four distinct zeros: four points of the plane are in convex position (two diagonals
meet) or one lies in the triangle of the other three (Radon). K4 at `a` then reads
`∃ ζ ∈ roots F', 4 |a - ζ| ≤ |q - p| + |s - p| + |u - p|` (`exists_critical_iff_triangle`), and
when `a` itself lies in the triangle, `a` is a median and K4 holds there
(`exists_critical_of_mem_triangle`, with Lemma 7 of the note).
-/

namespace BorceaDegreeFour

/-- Two unit vectors with a nonnegative, nonzero combination equal to zero are opposite. -/
lemma unit_pair_cancel (x₁ y₁ x₂ y₂ m₁ m₂ : ℝ) (h₁ : x₁ ^ 2 + y₁ ^ 2 = 1)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 = 1) (hm₂ : 0 ≤ m₂) (hpos : 0 < m₁ + m₂)
    (hx : m₁ * x₁ + m₂ * x₂ = 0) (hy : m₁ * y₁ + m₂ * y₂ = 0) :
    x₁ + x₂ = 0 ∧ y₁ + y₂ = 0 := by
  have hsq : m₁ ^ 2 = m₂ ^ 2 := by
    linear_combination -m₁ ^ 2 * h₁ + m₂ ^ 2 * h₂ + (m₁ * x₁ - m₂ * x₂) * hx
      + (m₁ * y₁ - m₂ * y₂) * hy
  have heq : m₁ = m₂ := by nlinarith [hm₂]
  subst heq
  have hm : 0 < m₁ := by linarith
  constructor
  · have : m₁ * (x₁ + x₂) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  · have : m₁ * (y₁ + y₂) = 0 := by linear_combination hy
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h

/-- Three unit vectors of the plane with a nonnegative, nonzero combination equal to zero
(the origin lies in their convex hull) have a sum of norm at most one: with the Gram entries
`g_{ij}`, `2 m₁ m₂ m₃ (g₁₂ + g₁₃ + g₂₃ + 1) = -(m₁ + m₂ - m₃)(m₂ + m₃ - m₁)(m₃ + m₁ - m₂)`. -/
lemma unit_sum_sq_le (x₁ y₁ x₂ y₂ x₃ y₃ m₁ m₂ m₃ : ℝ) (h₁ : x₁ ^ 2 + y₁ ^ 2 = 1)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 = 1) (h₃ : x₃ ^ 2 + y₃ ^ 2 = 1) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hm₃ : 0 ≤ m₃) (hpos : 0 < m₁ + m₂ + m₃)
    (hx : m₁ * x₁ + m₂ * x₂ + m₃ * x₃ = 0) (hy : m₁ * y₁ + m₂ * y₂ + m₃ * y₃ = 0) :
    (x₁ + x₂ + x₃) ^ 2 + (y₁ + y₂ + y₃) ^ 2 ≤ 1 := by
  rcases hm₁.lt_or_eq with p₁ | e₁
  · rcases hm₂.lt_or_eq with p₂ | e₂
    · rcases hm₃.lt_or_eq with p₃ | e₃
      · set a := x₁ * x₂ + y₁ * y₂
        set b := x₁ * x₃ + y₁ * y₃
        set c := x₂ * x₃ + y₂ * y₃
        have r₃ : m₃ ^ 2 = m₁ ^ 2 + m₂ ^ 2 + 2 * m₁ * m₂ * a := by
          linear_combination -m₃ ^ 2 * h₃ + m₁ ^ 2 * h₁ + m₂ ^ 2 * h₂
            + (m₃ * x₃ - m₁ * x₁ - m₂ * x₂) * hx + (m₃ * y₃ - m₁ * y₁ - m₂ * y₂) * hy
        have r₂ : m₂ ^ 2 = m₁ ^ 2 + m₃ ^ 2 + 2 * m₁ * m₃ * b := by
          linear_combination -m₂ ^ 2 * h₂ + m₁ ^ 2 * h₁ + m₃ ^ 2 * h₃
            + (m₂ * x₂ - m₁ * x₁ - m₃ * x₃) * hx + (m₂ * y₂ - m₁ * y₁ - m₃ * y₃) * hy
        have r₁ : m₁ ^ 2 = m₂ ^ 2 + m₃ ^ 2 + 2 * m₂ * m₃ * c := by
          linear_combination -m₁ ^ 2 * h₁ + m₂ ^ 2 * h₂ + m₃ ^ 2 * h₃
            + (m₁ * x₁ - m₂ * x₂ - m₃ * x₃) * hx + (m₁ * y₁ - m₂ * y₂ - m₃ * y₃) * hy
        have ha : a ≤ 1 := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
        have hb : b ≤ 1 := by nlinarith [sq_nonneg (x₁ - x₃), sq_nonneg (y₁ - y₃)]
        have hc : c ≤ 1 := by nlinarith [sq_nonneg (x₂ - x₃), sq_nonneg (y₂ - y₃)]
        have t₃ : m₃ ≤ m₁ + m₂ := by nlinarith [mul_pos p₁ p₂]
        have t₂ : m₂ ≤ m₁ + m₃ := by nlinarith [mul_pos p₁ p₃]
        have t₁ : m₁ ≤ m₂ + m₃ := by nlinarith [mul_pos p₂ p₃]
        have key : 2 * m₁ * m₂ * m₃ * (a + b + c + 1)
            = -((m₁ + m₂ - m₃) * (m₂ + m₃ - m₁) * (m₃ + m₁ - m₂)) := by
          linear_combination -(m₃ * r₃ + m₂ * r₂ + m₁ * r₁)
        have hprod : 0 ≤ (m₁ + m₂ - m₃) * (m₂ + m₃ - m₁) * (m₃ + m₁ - m₂) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have hm : 0 < 2 * m₁ * m₂ * m₃ := by positivity
        have hs : a + b + c + 1 ≤ 0 := by
          by_contra hlt
          push Not at hlt
          nlinarith [mul_pos hm hlt]
        nlinarith
      · subst e₃
        obtain ⟨hx', hy'⟩ := unit_pair_cancel x₁ y₁ x₂ y₂ m₁ m₂ h₁ h₂ hm₂ (by linarith)
          (by linarith) (by linarith)
        rw [hx', hy']; linarith
    · subst e₂
      obtain ⟨hx', hy'⟩ := unit_pair_cancel x₁ y₁ x₃ y₃ m₁ m₃ h₁ h₃ hm₃ (by linarith)
        (by linarith) (by linarith)
      have : x₁ + x₂ + x₃ = x₂ := by linarith
      have h' : y₁ + y₂ + y₃ = y₂ := by linarith
      rw [this, h']; linarith
  · subst e₁
    obtain ⟨hx', hy'⟩ := unit_pair_cancel x₂ y₂ x₃ y₃ m₂ m₃ h₂ h₃ hm₃ (by linarith)
      (by linarith) (by linarith)
    have : x₁ + x₂ + x₃ = x₁ := by linarith
    have h' : y₁ + y₂ + y₃ = y₁ := by linarith
    rw [this, h']; linarith


/-- The complex form: three unit vectors with a nonnegative, nonzero combination equal to zero
have a sum of norm at most one. -/
lemma unit_sum_norm_le (e₁ e₂ e₃ : ℂ) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₃ : ‖e₃‖ = 1)
    (m₁ m₂ m₃ : ℝ) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃) (hpos : 0 < m₁ + m₂ + m₃)
    (hsum : (m₁ : ℂ) * e₁ + (m₂ : ℂ) * e₂ + (m₃ : ℂ) * e₃ = 0) :
    ‖e₁ + e₂ + e₃‖ ≤ 1 := by
  have hx := congrArg Complex.re hsum
  have hy := congrArg Complex.im hsum
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re, Complex.add_im,
    Complex.im_ofReal_mul, Complex.zero_im] at hx hy
  have nsq : ∀ e : ℂ, ‖e‖ = 1 → e.re ^ 2 + e.im ^ 2 = 1 := by
    intro e he
    have h := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at h
    nlinarith [h]
  have key := unit_sum_sq_le e₁.re e₁.im e₂.re e₂.im e₃.re e₃.im m₁ m₂ m₃ (nsq e₁ h₁)
    (nsq e₂ h₂) (nsq e₃ h₃) hm₁ hm₂ hm₃ hpos hx hy
  have hS : ‖e₁ + e₂ + e₃‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    nlinarith [key]
  nlinarith [norm_nonneg (e₁ + e₂ + e₃)]

/-- One zero's share in the dual certificate of the triangle case: with the unit vector
`e = (v - p)/‖v - p‖`, `‖v - p‖ + Re(conj(e) (p - c)) ≤ ‖v - c‖`. -/
lemma share_unit (v p c : ℂ) (hv : v ≠ p) :
    ‖v - p‖ + (starRingEnd ℂ ((v - p) / (‖v - p‖ : ℂ)) * (p - c)).re ≤ ‖v - c‖ := by
  have hr : 0 < ‖v - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hr' : (‖v - p‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set e := (v - p) / (‖v - p‖ : ℂ) with he
  have h1 : starRingEnd ℂ e * (v - p) = (‖v - p‖ : ℂ) := by
    rw [he, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    field_simp
  have hne : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have h2 : (‖v - p‖ : ℝ) + (starRingEnd ℂ e * (p - c)).re
      = (starRingEnd ℂ e * (v - c)).re := by
    rw [show v - c = (v - p) + (p - c) by ring, mul_add, Complex.add_re, h1,
      Complex.ofReal_re]
  rw [h2]
  calc (starRingEnd ℂ e * (v - c)).re ≤ ‖starRingEnd ℂ e * (v - c)‖ := Complex.re_le_norm _
    _ = ‖v - c‖ := by rw [norm_mul, Complex.norm_conj, hne, one_mul]

/-- Lemma 5(b) of the note: if the zero `p` lies in the closed triangle of the other three zeros
`q, s, u` (`p = l₁ q + l₂ s + l₃ u`, `lᵢ ≥ 0`, `l₁ + l₂ + l₃ = 1`), then `p` is a geometric
median of the zeros and `σ_1(F) = (‖q - p‖ + ‖s - p‖ + ‖u - p‖)/4`. Dual certificate: the unit
vectors `e_v = (v - p)/‖v - p‖` at `v = q, s, u` and `-(e_q + e_s + e_u)` at `p`, of norm at
most one (`unit_sum_norm_le`, since `∑ lᵥ ‖v - p‖ e_v = 0`). -/
theorem pVariance_eq_triangle (F : ℂ[X]) (hF : F.natDegree = 4) (p q s u : ℂ)
    (hr : F.roots = p ::ₘ q ::ₘ s ::ₘ {u}) (hpq : p ≠ q) (hps : p ≠ s) (hpu : p ≠ u)
    (l₁ l₂ l₃ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 ≤ l₃) (hl : l₁ + l₂ + l₃ = 1)
    (hp : p = (l₁ : ℂ) * q + (l₂ : ℂ) * s + (l₃ : ℂ) * u) :
    pVariance 1 F = (‖q - p‖ + ‖s - p‖ + ‖u - p‖) / 4 := by
  apply le_antisymm
  · refine le_trans (pVariance_one_le F p) (le_of_eq ?_)
    rw [meanDist_four F hF p q s u hr p, sub_self, norm_zero, zero_add]
  · apply le_pVariance_one
    intro c
    rw [meanDist_four F hF p q s u hr c]
    have rq : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
    have rs : 0 < ‖s - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hps.symm)
    have ru : 0 < ‖u - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpu.symm)
    set eq' := (q - p) / (‖q - p‖ : ℂ) with heq'
    set es := (s - p) / (‖s - p‖ : ℂ) with hes
    set eu := (u - p) / (‖u - p‖ : ℂ) with heu
    have nrm : ∀ v : ℂ, 0 < ‖v - p‖ → ‖(v - p) / (‖v - p‖ : ℂ)‖ = 1 := by
      intro v hv
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv.le, div_self hv.ne']
    have mul_e : ∀ v : ℂ, 0 < ‖v - p‖ → (‖v - p‖ : ℂ) * ((v - p) / (‖v - p‖ : ℂ)) = v - p := by
      intro v hv
      have : (‖v - p‖ : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      field_simp
    have hsum : ((l₁ * ‖q - p‖ : ℝ) : ℂ) * eq' + ((l₂ * ‖s - p‖ : ℝ) : ℂ) * es
        + ((l₃ * ‖u - p‖ : ℝ) : ℂ) * eu = 0 := by
      push_cast
      rw [mul_assoc, mul_assoc, mul_assoc, heq', hes, heu, mul_e q rq, mul_e s rs, mul_e u ru]
      have hl' : (l₁ : ℂ) + l₂ + l₃ = 1 := by exact_mod_cast hl
      linear_combination (-1 : ℂ) * hp - p * hl'
    have hpos : 0 < l₁ * ‖q - p‖ + l₂ * ‖s - p‖ + l₃ * ‖u - p‖ := by
      rcases (show 0 < l₁ ∨ 0 < l₂ ∨ 0 < l₃ by
        by_contra h; push Not at h; linarith [h.1, h.2.1, h.2.2]) with h | h | h
      · nlinarith [mul_pos h rq, mul_nonneg hl₂ rs.le, mul_nonneg hl₃ ru.le]
      · nlinarith [mul_pos h rs, mul_nonneg hl₁ rq.le, mul_nonneg hl₃ ru.le]
      · nlinarith [mul_pos h ru, mul_nonneg hl₁ rq.le, mul_nonneg hl₂ rs.le]
    have hS := unit_sum_norm_le eq' es eu (nrm q rq) (nrm s rs) (nrm u ru) _ _ _
      (mul_nonneg hl₁ rq.le) (mul_nonneg hl₂ rs.le) (mul_nonneg hl₃ ru.le) hpos hsum
    have sq := share_unit q p c hpq.symm
    have ss := share_unit s p c hps.symm
    have su := share_unit u p c hpu.symm
    have sp : (starRingEnd ℂ (-(eq' + es + eu)) * (p - c)).re ≤ ‖p - c‖ := by
      calc (starRingEnd ℂ (-(eq' + es + eu)) * (p - c)).re
          ≤ ‖starRingEnd ℂ (-(eq' + es + eu)) * (p - c)‖ := Complex.re_le_norm _
        _ = ‖eq' + es + eu‖ * ‖p - c‖ := by rw [norm_mul, Complex.norm_conj, norm_neg]
        _ ≤ 1 * ‖p - c‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ = ‖p - c‖ := one_mul _
    have hsplit : (starRingEnd ℂ (-(eq' + es + eu)) * (p - c)).re
        = -((starRingEnd ℂ eq' * (p - c)).re + (starRingEnd ℂ es * (p - c)).re
          + (starRingEnd ℂ eu * (p - c)).re) := by
      simp only [map_neg, map_add, neg_mul, add_mul, Complex.neg_re, Complex.add_re]
    rw [← heq'] at sq
    rw [← hes] at ss
    rw [← heu] at su
    linarith

/-- K4 at a zero `a` in the triangle case is the inequality
`4 |a - ζ| ≤ |q - p| + |s - p| + |u - p|` for some critical point `ζ`; no infimum remains. -/
theorem exists_critical_iff_triangle (F : ℂ[X]) (hF : F.natDegree = 4) (p q s u : ℂ)
    (hr : F.roots = p ::ₘ q ::ₘ s ::ₘ {u}) (hpq : p ≠ q) (hps : p ≠ s) (hpu : p ≠ u)
    (l₁ l₂ l₃ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 ≤ l₃) (hl : l₁ + l₂ + l₃ = 1)
    (hp : p = (l₁ : ℂ) * q + (l₂ : ℂ) * s + (l₃ : ℂ) * u) (a : ℂ) :
    (∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F) ↔
      ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖q - p‖ + ‖s - p‖ + ‖u - p‖ := by
  rw [pVariance_eq_triangle F hF p q s u hr hpq hps hpu l₁ l₂ l₃ hl₁ hl₂ hl₃ hl hp]
  constructor <;> rintro ⟨ζ, hζ, h⟩ <;> exact ⟨ζ, hζ, by linarith⟩

/-- K4 at a zero `a` lying in the closed triangle of the other three zeros: `a` is a geometric
median (Lemma 5(b) of the note), so Lemma 7 of the note applies. -/
theorem exists_critical_of_mem_triangle (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (l₁ l₂ l₃ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 ≤ l₃) (hl : l₁ + l₂ + l₃ = 1)
    (ha : a = (l₁ : ℂ) * x + (l₂ : ℂ) * y + (l₃ : ℂ) * z) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  refine exists_critical_of_median F hF a x y z hr fun c => ?_
  have h1 := pVariance_one_le F c
  rw [pVariance_eq_triangle F hF a x y z hr hax hay haz l₁ l₂ l₃ hl₁ hl₂ hl₃ hl ha] at h1
  rw [meanDist_four F hF a x y z hr a, sub_self, norm_zero, zero_add]
  exact h1

end BorceaDegreeFour
