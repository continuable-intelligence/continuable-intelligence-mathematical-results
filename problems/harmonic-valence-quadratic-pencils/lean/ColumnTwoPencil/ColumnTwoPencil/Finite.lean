import Mathlib
import HarmonicValenceTwo.Statement

set_option autoImplicit false

/-!
# Finiteness of the zero set for `q = c X²`

For `c ≠ 0` and `deg p ≥ 3` the zero set of `p + conj (c z²)` is finite. With `w = conj z` the
equation gives `w² = s(z)`, `s = −(conj c)⁻¹ p`; the conjugate equation is `p̄(w) + c z² = 0`
with `p̄ = E(w²) + w O(w²)` (even and odd parts, `Polynomial.contract`). Eliminating `w` gives
`Φ = s (O ∘ s)² − (c X² + E ∘ s)²`, which vanishes on the zero set and has degree `n²`.
-/

namespace ColumnTwoPencil

open Polynomial ComplexConjugate

/-- Even part: `evenPart f = Σ f_{2k} X^k`. -/
noncomputable def evenPart (f : ℂ[X]) : ℂ[X] := contract 2 f

/-- Odd part: `oddPart f = Σ f_{2k+1} X^k`. -/
noncomputable def oddPart (f : ℂ[X]) : ℂ[X] := contract 2 f.divX

theorem coeff_evenPart (f : ℂ[X]) (k : ℕ) : (evenPart f).coeff k = f.coeff (2 * k) := by
  rw [evenPart, coeff_contract two_ne_zero, mul_comm]

theorem coeff_oddPart (f : ℂ[X]) (k : ℕ) : (oddPart f).coeff k = f.coeff (2 * k + 1) := by
  rw [oddPart, coeff_contract two_ne_zero, coeff_divX, mul_comm]

theorem eq_expand_evenPart_add (f : ℂ[X]) :
    f = expand ℂ 2 (evenPart f) + X * expand ℂ 2 (oddPart f) := by
  ext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp [coeff_expand two_pos, coeff_evenPart]
    · have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [coeff_add, coeff_expand_mul' two_pos, coeff_evenPart, h, coeff_X_mul,
        coeff_expand two_pos, if_neg (by omega), add_zero]
  · rw [coeff_add, coeff_X_mul, coeff_expand_mul' two_pos, coeff_oddPart,
      coeff_expand two_pos, if_neg (by omega), zero_add]

theorem eval_eq_evenPart_add (f : ℂ[X]) (w : ℂ) :
    f.eval w = (evenPart f).eval (w ^ 2) + w * (oddPart f).eval (w ^ 2) := by
  conv_lhs => rw [eq_expand_evenPart_add f]
  simp only [eval_add, eval_mul, eval_X, expand_eval]

theorem natDegree_evenPart_le (f : ℂ[X]) : (evenPart f).natDegree ≤ f.natDegree / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_evenPart]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem natDegree_oddPart_le (f : ℂ[X]) : (oddPart f).natDegree ≤ (f.natDegree - 1) / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_oddPart]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem natDegree_evenPart_of_even (f : ℂ[X]) (hf : f ≠ 0) (k : ℕ) (hk : f.natDegree = 2 * k) :
    (evenPart f).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := natDegree_evenPart_le f
    omega
  · rw [coeff_evenPart, ← hk]
    exact leadingCoeff_ne_zero.mpr hf

theorem natDegree_oddPart_of_odd (f : ℂ[X]) (hf : f ≠ 0) (k : ℕ)
    (hk : f.natDegree = 2 * k + 1) : (oddPart f).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := natDegree_oddPart_le f
    omega
  · rw [coeff_oddPart, ← hk]
    exact leadingCoeff_ne_zero.mpr hf

/-- The eliminant `Φ = s (O ∘ s)² − (c X² + E ∘ s)²` with `s = −(conj c)⁻¹ p` and `E`, `O` the
even and odd parts of `p̄`. -/
noncomputable def eliminant (p : ℂ[X]) (c : ℂ) : ℂ[X] :=
  let s := C (-(conj c)⁻¹) * p
  let f := p.map (starRingEnd ℂ)
  s * ((oddPart f).comp s) ^ 2 - (C c * X ^ 2 + (evenPart f).comp s) ^ 2

theorem eval_eliminant_eq_zero (p : ℂ[X]) {c : ℂ} (hc : c ≠ 0) {z : ℂ}
    (hz : z ∈ HarmonicValenceTwo.zeroSet p (C c * X ^ 2)) : (eliminant p c).eval z = 0 := by
  simp only [HarmonicValenceTwo.zeroSet, Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow,
    eval_X, map_mul, map_pow] at hz
  have hcc : conj c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hsz : -(conj c)⁻¹ * p.eval z = conj z ^ 2 := by
    have h : p.eval z = -conj c * conj z ^ 2 := by linear_combination hz
    rw [h]
    field_simp
  have hconj : (p.map (starRingEnd ℂ)).eval (conj z) + c * z ^ 2 = 0 := by
    have h1 : (p.map (starRingEnd ℂ)).eval (conj z) = conj (p.eval z) := by
      rw [eval_map, eval₂_at_apply]
    have h2 := congrArg conj hz
    simp only [map_add, map_mul, map_pow, Complex.conj_conj, map_zero] at h2
    rw [h1]
    linear_combination h2
  rw [eval_eq_evenPart_add _ (conj z)] at hconj
  simp only [eliminant, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_comp]
  rw [hsz]
  linear_combination (conj z * (oddPart (p.map (starRingEnd ℂ))).eval (conj z ^ 2) - c * z ^ 2 -
    (evenPart (p.map (starRingEnd ℂ))).eval (conj z ^ 2)) * hconj

theorem natDegree_eliminant (p : ℂ[X]) {c : ℂ} (hc : c ≠ 0) (hp : 3 ≤ p.natDegree) :
    (eliminant p c).natDegree = p.natDegree ^ 2 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  set n := p.natDegree with hn
  have ha : -(conj c)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ((_root_.map_ne_zero _).mpr hc))
  set s := C (-(conj c)⁻¹) * p with hs
  set f := p.map (starRingEnd ℂ) with hf
  have hsn : s.natDegree = n := by rw [hs, natDegree_C_mul ha]
  have hfn : f.natDegree = n := by rw [hf, natDegree_map]
  have hf0 : f ≠ 0 := by
    rw [hf]
    exact (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hp0
  have hX : (C c * X ^ 2 : ℂ[X]).natDegree = 2 := natDegree_C_mul_X_pow 2 c hc
  have hEle : ((evenPart f).comp s).natDegree ≤ n / 2 * n := by
    calc ((evenPart f).comp s).natDegree ≤ (evenPart f).natDegree * s.natDegree :=
          natDegree_comp_le
      _ ≤ n / 2 * n := by
          rw [hsn]
          exact Nat.mul_le_mul_right _ (hfn ▸ natDegree_evenPart_le f)
  have hOle : ((oddPart f).comp s).natDegree ≤ (n - 1) / 2 * n := by
    calc ((oddPart f).comp s).natDegree ≤ (oddPart f).natDegree * s.natDegree :=
          natDegree_comp_le
      _ ≤ (n - 1) / 2 * n := by
          rw [hsn]
          exact Nat.mul_le_mul_right _ (hfn ▸ natDegree_oddPart_le f)
  simp only [eliminant]
  rw [← hs, ← hf]
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · -- even degree: the square `(c X² + E ∘ s)²` dominates
    have hk2 : 2 ≤ k := by omega
    have hE : ((evenPart f).comp s).natDegree = k * n := by
      rw [natDegree_comp, natDegree_evenPart_of_even f hf0 k (hfn.trans hk), hsn]
    have hsum : (C c * X ^ 2 + (evenPart f).comp s).natDegree = k * n := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hX, hE]; nlinarith), hE]
    have hsq : ((C c * X ^ 2 + (evenPart f).comp s) ^ 2).natDegree = n ^ 2 := by
      rw [natDegree_pow, hsum, hk]
      ring
    have hother : (s * ((oddPart f).comp s) ^ 2).natDegree < n ^ 2 := by
      calc (s * ((oddPart f).comp s) ^ 2).natDegree
          ≤ s.natDegree + (((oddPart f).comp s) ^ 2).natDegree := natDegree_mul_le
        _ ≤ n + 2 * ((n - 1) / 2 * n) := by
            rw [hsn]
            exact Nat.add_le_add_left (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hOle)) n
        _ < n ^ 2 := by
            have h1 : (n - 1) / 2 = k - 1 := by omega
            rw [h1, hk]
            have h2 : k - 1 + 1 = k := by omega
            nlinarith [h2]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hsq]; exact hother), hsq]
  · -- odd degree: the term `s (O ∘ s)²` dominates
    have hk1 : 1 ≤ k := by omega
    have hO : ((oddPart f).comp s).natDegree = k * n := by
      rw [natDegree_comp, natDegree_oddPart_of_odd f hf0 k (hfn.trans hk), hsn]
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hsn
      omega
    have hO0 : (oddPart f).comp s ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hO
      have : 0 < k * n := Nat.mul_pos (by omega) (by omega)
      omega
    have hmain : (s * ((oddPart f).comp s) ^ 2).natDegree = n ^ 2 := by
      rw [natDegree_mul hs0 (pow_ne_zero 2 hO0), natDegree_pow, hO, hsn, hk]
      ring
    have hother : ((C c * X ^ 2 + (evenPart f).comp s) ^ 2).natDegree < n ^ 2 := by
      calc ((C c * X ^ 2 + (evenPart f).comp s) ^ 2).natDegree
          ≤ 2 * (C c * X ^ 2 + (evenPart f).comp s).natDegree := natDegree_pow_le
        _ ≤ 2 * max 2 (n / 2 * n) := by
            apply Nat.mul_le_mul_left
            exact (natDegree_add_le _ _).trans (max_le_max (le_of_eq hX) hEle)
        _ < n ^ 2 := by
            have h1 : n / 2 = k := by omega
            rw [h1, hk]
            rcases le_total 2 (k * (2 * k + 1)) with h | h
            · rw [max_eq_right h]
              nlinarith
            · rw [max_eq_left h]
              nlinarith
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hmain]; exact hother), hmain]

/-- For `c ≠ 0` and `deg p ≥ 3` the zero set of `p + conj (c z²)` is finite. -/
theorem zeroSet_C_mul_X_sq_finite (p : ℂ[X]) {c : ℂ} (hc : c ≠ 0) (hp : 3 ≤ p.natDegree) :
    (HarmonicValenceTwo.zeroSet p (C c * X ^ 2)).Finite := by
  have hne : eliminant p c ≠ 0 := by
    intro h
    have := natDegree_eliminant p hc hp
    rw [h, natDegree_zero] at this
    nlinarith
  apply (eliminant p c).rootSet_finite ℂ |>.subset
  intro z hz
  rw [mem_rootSet_of_ne hne]
  simpa using eval_eliminant_eq_zero p hc hz

end ColumnTwoPencil
