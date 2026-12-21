import PairMortalityFinite.Invariant

/-!
# A prime `p`: immortality under conjunct 1

With `a, b, c, d = v_p(h₁₁), v_p(h₁₂), v_p(h₂₁), v_p(h₂₂)` and `ν = v_p(ρ) < 0`, the set
`PadicGood`: `u₁ ≠ 0`, `u₂ ≠ 0`, `v(u₁) - v(u₂) > max(b - a, d - c) + ν`, contains `H e₁` and is
kept by every step `u ↦ H (u₁, t u₂)`:

* `t = 0` (the member `k = 0`): the image `u₁ (h₁₁, h₂₁)` has `v(u₁) - v(u₂) = a - c`;
* `k ≥ 1`: `v(1 - ρᵏ) = k ν ≤ ν` (`val_one_sub_pow_eq`), the terms `h₁₂ t u₂`, `h₂₂ t u₂` dominate
  (`dom_sum`, ultrametric), and the image has `v(u₁) - v(u₂) = b - d`.

The two hypotheses `ν + 2d < b + c` and `ν + b + c < 2a` are exactly what `a - c` and `b - d` need
(their sum gives `ν < a - d`). `dom_sum` and `val_one_sub_pow_eq` follow `dom` and `val_one_sub_pow`
of the earlier note of this collection on the same pairs, with the valuation of `1 - ρᵏ` now stated
as an equality.
-/

set_option autoImplicit false

namespace PairMortalityFinite

open Matrix PairMortalityThree PairMortalityOrbit

section Valuation

variable {p : ℕ} [Fact p.Prime]

theorem dom_sum (x y : ℚ) (hx : x ≠ 0) (h : y ≠ 0 → padicValRat p x < padicValRat p y) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  by_cases hy : y = 0
  · simp [hy, hx]
  · have hlt := h hy
    have hne : x + y ≠ 0 := by
      intro h0
      have hyx : y = -x := by linarith
      rw [hyx, padicValRat.neg] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hne, padicValRat.add_eq_of_lt hne hx hy hlt⟩

theorem val_one_sub_pow_eq (ρ : ℚ) (hρ : padicValRat p ρ < 0) (k : ℕ) (hk : 1 ≤ k) :
    1 - ρ ^ k ≠ 0 ∧ padicValRat p (1 - ρ ^ k) = k * padicValRat p ρ := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    simp at hρ
  have hval : padicValRat p (-ρ ^ k) = k * padicValRat p ρ := by
    rw [padicValRat.neg, padicValRat.pow]
  have hneg : (k : ℤ) * padicValRat p ρ < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hk) hρ
  obtain ⟨hne, hv⟩ := dom_sum (p := p) (-ρ ^ k) 1 (neg_ne_zero.2 (pow_ne_zero k hρ0))
    (fun _ => by rw [hval, padicValRat.one]; exact hneg)
  have he : -ρ ^ k + 1 = 1 - ρ ^ k := by ring
  rw [he] at hne hv
  exact ⟨hne, by rw [hv, hval]⟩

end Valuation

/-- The p-adic invariant set: nonzero entries and
`v(u₁) - v(u₂) > max(v(h₁₂) - v(h₁₁), v(h₂₂) - v(h₂₁)) + v(ρ)`. -/
def PadicGood (p : ℕ) (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (u : Fin 2 → ℚ) : Prop :=
  u 0 ≠ 0 ∧ u 1 ≠ 0 ∧
    padicValRat p (H 0 1) - padicValRat p (H 0 0) + padicValRat p ρ <
      padicValRat p (u 0) - padicValRat p (u 1) ∧
    padicValRat p (H 1 1) - padicValRat p (H 1 0) + padicValRat p ρ <
      padicValRat p (u 0) - padicValRat p (u 1)

theorem not_mortal_of_padic (p : ℕ) (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hp : p.Prime)
    (hH : ∀ i j, H i j ≠ 0) (hρ : padicValRat p ρ < 0)
    (h1 : padicValRat p ρ + 2 * padicValRat p (H 1 1) < padicValRat p (H 0 1 * H 1 0))
    (h2 : padicValRat p ρ + padicValRat p (H 0 1 * H 1 0) < 2 * padicValRat p (H 0 0)) :
    ¬ Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  have := Fact.mk hp
  rw [padicValRat.mul (hH 0 1) (hH 1 0)] at h1 h2
  set a := padicValRat p (H 0 0)
  set b := padicValRat p (H 0 1)
  set c := padicValRat p (H 1 0)
  set d := padicValRat p (H 1 1)
  set ν := padicValRat p ρ
  -- the image of a vector `(u₁, 0)`: `u₁ (h₁₁, h₂₁)`
  have hfirst : ∀ x : ℚ, x ≠ 0 → PadicGood p ρ H (H *ᵥ ![x, 0]) := by
    intro x hx
    simp only [PadicGood, vec_zero, vec_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero]
    refine ⟨mul_ne_zero (hH 0 0) hx, mul_ne_zero (hH 1 0) hx, ?_, ?_⟩ <;>
      rw [padicValRat.mul (hH 0 0) hx, padicValRat.mul (hH 1 0) hx] <;> omega
  refine not_mortal_of_invariant ρ H (PadicGood p ρ H) (hfirst 1 one_ne_zero) ?_
    fun u hu => hu.1
  rintro k u ⟨hu0, hu1, r1, r2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hfirst (u 0) hu0
  · obtain ⟨ht, vt⟩ := val_one_sub_pow_eq (p := p) ρ hρ k hk
    set t := 1 - ρ ^ k
    have hkν : (k : ℤ) * ν ≤ ν := by
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hx0 : H 0 1 * (t * u 1) ≠ 0 := mul_ne_zero (hH 0 1) (mul_ne_zero ht hu1)
    have hx1 : H 1 1 * (t * u 1) ≠ 0 := mul_ne_zero (hH 1 1) (mul_ne_zero ht hu1)
    have vx0 : padicValRat p (H 0 1 * (t * u 1)) = b + ((k : ℤ) * ν + padicValRat p (u 1)) := by
      rw [padicValRat.mul (hH 0 1) (mul_ne_zero ht hu1), padicValRat.mul ht hu1, vt]
    have vx1 : padicValRat p (H 1 1 * (t * u 1)) = d + ((k : ℤ) * ν + padicValRat p (u 1)) := by
      rw [padicValRat.mul (hH 1 1) (mul_ne_zero ht hu1), padicValRat.mul ht hu1, vt]
    obtain ⟨n0, w0⟩ := dom_sum (p := p) (H 0 1 * (t * u 1)) (H 0 0 * u 0) hx0 (fun _ => by
      rw [vx0, padicValRat.mul (hH 0 0) hu0]; omega)
    obtain ⟨n1, w1⟩ := dom_sum (p := p) (H 1 1 * (t * u 1)) (H 1 0 * u 0) hx1 (fun _ => by
      rw [vx1, padicValRat.mul (hH 1 0) hu0]; omega)
    rw [add_comm] at n0 n1 w0 w1
    simp only [PadicGood, vec_zero, vec_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨n0, n1, ?_, ?_⟩ <;> rw [w0, w1, vx0, vx1] <;> omega

end PairMortalityFinite
