import ZarembaSeven.TwistedLayer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The reversed end of a twisted fold `T_t` is a second-order `× t` preimage of the forward end
of the prefix. For a prefix `w` with `M(w) = [[q, r], [p, s]]`,
`det M(w) = ε`, and a tail `u` with `M(u) = [[z q - t r, N'], [t q, S]]`, `det M(u) = ε'`:

* `twisted_reverse_state`: `t S ≡ ε ε' p (mod q)`;
* `twisted_reverse_state_sq`: the upper right entry `R` of the glued word satisfies
  `t² R ≡ ε ε' z q p - ε' t (mod z q²)`, so `R / (z q²) = ε ε' p / (t² q) - ε' / (t z q²)` up to
  an integer multiple of `1 / t²`. -/

/-- The square of the determinant of a continuant matrix is one. -/
theorem det_mat_sq (w : List ℕ) : det (mat w) ^ 2 = 1 := by
  rw [det_mat, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- After a twisted fold with factor `t` over any `z`, the lower right entry `S` of the tail
satisfies `t S ≡ ε ε' p (mod q)`, with `p` the lower left entry of the prefix (its forward
numerator), `ε`, `ε'` the determinants of prefix and tail. Explicitly,
`t S - ε ε' p = q (ε t S s - z ε p S + ε p t N')`. -/
theorem twisted_reverse_state (w u : List ℕ) (z q r t : ℤ) (hq : (mat w).q = q)
    (hr : (mat w).b = r) (hN : (mat u).q = z * q - t * r) (hD : (mat u).a = t * q) :
    t * (mat u).s ≡ det (mat w) * det (mat u) * (mat w).a [ZMOD q] := by
  have h2 := det_mat_sq w
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  refine ⟨det (mat w) * t * (mat u).s * (mat w).s - z * det (mat w) * (mat w).a * (mat u).s +
    det (mat w) * (mat w).a * t * (mat u).b, ?_⟩
  simp only [det] at h2 ⊢
  rw [hq, hr, hN, hD] at *
  linear_combination (-(t * (mat u).s)) * h2

/-- Second order: the upper right entry `R` of the glued word `w ++ u` satisfies
`t² R ≡ ε ε' z q p - ε' t (mod z q²)`. -/
theorem twisted_reverse_state_sq (w u : List ℕ) (z q r t : ℤ) (hq : (mat w).q = q)
    (hr : (mat w).b = r) (hN : (mat u).q = z * q - t * r) (hD : (mat u).a = t * q) :
    (mat (w ++ u)).q = z * q ^ 2 ∧
      t ^ 2 * (mat (w ++ u)).b ≡
        det (mat w) * det (mat u) * z * q * (mat w).a - det (mat u) * t [ZMOD z * q ^ 2] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (twisted_reverse_state w u z q r t hq hr hN hD).symm
  have hR : t * (mat (w ++ u)).b = z * q * (mat u).s - det (mat u) := by
    rw [mat_append]
    simp only [mul, det]
    rw [hq, hr, hN, hD]
    ring
  constructor
  · rw [mat_append]
    simp only [mul]
    rw [hq, hr, hN, hD]
    ring
  · refine (Int.modEq_iff_dvd.mpr ⟨k, ?_⟩).symm
    linear_combination t * hR + z * q * hk

end ZarembaSeven
