import ZarembaSeven.ProjectiveLevel

set_option autoImplicit false

namespace ZarembaSeven

open Finset Mat

attribute [local instance] fact_prime_seven_level

/-! The reduction of the projective line over `ℤ / 7 ^ (a + 1)` to the line over `ℤ / 7 ^ a`.

For `a ≥ 1` the ring hom `ℤ / 7 ^ (a + 1) → ℤ / 7 ^ a` keeps the reduction to `F_7`
(`redSeven_redZ`), so it maps vectors with a unit coordinate to such vectors, and the line of a
reduced vector is the reduction of the line (`redP_lineP`). Hence the reduction commutes with the
action of every matrix with a unit determinant (`redP_mobP`). On the two charts the reduction is
the reduction of the coordinate (`redP_inl`, `redP_inr`), and every fibre of a surjective ring hom
between finite rings of residues has the same number of points (`sum_castHom`), so every fibre of
the reduction has seven points: the sum of a function of the reduction is seven times the sum on
the lower line (`sum_redP`). -/

theorem seven_pow_dvd_succ (a : ℕ) : 7 ^ a ∣ 7 ^ (a + 1) := pow_dvd_pow 7 (Nat.le_succ a)

theorem seven_pow_pred_dvd (a : ℕ) : 7 ^ (a - 1) ∣ 7 ^ (a + 1 - 1) := pow_dvd_pow 7 (by omega)

/-- The reduction `ℤ / 7 ^ (a + 1) → ℤ / 7 ^ a`. -/
def redZ (a : ℕ) : ZMod (7 ^ (a + 1)) →+* ZMod (7 ^ a) :=
  ZMod.castHom (seven_pow_dvd_succ a) (ZMod (7 ^ a))

/-- The reduction of the second chart, `ℤ / 7 ^ a → ℤ / 7 ^ (a - 1)`. -/
def redZc (a : ℕ) : ZMod (7 ^ (a + 1 - 1)) →+* ZMod (7 ^ (a - 1)) :=
  ZMod.castHom (seven_pow_pred_dvd a) (ZMod (7 ^ (a - 1)))

theorem redSeven_redZ (a : ℕ) (ha : 1 ≤ a) (z : ZMod (7 ^ (a + 1))) :
    redSeven a (redZ a z) = redSeven (a + 1) z := by
  rw [redSeven_eq a ha, redSeven_eq (a + 1) (by omega)]
  change ((ZMod.castHom (seven_dvd_pow a ha) (ZMod 7)).comp (redZ a)) z = _
  rw [RingHom.ext_zmod ((ZMod.castHom (seven_dvd_pow a ha) (ZMod 7)).comp (redZ a))
    (ZMod.castHom (seven_dvd_pow (a + 1) (by omega)) (ZMod 7))]

/-- The reduction of a vector. -/
def redV (a : ℕ) (v : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1))) : ZMod (7 ^ a) × ZMod (7 ^ a) :=
  (redZ a v.1, redZ a v.2)

/-- The reduction of `P¹(ℤ / 7 ^ (a + 1))` to `P¹(ℤ / 7 ^ a)`: the line of the reduced
representative. -/
def redP (a : ℕ) (x : PLine (a + 1)) : PLine a := lineP a (redV a (repP (a + 1) x))

theorem matVec_redV (a : ℕ) (M : Mat) (v : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1))) :
    matVec M (redV a v) = redV a (matVec M v) := by
  simp only [matVec, redV, map_add, map_mul, map_intCast]

theorem isPrim_redV (a : ℕ) (ha : 1 ≤ a) (v : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1)))
    (hv : IsPrim (a + 1) v) : IsPrim a (redV a v) := by
  unfold IsPrim redV
  simp only [redSeven_redZ a ha]
  exact hv

/-- The line of a reduced vector with a unit coordinate is the reduction of its line. -/
theorem redP_lineP (a : ℕ) (ha : 1 ≤ a) (v : ZMod (7 ^ (a + 1)) × ZMod (7 ^ (a + 1)))
    (hv : IsPrim (a + 1) v) : redP a (lineP (a + 1) v) = lineP a (redV a v) := by
  obtain ⟨c, hc, e⟩ := repP_lineP (a + 1) (by omega) v hv
  have hc' : redSeven a (redZ a c) ≠ 0 := by rw [redSeven_redZ a ha]; exact hc
  unfold redP
  rw [e]
  have e2 : redV a (c * v.1, c * v.2) = (redZ a c * (redV a v).1, redZ a c * (redV a v).2) := by
    simp only [redV, map_mul]
  rw [e2, lineP_smul a ha _ hc']

/-- The reduction commutes with the action of a matrix with a unit determinant. -/
theorem redP_mobP (a : ℕ) (ha : 1 ≤ a) (M : Mat) (hM : ((det M : ℤ) : ZMod 7) ≠ 0)
    (x : PLine (a + 1)) : redP a (mobP (a + 1) M x) = mobP a M (redP a x) := by
  have hp := isPrim_matVec (a + 1) (by omega) M hM _ (isPrim_repP (a + 1) (by omega) x)
  change redP a (lineP (a + 1) (matVec M (repP (a + 1) x))) = mobP a M (redP a x)
  rw [redP_lineP a ha _ hp, ← matVec_redV, lineP_matVec a ha M _
    (isPrim_redV a ha _ (isPrim_repP (a + 1) (by omega) x))]
  rfl

theorem det_mat_seven (l : List ℕ) : ((det (mat l) : ℤ) : ZMod 7) ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [det_mat]
  push_cast
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- The reduction commutes with every loop matrix. -/
theorem redP_mobP_mat (a : ℕ) (ha : 1 ≤ a) (l : List ℕ) (x : PLine (a + 1)) :
    redP a (mobP (a + 1) (mat l) x) = mobP a (mat l) (redP a x) :=
  redP_mobP a ha (mat l) (det_mat_seven l) x

/-- On the first chart the reduction reduces the coordinate. -/
theorem redP_inl (a : ℕ) (ha : 1 ≤ a) (t : ZMod (7 ^ (a + 1))) :
    redP a (Sum.inl t) = Sum.inl (redZ a t) := by
  have h1 : redSeven a 1 ≠ 0 := by rw [redSeven_one a ha]; exact one_ne_zero
  simp only [redP, repP, redV, map_one, lineP, h1, if_false, one_pow, mul_one]

/-- On the second chart the reduction reduces the coordinate. -/
theorem redP_inr (a : ℕ) (ha : 1 ≤ a) (s : ZMod (7 ^ (a + 1 - 1))) :
    redP a (Sum.inr s) = Sum.inr (redZc a s) := by
  have e1 : redV a (repP (a + 1) (Sum.inr s)) = (1, ((7 * s.val : ℕ) : ZMod (7 ^ a))) := by
    simp only [repP, redV, map_one, map_mul, map_natCast, map_ofNat]
    push_cast
    rfl
  have h0 : redSeven a ((7 * s.val : ℕ) : ZMod (7 ^ a)) = 0 := by
    rw [redSeven_natCast a ha, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right 7 _
  have hmod : 7 * s.val % 7 ^ a = 7 * (s.val % 7 ^ (a - 1)) := by
    rw [pow_seven_eq a ha, Nat.mul_mod_mul_left]
  unfold redP
  rw [e1]
  simp only [lineP, h0, if_true, one_pow, mul_one, ZMod.val_natCast, hmod]
  rw [Nat.mul_div_cancel_left _ (by norm_num), ZMod.natCast_mod, redZc, ZMod.castHom_apply,
    ZMod.cast_eq_val]

/-- Every fibre of a surjective ring hom between rings of residues has `n / m` points: the sum
of a function of the reduction is `n / m` times the sum below. -/
theorem sum_castHom {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (H : ZMod m → ℝ) :
    ∑ t : ZMod n, H (ZMod.castHom h (ZMod m) t) = ((n / m : ℕ) : ℝ) * ∑ s, H s := by
  classical
  set f := ZMod.castHom h (ZMod m) with hf
  have hsurj : Function.Surjective f := ZMod.castHom_surjective h
  have hfib : ∀ s : ZMod m, #{t | f t = s} = #{t | f t = 0} := fun s =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj s) (hsurj 0)
  have e1 : ∑ t : ZMod n, H (f t) = ∑ s : ZMod m, (#{t | f t = s} : ℝ) * H s := by
    rw [← Finset.sum_fiberwise univ f (fun t => H (f t))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, nsmul_eq_mul]
  have e2 : n = m * #{t | f t = 0} := by
    have hc := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    rw [Finset.card_univ, ZMod.card, Finset.sum_congr rfl (fun s _ => hfib s), Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul] at hc
    exact hc
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have e3 : n / m = #{t | f t = 0} := Nat.div_eq_of_eq_mul_right hm e2
  rw [e1, e3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hfib s]

/-- Every fibre of the reduction of `P¹(ℤ / 7 ^ (a + 1))` to `P¹(ℤ / 7 ^ a)` has seven points:
the sum of a function of the reduction is seven times the sum on the lower line. -/
theorem sum_redP (a : ℕ) (ha : 1 ≤ a) (H : PLine a → ℝ) :
    ∑ x : PLine (a + 1), H (redP a x) = 7 * ∑ y, H y := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [redP_inl a ha, redP_inr a ha]
  have h1 := sum_castHom (seven_pow_dvd_succ a) (fun s => H (Sum.inl s))
  have h2 := sum_castHom (seven_pow_pred_dvd a) (fun s => H (Sum.inr s))
  have q1 : 7 ^ (a + 1) / 7 ^ a = 7 := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
  have q2 : 7 ^ (a + 1 - 1) / 7 ^ (a - 1) = 7 := by
    rw [show a + 1 - 1 = a by omega, pow_seven_eq a ha,
      Nat.mul_div_cancel _ (by positivity)]
  rw [q1] at h1
  rw [q2] at h2
  simp only [redZ, redZc]
  rw [h1, h2]
  push_cast
  ring

end ZarembaSeven
