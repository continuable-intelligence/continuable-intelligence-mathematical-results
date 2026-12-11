import HarmonicSecondFloor.Delta
import HarmonicSecondFloor.Statement

set_option autoImplicit false

namespace HarmonicSecondFloor

open GenContFract

/-- The greatest common divisor attached to an interval. -/
def divisor (x : ℕ × ℕ) : ℕ := Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1)

theorem exists_conv {x : ℕ × ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1) :
    ∃ n : ℕ, (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ) := by
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  obtain ⟨he1, he2⟩ := err_bounds ha hab hk0 hk
  obtain ⟨d, hd1, -, hd⟩ := exists_length_eq h1 hab le_rfl
  have he := err_eq hab hd (by linarith)
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1R
  have hQ0 : 0 ≤ ((ratio x.1 x.2).den : ℝ) ^ 2 * |cothHalf - (ratio x.1 x.2 : ℚ)| := by
    positivity
  have hQ : ((ratio x.1 x.2).den : ℝ) ^ 2 * |cothHalf - (ratio x.1 x.2 : ℚ)| < 1 / 2 := by
    nlinarith
  have hden : (0 : ℝ) < (ratio x.1 x.2).den := by exact_mod_cast (ratio x.1 x.2).den_pos
  have h3 : |cothHalf - (ratio x.1 x.2 : ℚ)| < 1 / (2 * ((ratio x.1 x.2).den : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact Real.exists_convs_eq_rat h3

theorem divisor_pos {x : ℕ × ℕ} (hx : x ∈ solutions) : 1 ≤ divisor x := by
  have h1 := hx.1
  exact Nat.gcd_pos_of_pos_left _ (by omega)

theorem sq_divisor {x : ℕ × ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1) :
    err x.1 x.2 = (divisor x : ℝ) ^ 2 *
      (((ratio x.1 x.2).den : ℝ) ^ 2 * |cothHalf - (ratio x.1 x.2 : ℚ)|) := by
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  have he := (err_bounds ha hab hk0 hk).1
  exact err_eq hab (length_eq h1 hab) (by linarith)

theorem pow_le_length {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions)
    (h : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ)) :
    (4 : ℝ) ^ n ≤ (x.2 + 1 - x.1 : ℕ) := by
  have h1 := (quality_bounds _ n h).1
  have h2 : (ratio x.1 x.2).den ≤ x.2 + 1 - x.1 := by
    rw [length_eq hx.1 hx.2.1]
    exact Nat.le_mul_of_pos_left _ (divisor_pos hx)
  have h3 : ((ratio x.1 x.2).den : ℝ) ≤ (x.2 + 1 - x.1 : ℕ) := by exact_mod_cast h2
  have h6 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have h7 : (4 : ℝ) ^ n ≤ 4 ^ n * n.factorial := le_mul_of_one_le_right (by positivity) h6
  linarith

/-- The index from which the powers of four dominate. -/
theorem exists_index : ∃ n₀ : ℕ, 100 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → 400000 * (4 * (n : ℝ) + 6) ^ 3 ≤ 4 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 4 by norm_num)
  have h1 := h.eventually_le_const (show (0 : ℝ) < 1 / 400000000 by norm_num)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max 100 n₁, le_max_left _ _, fun n hn => ?_⟩
  have h2 := hn₁ n ((le_max_right _ _).trans hn)
  rw [div_le_iff₀ (by positivity)] at h2
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (by norm_num) ((le_max_left 100 n₁).trans hn)
    exact_mod_cast this
  have h3 : (4 * (n : ℝ) + 6) ^ 3 ≤ (10 * (n : ℝ)) ^ 3 := by
    gcongr
    linarith
  have h4 : (10 * (n : ℝ)) ^ 3 = 1000 * (n : ℝ) ^ 3 := by ring
  linarith

/-- The distance of `d ^ 2 / (4 n + 6)` from the limit, for a solution far out. -/
theorem delta_bounds {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (h : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ)) (hn : 100 ≤ n)
    (hn' : 400000 * (4 * (n : ℝ) + 6) ^ 3 ≤ 4 ^ n) :
    2 * limitErr - 4 * limitErr / (4 * n + 6)
        ≤ (4 * (n : ℝ) + 6) ^ 2 * ((divisor x : ℝ) ^ 2 / (4 * n + 6) - limitErr) ∧
      (4 * (n : ℝ) + 6) ^ 2 * ((divisor x : ℝ) ^ 2 / (4 * n + 6) - limitErr)
        ≤ 2 * limitErr + 2 * limitErr / (4 * n + 6) := by
  have hd := sq_divisor hx ha
  have hl := pow_le_length hx h
  obtain ⟨f, hf, hf1, hf2⟩ := quality_exact _ n (by omega) h
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  have hs := err_sharp ha hab hk0 hk
  have hb := le_three_mul h1 hab hk
  have hl4 : ((x.2 + 1 - x.1 : ℕ) : ℝ) ≤ 4 * x.1 := by
    have : x.2 + 1 - x.1 ≤ 4 * x.1 := by omega
    exact_mod_cast this
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s1, s2⟩ := limitErr_bounds
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * (n : ℝ) + 6 := ⟨_, rfl⟩
  have e1 : 4 * (n : ℝ) + 11 = m + 5 := by rw [hm]; ring
  have e2 : 4 * (n : ℝ) + 3 = m - 3 := by rw [hm]; ring
  have e3 : 4 * (n : ℝ) + 10 = m + 4 := by rw [hm]; ring
  have e4 : 4 * (n : ℝ) + 2 = m - 4 := by rw [hm]; ring
  rw [e1, e2] at hf1
  rw [e3, e4] at hf2
  rw [← hm] at hf hn' ⊢
  have hm0 : 0 < m := by rw [hm]; positivity
  refine delta_core (f := f) (e := err x.1 x.2) (a := x.1) (by linarith) s1 s2 hf1 hf2
    (by linarith) hs ?_
  rw [hd, mul_sub, mul_div_cancel₀ _ hm0.ne']
  linear_combination -(divisor x : ℝ) ^ 2 * hf

/-- For a solution far out `d ^ 2 / (4 n + 6)` is a convergent of `sinh 1 / 6`. -/
theorem exists_second {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (h : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ)) (hn : 100 ≤ n)
    (hn' : 400000 * (4 * (n : ℝ) + 6) ^ 3 ≤ 4 ^ n) :
    ∃ j : ℕ, (divisor x : ℚ) ^ 2 / (4 * n + 6) = limitErr.convergent j := by
  obtain ⟨d1, d2⟩ := delta_bounds hx ha h hn hn'
  obtain ⟨s1, s2⟩ := limitErr_bounds
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.exists_rat_eq_convergent ?_
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (divisor x : ℚ) ^ 2 / (4 * n + 6) := ⟨_, rfl⟩
  have hrR : (r : ℝ) = (divisor x : ℝ) ^ 2 / (4 * n + 6) := by
    rw [hr]
    push_cast
    rfl
  have hden : (r.den : ℤ) ∣ ((4 * n + 6 : ℕ) : ℤ) := by
    have e : r = ((((divisor x) ^ 2 : ℕ) : ℤ) : ℚ) / (((4 * n + 6 : ℕ) : ℤ) : ℚ) := by
      rw [hr]
      push_cast
      rfl
    rw [e, ← Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have hden2 : r.den ≤ 4 * n + 6 :=
    Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hden)
  have hden3 : (r.den : ℝ) ≤ 4 * n + 6 := by exact_mod_cast hden2
  have hden0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [← hr, hrR]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * (n : ℝ) + 6 := ⟨_, rfl⟩
  rw [← hm] at d1 d2 hden3 ⊢
  have hm400 : 400 ≤ m := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (divisor x : ℝ) ^ 2 / m - limitErr := ⟨_, rfl⟩
  rw [← hD] at d1 d2
  rw [abs_sub_comm, ← hD]
  have hm2 : 0 < m ^ 2 := by positivity
  have t1 : 4 * limitErr / m ≤ limitErr := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have t2 : 2 * limitErr / m ≤ 1 / 100 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hD0 : 0 < D := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hm2.le hneg
    linarith
  rw [abs_of_pos hD0, lt_div_iff₀ (by positivity)]
  have h5 : (r.den : ℝ) ^ 2 ≤ m ^ 2 := by gcongr
  have h6 := mul_le_mul_of_nonneg_right h5 hD0.le
  linarith

/-- The index of the second convergent is logarithmic in the index of the first one. -/
theorem fib_le {x : ℕ × ℕ} {n j : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (h : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ)) (hn : 100 ≤ n)
    (hn' : 400000 * (4 * (n : ℝ) + 6) ^ 3 ≤ 4 ^ n)
    (hj : (divisor x : ℚ) ^ 2 / (4 * n + 6) = limitErr.convergent j) :
    (Nat.fib (j + 1) : ℝ) ≤ 3 * (4 * n + 6) := by
  have d1 := (delta_bounds hx ha h hn hn').1
  obtain ⟨s1, s2⟩ := limitErr_bounds
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (GenContFract.of limitErr).convs j = (divisor x : ℝ) ^ 2 / (4 * n + 6) := by
    rw [Real.convs_eq_convergent, ← hj]
    push_cast
    rfl
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * (n : ℝ) + 6 := ⟨_, rfl⟩
  rw [← hm] at d1 hc ⊢
  have hm400 : 400 ≤ m := by linarith
  have hm2 : 0 < m ^ 2 := by positivity
  have t1 : 4 * limitErr / m ≤ limitErr := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hδ : 1 / (9 * m ^ 2) ≤ (divisor x : ℝ) ^ 2 / m - limitErr := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hle : 1 / (9 * m ^ 2) ≤ |limitErr - (GenContFract.of limitErr).convs j| := by
    rw [hc, abs_sub_comm]
    exact hδ.trans (le_abs_self _)
  have h1 := fib_le_of_close (by positivity) hle
  rw [mul_one_div, div_le_one (by positivity)] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [show (3 * m) ^ 2 = 9 * m ^ 2 by ring]

/-- Far out the fraction `d ^ 2 / (4 n + 6)` determines the interval. -/
theorem index_not_lt {x y : ℕ × ℕ} {n n' : ℕ} (hx : x ∈ solutions) (hy : y ∈ solutions)
    (hxa : bigA ≤ x.1) (hya : bigA ≤ y.1)
    (h : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ))
    (h' : (GenContFract.of cothHalf).convs n' = (ratio y.1 y.2 : ℚ))
    (hn : 100 ≤ n) (hn2 : 400000 * (4 * (n : ℝ) + 6) ^ 3 ≤ 4 ^ n)
    (hn' : 100 ≤ n') (hn2' : 400000 * (4 * (n' : ℝ) + 6) ^ 3 ≤ 4 ^ n')
    (he : (divisor x : ℝ) ^ 2 / (4 * n + 6) = (divisor y : ℝ) ^ 2 / (4 * n' + 6)) :
    ¬ n < n' := by
  intro hlt
  have d1 := (delta_bounds hx hxa h hn hn2).1
  have d2 := (delta_bounds hy hya h' hn' hn2').2
  have s1 := limitErr_bounds.1
  rw [he] at d1
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hltR : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
  exact delta_ne (by linarith) (by linarith) (by linarith) d1 d2

theorem eq_of_second {x y : ℕ × ℕ} {n n' : ℕ} (hx : x ∈ solutions) (hy : y ∈ solutions)
    (hxa : bigA ≤ x.1) (hya : bigA ≤ y.1)
    (h : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ))
    (h' : (GenContFract.of cothHalf).convs n' = (ratio y.1 y.2 : ℚ))
    (hn : 100 ≤ n) (hn2 : 400000 * (4 * (n : ℝ) + 6) ^ 3 ≤ 4 ^ n)
    (hn' : 100 ≤ n') (hn2' : 400000 * (4 * (n' : ℝ) + 6) ^ 3 ≤ 4 ^ n')
    (he : (divisor x : ℝ) ^ 2 / (4 * n + 6) = (divisor y : ℝ) ^ 2 / (4 * n' + 6)) : x = y := by
  have e : n = n' := by
    have h1 := index_not_lt hx hy hxa hya h h' hn hn2 hn' hn2' he
    have h2 := index_not_lt hy hx hya hxa h' h hn' hn2' hn hn2 he.symm
    omega
  subst e
  have hr : ratio x.1 x.2 = ratio y.1 y.2 := by
    have := h.symm.trans h'
    exact_mod_cast this
  have hm : (0 : ℝ) < 4 * n + 6 := by positivity
  have hd2 : (divisor x : ℝ) ^ 2 = (divisor y : ℝ) ^ 2 := (div_left_inj' hm.ne').1 he
  have hd : divisor x = divisor y := by
    have h3 : divisor x ^ 2 = divisor y ^ 2 := by exact_mod_cast hd2
    exact Nat.pow_left_injective (by norm_num) h3
  have hl : x.2 + 1 - x.1 = y.2 + 1 - y.1 := by
    rw [length_eq hx.1 hx.2.1, length_eq hy.1 hy.2.1, hr]
    exact congrArg (· * (ratio y.1 y.2).den) hd
  have hxab := hx.2.1
  have hyab := hy.2.1
  have hs : x.1 + x.2 = y.1 + y.2 := by
    unfold ratio at hr
    rw [hl] at hr
    have h0 : ((y.2 + 1 - y.1 : ℕ) : ℚ) ≠ 0 := by
      have : y.2 + 1 - y.1 ≠ 0 := by omega
      exact_mod_cast this
    have := (div_left_inj' h0).1 hr
    exact_mod_cast this
  refine Prod.ext ?_ ?_ <;> omega

/-- The solutions of bounded size or of bounded index. -/
def nearSolutions (n₀ : ℕ) : Set (ℕ × ℕ) :=
  {x | x ∈ solutions ∧ (x.1 < bigA ∨
    ∃ n < n₀, (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ))}

theorem nearSolutions_finite (n₀ : ℕ) : (nearSolutions n₀).Finite := by
  obtain ⟨D, hD⟩ := exists_nat_ge ((GenContFract.of cothHalf).dens n₀)
  set L : ℕ := bigA + 2 * ((4 * n₀ + 8) * D) + 2
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc 0 L ×ˢ Finset.Icc 0 (4 * L))) ?_
  rintro ⟨a, b⟩ ⟨hx, hor⟩
  have hx' := hx
  obtain ⟨ha, hab, k, hk0, hk⟩ := hx'
  simp only at ha hab hk hor
  have hb := le_three_mul ha hab hk
  have haL : a ≤ L := by
    by_contra hlt
    push Not at hlt
    have hbig : bigA ≤ a := by omega
    rcases hor with h | ⟨n, hn, h⟩
    · omega
    · have he2 := (err_bounds hbig hab hk0 hk).2
      have h1 := sq_divisor hx hbig
      have h2 := length_eq ha hab
      have h8 := (quality_bounds _ n h).2.1
      simp only at h1
      have hd1R : (1 : ℝ) ≤ (divisor (a, b) : ℕ) := by exact_mod_cast divisor_pos hx
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hsq : (divisor (a, b) : ℝ) ^ 2 ≤ (4 * n + 8) * err a b := by
        rw [h1]
        have := mul_le_mul_of_nonneg_left h8 (sq_nonneg (divisor (a, b) : ℝ))
        linarith
      have hd : (divisor (a, b) : ℝ) ≤ 4 * n + 8 := by nlinarith
      have hd' : divisor (a, b) ≤ 4 * n₀ + 8 := by
        have : divisor (a, b) ≤ 4 * n + 8 := by exact_mod_cast hd
        omega
      have h3 := den_le_dens _ n h
      have hmono : Monotone (GenContFract.of cothHalf).dens :=
        monotone_nat_of_le_succ fun _ => of_den_mono
      have h4 := hmono hn.le
      have h5 : (ratio a b).den ≤ D := by exact_mod_cast h3.trans (h4.trans hD)
      have h6 : b + 1 - a ≤ (4 * n₀ + 8) * D := by
        rw [h2]
        exact Nat.mul_le_mul hd' h5
      have h7 := two_mul_le hbig hab hk0 hk
      omega
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

end HarmonicSecondFloor
