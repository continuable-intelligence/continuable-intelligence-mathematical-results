import HarmonicInterval.Main
import HarmonicInterval.Sharp

set_option autoImplicit false

namespace HarmonicInterval

open GenContFract

/-- All solutions, without a condition on the greatest common divisor. -/
def allSolutions : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 1}

/-- A common divisor `d` and an index `n` of a convergent attached to an interval. -/
structure Attached (x : ℕ × ℕ) (d n : ℕ) : Prop where
  /-- The fraction of the interval is the convergent of index `n`. -/
  conv : (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ)
  /-- The length of the interval is `d` times the denominator. -/
  len : x.2 + 1 - x.1 = d * (ratio x.1 x.2).den
  /-- The divisor is positive. -/
  pos : 1 ≤ d
  /-- The lower bound for the square of the divisor. -/
  low : (4 * n + 6) * err x.1 x.2 ≤ (d : ℝ) ^ 2
  /-- The upper bound for the square of the divisor. -/
  up : (d : ℝ) ^ 2 ≤ (4 * n + 8) * err x.1 x.2

theorem exists_attached {x : ℕ × ℕ} (hx : x ∈ allSolutions) (ha : bigA ≤ x.1) :
    ∃ d n : ℕ, Attached x d n := by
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
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat h3
  obtain ⟨-, q1, q2⟩ := quality_bounds _ n hn
  have hd0 : 0 ≤ (d : ℝ) ^ 2 := by positivity
  refine ⟨d, n, hn, hd, hd1, ?_, ?_⟩
  · rw [he]
    nlinarith [mul_le_mul_of_nonneg_left q2 hd0]
  · rw [he]
    nlinarith [mul_le_mul_of_nonneg_left q1 hd0]

theorem Attached.den_le {x : ℕ × ℕ} {d n : ℕ} (h : Attached x d n) :
    (4 : ℝ) ^ n * n.factorial ≤ (x.2 + 1 - x.1 : ℕ) := by
  have h1 := (quality_bounds _ n h.conv).1
  have h2 : (ratio x.1 x.2).den ≤ x.2 + 1 - x.1 := by
    rw [h.len]
    exact Nat.le_mul_of_pos_left _ h.pos
  have h3 : ((ratio x.1 x.2).den : ℝ) ≤ (x.2 + 1 - x.1 : ℕ) := by exact_mod_cast h2
  exact h1.trans h3

/-- The left end is at least quadratic in the index. -/
theorem Attached.sq_le {x : ℕ × ℕ} {d n : ℕ} (hx : x ∈ allSolutions) (h : Attached x d n) :
    ((n : ℝ) + 1) ^ 2 ≤ 4 * x.1 := by
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  have hb := le_three_mul h1 hab hk
  have h2 := h.den_le
  have h3 : ((x.2 + 1 - x.1 : ℕ) : ℝ) ≤ 4 * x.1 := by
    have : x.2 + 1 - x.1 ≤ 4 * x.1 := by omega
    exact_mod_cast this
  have h4 : ((n : ℝ) + 1) ≤ 2 ^ n := by
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have h5 : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
    calc ((n : ℝ) + 1) ^ 2 ≤ (2 ^ n) ^ 2 := by gcongr
      _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h6 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have h7 : (4 : ℝ) ^ n ≤ 4 ^ n * n.factorial := le_mul_of_one_le_right (by positivity) h6
  linarith

/-- The index from which the divisor determines the interval. -/
def bigN : ℕ := 100000000

theorem Attached.not_lt {x y : ℕ × ℕ} {d n n' : ℕ} (hx : x ∈ allSolutions)
    (hy : y ∈ allSolutions) (hxa : bigA ≤ x.1) (hya : bigA ≤ y.1) (h : Attached x d n)
    (h' : Attached y d n') (hn : bigN ≤ n) : ¬ n < n' := by
  intro hlt
  have s1 := h.sq_le hx
  have s2 := h'.sq_le hy
  obtain ⟨-, hab, k, hk0, hk⟩ := hx
  obtain ⟨-, hab', k', hk0', hk'⟩ := hy
  have e1 := abs_le.1 (err_sharp hxa hab hk0 hk)
  have e2 := abs_le.1 (err_sharp hya hab' hk0' hk')
  have e3 := (err_bounds hya hab' hk0' hk').1
  have e4 := h.up
  have e5 := h'.low
  have hnR : (100000000 : ℝ) ≤ n := by
    have : 100000000 ≤ n := hn
    exact_mod_cast this
  have hltR : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
  set M : ℝ := (n : ℝ) + 1 with hM
  have hM0 : 0 < M := by linarith
  have b1 : 4000 / (x.1 : ℝ) ≤ 16000 / M ^ 2 := by
    have hx0 : (0 : ℝ) < x.1 := by
      have : 0 < M ^ 2 := by positivity
      linarith
    rw [div_le_div_iff₀ hx0 (by positivity)]
    linarith
  have b2 : 4000 / (y.1 : ℝ) ≤ 16000 / M ^ 2 := by
    have hMn : M ^ 2 ≤ ((n' : ℝ) + 1) ^ 2 := by
      gcongr
      linarith
    have hy0 : (0 : ℝ) < y.1 := by
      have : 0 < M ^ 2 := by positivity
      linarith
    rw [div_le_div_iff₀ hy0 (by positivity)]
    linarith
  have b3 : err x.1 x.2 - err y.1 y.2 ≤ 32000 / M ^ 2 := by
    have : 32000 / M ^ 2 = 16000 / M ^ 2 + 16000 / M ^ 2 := by ring
    linarith
  have b4 : 2 * err y.1 y.2 ≤ (4 * n + 8) * (err x.1 x.2 - err y.1 y.2) := by
    nlinarith
  have b5 : (4 * (n : ℝ) + 8) * (err x.1 x.2 - err y.1 y.2) ≤ 8 * M * (32000 / M ^ 2) := by
    refine (mul_le_mul_of_nonneg_left b3 (by linarith)).trans ?_
    gcongr
    linarith
  have b6 : 8 * M * (32000 / M ^ 2) = 256000 / M := by
    field_simp
    norm_num
  have b7 : 256000 / M ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hM0 (by norm_num)]
    linarith
  linarith

/-- Far out, the divisor determines the interval. -/
theorem Attached.eq_of_eq {x y : ℕ × ℕ} {d n n' : ℕ} (hx : x ∈ allSolutions)
    (hy : y ∈ allSolutions) (hxa : bigA ≤ x.1) (hya : bigA ≤ y.1) (h : Attached x d n)
    (h' : Attached y d n') (hn : bigN ≤ n) (hn' : bigN ≤ n') : x = y := by
  have e : n = n' := by
    have h1 := Attached.not_lt hx hy hxa hya h h' hn
    have h2 := Attached.not_lt hy hx hya hxa h' h hn'
    omega
  subst e
  have hr : ratio x.1 x.2 = ratio y.1 y.2 := by
    have := h.conv.symm.trans h'.conv
    exact_mod_cast this
  have hl : x.2 + 1 - x.1 = y.2 + 1 - y.1 := by rw [h.len, h'.len, hr]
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

/-- The solutions which are not far out. -/
def nearSolutions : Set (ℕ × ℕ) :=
  {x | x ∈ allSolutions ∧ (x.1 < bigA ∨ ∃ d n : ℕ, n < bigN ∧ Attached x d n)}

theorem nearSolutions_finite : nearSolutions.Finite := by
  obtain ⟨D, hD⟩ := exists_nat_ge ((GenContFract.of cothHalf).dens bigN)
  set L : ℕ := bigA + 2 * ((4 * bigN + 8) * D) + 2
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc 0 L ×ˢ Finset.Icc 0 (4 * L))) ?_
  rintro ⟨a, b⟩ ⟨⟨ha, hab, k, hk0, hk⟩, hor⟩
  simp only at ha hab hk hor
  have hb := le_three_mul ha hab hk
  have haL : a ≤ L := by
    by_contra hlt
    push Not at hlt
    have hbig : bigA ≤ a := by omega
    rcases hor with h | ⟨d, n, hn, h⟩
    · omega
    · have he2 := (err_bounds hbig hab hk0 hk).2
      have h1 := h.up
      have h2 := h.len
      simp only at h1 h2
      have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast h.pos
      have hd : (d : ℝ) ≤ 4 * n + 8 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have hd' : d ≤ 4 * bigN + 8 := by
        have : d ≤ 4 * n + 8 := by exact_mod_cast hd
        omega
      have h3 := den_le_dens _ n h.conv
      have hmono : Monotone (GenContFract.of cothHalf).dens :=
        monotone_nat_of_le_succ fun _ => of_den_mono
      have h4 := hmono hn.le
      have h5 : (ratio a b).den ≤ D := by exact_mod_cast h3.trans (h4.trans hD)
      have h6 : b + 1 - a ≤ (4 * bigN + 8) * D := by
        rw [h2]
        exact Nat.mul_le_mul hd' h5
      have h7 := two_mul_le hbig hab hk0 hk
      omega
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

/-- The index of a factorial below `X` is at most `4 log X / log log X`. -/
theorem index_le {X n : ℕ} (hX : 3 ≤ X) (hn : (n.factorial : ℝ) ≤ X) :
    (n : ℝ) ≤ 4 * (Real.log X / Real.log (Real.log X)) := by
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log X := ⟨_, rfl⟩
  have hl1 : 1 < l := by
    rw [hl, Real.lt_log_iff_exp_lt hX0]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.log l := ⟨_, rfl⟩
  have hv0 : 0 < v := by
    rw [hv]
    exact Real.log_pos hl1
  rw [← hl, ← hv]
  by_contra hlt
  push Not at hlt
  have hy : 0 < l / v := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : Real.log (4 * (l / v)) ≤ Real.log n := Real.log_le_log (by positivity) hlt.le
  rw [Real.log_mul (by norm_num) hy.ne', Real.log_div (by linarith) hv0.ne', ← hv] at h1
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_gt_d9
  have h4 : Real.log v ≤ v / 2 - 1 + Real.log 2 := by
    have h5 := Real.log_le_sub_one_of_pos (show 0 < v / 2 by positivity)
    rw [Real.log_div hv0.ne' (by norm_num)] at h5
    linarith
  have h6 : v / 2 < Real.log n - 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h7 : (n : ℝ) ^ n / n.factorial ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
  have h8 : (n : ℝ) ^ n ≤ Real.exp n * X := by
    rw [div_le_iff₀ (by positivity)] at h7
    exact h7.trans (by gcongr)
  have h9 : n * Real.log n ≤ n + l := by
    have h10 := Real.log_le_log (by positivity) h8
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hX0.ne', Real.log_exp, ← hl] at h10
    exact h10
  have h11 : n * (v / 2) < l := by nlinarith
  have h12 : 4 * (l / v) * (v / 2) ≤ n * (v / 2) := by gcongr
  have h13 : 4 * (l / v) * (v / 2) = 2 * l := by
    field_simp
    norm_num
  linarith

theorem count_main : CountStatement := by
  refine ⟨nearSolutions.ncard + 6, fun X hX => ?_⟩
  set S : Set (ℕ × ℕ) := {x : ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ X ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 1} with hS
  set F : Set (ℕ × ℕ) := {x | x ∈ S ∧ x ∉ nearSolutions} with hF
  have hSall : ∀ x ∈ S, x ∈ allSolutions := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log X / Real.log (Real.log X) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by
    have hl1 : 1 < Real.log X := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.log X by linarith)
    rw [hy, one_le_div (Real.log_pos hl1)]
    linarith
  have hfar : ∀ x ∈ F, bigA ≤ x.1 := fun x hx => by
    by_contra h
    push Not at h
    exact hx.2 ⟨hSall x hx.1, Or.inl h⟩
  have hdata : ∀ x : ℕ × ℕ, ∃ d n : ℕ, x ∈ F → Attached x d n := fun x => by
    by_cases hx : x ∈ F
    · obtain ⟨d, n, h⟩ := exists_attached (hSall x hx.1) (hfar x hx)
      exact ⟨d, n, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose d n hdn using hdata
  have hnbig : ∀ x ∈ F, bigN ≤ n x := fun x hx => by
    by_contra h
    push Not at h
    exact hx.2 ⟨hSall x hx.1, Or.inr ⟨d x, n x, h, hdn x hx⟩⟩
  have hinj : Set.InjOn d F := fun x hx z hz hxz => by
    have h1 := hdn x hx
    rw [hxz] at h1
    exact Attached.eq_of_eq (hSall x hx.1) (hSall z hz.1) (hfar x hx) (hfar z hz) h1
      (hdn z hz) (hnbig x hx) (hnbig z hz)
  have hmap : ∀ x ∈ F, d x ∈ (Finset.Icc 1 ⌊5 * √y⌋₊ : Set ℕ) := fun x hx => by
    have h := hdn x hx
    obtain ⟨ha1, hab, hbX, k, hk0, hk⟩ := hx.1
    have he2 := (err_bounds (hfar x hx) hab hk0 hk).2
    have hfac : ((n x).factorial : ℝ) ≤ X := by
      have h1 := h.den_le
      have h2 : ((x.2 + 1 - x.1 : ℕ) : ℝ) ≤ X := by
        have : x.2 + 1 - x.1 ≤ X := by omega
        exact_mod_cast this
      have h3 : (1 : ℝ) ≤ 4 ^ n x := one_le_pow₀ (by norm_num)
      have h4 : ((n x).factorial : ℝ) ≤ 4 ^ n x * (n x).factorial :=
        le_mul_of_one_le_left (by positivity) h3
      linarith
    have hny := index_le hX hfac
    rw [← hy] at hny
    have hup := h.up
    have hn0 : (0 : ℝ) ≤ n x := Nat.cast_nonneg _
    have hd2 : (d x : ℝ) ^ 2 ≤ (5 * √y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    have hd : (d x : ℝ) ≤ 5 * √y := le_of_sq_le_sq hd2 (by positivity)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h.pos, Nat.le_floor hd⟩
  have hcard : F.ncard ≤ ⌊5 * √y⌋₊ := by
    have h1 := Set.ncard_le_ncard_of_injOn d hmap hinj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at h1
  have hFfin : F.Finite :=
    Set.Finite.of_injOn hmap hinj (Finset.finite_toSet _)
  have hsub : S ⊆ nearSolutions ∪ F := fun x hx => by
    by_cases h : x ∈ nearSolutions
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have htot : S.ncard ≤ nearSolutions.ncard + F.ncard :=
    (Set.ncard_le_ncard hsub (nearSolutions_finite.union hFfin)).trans (Set.ncard_union_le _ _)
  have htotR : (S.ncard : ℝ) ≤ nearSolutions.ncard + F.ncard := by exact_mod_cast htot
  have hs1 : 1 ≤ √y := by
    rw [Real.one_le_sqrt]
    exact hy1
  have hcR : (F.ncard : ℝ) ≤ 5 * √y :=
    (Nat.cast_le.2 hcard).trans (Nat.floor_le (by positivity))
  rw [← hy]
  have h0 : (0 : ℝ) ≤ nearSolutions.ncard := Nat.cast_nonneg _
  nlinarith

end HarmonicInterval
