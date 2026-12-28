import ZarembaSeven.FirstReturns

set_option autoImplicit false

namespace ZarembaSeven

open Finset Mat

theorem fact_prime_seven_level : Fact (Nat.Prime 7) := ⟨by norm_num⟩

attribute [local instance] fact_prime_seven_level

/-! The projective line over `ℤ / 7 ^ a`, the walk of loop matrices on it, and tables of
matrix powers.

For `a ≥ 1` the points of `P¹(ℤ / 7 ^ a)` are the vectors with a unit coordinate up to the
units: `inl t` is the line `(t : 1)`, `inr s` the line `(1 : 7 s)`, `8 · 7 ^ (a - 1)` points
(`card_PLine`). A vector goes to its line by `lineP`, with the inverse of a unit `c` written as
`c ^ invExp a` (`mul_pow_invExp`); the line does not change under a unit (`lineP_smul`) and the
representative of the line of a vector is a unit multiple of it (`repP_lineP`), so a matrix acts
on the lines (`lineP_matVec`), by a bijection when its determinant is a unit (`mobP_injective`).
The column of a word has a unit coordinate (`colMod_prim`), so the twisted sum over the loop words
at level `a` is the iterate of the walk of the loop matrices on `P¹(ℤ / 7 ^ a)` at the line
`(1 : 0)` (`twisted_loop_sum_level`); a coefficient of the walk gives the loop form of the level
law at level `a` (`level_theta_rel_level`, `level_theta_rel_level_count`) and the count of loop
words with `7 ^ a ∣ den` (`cusp_level_count`).

A matrix on a listed finite set is a table of rows (`tab`); the table of a product is the table of
the first factor against the table of the transposed second (`tab_mul`), so a power of a count
matrix is computed as data (`tab_pow_succ`), and a common part of every two rows of the table is
one of the matrix (`common_of_tab`). -/

/-- The points of `P¹(ℤ / 7 ^ a)`: `inl t` is the line `(t : 1)`, `inr s` the line `(1 : 7 s)`. -/
abbrev PLine (a : ℕ) : Type := ZMod (7 ^ a) ⊕ ZMod (7 ^ (a - 1))

/-- The exponent `φ (7 ^ a) - 1` of the inverse of a unit of `ℤ / 7 ^ a`. -/
def invExp (a : ℕ) : ℕ := 6 * 7 ^ (a - 1) - 1

/-- The reduction of `ℤ / 7 ^ a` to `F_7`. -/
def redSeven (a : ℕ) (z : ZMod (7 ^ a)) : ZMod 7 := (z.val : ZMod 7)

/-- The line of a vector of `(ℤ / 7 ^ a) ^ 2`: `(x y⁻¹ : 1)` when `y` is a unit, `(1 : y x⁻¹)`
otherwise, with `y x⁻¹ = 7 s`. -/
def lineP (a : ℕ) (v : ZMod (7 ^ a) × ZMod (7 ^ a)) : PLine a :=
  if redSeven a v.2 = 0 then Sum.inr (((v.2 * v.1 ^ invExp a).val / 7 : ℕ) : ZMod (7 ^ (a - 1)))
  else Sum.inl (v.1 * v.2 ^ invExp a)

/-- The representative vector of a point of `P¹(ℤ / 7 ^ a)`. -/
def repP (a : ℕ) : PLine a → ZMod (7 ^ a) × ZMod (7 ^ a)
  | Sum.inl t => (t, 1)
  | Sum.inr s => (1, 7 * (s.val : ZMod (7 ^ a)))

/-- The action of a matrix on `P¹(ℤ / 7 ^ a)`. -/
def mobP (a : ℕ) (M : Mat) (x : PLine a) : PLine a := lineP a (matVec M (repP a x))

/-- A vector of `(ℤ / 7 ^ a) ^ 2` with a unit coordinate. -/
def IsPrim (a : ℕ) (v : ZMod (7 ^ a) × ZMod (7 ^ a)) : Prop :=
  redSeven a v.1 ≠ 0 ∨ redSeven a v.2 ≠ 0

theorem seven_dvd_pow (a : ℕ) (ha : 1 ≤ a) : 7 ∣ 7 ^ a := dvd_pow_self 7 (by omega)

theorem redSeven_eq (a : ℕ) (ha : 1 ≤ a) (z : ZMod (7 ^ a)) :
    redSeven a z = ZMod.castHom (seven_dvd_pow a ha) (ZMod 7) z := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rfl

theorem redSeven_mul (a : ℕ) (ha : 1 ≤ a) (z w : ZMod (7 ^ a)) :
    redSeven a (z * w) = redSeven a z * redSeven a w := by
  simp only [redSeven_eq a ha, map_mul]

theorem redSeven_pow (a : ℕ) (ha : 1 ≤ a) (z : ZMod (7 ^ a)) (k : ℕ) :
    redSeven a (z ^ k) = redSeven a z ^ k := by
  simp only [redSeven_eq a ha, map_pow]

theorem redSeven_one (a : ℕ) (ha : 1 ≤ a) : redSeven a 1 = 1 := by
  simp only [redSeven_eq a ha, map_one]

theorem redSeven_natCast (a : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    redSeven a (k : ZMod (7 ^ a)) = (k : ZMod 7) := by
  rw [redSeven_eq a ha, map_natCast]

theorem redSeven_intCast (a : ℕ) (ha : 1 ≤ a) (k : ℤ) :
    redSeven a (k : ZMod (7 ^ a)) = (k : ZMod 7) := by
  rw [redSeven_eq a ha, map_intCast]

theorem isUnit_of_redSeven (a : ℕ) (c : ZMod (7 ^ a)) (hc : redSeven a c ≠ 0) : IsUnit c := by
  have hcop : Nat.Coprime c.val (7 ^ a) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro h
    apply hc
    unfold redSeven
    rw [ZMod.natCast_eq_zero_iff]
    exact h
  have h := (ZMod.isUnit_iff_coprime c.val (7 ^ a)).mpr hcop
  rwa [ZMod.natCast_zmod_val] at h

/-- A unit times its power `invExp a` is one (Euler). -/
theorem mul_pow_invExp (a : ℕ) (ha : 1 ≤ a) (c : ZMod (7 ^ a)) (hc : redSeven a c ≠ 0) :
    c * c ^ invExp a = 1 := by
  obtain ⟨u, rfl⟩ := isUnit_of_redSeven a c hc
  have h1 := ZMod.pow_totient u
  rw [Nat.totient_prime_pow (by norm_num) (by omega)] at h1
  have e : invExp a + 1 = 7 ^ (a - 1) * (7 - 1) := by
    unfold invExp
    have : 1 ≤ 7 ^ (a - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [← pow_succ', e, ← Units.val_pow_eq_pow_val, h1, Units.val_one]

theorem pow_seven_eq (a : ℕ) (ha : 1 ≤ a) : 7 ^ a = 7 * 7 ^ (a - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- The line of the representative of a point is the point. -/
theorem lineP_repP (a : ℕ) (ha : 1 ≤ a) (x : PLine a) : lineP a (repP a x) = x := by
  cases x with
  | inl t =>
    have h1 : redSeven a 1 ≠ 0 := by rw [redSeven_one a ha]; exact one_ne_zero
    simp only [repP, lineP, h1, if_false, one_pow, mul_one]
  | inr s =>
    have hs : s.val < 7 ^ (a - 1) := ZMod.val_lt s
    have hlt : 7 * s.val < 7 ^ a := by rw [pow_seven_eq a ha]; omega
    have hc : (7 : ZMod (7 ^ a)) * (s.val : ZMod (7 ^ a)) = ((7 * s.val : ℕ) : ZMod (7 ^ a)) := by
      push_cast
      ring
    have hv : ((7 * s.val : ℕ) : ZMod (7 ^ a)).val = 7 * s.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h0 : redSeven a ((7 * s.val : ℕ) : ZMod (7 ^ a)) = 0 := by
      unfold redSeven
      rw [hv, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right 7 _
    simp only [repP, lineP, hc, h0, if_true, one_pow, mul_one, hv]
    rw [Nat.mul_div_cancel_left _ (by norm_num), ZMod.natCast_zmod_val]

/-- A unit does not change the line of a vector. -/
theorem lineP_smul (a : ℕ) (ha : 1 ≤ a) (c : ZMod (7 ^ a)) (hc : redSeven a c ≠ 0)
    (v : ZMod (7 ^ a) × ZMod (7 ^ a)) : lineP a (c * v.1, c * v.2) = lineP a v := by
  have hcc := mul_pow_invExp a ha c hc
  unfold lineP
  simp only [redSeven_mul a ha, mul_eq_zero, hc, false_or]
  split_ifs with h
  · have e : c * v.2 * (c * v.1) ^ invExp a = v.2 * v.1 ^ invExp a := by
      rw [mul_pow]
      calc c * v.2 * (c ^ invExp a * v.1 ^ invExp a) =
            (c * c ^ invExp a) * (v.2 * v.1 ^ invExp a) := by ring
        _ = v.2 * v.1 ^ invExp a := by rw [hcc, one_mul]
    rw [e]
  · have e : c * v.1 * (c * v.2) ^ invExp a = v.1 * v.2 ^ invExp a := by
      rw [mul_pow]
      calc c * v.1 * (c ^ invExp a * v.2 ^ invExp a) =
            (c * c ^ invExp a) * (v.1 * v.2 ^ invExp a) := by ring
        _ = v.1 * v.2 ^ invExp a := by rw [hcc, one_mul]
    rw [e]

/-- The representative of the line of a vector with a unit coordinate is a unit multiple of it. -/
theorem repP_lineP (a : ℕ) (ha : 1 ≤ a) (v : ZMod (7 ^ a) × ZMod (7 ^ a)) (hv : IsPrim a v) :
    ∃ c, redSeven a c ≠ 0 ∧ repP a (lineP a v) = (c * v.1, c * v.2) := by
  by_cases h2 : redSeven a v.2 = 0
  · have h1 : redSeven a v.1 ≠ 0 := hv.resolve_right (not_not.mpr h2)
    refine ⟨v.1 ^ invExp a, by rw [redSeven_pow a ha]; exact pow_ne_zero _ h1, ?_⟩
    simp only [lineP, h2, if_true, repP]
    set z := v.2 * v.1 ^ invExp a with hz
    have hz0 : 7 ∣ z.val := by
      have h : redSeven a z = 0 := by rw [hz, redSeven_mul a ha, h2, zero_mul]
      unfold redSeven at h
      rwa [ZMod.natCast_eq_zero_iff] at h
    have hq : z.val / 7 < 7 ^ (a - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      have h7 : z.val < 7 * 7 ^ (a - 1) := lt_of_lt_of_eq (ZMod.val_lt z) (pow_seven_eq a ha)
      linarith
    have hsv : ((z.val / 7 : ℕ) : ZMod (7 ^ (a - 1))).val = z.val / 7 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    have h7 : (7 : ZMod (7 ^ a)) * ((z.val / 7 : ℕ) : ZMod (7 ^ a)) = z := by
      have : ((7 * (z.val / 7) : ℕ) : ZMod (7 ^ a)) = z := by
        rw [Nat.mul_div_cancel' hz0, ZMod.natCast_zmod_val]
      push_cast at this
      exact this
    rw [hsv, h7]
    refine Prod.ext ?_ ?_
    · change 1 = v.1 ^ invExp a * v.1
      rw [mul_comm]
      exact (mul_pow_invExp a ha v.1 h1).symm
    · change z = v.1 ^ invExp a * v.2
      rw [hz]
      ring
  · refine ⟨v.2 ^ invExp a, by rw [redSeven_pow a ha]; exact pow_ne_zero _ h2, ?_⟩
    simp only [lineP, h2, if_false, repP]
    refine Prod.ext ?_ ?_
    · change v.1 * v.2 ^ invExp a = v.2 ^ invExp a * v.1
      ring
    · change 1 = v.2 ^ invExp a * v.2
      rw [mul_comm]
      exact (mul_pow_invExp a ha v.2 h2).symm

theorem matVec_smul {N : ℕ} (M : Mat) (c : ZMod N) (v : ZMod N × ZMod N) :
    matVec M (c * v.1, c * v.2) = (c * (matVec M v).1, c * (matVec M v).2) := by
  refine Prod.ext ?_ ?_ <;> simp only [matVec] <;> ring

/-- A matrix acts on the lines of the vectors with a unit coordinate. -/
theorem lineP_matVec (a : ℕ) (ha : 1 ≤ a) (M : Mat) (v : ZMod (7 ^ a) × ZMod (7 ^ a))
    (hv : IsPrim a v) : lineP a (matVec M v) = mobP a M (lineP a v) := by
  obtain ⟨c, hc, e⟩ := repP_lineP a ha v hv
  unfold mobP
  rw [e, matVec_smul, lineP_smul a ha c hc]

/-- The column of a word modulo `7 ^ a` has a unit coordinate. -/
theorem colMod_prim (a : ℕ) (ha : 1 ≤ a) (w : List ℕ) : IsPrim a (colMod (7 ^ a) w) := by
  by_contra h
  simp only [IsPrim, not_or, not_not, colMod, redSeven_natCast a ha] at h
  obtain ⟨h1, h2⟩ := h
  rw [ZMod.natCast_eq_zero_iff] at h1 h2
  have h7 : 7 ∣ Nat.gcd (num w) (den w) := Nat.dvd_gcd h2 h1
  rw [(coprime_word w).gcd_eq_one] at h7
  omega

theorem matVec_adj_level {N : ℕ} (M : Mat) (v : ZMod N × ZMod N) :
    matVec ⟨M.s, -M.b, -M.a, M.q⟩ (matVec M v) =
      (((det M : ℤ) : ZMod N) * v.1, ((det M : ℤ) : ZMod N) * v.2) := by
  simp only [matVec, det]
  ext <;> push_cast <;> ring

theorem isPrim_repP (a : ℕ) (ha : 1 ≤ a) (x : PLine a) : IsPrim a (repP a x) := by
  have h1 : redSeven a 1 ≠ 0 := by rw [redSeven_one a ha]; exact one_ne_zero
  cases x with
  | inl t => exact Or.inr h1
  | inr s => exact Or.inl h1

/-- A matrix with a unit determinant keeps a unit coordinate. -/
theorem isPrim_matVec (a : ℕ) (ha : 1 ≤ a) (M : Mat) (hM : ((det M : ℤ) : ZMod 7) ≠ 0)
    (v : ZMod (7 ^ a) × ZMod (7 ^ a)) (hv : IsPrim a v) : IsPrim a (matVec M v) := by
  have hred : ((redSeven a (matVec M v).1, redSeven a (matVec M v).2) : ZMod 7 × ZMod 7) =
      matVec M (redSeven a v.1, redSeven a v.2) := by
    simp only [matVec, redSeven_eq a ha, map_add, map_mul, map_intCast]
  by_contra h
  simp only [IsPrim, not_or, not_not] at h
  rw [h.1, h.2] at hred
  have hz := matVec_adj M (redSeven a v.1, redSeven a v.2)
  rw [← hred] at hz
  have z : matVec (N := 7) ⟨M.s, -M.b, -M.a, M.q⟩ ((0, 0) : ZMod 7 × ZMod 7) = (0, 0) := by
    ext <;> simp [matVec]
  rw [z] at hz
  have e1 := congrArg Prod.fst hz
  have e2 := congrArg Prod.snd hz
  simp only at e1 e2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rcases hv with h1 | h2
  · exact h1 ((mul_eq_zero.mp e1.symm).resolve_left hM)
  · exact h2 ((mul_eq_zero.mp e2.symm).resolve_left hM)

/-- A matrix with a unit determinant acts on `P¹(ℤ / 7 ^ a)` by a bijection. -/
theorem mobP_injective (a : ℕ) (ha : 1 ≤ a) (M : Mat) (hM : ((det M : ℤ) : ZMod 7) ≠ 0) :
    Function.Injective (mobP a M) := by
  have hl : ∀ x, mobP a ⟨M.s, -M.b, -M.a, M.q⟩ (mobP a M x) = x := by
    intro x
    have hp := isPrim_matVec a ha M hM _ (isPrim_repP a ha x)
    obtain ⟨c, hc, e⟩ := repP_lineP a ha _ hp
    have hd : redSeven a ((det M : ℤ) : ZMod (7 ^ a)) ≠ 0 := by
      rw [redSeven_intCast a ha]
      exact hM
    have hcd : redSeven a (c * ((det M : ℤ) : ZMod (7 ^ a))) ≠ 0 := by
      rw [redSeven_mul a ha]
      exact mul_ne_zero hc hd
    change lineP a (matVec _ (repP a (lineP a (matVec M (repP a x))))) = x
    rw [e, matVec_smul, matVec_adj_level]
    have e2 : ((c * (((det M : ℤ) : ZMod (7 ^ a)) * (repP a x).1),
        c * (((det M : ℤ) : ZMod (7 ^ a)) * (repP a x).2)) : ZMod (7 ^ a) × ZMod (7 ^ a)) =
        (c * ((det M : ℤ) : ZMod (7 ^ a)) * (repP a x).1,
          c * ((det M : ℤ) : ZMod (7 ^ a)) * (repP a x).2) := by
      ext <;> simp only <;> ring
    rw [e2, lineP_smul a ha _ hcd, lineP_repP a ha]
  exact Function.LeftInverse.injective hl

theorem mobP_mat_injective (a : ℕ) (ha : 1 ≤ a) (l : List ℕ) :
    Function.Injective (mobP a (mat l)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine mobP_injective a ha _ ?_
  rw [det_mat]
  push_cast
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- The maps of a loop list on `P¹(ℤ / 7 ^ a)`. -/
def loopMapsP (a : ℕ) (Λ : List (List ℕ)) : List (PLine a → PLine a) :=
  Λ.map fun l => mobP a (mat l)

theorem loopMapsP_injective (a : ℕ) (ha : 1 ≤ a) (Λ : List (List ℕ)) :
    ∀ σ ∈ loopMapsP a Λ, Function.Injective σ := by
  intro σ hσ
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hσ
  exact mobP_mat_injective a ha l

theorem lineP_one_zero (a : ℕ) : lineP a (1, 0) = Sum.inr 0 := by
  simp [lineP, redSeven]

/-- The twisted sum over the loop words at level `a` is the iterate of the walk of the loop
matrices on `P¹(ℤ / 7 ^ a)` at the line `(1 : 0)` of the empty word. -/
theorem twisted_loop_sum_level (a : ℕ) (ha : 1 ≤ a) (Λ : List (List ℕ)) :
    ∀ n (F : PLine a → ℝ), ((loopWords Λ n).map fun w => F (lineP a (colMod (7 ^ a) w))).sum =
      (walk (loopMapsP a Λ))^[n] F (Sum.inr 0) := by
  intro n
  induction n with
  | zero =>
    intro F
    have e : colMod (7 ^ a) [] = (1, 0) := by simp [colMod, den, num]
    simp [loopWords, e, lineP_one_zero]
  | succ n ih =>
    intro F
    rw [Function.iterate_succ_apply, walk_iterate_list_sum, loopWords, sum_map_flatMap,
      loopMapsP, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_def, List.map_map]
    rw [← loopMapsP, ← ih (fun y => F (mobP a (mat l) y))]
    congr 1
    refine List.map_congr_left fun w _ => ?_
    rw [colMod_append, lineP_matVec a ha _ _ (colMod_prim a ha w)]

/-- The loop form of the level law at level `a`: under the coefficient `κ` of the walk of the loop
matrices on `P¹(ℤ / 7 ^ a)` at the step `L`, every function of sum zero has twisted sum over the
`r ^ n` loop words at most `2 r ^ (n % L) κ ^ (n / L)` times its `ℓ²` norm. -/
theorem level_theta_rel_level (a : ℕ) (ha : 1 ≤ a) (Λ : List (List ℕ)) (L : ℕ) (κ : ℝ)
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ x x', (((loopMapsP a Λ).length ^ L : ℕ) : ℝ) - ∑ y, ((min
      (cnt (walkImg (loopMapsP a Λ) L x) y) (cnt (walkImg (loopMapsP a Λ) L x') y) : ℕ) : ℝ) ≤ κ)
    (n : ℕ) (f : PLine a → ℝ) (hf : ∑ y, f y = 0) :
    |((loopWords Λ n).map fun w => f (lineP a (colMod (7 ^ a) w))).sum| ≤
      2 * (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * Real.sqrt (∑ y, f y ^ 2) := by
  rw [twisted_loop_sum_level a ha]
  have h := twisted_walk_bound (loopMapsP a Λ) (loopMapsP_injective a ha Λ) L κ hκ0 hκ f hf n
    (Sum.inr 0)
  have hlen : (loopMapsP a Λ).length = Λ.length := by simp [loopMapsP]
  rw [hlen] at h
  have h2 := osc_le_two_norm f
  have hp : (0 : ℝ) ≤ (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) := by positivity
  calc |(walk (loopMapsP a Λ))^[n] f (Sum.inr 0)| ≤
        (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * osc f := h
    _ ≤ (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * (2 * Real.sqrt (∑ y, f y ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hp
    _ = 2 * (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * Real.sqrt (∑ y, f y ^ 2) := by ring

/-- The level law at level `a` from a common part `m` of every two rows of one power of the count
matrix of the loop maps on `P¹(ℤ / 7 ^ a)`. -/
theorem level_theta_rel_level_count (a : ℕ) (ha : 1 ≤ a) (Λ : List (List ℕ)) (L m : ℕ)
    (hmL : m ≤ Λ.length ^ L)
    (hm : ∀ x x', m ≤ ∑ y, min ((countMat (loopMapsP a Λ) ^ L) x y)
      ((countMat (loopMapsP a Λ) ^ L) x' y))
    (n : ℕ) (f : PLine a → ℝ) (hf : ∑ y, f y = 0) :
    |((loopWords Λ n).map fun w => f (lineP a (colMod (7 ^ a) w))).sum| ≤
      2 * (Λ.length : ℝ) ^ (n % L) * ((Λ.length ^ L - m : ℕ) : ℝ) ^ (n / L) *
        Real.sqrt (∑ y, f y ^ 2) := by
  have hlen : (loopMapsP a Λ).length = Λ.length := by simp [loopMapsP]
  refine level_theta_rel_level a ha Λ L _ (Nat.cast_nonneg _) (fun x x' => ?_) n f hf
  have h := count_certificate (loopMapsP a Λ) L m hm x x'
  rw [hlen] at h ⊢
  rw [Nat.cast_sub hmL]
  exact h

/-- The line of the column of a word modulo `7 ^ a` is `(0 : 1)` iff `7 ^ a ∣ den`. -/
theorem lineP_colMod_eq_zero_iff (a : ℕ) (ha : 1 ≤ a) (w : List ℕ) :
    lineP a (colMod (7 ^ a) w) = Sum.inl 0 ↔ 7 ^ a ∣ den w := by
  have hp := colMod_prim a ha w
  constructor
  · intro h
    unfold lineP at h
    split_ifs at h with h2
    have e := Sum.inl.inj h
    have hu := mul_pow_invExp a ha _ h2
    have h0 : ((den w : ℕ) : ZMod (7 ^ a)) = 0 := by
      have : (colMod (7 ^ a) w).1 * (colMod (7 ^ a) w).2 ^ invExp a *
          (colMod (7 ^ a) w).2 = 0 := by rw [e, zero_mul]
      rw [_root_.mul_assoc, mul_comm ((colMod (7 ^ a) w).2 ^ invExp a), hu, mul_one] at this
      exact this
    rwa [ZMod.natCast_eq_zero_iff] at h0
  · intro h
    have h0 : ((den w : ℕ) : ZMod (7 ^ a)) = 0 := by rwa [ZMod.natCast_eq_zero_iff]
    have h2 : redSeven a (colMod (7 ^ a) w).2 ≠ 0 := by
      rcases hp with h1 | h2
      · exfalso
        apply h1
        change redSeven a ((den w : ℕ) : ZMod (7 ^ a)) = 0
        rw [h0, show (0 : ZMod (7 ^ a)) = ((0 : ℕ) : ZMod (7 ^ a)) by simp, redSeven_natCast a ha]
        simp
      · exact h2
    unfold lineP
    rw [if_neg h2]
    change Sum.inl ((den w : ZMod (7 ^ a)) * _) = Sum.inl 0
    rw [h0, zero_mul]

theorem card_PLine (a : ℕ) (ha : 1 ≤ a) : Fintype.card (PLine a) = 8 * 7 ^ (a - 1) := by
  rw [Fintype.card_sum, ZMod.card, ZMod.card, pow_seven_eq a ha]
  ring

/-- The count of loop words with `7 ^ a ∣ den` under the coefficient `κ` of the walk on
`P¹(ℤ / 7 ^ a)`. -/
theorem cusp_level_count (a : ℕ) (ha : 1 ≤ a) (Λ : List (List ℕ)) (L : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x x', (((loopMapsP a Λ).length ^ L : ℕ) : ℝ) - ∑ y, ((min
      (cnt (walkImg (loopMapsP a Λ) L x) y) (cnt (walkImg (loopMapsP a Λ) L x') y) : ℕ) : ℝ) ≤ κ)
    (n : ℕ) :
    (Λ.length : ℝ) ^ n / (8 * 7 ^ (a - 1)) - (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) ≤
      (((loopWords Λ n).filter fun w => decide (7 ^ a ∣ den w)).length : ℝ) := by
  set N : ℝ := 8 * 7 ^ (a - 1) with hN
  have hN0 : 0 < N := by positivity
  set F : PLine a → ℝ := fun y => (if y = Sum.inl 0 then 1 else 0) - 1 / N with hFdef
  have hcard : (Fintype.card (PLine a) : ℝ) = N := by
    rw [card_PLine a ha, hN]
    push_cast
    ring
  have hF : ∑ y, F y = 0 := by
    simp only [hFdef, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true,
      Finset.sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [mul_one_div_cancel hN0.ne', sub_self]
  have hosc : osc F ≤ 1 := by
    have h1 : univ.sup' univ_nonempty F ≤ 1 - 1 / N := Finset.sup'_le _ _ fun y _ => by
      simp only [hFdef]
      split_ifs <;> linarith [one_div_pos.mpr hN0]
    have h2 : -(1 / N) ≤ univ.inf' univ_nonempty F := Finset.le_inf' _ _ fun y _ => by
      simp only [hFdef]
      split_ifs <;> linarith [one_div_pos.mpr hN0]
    unfold osc
    linarith
  have h := twisted_walk_bound (loopMapsP a Λ) (loopMapsP_injective a ha Λ) L κ hκ0 hκ F hF n
    (Sum.inr 0)
  have hlen : (loopMapsP a Λ).length = Λ.length := by simp [loopMapsP]
  rw [hlen, ← twisted_loop_sum_level a ha] at h
  have hp : (0 : ℝ) ≤ (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) := by positivity
  have h' : |((loopWords Λ n).map fun w => F (lineP a (colMod (7 ^ a) w))).sum| ≤
      (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) :=
    h.trans (by nlinarith)
  have hs : ((loopWords Λ n).map fun w => F (lineP a (colMod (7 ^ a) w))).sum =
      (((loopWords Λ n).filter fun w => decide (7 ^ a ∣ den w)).length : ℝ) -
        (Λ.length : ℝ) ^ n / N := by
    have e1 : ((loopWords Λ n).map fun w => F (lineP a (colMod (7 ^ a) w))) =
        ((loopWords Λ n).map fun w => (if 7 ^ a ∣ den w then (1 : ℝ) else 0) - 1 / N) := by
      refine List.map_congr_left fun w _ => ?_
      simp only [hFdef, lineP_colMod_eq_zero_iff a ha]
    rw [e1, list_sum_map_sub, sum_map_ite_eq_length_filter]
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, loopWords_length]
    push_cast
    ring
  rw [hs] at h'
  have := (abs_le.mp h').1
  linarith

/-! ### Tables of matrices on a listed finite set -/

section Tables

variable {X : Type} [Fintype X]

/-- The table of a matrix along a list of points: the rows of `A` listed along `pts`. -/
def tab (pts : List X) (A : Matrix X X ℕ) : List (List ℕ) := pts.map fun x => pts.map fun y => A x y

/-- The sum of the products of two lists entry by entry. -/
def dotList (u v : List ℕ) : ℕ := (List.zipWith (· * ·) u v).sum

/-- The product of a table of rows with a table of columns. -/
def mulTab (S C : List (List ℕ)) : List (List ℕ) := S.map fun u => C.map fun v => dotList u v

omit [Fintype X] in
theorem zipWith_map_map (l : List X) (g h : X → ℕ) (op : ℕ → ℕ → ℕ) :
    List.zipWith op (l.map g) (l.map h) = l.map fun x => op (g x) (h x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- Over a list of all points without repetition the list sum is the sum over the points. -/
theorem list_sum_eq_univ_sum (pts : List X) (hnd : pts.Nodup) (hall : ∀ x, x ∈ pts)
    (g : X → ℕ) : (pts.map g).sum = ∑ x, g x := by
  classical
  rw [← List.sum_toFinset g hnd]
  congr 1
  ext x
  simp [hall x]

/-- The table of a product: the rows of the first factor against the columns of the second. -/
theorem tab_mul (pts : List X) (hnd : pts.Nodup) (hall : ∀ x, x ∈ pts) (A B : Matrix X X ℕ) :
    tab pts (A * B) = mulTab (tab pts A) (tab pts B.transpose) := by
  unfold tab mulTab
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  rw [Function.comp_apply, dotList, zipWith_map_map, list_sum_eq_univ_sum pts hnd hall,
    Matrix.mul_apply]
  rfl

/-- The table of the next power of a matrix from the table of the power and of the transpose. -/
theorem tab_pow_succ [DecidableEq X] (pts : List X) (hnd : pts.Nodup)
    (hall : ∀ x, x ∈ pts) (A : Matrix X X ℕ)
    (L : ℕ) : tab pts (A ^ (L + 1)) = mulTab (tab pts (A ^ L)) (tab pts A.transpose) := by
  rw [pow_succ, tab_mul pts hnd hall]

/-- A common part of every two rows of the table is a common part of every two rows of the
matrix. -/
theorem common_of_tab (pts : List X) (hnd : pts.Nodup) (hall : ∀ x, x ∈ pts)
    (A : Matrix X X ℕ) (m : ℕ)
    (h : ∀ u ∈ tab pts A, ∀ v ∈ tab pts A, m ≤ (List.zipWith min u v).sum) (x x' : X) :
    m ≤ ∑ y, min (A x y) (A x' y) := by
  have hu : (pts.map fun y => A x y) ∈ tab pts A := List.mem_map.mpr ⟨x, hall x, rfl⟩
  have hv : (pts.map fun y => A x' y) ∈ tab pts A := List.mem_map.mpr ⟨x', hall x', rfl⟩
  have := h _ hu _ hv
  rwa [zipWith_map_map, list_sum_eq_univ_sum pts hnd hall] at this

end Tables

/-- The points of `P¹(ℤ / 7 ^ a)` listed: `inl i` for `i < 7 ^ a`, then `inr i` for
`i < 7 ^ (a - 1)`. -/
def ptsP (a : ℕ) : List (PLine a) :=
  (List.range (7 ^ a)).map (fun i : ℕ => Sum.inl ((i : ℕ) : ZMod (7 ^ a))) ++
    (List.range (7 ^ (a - 1))).map (fun i : ℕ => Sum.inr ((i : ℕ) : ZMod (7 ^ (a - 1))))

theorem mem_ptsP (a : ℕ) (x : PLine a) : x ∈ ptsP a := by
  cases x with
  | inl t =>
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨t.val, List.mem_range.mpr (ZMod.val_lt t), by rw [ZMod.natCast_zmod_val]⟩)
  | inr s =>
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨s.val, List.mem_range.mpr (ZMod.val_lt s), by rw [ZMod.natCast_zmod_val]⟩)

theorem natCast_injOn_range (n : ℕ) [NeZero n] :
    ∀ i ∈ List.range n, ∀ j ∈ List.range n, (i : ZMod n) = (j : ZMod n) → i = j := by
  intro i hi j hj hij
  have := congrArg ZMod.val hij
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.mp hi),
    Nat.mod_eq_of_lt (List.mem_range.mp hj)] at this

theorem ptsP_nodup (a : ℕ) : (ptsP a).Nodup := by
  unfold ptsP
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    exact natCast_injOn_range _ i hi j hj (Sum.inl.inj hij)
  · refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    exact natCast_injOn_range _ i hi j hj (Sum.inr.inj hij)
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact Sum.inl_ne_inr hxy

end ZarembaSeven
