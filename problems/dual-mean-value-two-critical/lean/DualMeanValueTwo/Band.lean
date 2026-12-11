import DualMeanValueTwo.Proj

set_option autoImplicit false

/-!
# The frequency band in the far orientation

Setting of `Proj.lean`: `M ≤ K`, `z = x/D` on the Fejér circle, `P(z) = ∑_{j ≤ K} e_j z^j = q(x)`,
`φ = |arg z|`, `cos φ = |z|`. On the band `π/K < φ`, `cos² φ > 21/25` the projection PJ needs
`Re((1 - z)P) = ∑_i P(J = i) (1 - cos^i φ cos(iφ)) ≥ sin φ`. Two uniform lemmas give it:

* T (`trig_band`, no law of `J`): `i² φ ≥ 4` implies `1 - cos^i φ cos(iφ) ≥ (7/5) sin φ`
  (three ranges of `θ = iφ`: `θ ≤ π/2` by `1 - cos θ = 2 sin²(θ/2)` and `sin x ≥ x - x³/6`;
  `π/2 < θ < 3π/2` by `cos θ < 0`; `θ ≥ 3π/2` by `cos^i φ ≤ exp(-i sin² φ/2) ≤ exp(-(57/25) sin φ)`
  and `exp(-(57/25)s) ≤ 1 - (7/5)s` on `[0, 2/5]`).
* E (`five_sevenths_le_ec`): for `M ≤ K` and `π j² ≤ 4K`, `e_j ≥ 5/7` (each factor
  `1 - h_l` of the survival is at least `exp(-l M/(n(K - l)))`, the exponents sum to at most `1/3`,
  and `exp(1/3) ≤ 7/5`).

With `j₀ = ⌊√(4/φ)⌋` (so `π j₀² ≤ 4K` because `φ > π/K`) the tail weight is `e_{j₀}`
(`tail_sum`), and `(7/5) sin φ · e_{j₀} ≥ sin φ ≥ |1 - z|`. Together with the arcs RP and PI of
`Proj.lean` this is `one_le_norm_far`: `|q| ≥ 1` on the whole boundary circle for every
`M ≤ K`, with no hypothesis.
-/

namespace DualMeanValueTwo

open Finset Complex

/-- The core inequality of range `θ ≥ 3π/2` in lemma T: `exp(-(57/25) s) ≤ 1 - (7/5) s` on
`0 ≤ s ≤ 2/5` (from `exp a ≥ 1 + a + a²/2`). -/
lemma exp_neg_le_band (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 2 / 5) :
    Real.exp (-(57 / 25 * s)) ≤ 1 - 7 / 5 * s := by
  set a := 57 / 25 * s with ha
  have ha0 : 0 ≤ a := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg ha0
  have hprod : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 ≤ 1 - 7 / 5 * s := by linarith
  have hpoly : 0 ≤ 22 / 25 - 741 / 1250 * s - 22743 / 6250 * s ^ 2 := by nlinarith
  have hkey : 1 ≤ (1 - 7 / 5 * s) * (1 + a + a ^ 2 / 2) := by
    rw [ha]; nlinarith [mul_nonneg hs0 hpoly]
  have h2 : 1 ≤ (1 - 7 / 5 * s) * Real.exp a :=
    hkey.trans (mul_le_mul_of_nonneg_left hq hpos)
  have he : 0 < Real.exp (-a) := Real.exp_pos _
  calc Real.exp (-a) = Real.exp (-a) * 1 := by ring
    _ ≤ Real.exp (-a) * ((1 - 7 / 5 * s) * Real.exp a) := mul_le_mul_of_nonneg_left h2 he.le
    _ = (1 - 7 / 5 * s) * (Real.exp (-a) * Real.exp a) := by ring
    _ = 1 - 7 / 5 * s := by rw [hprod, mul_one]

/-- The trigonometric bound (no law of `J`): on the band `cos² φ ≥ 21/25`, every index with
`i² φ ≥ 4` has `1 - cos^i φ cos(iφ) ≥ (7/5) sin φ`. -/
lemma trig_band (φ : ℝ) (h0 : 0 < φ) (h2 : φ ≤ Real.pi / 2) (hc : 21 / 25 ≤ Real.cos φ ^ 2)
    (i : ℕ) (hi : 4 ≤ (i : ℝ) ^ 2 * φ) :
    7 / 5 * Real.sin φ ≤ 1 - Real.cos φ ^ i * Real.cos (i * φ) := by
  have hc0 : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h2
  have hs0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hcs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hs25 : Real.sin φ ≤ 2 / 5 := by nlinarith
  have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hci0 : 0 ≤ Real.cos φ ^ i := pow_nonneg hc0 i
  have hci1 : Real.cos φ ^ i ≤ 1 := pow_le_one₀ hc0 hc1
  have hsle : Real.sin φ ≤ φ := Real.sin_le h0.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hθ0 : 0 ≤ (i : ℝ) * φ := mul_nonneg hi0 h0.le
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  by_cases hA : (i : ℝ) * φ ≤ Real.pi / 2
  · -- the first quarter: `1 - cos θ = 2 sin²(θ/2)` and `sin x ≥ x - x³/6`
    set θ := (i : ℝ) * φ with hθ
    have hcosθ : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hA
    have h1 : Real.cos φ ^ i * Real.cos θ ≤ Real.cos θ := by nlinarith
    have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have e := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at e
      rw [e]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    set x := θ / 2 with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    have hx2 : x ^ 2 ≤ 10 / 16 := by
      have : x ≤ Real.pi / 4 := by rw [hx]; linarith
      nlinarith
    have hsx := Real.sin_ge_sub_cube hx0
    have hsx' : 43 / 48 * x ≤ Real.sin x := by nlinarith
    have hsq : (43 / 48 * x) ^ 2 ≤ Real.sin x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsx' 2
    have hθ2 : 4 * φ ≤ θ ^ 2 := by
      rw [hθ]; nlinarith
    have : 7 / 5 * φ ≤ 1 - Real.cos θ := by
      rw [hhalf]
      have : θ ^ 2 = 4 * x ^ 2 := by rw [hx]; ring
      nlinarith
    linarith
  · by_cases hB : (i : ℝ) * φ < Real.pi + Real.pi / 2
    · -- the middle: `cos θ < 0`
      have hneg : Real.cos (i * φ) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.mp hA) hB
      have : Real.cos φ ^ i * Real.cos (i * φ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hci0 hneg.le
      linarith
    · -- `θ ≥ 3π/2`: the factor `cos^i φ ≤ exp(-i sin² φ / 2)` is small
      have hθ3 : Real.pi + Real.pi / 2 ≤ (i : ℝ) * φ := not_lt.mp hB
      have hcpos : 0 < Real.cos φ := by
        rcases hc0.lt_or_eq with h | h
        · exact h
        · rw [← h] at hc; norm_num at hc
      have hφ2 : φ < Real.pi / 2 := by
        rcases h2.lt_or_eq with h | h
        · exact h
        · rw [h, Real.cos_pi_div_two] at hcpos; exact absurd hcpos (lt_irrefl 0)
      -- `φ² ≤ 4/21` from `φ < tan φ`
      have htan := Real.lt_tan h0 hφ2
      rw [Real.tan_eq_sin_div_cos] at htan
      have hφs : φ * Real.cos φ < Real.sin φ := by
        rwa [lt_div_iff₀ hcpos] at htan
      have hφ2' : φ ^ 2 ≤ 4 / 21 := by
        have h1 : (φ * Real.cos φ) ^ 2 ≤ Real.sin φ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hφs.le 2
        nlinarith
      -- `sin φ ≥ (61/63) φ`
      have hsc := Real.sin_ge_sub_cube h0.le
      have hs61 : 61 / 63 * φ ≤ Real.sin φ := by nlinarith
      -- `i sin φ ≥ 114/25`
      have his : 114 / 25 ≤ (i : ℝ) * Real.sin φ := by
        have h1 : (i : ℝ) * (61 / 63 * φ) ≤ i * Real.sin φ := mul_le_mul_of_nonneg_left hs61 hi0
        have h2 : (471 / 100 : ℝ) ≤ i * φ := by linarith
        have e : (i : ℝ) * (61 / 63 * φ) = 61 / 63 * (i * φ) := by ring
        linarith
      -- `cos^i φ ≤ exp(-(57/25) sin φ)`
      have hc2 : Real.cos φ ^ 2 ≤ Real.exp (-(Real.sin φ ^ 2)) := by
        have := Real.add_one_le_exp (-(Real.sin φ ^ 2)); linarith
      have hpow : (Real.cos φ ^ i) ^ 2 ≤ Real.exp (-(57 / 25 * Real.sin φ)) ^ 2 := by
        calc (Real.cos φ ^ i) ^ 2 = (Real.cos φ ^ 2) ^ i := by ring
          _ ≤ Real.exp (-(Real.sin φ ^ 2)) ^ i := pow_le_pow_left₀ (sq_nonneg _) hc2 i
          _ = Real.exp ((i : ℝ) * -(Real.sin φ ^ 2)) := (Real.exp_nat_mul _ i).symm
          _ ≤ Real.exp (2 * -(57 / 25 * Real.sin φ)) := by
              apply Real.exp_le_exp.mpr
              have h3 := mul_le_mul_of_nonneg_right his hs0.le
              have e : (i : ℝ) * Real.sin φ ^ 2 = (i * Real.sin φ) * Real.sin φ := by ring
              linarith
          _ = Real.exp (-(57 / 25 * Real.sin φ)) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      have hci : Real.cos φ ^ i ≤ Real.exp (-(57 / 25 * Real.sin φ)) :=
        (pow_le_pow_iff_left₀ hci0 (Real.exp_pos _).le two_ne_zero).mp hpow
      have hcore := exp_neg_le_band (Real.sin φ) hs0.le hs25
      have hcos1 : Real.cos (i * φ) ≤ 1 := Real.cos_le_one _
      have : Real.cos φ ^ i * Real.cos (i * φ) ≤ Real.cos φ ^ i :=
        mul_le_of_le_one_right hci0 hcos1
      linarith

/-- One step of the survival law: `e_{j+1} = e_j (K - j) D / (M + K - j)`. -/
lemma ec_succ_eq (K M j : ℕ) (hK : 1 ≤ K) (hj : j < K) :
    ec K M (j + 1) = ec K M j * (((K : ℝ) - j) * ((K + M) / K) / ((M : ℝ) + K - j)) := by
  unfold ec
  have hrec := rc_succ K M j hj
  have hnj : (0 : ℝ) < (M : ℝ) + K - j := by
    have : (j : ℝ) < K := by exact_mod_cast hj
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  set r0 := (K.choose j : ℝ) / ((M + K).choose j : ℝ)
  set r1 := (K.choose (j + 1) : ℝ) / ((M + K).choose (j + 1) : ℝ)
  have hr1 : r1 = ((K : ℝ) - j) * r0 / ((M : ℝ) + K - j) := by
    field_simp; linarith
  rw [hr1, pow_succ]
  field_simp

/-- The survival bound, exponential form: `e_j · exp(∑_{l<j} l M/(n (K - l))) ≥ 1` for `j ≤ K`
(each factor `1 - h_l` is at least `exp(-h_l/(1 - h_l))`). -/
lemma one_le_ec_mul_exp (K M : ℕ) (hK : 1 ≤ K) :
    ∀ j, j ≤ K → 1 ≤ ec K M j *
      Real.exp (∑ l ∈ range j, (l : ℝ) * M / (((K : ℝ) + M) * ((K : ℝ) - l))) := by
  intro j
  induction j with
  | zero => intro _; simp [ec_zero]
  | succ j ih =>
    intro hj
    have hjK : j < K := by omega
    have ih' := ih hjK.le
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hjK' : (j : ℝ) < K := by exact_mod_cast hjK
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hKj : (0 : ℝ) < (K : ℝ) - j := by linarith
    have hnj : (0 : ℝ) < (M : ℝ) + K - j := by linarith
    have hn : (0 : ℝ) < (K : ℝ) + M := by linarith
    set a := (j : ℝ) * M / (((K : ℝ) + M) * ((K : ℝ) - j)) with ha
    set r := ((K : ℝ) - j) * ((K + M) / K) / ((M : ℝ) + K - j) with hr
    have hr0 : 0 ≤ r := by positivity
    have hra : r * (1 + a) = 1 := by
      rw [hr, ha]; field_simp; ring
    have hexp : r * Real.exp a ≥ 1 := by
      have := Real.add_one_le_exp a
      nlinarith
    rw [ec_succ_eq K M j hK hjK, Finset.sum_range_succ, Real.exp_add]
    have he0 : 0 ≤ ec K M j := ec_nonneg K M j hK
    have hE0 : 0 < Real.exp (∑ l ∈ range j, (l : ℝ) * M / (((K : ℝ) + M) * ((K : ℝ) - l))) :=
      Real.exp_pos _
    have e : ec K M j * r * (Real.exp (∑ l ∈ range j, (l : ℝ) * M / (((K : ℝ) + M) * ((K : ℝ) - l)))
        * Real.exp a) = (ec K M j * Real.exp (∑ l ∈ range j, (l : ℝ) * M
          / (((K : ℝ) + M) * ((K : ℝ) - l)))) * (r * Real.exp a) := by ring
    rw [e]
    nlinarith

lemma sum_range_cast_mul_two (j : ℕ) : (∑ l ∈ range j, (l : ℝ)) * 2 = j * ((j : ℝ) - 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

/-- An index with `π j² ≤ 4K` is at most `K`. -/
lemma le_of_pi_sq_le (K j : ℕ) (h : Real.pi * (j : ℝ) ^ 2 ≤ 4 * K) : j ≤ K := by
  by_contra hc
  have hc' : (K : ℝ) + 1 ≤ j := by exact_mod_cast (not_le.mp hc)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hπ := Real.pi_gt_three
  nlinarith

/-- Survival: for `M ≤ K` and `π j² ≤ 4K`, the survival `e_j = P(J > j)` is at least `5/7`. -/
lemma five_sevenths_le_ec (K M j : ℕ) (hK : 1 ≤ K) (hMK : M ≤ K)
    (hj : Real.pi * (j : ℝ) ^ 2 ≤ 4 * K) : 5 / 7 ≤ ec K M j := by
  have hjK := le_of_pi_sq_le K j hj
  have h1 := one_le_ec_mul_exp K M hK j hjK
  set S := ∑ l ∈ range j, (l : ℝ) * M / (((K : ℝ) + M) * ((K : ℝ) - l)) with hS
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hMK' : (M : ℝ) ≤ K := by exact_mod_cast hMK
  have hjK' : (j : ℝ) ≤ K := by exact_mod_cast hjK
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd : (0 : ℝ) < (K : ℝ) - j + 1 := by linarith
  -- each term is at most `l / (2 (K - j + 1))`
  have hterm : ∀ l ∈ range j, (l : ℝ) * M / (((K : ℝ) + M) * ((K : ℝ) - l))
      ≤ (l : ℝ) / (2 * ((K : ℝ) - j + 1)) := by
    intro l hl
    have hlj : l + 1 ≤ j := Finset.mem_range.mp hl
    have hlj' : (l : ℝ) + 1 ≤ j := by exact_mod_cast hlj
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hKl : (K : ℝ) - j + 1 ≤ (K : ℝ) - l := by linarith
    have hn : (0 : ℝ) < (K : ℝ) + M := by linarith
    have hKl0 : (0 : ℝ) < (K : ℝ) - l := by linarith
    rw [div_le_div_iff₀ (mul_pos hn hKl0) (by linarith)]
    have h2 : (M : ℝ) * (2 * ((K : ℝ) - j + 1)) ≤ ((K : ℝ) + M) * ((K : ℝ) - l) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hl0]
  have hS1 : S ≤ (∑ l ∈ range j, (l : ℝ)) / (2 * ((K : ℝ) - j + 1)) := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum hterm
  have hgauss := sum_range_cast_mul_two j
  -- `3 j² + j ≤ 4K + 4` from `π j² ≤ 4K`
  have hπ := Real.pi_gt_d2
  have hjj : 3 * (j : ℝ) ^ 2 + j ≤ 4 * K + 4 := by
    have hj2 : (157 / 50 : ℝ) * j ^ 2 ≤ 4 * K := by nlinarith
    nlinarith [sq_nonneg ((j : ℝ) - 6)]
  have hS3 : S ≤ 1 / 3 := by
    refine hS1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- `exp(1/3) ≤ 7/5`
  have hexp3 : Real.exp (1 / 3) ≤ 7 / 5 := by
    have he := Real.exp_one_lt_d9
    have hc : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hcon
    have hlt : (7 / 5 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 :=
      pow_lt_pow_left₀ (not_le.mp hcon) (by norm_num) (by norm_num)
    rw [hc] at hlt
    norm_num at hlt he
    linarith
  have hES : Real.exp S ≤ 7 / 5 := (Real.exp_le_exp.mpr hS3).trans hexp3
  have he0 : 0 ≤ ec K M j := ec_nonneg K M j hK
  nlinarith

/-- Telescoping of the tail: with the indicator of `i ≥ j₀ + 1`,
`∑_{j<N} (e_j - e_{j+1}) [j₀ ≤ j] a + e_N a = e_{j₀} a` for `j₀ ≤ N`. -/
lemma tail_sum (e : ℕ → ℝ) (a : ℝ) (j₀ : ℕ) :
    ∀ N, j₀ ≤ N → ∑ j ∈ range N, (e j - e (j + 1)) * (if j₀ + 1 ≤ j + 1 then a else 0)
      + e N * a = e j₀ * a := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have : ∑ j ∈ range j₀, (e j - e (j + 1)) * (if j₀ + 1 ≤ j + 1 then a else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ (j₀ + 1 ≤ j + 1) := by have := Finset.mem_range.mp hj; omega
      rw [if_neg this, mul_zero]
    rw [this, zero_add]
  | succ N hN ih =>
    rw [Finset.sum_range_succ, if_pos (by omega)]
    linarith

/-- The far mode bound on the whole boundary circle, for every pair with `M ≤ K`:
the arc `|arg z| ≤ π/K` by RP, the arc `Re z ≤ 21/25` by PI, and the band between them by the
projection PJ with the weights `L i = (7/5) sin φ` for `i² φ ≥ 4` (lemma T) and the survival
`e_{j₀} ≥ 5/7` at `j₀ = ⌊√(4/φ)⌋` (lemma E, `π j₀² ≤ 4K` because `φ ≥ π/K`). -/
theorem one_le_norm_far (K M : ℕ) (hK : 1 ≤ K) (hMK : M ≤ K) (x : ℂ)
    (hx : Complex.normSq x = (((K : ℝ) + M) / K) * x.re) : 1 ≤ ‖1 + shiftedS M K x‖ := by
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  set z : ℂ := x / (D : ℂ) with hzdef
  have hq : 1 + shiftedS M K x = ∑ j ∈ range (K + 1), (ec K M j : ℂ) * z ^ j :=
    one_add_shiftedS_eq_ec K M hK x
  have hzc : Complex.normSq z = z.re := by
    have e1 : Complex.normSq z = Complex.normSq x / (D * D) := by
      rw [hzdef, Complex.normSq_div, Complex.normSq_ofReal]
    have e2 : z.re = x.re / D := by rw [hzdef, Complex.div_ofReal_re]
    rw [e1, e2, hx]; field_simp
  rw [hq]
  set P := ∑ j ∈ range (K + 1), (ec K M j : ℂ) * z ^ j with hP
  have he0 := ec_zero K M
  have he1 := ec_one K M hK
  have hN := ec_nonneg K M K hK
  have hmono : ∀ j < K, ec K M (j + 1) ≤ ec K M j := fun j hj => ec_succ_le K M j hK hj
  have hzn : ‖z‖ ^ 2 = z.re := by rw [← Complex.normSq_eq_norm_sq, hzc]
  have hz1 : ‖z‖ ≤ 1 := by
    have := Complex.re_le_norm z; nlinarith [norm_nonneg z]
  have hn2 : ‖1 - z‖ ^ 2 = 1 - z.re := by
    have hb : z.im ^ 2 = z.re - z.re ^ 2 := by
      rw [Complex.normSq_apply] at hzc; nlinarith [hzc]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [hb]
  have htel : ∑ j ∈ range K, (ec K M j - ec K M (j + 1)) = ec K M 0 - ec K M K :=
    Finset.sum_range_sub' _ K
  by_cases hb : z.re ≤ 21 / 25
  · -- the outer arc: the per-index bound
    have hne : z ≠ 1 := by intro h; rw [h] at hb; norm_num at hb
    refine one_le_norm_of_proj P z hne ?_
    have hs := sum_le_re_one_sub_mul (ec K M) he0 he1 K hK hN hmono z (fun _ => ‖1 - z‖)
      (fun i hi _ => norm_one_sub_le_of_index z hzc hb i hi)
    have e : ∑ j ∈ range K, (ec K M j - ec K M (j + 1)) * ‖1 - z‖ + ec K M K * ‖1 - z‖
        = ‖1 - z‖ := by
      rw [← Finset.sum_mul, htel, he0]; ring
    linarith
  · have hb' : 21 / 25 < z.re := not_le.mp hb
    have hz0 : z ≠ 0 := by intro h; rw [h] at hb'; norm_num at hb'
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hcos : Real.cos (arg z) = ‖z‖ := by
      have h1 : ‖z‖ * Real.cos (arg z) = ‖z‖ * ‖z‖ := by
        rw [Complex.norm_mul_cos_arg, ← hzn]; ring
      exact mul_left_cancel₀ hnz.ne' h1
    have hθ2 : |arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    by_cases hs : |arg z| ≤ Real.pi / K
    · -- the arc near `z = 1`: `Re P ≥ 1`
      have hre := one_le_re_of_im (ec K M) he0 K hN hmono z hzc
        (fun j hj => im_mul_im_pow_nonneg z K hK hs j hj)
      exact hre.trans (Complex.re_le_norm P)
    · -- the band: lemmas T and E
      have hs' : Real.pi / K < |arg z| := not_le.mp hs
      have hpiK : 0 < Real.pi / K := by positivity
      set φ := |arg z| with hφdef
      have hφ0 : 0 < φ := hpiK.trans hs'
      have hcosφ : Real.cos φ = ‖z‖ := by rw [hφdef, Real.cos_abs]; exact hcos
      have hsinφ : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      have hc2 : 21 / 25 ≤ Real.cos φ ^ 2 := by rw [hcosφ, hzn]; exact hb'.le
      have hne : z ≠ 1 := by
        intro h
        rw [hφdef, h, Complex.arg_one, abs_zero] at hs'
        linarith
      refine one_le_norm_of_proj P z hne ?_
      have hcosj : ∀ i : ℕ, Real.cos (i * φ) = Real.cos (i * arg z) := by
        intro i
        rw [hφdef]
        rcases abs_choice (arg z) with h' | h' <;> rw [h']
        rw [mul_neg, Real.cos_neg]
      -- the threshold index `j₀ = ⌊√(4/φ)⌋`
      set j₀ := ⌊Real.sqrt (4 / φ)⌋₊ with hj₀
      have hj₀a : (j₀ : ℝ) ≤ Real.sqrt (4 / φ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hj₀b : Real.sqrt (4 / φ) < j₀ + 1 := Nat.lt_floor_add_one _
      have hsq : Real.sqrt (4 / φ) ^ 2 = 4 / φ := Real.sq_sqrt (by positivity)
      have hj₀sq : (j₀ : ℝ) ^ 2 * φ ≤ 4 := by
        have : (j₀ : ℝ) ^ 2 ≤ 4 / φ := by
          rw [← hsq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hj₀a 2
        rwa [le_div_iff₀ hφ0] at this
      have hπj : Real.pi * (j₀ : ℝ) ^ 2 ≤ 4 * K := by
        have h1 : Real.pi < φ * K := by rwa [div_lt_iff₀ hK0] at hs'
        have hj2 : (0 : ℝ) ≤ (j₀ : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      have hj₀K : j₀ ≤ K := le_of_pi_sq_le K j₀ hπj
      have hE := five_sevenths_le_ec K M j₀ hK hMK hπj
      -- the weights
      have hL : ∀ i, 2 ≤ i → i ≤ K + 1 →
          (fun i : ℕ => if j₀ + 1 ≤ i then 7 / 5 * Real.sin φ else 0) i ≤ 1 - (z ^ i).re := by
        intro i _ _
        have hre : (z ^ i).re = Real.cos φ ^ i * Real.cos (i * φ) := by
          rw [re_pow_polar, hcosφ, hcosj]
        by_cases hi : j₀ + 1 ≤ i
        · simp only [if_pos hi]
          rw [hre]
          refine trig_band φ hφ0 hθ2.le hc2 i ?_
          have hi' : (j₀ : ℝ) + 1 ≤ i := by exact_mod_cast hi
          have h1 : Real.sqrt (4 / φ) < i := lt_of_lt_of_le hj₀b hi'
          have h2 : 4 / φ < (i : ℝ) ^ 2 := by
            rw [← hsq]; exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
          rw [div_lt_iff₀ hφ0] at h2
          linarith
        · simp only [if_neg hi]
          have : (z ^ i).re ≤ 1 :=
            (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz1)
          linarith
      have hsum := sum_le_re_one_sub_mul (ec K M) he0 he1 K hK hN hmono z _ hL
      have hlast : (if j₀ + 1 ≤ K + 1 then 7 / 5 * Real.sin φ else 0) = 7 / 5 * Real.sin φ :=
        if_pos (by omega)
      rw [hlast, tail_sum (ec K M) (7 / 5 * Real.sin φ) j₀ K hj₀K] at hsum
      have hsin2 : Real.sin φ ^ 2 = 1 - z.re := by
        rw [Real.sin_sq, hcosφ, hzn]
      have hle : ‖1 - z‖ ≤ Real.sin φ :=
        le_of_sq_le_sq' _ _ (norm_nonneg _) hsinφ (by rw [hn2, hsin2])
      have : Real.sin φ ≤ ec K M j₀ * (7 / 5 * Real.sin φ) := by nlinarith
      linarith

/-- The hard zone of `Far.lean` holds for every pair with `M ≤ K`. -/
theorem hardZone_far (K M : ℕ) (hK : 1 ≤ K) (hMK : M ≤ K) : HardZone K M :=
  fun x hx _ => one_le_norm_far K M hK hMK x hx

end DualMeanValueTwo
