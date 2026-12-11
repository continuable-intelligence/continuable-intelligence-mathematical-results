import Mathlib

set_option autoImplicit false

/-!
# One line of the family: real roots of `e u^n + a u^2 + b u + c`

The quadratic `a u^2 + b u + c` with `a ≠ 0`, `c > 0`
and positive discriminant changes sign twice at three fixed points (`quad_signs`); a small
perturbation `e u^n` keeps these signs (an open condition, so it holds eventually as `e → 0`),
and at a far point `±U` the term `e u^n` dominates (`far_point`, with `U` explicit in `e`).
Sign changes at increasing points give distinct roots by the intermediate value theorem
(`le_card_roots_of_signs`). The thresholds are the ones of the fixed points, so `line_count`
holds on a punctured neighbourhood of `0`; the finitely many lines are combined by
`Filter.eventually_all_finset`.
-/

namespace WilmshurstColumnTwo

open Polynomial Filter Topology

/-- The real polynomial `e X^n + a X^2 + b X + c` carried by one line. -/
noncomputable def linePoly (n : ℕ) (e a b c : ℝ) : ℝ[X] :=
  C e * X ^ n + C a * X ^ 2 + C b * X + C c

theorem eval_linePoly (n : ℕ) (e a b c u : ℝ) :
    (linePoly n e a b c).eval u = e * u ^ n + a * u ^ 2 + b * u + c := by
  simp [linePoly]

theorem eval_linePoly_zero (n : ℕ) (hn : n ≠ 0) (e a b c : ℝ) :
    (linePoly n e a b c).eval 0 = c := by
  rw [eval_linePoly]; simp [zero_pow hn]

theorem linePoly_ne_zero (n : ℕ) (hn : n ≠ 0) (e a b c : ℝ) (hc : c ≠ 0) :
    linePoly n e a b c ≠ 0 := by
  intro h
  have h0 := eval_linePoly_zero n hn e a b c
  rw [h, eval_zero] at h0
  exact hc h0.symm

/-- A sign change of a real polynomial between `x < y` gives a root in `(x, y)`. -/
theorem exists_root_of_mul_neg (f : ℝ[X]) {x y : ℝ} (hxy : x < y)
    (h : f.eval x * f.eval y < 0) : ∃ r ∈ Set.Ioo x y, f.eval r = 0 := by
  have hc : ContinuousOn (fun t => f.eval t) (Set.Icc x y) := f.continuous.continuousOn
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hxy.le hc ⟨hy, hx⟩
    exact ⟨r, hr, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hxy.le hc ⟨hx, hy⟩
    exact ⟨r, hr, hr0⟩

/-- `k` sign changes along `k + 1` increasing points give `k` distinct real roots. -/
theorem le_card_roots_of_signs (f : ℝ[X]) (hf : f ≠ 0) (k : ℕ) (x : Fin (k + 1) → ℝ)
    (hx : StrictMono x) (hs : ∀ i : Fin k, f.eval (x i.castSucc) * f.eval (x i.succ) < 0) :
    k ≤ f.roots.toFinset.card := by
  have hx' := Fin.strictMono_iff_lt_succ.mp hx
  have hr : ∀ i : Fin k, ∃ r, r ∈ Set.Ioo (x i.castSucc) (x i.succ) ∧ f.eval r = 0 := fun i =>
    let ⟨r, h1, h2⟩ := exists_root_of_mul_neg f (hx' i) (hs i)
    ⟨r, h1, h2⟩
  choose r hrI hr0 using hr
  have hrmono : StrictMono r := by
    intro i j hij
    have h1 : x i.succ ≤ x j.castSucc := hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact lt_of_lt_of_le (hrI i).2 (le_trans h1 (hrI j).1.le)
  have hsub : Finset.univ.map ⟨r, hrmono.injective⟩ ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
    rw [Multiset.mem_toFinset, mem_roots hf]
    exact hr0 i
  have := Finset.card_le_card hsub
  simpa using this

theorem mul_neg_of_signs {s u w : ℝ} (h1 : 0 < s * u) (h2 : s * w < 0) : u * w < 0 := by
  by_contra h
  push Not at h
  have : 0 ≤ (s * u) * (s * w) := by
    have : (s * u) * (s * w) = s ^ 2 * (u * w) := by ring
    rw [this]; positivity
  nlinarith [mul_neg_of_pos_of_neg h1 h2]

theorem mul_pos_of_signs {s u w : ℝ} (h1 : 0 < s * u) (h2 : 0 < s * w) : 0 < u * w := by
  by_contra h
  push Not at h
  have : (s * u) * (s * w) ≤ 0 := by
    have : (s * u) * (s * w) = s ^ 2 * (u * w) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h
  nlinarith [mul_pos h1 h2]

/-- Three fixed points where the quadratic `a u^2 + b u + c` changes sign twice, weighted by `a`. -/
theorem quad_signs (a b c : ℝ) (ha : a ≠ 0) (hc : 0 < c) (hD : 4 * a * c < b ^ 2) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      0 < a * (a * x₁ ^ 2 + b * x₁ + c) ∧ a * (a * x₂ ^ 2 + b * x₂ + c) < 0 ∧
      0 < a * (a * x₃ ^ 2 + b * x₃ + c) := by
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · -- `a < 0`: the points `-T, 0, T`
    set T : ℝ := (|b| + c + 1) / (-a) + 1 with hT
    have hT1 : 1 ≤ T := by
      have : 0 ≤ (|b| + c + 1) / (-a) := div_nonneg (by positivity) (by linarith)
      linarith
    have hTa : |b| + c + 1 ≤ -a * T := by
      have h1 : (|b| + c + 1) / (-a) ≤ T := by linarith
      have := (div_le_iff₀ (by linarith : (0:ℝ) < -a)).mp h1
      linarith
    have hb1 := le_abs_self b
    have hb2 := neg_abs_le b
    have hQ1 : a * T ^ 2 + b * T + c < 0 := by nlinarith
    have hQ2 : a * (-T) ^ 2 + b * (-T) + c < 0 := by nlinarith
    refine ⟨-T, 0, T, by linarith, by linarith, ?_, ?_, ?_⟩
    · exact mul_pos_of_neg_of_neg ha' hQ2
    · have h0 : a * 0 ^ 2 + b * 0 + c = c := by ring
      rw [h0]; exact mul_neg_of_neg_of_pos ha' hc
    · exact mul_pos_of_neg_of_neg ha' hQ1
  · -- `a > 0`: the points `0, v, 2v` with the vertex `v = -b / (2a)`
    have hb : b ≠ 0 := by
      intro hb; rw [hb] at hD; nlinarith
    set v : ℝ := -b / (2 * a) with hv
    have hv0 : v ≠ 0 := by
      rw [hv]; exact div_ne_zero (neg_ne_zero.mpr hb) (by positivity)
    have hva : 2 * a * v = -b := by rw [hv]; field_simp
    have hQv : a * v ^ 2 + b * v + c < 0 := by
      have : 4 * a * (a * v ^ 2 + b * v + c) = 4 * a * c - b ^ 2 := by
        have : b = -(2 * a * v) := by linarith
        rw [this]; ring
      nlinarith
    have hQ2v : a * (2 * v) ^ 2 + b * (2 * v) + c = c := by
      have : b = -(2 * a * v) := by linarith
      rw [this]; ring
    have hQ0 : a * 0 ^ 2 + b * 0 + c = c := by ring
    rcases lt_or_gt_of_ne hv0 with hvn | hvp
    · refine ⟨2 * v, v, 0, by linarith, hvn, ?_, ?_, ?_⟩
      · rw [hQ2v]; positivity
      · exact mul_neg_of_pos_of_neg ha' hQv
      · rw [hQ0]; positivity
    · refine ⟨0, v, 2 * v, hvp, by linarith, ?_, ?_, ?_⟩
      · rw [hQ0]; positivity
      · exact mul_neg_of_pos_of_neg ha' hQv
      · rw [hQ2v]; positivity

/-- A far point: for `e ≠ 0` the term `e u^n` dominates the quadratic at `±U`. -/
theorem far_point (n : ℕ) (hn : 3 ≤ n) (a b c e M : ℝ) (he : e ≠ 0) :
    ∃ U : ℝ, M < U ∧ 0 < e * (e * U ^ n + a * U ^ 2 + b * U + c) ∧
      0 < e * (e * (-U) ^ n + a * (-U) ^ 2 + b * (-U) + c) * (-1) ^ n := by
  set K : ℝ := |a| + |b| + |c| with hK
  have hK0 : 0 ≤ K := by positivity
  have hae : 0 < |e| := abs_pos.mpr he
  set U : ℝ := |M| + K / |e| + 1 with hU
  have hKe : 0 ≤ K / |e| := div_nonneg hK0 hae.le
  have hU1 : 1 ≤ U := by have := abs_nonneg M; linarith
  have hMU : M < U := by have := le_abs_self M; linarith
  have hUe : K < |e| * U := by
    have h1 : K / |e| < U := by have := abs_nonneg M; linarith
    have := (div_lt_iff₀ hae).mp h1
    linarith
  have hUn : U ^ 3 ≤ U ^ n := pow_le_pow_right₀ hU1 hn
  have hU0 : 0 < U := by linarith
  -- `|a (sU)^2 + b (sU) + c| ≤ K U^2 < |e| U^n` for `s = ±1`
  have hdom : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      |a * (s * U) ^ 2 + b * (s * U) + c| < |e| * U ^ n := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc |a * (s * U) ^ 2 + b * (s * U) + c|
        ≤ |a * (s * U) ^ 2| + |b * (s * U)| + |c| := abs_add_three _ _ _
      _ = |a| * U ^ 2 + |b| * U + |c| := by
          rw [abs_mul, abs_mul, abs_mul, mul_pow, hs2, one_mul, habs, one_mul,
            abs_of_pos hU0, abs_of_nonneg (sq_nonneg U)]
      _ ≤ K * U ^ 2 := by
          have h1 : |b| * U ≤ |b| * U ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg b); nlinarith
          have h2 : |c| ≤ |c| * U ^ 2 := by
            have : 1 ≤ U ^ 2 := by nlinarith
            nlinarith [abs_nonneg c]
          rw [hK]; nlinarith
      _ < |e| * U * U ^ 2 := by
          apply mul_lt_mul_of_pos_right hUe; positivity
      _ = |e| * U ^ 3 := by ring
      _ ≤ |e| * U ^ n := mul_le_mul_of_nonneg_left hUn hae.le
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      0 < e * (e * s ^ n * U ^ n + (a * (s * U) ^ 2 + b * (s * U) + c)) * s ^ n := by
    intro s hs
    have hsn : (s ^ n) ^ 2 = 1 := by
      rcases hs with rfl | rfl
      · simp
      · rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h := hdom s hs
    set Q := a * (s * U) ^ 2 + b * (s * U) + c
    have hexp : e * (e * s ^ n * U ^ n + Q) * s ^ n = e ^ 2 * U ^ n + e * Q * s ^ n := by
      have : e * (e * s ^ n * U ^ n + Q) * s ^ n =
          e ^ 2 * (s ^ n) ^ 2 * U ^ n + e * Q * s ^ n := by ring
      rw [this, hsn, mul_one]
    rw [hexp]
    have hsabs : |s ^ n| = 1 := by
      rw [abs_pow]; rcases hs with rfl | rfl <;> norm_num
    have hbound : |e * Q * s ^ n| < e ^ 2 * U ^ n := by
      rw [abs_mul, abs_mul, hsabs, mul_one]
      calc |e| * |Q| < |e| * (|e| * U ^ n) := mul_lt_mul_of_pos_left h hae
        _ = e ^ 2 * U ^ n := by rw [← mul_assoc, ← sq, sq_abs]
    have := neg_abs_le (e * Q * s ^ n)
    linarith
  refine ⟨U, hMU, ?_, ?_⟩
  · have h := key 1 (Or.inl rfl)
    have e1 : e * (e * 1 ^ n * U ^ n + (a * (1 * U) ^ 2 + b * (1 * U) + c)) * 1 ^ n =
        e * (e * U ^ n + a * U ^ 2 + b * U + c) := by ring
    rwa [e1] at h
  · have h := key (-1) (Or.inr rfl)
    have e1 : e * (e * (-1) ^ n * U ^ n + (a * (-1 * U) ^ 2 + b * (-1 * U) + c)) * (-1) ^ n =
        e * (e * (-U) ^ n + a * (-U) ^ 2 + b * (-U) + c) * (-1) ^ n := by
      rw [neg_pow U n]; ring
    rwa [e1] at h

theorem strictMono_vec3 {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    StrictMono ![x₁, x₂, x₃] :=
  Fin.strictMono_iff_lt_succ.mpr (by simp [Fin.forall_fin_two, h12, h23])

theorem strictMono_vec4 {x₁ x₂ x₃ x₄ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    StrictMono ![x₁, x₂, x₃, x₄] :=
  Fin.strictMono_iff_lt_succ.mpr (by simp [Fin.forall_fin_succ, h12, h23, h34])

theorem strictMono_vec5 {x₁ x₂ x₃ x₄ x₅ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (h45 : x₄ < x₅) : StrictMono ![x₁, x₂, x₃, x₄, x₅] :=
  Fin.strictMono_iff_lt_succ.mpr (by simp [Fin.forall_fin_succ, h12, h23, h34, h45])

/-- Root count on one line (nodes L2 and L3 of the route): for every small nonzero `ε` the
polynomial `ε σ u^n + a u^2 + b u + c` has two real roots near those of the quadratic, a third
one far out when `n` is odd, and two far ones when `n` is even and `ε σ a < 0`. -/
theorem line_count (n : ℕ) (hn : 3 ≤ n) (a b c σ : ℝ) (ha : a ≠ 0) (hc : 0 < c)
    (hD : 4 * a * c < b ^ 2) (hσ : σ ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      2 ≤ (linePoly n (ε * σ) a b c).roots.toFinset.card ∧
      (Odd n → 3 ≤ (linePoly n (ε * σ) a b c).roots.toFinset.card) ∧
      (Even n → ε * σ * a < 0 → 4 ≤ (linePoly n (ε * σ) a b c).roots.toFinset.card) := by
  obtain ⟨x₁, x₂, x₃, h12, h23, s1, s2, s3⟩ := quad_signs a b c ha hc hD
  have hcont : ∀ x : ℝ, Continuous (fun ε : ℝ => a * (ε * σ * x ^ n + a * x ^ 2 + b * x + c)) :=
    fun x => by fun_prop
  have pos_ev : ∀ x : ℝ, 0 < a * (a * x ^ 2 + b * x + c) →
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < a * (ε * σ * x ^ n + a * x ^ 2 + b * x + c) := by
    intro x hx
    apply nhdsWithin_le_nhds
    exact ((hcont x).tendsto 0).eventually_const_lt (by simpa using hx)
  have neg_ev : ∀ x : ℝ, a * (a * x ^ 2 + b * x + c) < 0 →
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ), a * (ε * σ * x ^ n + a * x ^ 2 + b * x + c) < 0 := by
    intro x hx
    apply nhdsWithin_le_nhds
    exact ((hcont x).tendsto 0).eventually_lt_const (by simpa using hx)
  filter_upwards [pos_ev x₁ s1, neg_ev x₂ s2, pos_ev x₃ s3, self_mem_nhdsWithin]
    with ε g1 g2 g3 hε
  have hε0 : ε ≠ 0 := hε
  set e := ε * σ with he_def
  have he : e ≠ 0 := mul_ne_zero hε0 hσ
  set f := linePoly n e a b c with hf_def
  have hf : f ≠ 0 := linePoly_ne_zero n (by omega) e a b c hc.ne'
  have ev : ∀ u, f.eval u = e * u ^ n + a * u ^ 2 + b * u + c := fun u => eval_linePoly n e a b c u
  rw [← ev] at g1 g2 g3
  obtain ⟨U, hMU, f1, f2⟩ := far_point n hn a b c e (|x₁| + |x₃|) he
  rw [← ev] at f1
  rw [← ev] at f2
  have hU1 : -U < x₁ := by
    have := neg_abs_le x₁; have := abs_nonneg x₃; linarith
  have hU3 : x₃ < U := by
    have := le_abs_self x₃; have := abs_nonneg x₁; linarith
  have c12 : f.eval x₁ * f.eval x₂ < 0 := mul_neg_of_signs g1 g2
  have c23 : f.eval x₂ * f.eval x₃ < 0 := by
    rw [mul_comm]; exact mul_neg_of_signs g3 g2
  have two : 2 ≤ f.roots.toFinset.card := by
    refine le_card_roots_of_signs f hf 2 ![x₁, x₂, x₃] (strictMono_vec3 h12 h23) ?_
    intro i; fin_cases i
    · simpa using c12
    · simpa using c23
  refine ⟨two, ?_, ?_⟩
  · intro hodd
    have hneg1 : ((-1 : ℝ)) ^ n = -1 := hodd.neg_one_pow
    rw [hneg1] at f2
    rcases lt_or_gt_of_ne (mul_ne_zero he ha) with hea | hea
    · -- the far root on the positive side
      have gU : a * f.eval U < 0 := by
        have := mul_neg_of_signs f1 hea; linarith [mul_comm (f.eval U) a]
      have c3U : f.eval x₃ * f.eval U < 0 := mul_neg_of_signs g3 gU
      refine le_card_roots_of_signs f hf 3 ![x₁, x₂, x₃, U] (strictMono_vec4 h12 h23 hU3) ?_
      intro i; fin_cases i
      · simpa using c12
      · simpa using c23
      · simpa using c3U
    · -- the far root on the negative side
      have hm : e * f.eval (-U) < 0 := by linarith
      have gU : a * f.eval (-U) < 0 := mul_neg_of_signs hea hm
      have cU1 : f.eval (-U) * f.eval x₁ < 0 := by
        rw [mul_comm]; exact mul_neg_of_signs g1 gU
      refine le_card_roots_of_signs f hf 3 ![-U, x₁, x₂, x₃] (strictMono_vec4 hU1 h12 h23) ?_
      intro i; fin_cases i
      · simpa using cU1
      · simpa using c12
      · simpa using c23
  · intro hev hea
    have hpos1 : ((-1 : ℝ)) ^ n = 1 := hev.neg_one_pow
    rw [hpos1, mul_one] at f2
    have gU : a * f.eval U < 0 := by
      have := mul_neg_of_signs f1 hea; linarith [mul_comm (f.eval U) a]
    have gU' : a * f.eval (-U) < 0 := by
      have := mul_neg_of_signs f2 hea; linarith [mul_comm (f.eval (-U)) a]
    have c3U : f.eval x₃ * f.eval U < 0 := mul_neg_of_signs g3 gU
    have cU1 : f.eval (-U) * f.eval x₁ < 0 := by
      rw [mul_comm]; exact mul_neg_of_signs g1 gU'
    refine le_card_roots_of_signs f hf 4 ![-U, x₁, x₂, x₃, U]
      (strictMono_vec5 hU1 h12 h23 hU3) ?_
    intro i; fin_cases i
    · simpa using cU1
    · simpa using c12
    · simpa using c23
    · simpa using c3U

end WilmshurstColumnTwo
