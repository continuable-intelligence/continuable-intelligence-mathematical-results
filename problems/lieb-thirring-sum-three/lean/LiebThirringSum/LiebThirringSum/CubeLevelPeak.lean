import LiebThirringSum.CubeLevelLarge

set_option autoImplicit false

/-!
# The cube level sum in the middle range: exact peak ratios of the remainder weights

The remainder weights of the level laws at exponents one, three halves and two are
`ω(k) = K π k κ^(n+1) / (κ + 2)`, `κ = √(t - k²)`, with `(K, n) = (2, 0), (3, 1), (4, 2)`. With
`k = s √t` and `κ = q √t` the ratio `ω / (8 √t^(n+1)) = (K π / 8) s q^(n+1) h(q √t)`, where
`h(z) = z / (z + 2)` is increasing, so the ratio is nondecreasing in the depth: a bound on the
quarter circle `s² + q² = 1` at the radius `U` holds at every depth `t` with `√t ≤ U`
(`levelWeight_le_of_arc`), and the arc bound reduces to one polynomial inequality in `q` on
`[0, 1]` (`arc_of_sq_le`).

The three layers of `B(g)` are summed with level laws carrying remainder constants `c₁, c_{3/2}, c₂`
on `(0, g]` (`cubeLevelSum_le_sub_of_laws`):

  `B(g) ≤ g^(5/2)/(15π²) - A g² + C g √g + D g + E √g`,

with `A = 5/(64π) - 1/(6π²)` and `C, D, E` the chain coefficients `cubeChainC`, `cubeChainD`,
`cubeChainE`. The exact peak ratios at the depths `169`, `(4899/500)²` and `(4627/500)²` give
three ranges on which `C g √g + D g + E √g ≤ A g²`, each threshold the largest root of the cubic
`A x³ - C x² - D x - E` rounded up, so `B(g) ≤ g^(5/2)/(15π²)` for every `g ≥ (1142/125)²`.

* `levelWeight_le_of_arc`, `arc_of_sq_le`: the peak ratio law;
* `sum_wellDepth_le_of_arc`, `sum_rpow_wellDepth_le_of_arc`, `sum_sq_wellDepth_le_of_arc`;
* `sum_sum_wellDepth_le_of_laws`, `cubeLevelSum_le_sub_of_laws`, `cubeLevelSum_le_of_arcs`;
* `cubeChainA_ge`, `cubeChainC_le`, `cubeChainD_le`, `cubeChainE_le`, `quartic_le_of_taylor`;
* `cubeLevelSum_le_of_mem_Icc_9798`, `cubeLevelSum_le_of_mem_Icc_9254`,
  `cubeLevelSum_le_of_mem_Icc_9136`, `cubeLevelSum_le_of_ge_9136`.
-/

open Real Set

namespace LiebThirringSum

theorem pi_gt_d4_div : (31415 / 10000 : ℝ) < π := by
  have h := pi_gt_d4
  norm_num at h ⊢
  linarith

theorem pi_lt_d4_div : π < (31416 / 10000 : ℝ) := by
  have h := pi_lt_d4
  norm_num at h ⊢
  linarith

/-- The weight `K π k κ^(n+1) / (κ + 2)`, `κ = √(t - k²)`, at a depth `t` with `√t ≤ U` is at most
`8 c √t^(n+1)` whenever `U q (K π s q^n - 8 c) ≤ 16 c` on the quarter circle `s² + q² = 1`. -/
theorem levelWeight_le_of_arc {K U c t k : ℝ} (n : ℕ) (hc : 0 ≤ c) (ht : 0 < t) (hU : √t ≤ U)
    (harc : ∀ s q : ℝ, 0 ≤ s → 0 ≤ q → s ^ 2 + q ^ 2 = 1 →
      U * q * (K * π * s * q ^ n - 8 * c) ≤ 16 * c)
    (hk : k ∈ Icc 0 √t) :
    K * π * k * √(t - k ^ 2) ^ (n + 1) / (√(t - k ^ 2) + 2) ≤ 8 * c * √t ^ (n + 1) := by
  have hu : 0 < √t := sqrt_pos.2 ht
  have hkt : k ^ 2 ≤ t := by
    have h := mul_le_mul hk.2 hk.2 hk.1 hu.le
    rw [mul_self_sqrt ht.le] at h
    nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(t - k ^ 2) := ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 ≤ κ := hκ ▸ sqrt_nonneg _
  have hκsq : κ ^ 2 = t - k ^ 2 := by rw [hκ, sq_sqrt (by linarith)]
  obtain ⟨u, hu'⟩ : ∃ u, u = √t := ⟨_, rfl⟩
  rw [← hu'] at hU hu ⊢
  have hut : u ^ 2 = t := by rw [hu', sq_sqrt ht.le]
  obtain ⟨s, hs⟩ : ∃ s, s = k / u := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = κ / u := ⟨_, rfl⟩
  have hks : k = s * u := by rw [hs]; field_simp
  have hκq : κ = q * u := by rw [hq]; field_simp
  have hs0 : 0 ≤ s := hs ▸ div_nonneg hk.1 hu.le
  have hq0 : 0 ≤ q := hq ▸ div_nonneg hκ0 hu.le
  have hsq : s ^ 2 + q ^ 2 = 1 := by
    rw [hs, hq, div_pow, div_pow, hκsq, hut]
    field_simp
    ring
  have key := harc s q hs0 hq0 hsq
  have hX : u * q * (K * π * s * q ^ n - 8 * c) ≤ 16 * c := by
    rcases le_or_gt (q * (K * π * s * q ^ n - 8 * c)) 0 with h | h
    · have h' : u * (q * (K * π * s * q ^ n - 8 * c)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hu.le h
      nlinarith
    · have h' : u * (q * (K * π * s * q ^ n - 8 * c)) ≤
          U * (q * (K * π * s * q ^ n - 8 * c)) :=
        mul_le_mul_of_nonneg_right hU h.le
      nlinarith
  rw [div_le_iff₀ (by positivity), hks, hκq]
  have hpow : 0 ≤ u ^ (n + 1) := by positivity
  have hid : K * π * (s * u) * (q * u) ^ (n + 1) - 8 * c * u ^ (n + 1) * (q * u + 2) =
      u ^ (n + 1) * (u * q * (K * π * s * q ^ n - 8 * c) - 16 * c) := by ring
  have hneg : u ^ (n + 1) * (u * q * (K * π * s * q ^ n - 8 * c) - 16 * c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpow (by linarith)
  linarith

/-- The arc bound of `levelWeight_le_of_arc` from one polynomial inequality on `[0, 1]`, for any
`p ≥ π`. -/
theorem arc_of_sq_le {K U c p : ℝ} (n : ℕ) (hK : 0 ≤ K) (hU : 0 ≤ U) (hc : 0 ≤ c) (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      K ^ 2 * p ^ 2 * U ^ 2 * q ^ (2 * n + 2) * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    ∀ s q : ℝ, 0 ≤ s → 0 ≤ q → s ^ 2 + q ^ 2 = 1 →
      U * q * (K * π * s * q ^ n - 8 * c) ≤ 16 * c := by
  intro s q hs hq hsq
  have hq1 : q ≤ 1 := by nlinarith
  have h1q : 0 ≤ 1 - q ^ 2 := by nlinarith
  have hR : 0 ≤ 16 * c + 8 * c * U * q := by positivity
  have hL : 0 ≤ K * π * U * s * q ^ (n + 1) := by have := pi_pos; positivity
  have hπ2 : π ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ pi_pos.le hp 2
  have hs2 : s ^ 2 = 1 - q ^ 2 := by linarith
  have e1 : (K * π * U * s * q ^ (n + 1)) ^ 2 =
      K ^ 2 * π ^ 2 * U ^ 2 * q ^ (2 * n + 2) * (1 - q ^ 2) := by
    rw [← hs2]
    ring
  have hm : 0 ≤ K ^ 2 * U ^ 2 * q ^ (2 * n + 2) * (1 - q ^ 2) := by
    have := pow_nonneg hq (2 * n + 2)
    positivity
  have hsq' : (K * π * U * s * q ^ (n + 1)) ^ 2 ≤ (16 * c + 8 * c * U * q) ^ 2 := by
    rw [e1]
    calc _ ≤ K ^ 2 * p ^ 2 * U ^ 2 * q ^ (2 * n + 2) * (1 - q ^ 2) := by nlinarith
      _ ≤ _ := hpoly q hq hq1
  have hLR : K * π * U * s * q ^ (n + 1) ≤ 16 * c + 8 * c * U * q := by nlinarith
  have hid : U * q * (K * π * s * q ^ n - 8 * c) =
      K * π * U * s * q ^ (n + 1) - 8 * c * U * q := by
    ring
  linarith

/-- The level law at exponent one with the remainder constant `c` of an arc certificate. -/
theorem sum_wellDepth_le_of_arc {t U c p : ℝ} (ht : 0 < t) (hU : √t ≤ U) (hc : 0 ≤ c)
    (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      2 ^ 2 * p ^ 2 * U ^ 2 * q ^ 2 * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n - 2 / (3 * π) * (t * √t)| ≤ c * √t := by
  have hU0 : 0 ≤ U := (sqrt_nonneg t).trans hU
  obtain ⟨c0, hc0, -, hR, -⟩ := abs_sum_wellDepth_sub_le ht
  have harc := arc_of_sq_le (K := 2) 0 (by norm_num) hU0 hc hp
    (fun q h0 h1 => by simpa using hpoly q h0 h1)
  have hw := levelWeight_le_of_arc 0 hc ht hU harc ⟨hc0.1.le, hc0.2.le⟩
  simp only [zero_add, pow_one] at hw
  have he : wellOmega t c0 = 2 * π * c0 * √(t - c0 ^ 2) / (√(t - c0 ^ 2) + 2) := rfl
  linarith

/-- The level law at exponent three halves with the remainder constant `c` of an arc
certificate. -/
theorem sum_rpow_wellDepth_le_of_arc {t U c p : ℝ} (ht : 0 < t) (hU : √t ≤ U) (hc : 0 ≤ c)
    (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      3 ^ 2 * p ^ 2 * U ^ 2 * q ^ 4 * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) -
        (3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t))| ≤ c * t := by
  have hU0 : 0 ≤ U := (sqrt_nonneg t).trans hU
  obtain ⟨c0, hc0, -, hR, -⟩ := abs_sum_rpow_wellDepth_sub_le ht
  have harc := arc_of_sq_le (K := 3) 1 (by norm_num) hU0 hc hp
    (fun q h0 h1 => by simpa using hpoly q h0 h1)
  have hw := levelWeight_le_of_arc 1 hc ht hU harc ⟨hc0.1.le, hc0.2.le⟩
  simp only [Nat.reduceAdd] at hw
  rw [sq_sqrt ht.le] at hw
  have he : wellOmegaThreeHalves t c0 =
      3 * π * c0 * √(t - c0 ^ 2) ^ 2 / (√(t - c0 ^ 2) + 2) := rfl
  linarith

/-- The level law at exponent two with the remainder constant `c` of an arc certificate. -/
theorem sum_sq_wellDepth_le_of_arc {t U c p : ℝ} (ht : 0 < t) (hU : √t ≤ U) (hc : 0 ≤ c)
    (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      4 ^ 2 * p ^ 2 * U ^ 2 * q ^ 6 * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ 2 -
        (8 / (15 * π) * (t ^ 2 * √t) - t ^ 2 / 8)| ≤ c * (t * √t) := by
  have hU0 : 0 ≤ U := (sqrt_nonneg t).trans hU
  obtain ⟨c0, hc0, -, hR, -⟩ := abs_sum_sq_wellDepth_sub_le ht
  have harc := arc_of_sq_le (K := 4) 2 (by norm_num) hU0 hc hp
    (fun q h0 h1 => by simpa using hpoly q h0 h1)
  have hw := levelWeight_le_of_arc 2 hc ht hU harc ⟨hc0.1.le, hc0.2.le⟩
  simp only [Nat.reduceAdd] at hw
  have h3 : √t ^ 3 = t * √t := by rw [pow_succ, sq_sqrt ht.le]
  rw [h3] at hw
  have he : wellOmegaSq t c0 = 4 * π * c0 * √(t - c0 ^ 2) ^ 3 / (√(t - c0 ^ 2) + 2) := rfl
  linarith

/-- The coefficient of `g √g` in the chain bound with the remainder constants `c₁, c_{3/2}, c₂`. -/
noncomputable def cubeChainC (c1 c32 c2 : ℝ) : ℝ :=
  c2 / (8 * π) + 2 / (3 * π) * (4 / (3 * π) - 1 / 2) ^ 2 +
    2 / (3 * π) * (2 / (3 * π) * c32 + c1 / 4)

/-- The coefficient of `g` in the chain bound, with the lower constant `c_{3/2}` of the outer
layer. -/
noncomputable def cubeChainD (c1 c32 : ℝ) : ℝ :=
  -(2 / (3 * π) * (4 / (3 * π) - 1 / 2)) * c32 + c1 / 4 * (2 / π - 1 / 2 + π / 16)

/-- The coefficient of `√g` in the chain bound. -/
noncomputable def cubeChainE (c1 c32 : ℝ) : ℝ :=
  (2 / (3 * π) * c32 + c1 / 4) * c1 + c1 * (2 / π - 1 / 2 + π / 16) ^ 2

/-- The two inner layers with level laws of remainder constants `c₁` (on `(0, u]`) and
`c_{3/2}` (at `u`). -/
theorem sum_sum_wellDepth_le_of_laws {u c1 c32 : ℝ} (hu : 0 < u) (hc1 : 0 ≤ c1)
    (h1 : ∀ t, 0 < t → t ≤ u → ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ≤
      2 / (3 * π) * (t * √t) + c1 * √t)
    (h32 : ∑ l ∈ Finset.Icc 1 (wellCount u), wellDepth u l ^ (3 / 2 : ℝ) ≤
      3 / 16 * u ^ 2 + (4 / (3 * π) - 1 / 2) * (u * √u) + c32 * u) :
    ∑ l ∈ Finset.Icc 1 (wellCount u), ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth u l)),
        wellDepth (wellDepth u l) j ≤
      1 / (8 * π) * u ^ 2 + 2 / (3 * π) * (4 / (3 * π) - 1 / 2) * (u * √u) +
        (2 / (3 * π) * c32 + c1 / 4) * u + c1 * (2 / π - 1 / 2 + π / 16) * √u := by
  have hπ : 0 < π := pi_pos
  have hinner : ∀ l ∈ Finset.Icc 1 (wellCount u),
      ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth u l)), wellDepth (wellDepth u l) j ≤
        2 / (3 * π) * wellDepth u l ^ (3 / 2 : ℝ) + c1 * √(wellDepth u l) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hd := wellDepth_pos hu hl.1 hl.2
    have hdu := wellDepth_lt hu hl.1 hl.2
    rw [rpow_three_halves_eq_mul_sqrt hd]
    exact h1 _ hd hdu.le
  have h12 := (abs_le.1 (abs_sum_sqrt_wellDepth_sub_le hu)).2
  calc _ ≤ ∑ l ∈ Finset.Icc 1 (wellCount u),
          (2 / (3 * π) * wellDepth u l ^ (3 / 2 : ℝ) + c1 * √(wellDepth u l)) :=
        Finset.sum_le_sum hinner
    _ = 2 / (3 * π) * ∑ l ∈ Finset.Icc 1 (wellCount u), wellDepth u l ^ (3 / 2 : ℝ) +
          c1 * ∑ l ∈ Finset.Icc 1 (wellCount u), √(wellDepth u l) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 / (3 * π) * (3 / 16 * u ^ 2 + (4 / (3 * π) - 1 / 2) * (u * √u) + c32 * u) +
          c1 * (u / 4 + (2 / π - 1 / 2) * √u + π * √u / 16) :=
        add_le_add (mul_le_mul_of_nonneg_left h32 (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) hc1)
    _ = _ := by ring

/-- The three layers with level laws of remainder constants `c₁, c_{3/2}` on `(0, g]`, the lower
constant `c_{3/2}'` and `c₂` at `g`:
`B(g) ≤ g^(5/2)/(15π²) - A g² + C g √g + D g + E √g`. -/
theorem cubeLevelSum_le_sub_of_laws {g c1 c32 c32l c2 : ℝ} (hg : 0 < g) (hc1 : 0 ≤ c1)
    (hc32 : 0 ≤ c32)
    (h1 : ∀ t, 0 < t → t ≤ g → ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ≤
      2 / (3 * π) * (t * √t) + c1 * √t)
    (h32 : ∀ t, 0 < t → t ≤ g →
      ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) ≤
        3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t) + c32 * t)
    (h32l : 3 / 16 * g ^ 2 + (4 / (3 * π) - 1 / 2) * (g * √g) - c32l * g ≤
      ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m ^ (3 / 2 : ℝ))
    (h2 : ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m ^ 2 ≤
      8 / (15 * π) * (g ^ 2 * √g) - g ^ 2 / 8 + c2 * (g * √g)) :
    cubeLevelSum g ≤ g ^ 2 * √g / (15 * π ^ 2) - (5 / (64 * π) - 1 / (6 * π ^ 2)) * g ^ 2 +
      cubeChainC c1 c32 c2 * (g * √g) + cubeChainD c1 c32l * g + cubeChainE c1 c32 * √g := by
  have hπ : 0 < π := pi_pos
  have hπ0 : π ≠ 0 := hπ.ne'
  have hπ3 : 3 < π := pi_gt_three
  have hmid : ∀ m ∈ Finset.Icc 1 (wellCount g),
      ∑ l ∈ Finset.Icc 1 (wellCount (wellDepth g m)),
          ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth (wellDepth g m) l)),
            wellDepth (wellDepth (wellDepth g m) l) j ≤
        1 / (8 * π) * wellDepth g m ^ 2 +
          2 / (3 * π) * (4 / (3 * π) - 1 / 2) * (wellDepth g m * √(wellDepth g m)) +
          (2 / (3 * π) * c32 + c1 / 4) * wellDepth g m +
          c1 * (2 / π - 1 / 2 + π / 16) * √(wellDepth g m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hd := wellDepth_pos hg hm.1 hm.2
    have hdg := (wellDepth_lt hg hm.1 hm.2).le
    exact sum_sum_wellDepth_le_of_laws hd hc1 (fun t ht htu => h1 t ht (htu.trans hdg))
      (h32 _ hd hdg)
  have h1g := h1 g hg le_rfl
  have h12 := (abs_le.1 (abs_sum_sqrt_wellDepth_sub_le hg)).2
  have hS : ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m ^ (3 / 2 : ℝ) =
      ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m * √(wellDepth g m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    exact rpow_three_halves_eq_mul_sqrt (wellDepth_pos hg hm.1 hm.2)
  rw [hS] at h32l
  have ha : 2 / (3 * π) * (4 / (3 * π) - 1 / 2) ≤ 0 := by
    have he : 2 / (3 * π) * (4 / (3 * π) - 1 / 2) = (8 - 3 * π) / (9 * π ^ 2) := by
      field_simp
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hy : 0 ≤ 2 / π - 1 / 2 + π / 16 := by
    have h : (1 : ℝ) / 2 ≤ 2 / π := by
      rw [le_div_iff₀ hπ]
      linarith [pi_le_four]
    linarith [div_pos hπ (by norm_num : (0 : ℝ) < 16)]
  have ha1 : 0 ≤ 2 / (3 * π) * c32 + c1 / 4 := by positivity
  have hb : 0 ≤ c1 * (2 / π - 1 / 2 + π / 16) := mul_nonneg hc1 hy
  calc cubeLevelSum g ≤ ∑ m ∈ Finset.Icc 1 (wellCount g),
        (1 / (8 * π) * wellDepth g m ^ 2 +
          2 / (3 * π) * (4 / (3 * π) - 1 / 2) * (wellDepth g m * √(wellDepth g m)) +
          (2 / (3 * π) * c32 + c1 / 4) * wellDepth g m +
          c1 * (2 / π - 1 / 2 + π / 16) * √(wellDepth g m)) := by
        unfold cubeLevelSum
        exact Finset.sum_le_sum hmid
    _ = 1 / (8 * π) * ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m ^ 2 +
          2 / (3 * π) * (4 / (3 * π) - 1 / 2) *
            ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m * √(wellDepth g m) +
          (2 / (3 * π) * c32 + c1 / 4) * ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m +
          c1 * (2 / π - 1 / 2 + π / 16) *
            ∑ m ∈ Finset.Icc 1 (wellCount g), √(wellDepth g m) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 1 / (8 * π) * (8 / (15 * π) * (g ^ 2 * √g) - g ^ 2 / 8 + c2 * (g * √g)) +
          2 / (3 * π) * (4 / (3 * π) - 1 / 2) *
            (3 / 16 * g ^ 2 + (4 / (3 * π) - 1 / 2) * (g * √g) - c32l * g) +
          (2 / (3 * π) * c32 + c1 / 4) * (2 / (3 * π) * (g * √g) + c1 * √g) +
          c1 * (2 / π - 1 / 2 + π / 16) * (g / 4 + (2 / π - 1 / 2) * √g + π * √g / 16) :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonpos_left h32l ha))
          (mul_le_mul_of_nonneg_left h1g ha1))
          (mul_le_mul_of_nonneg_left (by linarith) hb)
    _ = _ := by
        unfold cubeChainC cubeChainD cubeChainE
        field_simp
        ring

/-- The cube level bound at `g` from arc certificates at a radius `U ≥ √g` and the domination of the
lower-order terms. -/
theorem cubeLevelSum_le_of_arcs {g U c1 c32 c2 p : ℝ} (hg : 0 < g) (hgU : √g ≤ U)
    (hc1 : 0 ≤ c1) (hc32 : 0 ≤ c32) (hc2 : 0 ≤ c2) (hp : π ≤ p)
    (hq1 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      2 ^ 2 * p ^ 2 * U ^ 2 * q ^ 2 * (1 - q ^ 2) ≤ (16 * c1 + 8 * c1 * U * q) ^ 2)
    (hq32 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      3 ^ 2 * p ^ 2 * U ^ 2 * q ^ 4 * (1 - q ^ 2) ≤ (16 * c32 + 8 * c32 * U * q) ^ 2)
    (hq2 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      4 ^ 2 * p ^ 2 * U ^ 2 * q ^ 6 * (1 - q ^ 2) ≤ (16 * c2 + 8 * c2 * U * q) ^ 2)
    (hcub : cubeChainC c1 c32 c2 * (g * √g) + cubeChainD c1 c32 * g + cubeChainE c1 c32 * √g ≤
      (5 / (64 * π) - 1 / (6 * π ^ 2)) * g ^ 2) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hle : ∀ t, 0 < t → t ≤ g → √t ≤ U := fun t _ htg => (sqrt_le_sqrt htg).trans hgU
  have h1 : ∀ t, 0 < t → t ≤ g → ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ≤
      2 / (3 * π) * (t * √t) + c1 * √t := by
    intro t ht htg
    have h := (abs_le.1 (sum_wellDepth_le_of_arc ht (hle t ht htg) hc1 hp hq1)).2
    linarith
  have h32 : ∀ t, 0 < t → t ≤ g →
      ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) ≤
        3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t) + c32 * t := by
    intro t ht htg
    have h := (abs_le.1 (sum_rpow_wellDepth_le_of_arc ht (hle t ht htg) hc32 hp hq32)).2
    linarith
  have h32l := (abs_le.1 (sum_rpow_wellDepth_le_of_arc hg hgU hc32 hp hq32)).1
  have h2 := (abs_le.1 (sum_sq_wellDepth_le_of_arc hg hgU hc2 hp hq2)).2
  have h := cubeLevelSum_le_sub_of_laws (c32l := c32) (c2 := c2) hg hc1 hc32 h1 h32
    (by linarith) (by linarith)
  have hpow : g ^ ((5 : ℝ) / 2) = g ^ 2 * √g := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hg]
    norm_num
  rw [hpow]
  linarith

theorem cubeChainA_ge : (399 / 50000 : ℝ) ≤ 5 / (64 * π) - 1 / (6 * π ^ 2) := by
  have hπ : 0 < π := pi_pos
  have hl := pi_gt_d4_div
  have hu := pi_lt_d4_div
  have hπ2u : π ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hπ.le hu.le 2
  have he : 5 / (64 * π) - 1 / (6 * π ^ 2) = (30 * π - 64) / (384 * π ^ 2) := by
    field_simp
    ring
  rw [he, le_div_iff₀ (by positivity)]
  nlinarith

theorem cubeChainC_le {c1 c32 c2 : ℝ} (hc1 : 0 ≤ c1) (hc32 : 0 ≤ c32) (hc2 : 0 ≤ c2) :
    cubeChainC c1 c32 c2 ≤ c2 / (8 * (31415 / 10000)) +
      (3 * (31416 / 10000) - 8) ^ 2 / (54 * (31415 / 10000) ^ 3) +
      4 * c32 / (9 * (31415 / 10000) ^ 2) + c1 / (6 * (31415 / 10000)) := by
  have hπ : 0 < π := pi_pos
  have hl := pi_gt_d4_div
  have hu := pi_lt_d4_div
  have he : cubeChainC c1 c32 c2 = c2 / (8 * π) + (3 * π - 8) ^ 2 / (54 * π ^ 3) +
      4 * c32 / (9 * π ^ 2) + c1 / (6 * π) := by
    unfold cubeChainC
    field_simp
    ring
  rw [he]
  have hle : (31415 / 10000 : ℝ) ≤ π := hl.le
  have h1 : c2 / (8 * π) ≤ c2 / (8 * (31415 / 10000)) :=
    div_le_div_of_nonneg_left hc2 (by norm_num) (by linarith)
  have h2 : (3 * π - 8) ^ 2 / (54 * π ^ 3) ≤
      (3 * (31416 / 10000) - 8) ^ 2 / (54 * (31415 / 10000) ^ 3) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)
      (by gcongr)
  have h3 : 4 * c32 / (9 * π ^ 2) ≤ 4 * c32 / (9 * (31415 / 10000) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by gcongr)
  have h4 : c1 / (6 * π) ≤ c1 / (6 * (31415 / 10000)) :=
    div_le_div_of_nonneg_left hc1 (by norm_num) (by linarith)
  linarith

theorem wellChainY_le : 2 / π - 1 / 2 + π / 16 ≤
    2 / (31415 / 10000 : ℝ) - 1 / 2 + 31416 / 10000 / 16 := by
  have hl := pi_gt_d4_div
  have hu := pi_lt_d4_div
  have h : 2 / π ≤ 2 / (31415 / 10000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl.le
  linarith

theorem wellChainY_nonneg : 0 ≤ 2 / π - 1 / 2 + π / 16 := by
  have hπ : 0 < π := pi_pos
  have h : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ hπ]
    linarith [pi_le_four]
  linarith [div_pos hπ (by norm_num : (0 : ℝ) < 16)]

theorem cubeChainD_le {c1 c32 : ℝ} (hc1 : 0 ≤ c1) (hc32 : 0 ≤ c32) :
    cubeChainD c1 c32 ≤ (3 * (31416 / 10000) - 8) * c32 / (9 * (31415 / 10000) ^ 2) +
      c1 / 4 * (2 / (31415 / 10000) - 1 / 2 + 31416 / 10000 / 16) := by
  have hπ : 0 < π := pi_pos
  have hl := pi_gt_d4_div
  have hu := pi_lt_d4_div
  have he : cubeChainD c1 c32 = (3 * π - 8) * c32 / (9 * π ^ 2) +
      c1 / 4 * (2 / π - 1 / 2 + π / 16) := by
    unfold cubeChainD
    field_simp
    ring
  rw [he]
  have hle : (31415 / 10000 : ℝ) ≤ π := hl.le
  have h1 : (3 * π - 8) * c32 / (9 * π ^ 2) ≤
      (3 * (31416 / 10000) - 8) * c32 / (9 * (31415 / 10000) ^ 2) :=
    div_le_div₀ (mul_nonneg (by norm_num) hc32) (mul_le_mul_of_nonneg_right (by linarith) hc32)
      (by norm_num) (by gcongr)
  have h2 := mul_le_mul_of_nonneg_left wellChainY_le (by positivity : 0 ≤ c1 / 4)
  linarith

theorem cubeChainE_le {c1 c32 : ℝ} (hc1 : 0 ≤ c1) (hc32 : 0 ≤ c32) :
    cubeChainE c1 c32 ≤ (2 / (3 * (31415 / 10000)) * c32 + c1 / 4) * c1 +
      c1 * (2 / (31415 / 10000) - 1 / 2 + 31416 / 10000 / 16) ^ 2 := by
  have hπ : 0 < π := pi_pos
  have hl := pi_gt_d4_div
  have h1 : 2 / (3 * π) * c32 + c1 / 4 ≤ 2 / (3 * (31415 / 10000)) * c32 + c1 / 4 := by
    have h : 2 / (3 * π) ≤ 2 / (3 * (31415 / 10000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h' := mul_le_mul_of_nonneg_right h hc32
    linarith
  have h2 : (2 / π - 1 / 2 + π / 16) ^ 2 ≤
      (2 / (31415 / 10000 : ℝ) - 1 / 2 + 31416 / 10000 / 16) ^ 2 :=
    pow_le_pow_left₀ wellChainY_nonneg wellChainY_le 2
  unfold cubeChainE
  have h3 := mul_le_mul_of_nonneg_right h1 hc1
  have h4 := mul_le_mul_of_nonneg_left h2 hc1
  linarith

/-- `C x³ + D x² + E x ≤ A x⁴` for every `x ≥ x₁` from bounds `a ≤ A`, `C ≤ c`, `D ≤ d`, `E ≤ e`
and the nonnegative Taylor coefficients of `a x³ - c x² - d x - e` at `x₁`. -/
theorem quartic_le_of_taylor {A C D E a c d e x x1 : ℝ} (hA : a ≤ A) (hC : C ≤ c) (hD : D ≤ d)
    (hE : E ≤ e) (hx1 : 0 ≤ x1) (hx : x1 ≤ x) (h0 : 0 ≤ a) (h1 : 0 ≤ 3 * a * x1 - c)
    (h2 : 0 ≤ 3 * a * x1 ^ 2 - 2 * c * x1 - d) (h3 : 0 ≤ a * x1 ^ 3 - c * x1 ^ 2 - d * x1 - e) :
    C * (x ^ 2 * x) + D * x ^ 2 + E * x ≤ A * (x ^ 2) ^ 2 := by
  have hx0 : 0 ≤ x := hx1.trans hx
  have hy : 0 ≤ x - x1 := by linarith
  have hid : a * (x ^ 2) ^ 2 - (c * (x ^ 2 * x) + d * x ^ 2 + e * x) =
      x * (a * (x - x1) ^ 3 + (3 * a * x1 - c) * (x - x1) ^ 2 +
        (3 * a * x1 ^ 2 - 2 * c * x1 - d) * (x - x1) + (a * x1 ^ 3 - c * x1 ^ 2 - d * x1 - e)) := by
    ring
  have hpos : 0 ≤ x * (a * (x - x1) ^ 3 + (3 * a * x1 - c) * (x - x1) ^ 2 +
      (3 * a * x1 ^ 2 - 2 * c * x1 - d) * (x - x1) + (a * x1 ^ 3 - c * x1 ^ 2 - d * x1 - e)) :=
    mul_nonneg hx0 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0 (pow_nonneg hy 3))
      (mul_nonneg h1 (pow_nonneg hy 2))) (mul_nonneg h2 hy)) h3)
  have hx3 : 0 ≤ x ^ 2 * x := by positivity
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hx4 : 0 ≤ (x ^ 2) ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_right hC hx3
  have k2 := mul_le_mul_of_nonneg_right hD hx2
  have k3 := mul_le_mul_of_nonneg_right hE hx0
  have k4 := mul_le_mul_of_nonneg_right hA hx4
  linarith

/-- The range `[9.798², 169]`, with the exact peak ratios at depth `169` (`U = 13`). -/
theorem cubeLevelSum_le_of_mem_Icc_9798 {g : ℝ} (hg1 : (4899 / 500 : ℝ) ^ 2 ≤ g)
    (hg2 : g ≤ 169) : cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hx1 : (4899 / 500 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg1
    rwa [sqrt_sq (by norm_num)] at h
  have hgU : √g ≤ 13 := by
    have h := sqrt_le_sqrt hg2
    rwa [show (169 : ℝ) = 13 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h
  refine cubeLevelSum_le_of_arcs (c1 := 52269 / 100000) (c32 := 6069 / 12500)
    (c2 := 2037 / 4000) hg hgU (by norm_num) (by norm_num) (by norm_num) pi_lt_d4_div.le
    ?_ ?_ ?_ ?_
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 14077 / 31250)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 734733 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 41329 / 50000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 6)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 5)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 5) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 6) (pow_nonneg h1q 0))]
  · have h := quartic_le_of_taylor cubeChainA_ge
      ((cubeChainC_le (c1 := 52269 / 100000) (c32 := 6069 / 12500) (c2 := 2037 / 4000)
        (by norm_num) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (17767751 / 250000000 : ℝ)))
      ((cubeChainD_le (c1 := 52269 / 100000) (c32 := 6069 / 12500)
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (51300777 / 1000000000 : ℝ)))
      ((cubeChainE_le (c1 := 52269 / 100000) (c32 := 6069 / 12500)
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (90056209 / 500000000 : ℝ)))
      (by norm_num) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [sq_sqrt hg.le] at h

/-- The range `[9.254², 9.798²]`, with the exact peak ratios at depth `9.798²`. -/
theorem cubeLevelSum_le_of_mem_Icc_9254 {g : ℝ} (hg1 : (4627 / 500 : ℝ) ^ 2 ≤ g)
    (hg2 : g ≤ (4899 / 500 : ℝ) ^ 2) : cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hx1 : (4627 / 500 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg1
    rwa [sqrt_sq (by norm_num)] at h
  have hgU : √g ≤ 4899 / 500 := by
    have h := sqrt_le_sqrt hg2
    rwa [sqrt_sq (by norm_num)] at h
  refine cubeLevelSum_le_of_arcs (c1 := 48343 / 100000) (c32 := 1149 / 2500)
    (c2 := 12111 / 25000) hg hgU (by norm_num) (by norm_num) (by norm_num) pi_lt_d4_div.le
    ?_ ?_ ?_ ?_
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 479507 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 740771 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 829013 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 6)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 5)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 5) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 6) (pow_nonneg h1q 0))]
  · have h := quartic_le_of_taylor cubeChainA_ge
      ((cubeChainC_le (c1 := 48343 / 100000) (c32 := 1149 / 2500) (c2 := 12111 / 25000)
        (by norm_num) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (66833659 / 1000000000 : ℝ)))
      ((cubeChainD_le (c1 := 48343 / 100000) (c32 := 1149 / 2500) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (47616707 / 1000000000 : ℝ)))
      ((cubeChainE_le (c1 := 48343 / 100000) (c32 := 1149 / 2500) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (31835983 / 200000000 : ℝ)))
      (by norm_num) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [sq_sqrt hg.le] at h

/-- The range `[9.136², 9.254²]`, with the exact peak ratios at depth `9.254²`. -/
theorem cubeLevelSum_le_of_mem_Icc_9136 {g : ℝ} (hg1 : (1142 / 125 : ℝ) ^ 2 ≤ g)
    (hg2 : g ≤ (4627 / 500 : ℝ) ^ 2) : cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hx1 : (1142 / 125 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg1
    rwa [sqrt_sq (by norm_num)] at h
  have hgU : √g ≤ 4627 / 500 := by
    have h := sqrt_le_sqrt hg2
    rwa [sqrt_sq (by norm_num)] at h
  refine cubeLevelSum_le_of_arcs (c1 := 47513 / 100000) (c32 := 9077 / 20000)
    (c2 := 2993 / 6250) hg hgU (by norm_num) (by norm_num) (by norm_num) pi_lt_d4_div.le
    ?_ ?_ ?_ ?_
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 485313 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 742069 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 207387 / 250000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 6)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 5)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 5) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 6) (pow_nonneg h1q 0))]
  · have h := quartic_le_of_taylor cubeChainA_ge
      ((cubeChainC_le (c1 := 47513 / 100000) (c32 := 9077 / 20000) (c2 := 2993 / 6250)
        (by norm_num) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (32956569 / 500000000 : ℝ)))
      ((cubeChainD_le (c1 := 47513 / 100000) (c32 := 9077 / 20000)
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (23416759 / 500000000 : ℝ)))
      ((cubeChainE_le (c1 := 47513 / 100000) (c32 := 9077 / 20000)
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (77440649 / 500000000 : ℝ)))
      (by norm_num) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [sq_sqrt hg.le] at h

/-- The cube level bound for every `g ≥ (1142/125)² = 83.466496`: `B(g) ≤ g^(5/2)/(15π²)`. -/
theorem cubeLevelSum_le_of_ge_9136 {g : ℝ} (hg : (1142 / 125 : ℝ) ^ 2 ≤ g) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  rcases le_or_gt g ((4627 / 500 : ℝ) ^ 2) with h1 | h1
  · exact cubeLevelSum_le_of_mem_Icc_9136 hg h1
  rcases le_or_gt g ((4899 / 500 : ℝ) ^ 2) with h2 | h2
  · exact cubeLevelSum_le_of_mem_Icc_9254 h1.le h2
  rcases le_or_gt g 169 with h3 | h3
  · exact cubeLevelSum_le_of_mem_Icc_9798 h2.le h3
  · exact cubeLevelSum_le_of_ge h3.le

end LiebThirringSum
