import Mathlib

set_option autoImplicit false

/-!
# Levels of the one-dimensional unit well

For `t > 0` the operator `-d²/ds² - t 1_[0,1]` on the line has the negative eigenvalues
`-d_n(t)`, `d_n(t) = t - k_n²`, where `k_n` is the root of `k + 2 arcsin (k / √t) = n π` on
`[0, √t]`, for `n = 1, …, ⌈√t / π⌉`. This file defines the phase, the count, the root, the depth
and the triple level sum `B(g)` of the cube well, and proves the level law.

* `wellPhase_strictMono`, `continuous_wellPhase`: the phase is continuous and strictly increasing;
* `le_wellCount_iff`: `n ≤ ⌈√t / π⌉` iff `(n - 1) π < √t`, and `one_le_wellCount`;
* `wellRoot_eq`, `wellRoot_spec`: the root exists, is unique, and is `wellRoot t n`;
* `exists_root_iff_le_wellCount`: the exact condition for a level of positive depth;
* `wellRoot_mem_Ioo`, `wellDepth_pos`, `wellDepth_lt`: `(n - 1) π < k_n < n π`, `0 < d_n < t`;
* `wellRoot_param`: `√t = (n π - 2 arcsin u) / u` and `d_n = t (1 - u²)` for `u = k_n / √t`;
* `wellRoot_of_param`: the converse parametrisation;
* `wellGround`, `exists_wellGround`: `√t = 2 v / cos v`, `k_1 = 2 v`, `d_1 = t sin² v`;
* `wellDepth_one_le`: `d_1(t) ≤ t² / 4`;
* `cubeLevelSum_pos`: `0 < B(g)` for `g > 0`;
* `cubeLevelSum_eq_of_le`: `B(g) = d_1(d_1(d_1(g)))` for `0 < g ≤ π²`;
* `cubeLevelSum_le_of_le_two`: `B(g) ≤ g^(5/2) / (15 π²)` for `0 < g ≤ 2`.
-/

open Real Set

namespace LiebThirringSum

/-- The phase `k + 2 arcsin (k / √t)` of the unit well of depth `t`. -/
noncomputable def wellPhase (t k : ℝ) : ℝ := k + 2 * arcsin (k / √t)

/-- The number `⌈√t / π⌉` of bound states of the unit well of depth `t`. -/
noncomputable def wellCount (t : ℝ) : ℕ := ⌈√t / π⌉₊

/-- The root of `wellPhase t k = n π` on `[0, √t]`: the least `k` there with phase `≥ n π`. -/
noncomputable def wellRoot (t : ℝ) (n : ℕ) : ℝ :=
  sInf {k | k ∈ Icc 0 √t ∧ (n : ℝ) * π ≤ wellPhase t k}

/-- The depth `d_n(t) = t - k_n²` of the `n`-th level of the unit well. -/
noncomputable def wellDepth (t : ℝ) (n : ℕ) : ℝ := t - wellRoot t n ^ 2

/-- The triple level sum `B(g) = Σ_m Σ_l Σ_j d_j(d_l(d_m(g)))` of the cube well. -/
noncomputable def cubeLevelSum (g : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (wellCount g), ∑ l ∈ Finset.Icc 1 (wellCount (wellDepth g m)),
    ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth (wellDepth g m) l)),
      wellDepth (wellDepth (wellDepth g m) l) j

theorem continuous_wellPhase (t : ℝ) : Continuous (wellPhase t) :=
  continuous_id.add (continuous_const.mul (continuous_arcsin.comp (continuous_id.div_const _)))

theorem wellPhase_strictMono (t : ℝ) : StrictMono (wellPhase t) := by
  intro a b hab
  have h1 : a / √t ≤ b / √t := div_le_div_of_nonneg_right hab.le (sqrt_nonneg t)
  have h2 := monotone_arcsin h1
  unfold wellPhase
  linarith

theorem wellPhase_zero (t : ℝ) : wellPhase t 0 = 0 := by simp [wellPhase]

theorem wellPhase_sqrt {t : ℝ} (ht : 0 < t) : wellPhase t √t = √t + π := by
  have hs : √t ≠ 0 := (sqrt_pos.2 ht).ne'
  rw [wellPhase, div_self hs, arcsin_one]
  ring

/-- On `(0, √t)` the phase lies strictly between `k` and `k + π`. -/
theorem wellPhase_mem {t k : ℝ} (hk0 : 0 < k) (hkt : k < √t) :
    k < wellPhase t k ∧ wellPhase t k < k + π := by
  have hs : 0 < √t := hk0.trans hkt
  have h1 := arcsin_pos.2 (div_pos hk0 hs)
  have h2 := arcsin_lt_pi_div_two.2 ((div_lt_one hs).2 hkt)
  unfold wellPhase
  constructor <;> linarith

theorem le_wellCount_iff {t : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    n ≤ wellCount t ↔ ((n : ℝ) - 1) * π < √t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [wellCount, Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ pi_pos]
  push_cast
  rw [add_sub_cancel_right]

/-- Every well binds: `1 ≤ ⌈√t / π⌉` for `t > 0`. -/
theorem one_le_wellCount {t : ℝ} (ht : 0 < t) : 1 ≤ wellCount t := by
  rw [le_wellCount_iff le_rfl]
  simpa using sqrt_pos.2 ht

theorem exists_wellPhase_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : ∃ k ∈ Ioo 0 √t, wellPhase t k = n * π := by
  have hlt : ((n : ℝ) - 1) * π < √t := (le_wellCount_iff hn).1 hN
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : wellPhase t 0 < n * π := by
    rw [wellPhase_zero]; exact mul_pos (by linarith) pi_pos
  have h1 : (n : ℝ) * π < wellPhase t √t := by
    rw [wellPhase_sqrt ht]; linarith
  obtain ⟨k, hk, hkeq⟩ :=
    intermediate_value_Ioo (sqrt_nonneg t) (continuous_wellPhase t).continuousOn ⟨h0, h1⟩
  exact ⟨k, hk, hkeq⟩

/-- A root of the phase equation on `[0, √t]` is `wellRoot t n` (uniqueness). -/
theorem wellRoot_eq {t : ℝ} {n : ℕ} {k : ℝ} (hk : k ∈ Icc 0 √t)
    (hkeq : wellPhase t k = n * π) : wellRoot t n = k := by
  have hset : {x | x ∈ Icc 0 √t ∧ (n : ℝ) * π ≤ wellPhase t x} = Icc k √t := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨_, hxt⟩, hx⟩
      rw [← hkeq] at hx
      exact ⟨(wellPhase_strictMono t).le_iff_le.1 hx, hxt⟩
    · rintro ⟨hkx, hxt⟩
      refine ⟨⟨hk.1.trans hkx, hxt⟩, ?_⟩
      rw [← hkeq]
      exact (wellPhase_strictMono t).monotone hkx
  rw [wellRoot, hset, csInf_Icc hk.2]

/-- The root exists for `1 ≤ n ≤ ⌈√t / π⌉`: `wellRoot t n` solves the phase equation in
`(0, √t)`. -/
theorem wellRoot_spec {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    wellPhase t (wellRoot t n) = n * π ∧ wellRoot t n ∈ Ioo 0 √t := by
  obtain ⟨k, hk, hkeq⟩ := exists_wellPhase_eq ht hn hN
  rw [wellRoot_eq (Ioo_subset_Icc_self hk) hkeq]
  exact ⟨hkeq, hk⟩

/-- The exact condition: for `t > 0` and `n ≥ 1` a root in `[0, √t)` (a level of positive
depth) exists iff `n ≤ ⌈√t / π⌉`. -/
theorem exists_root_iff_le_wellCount {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (∃ k ∈ Ico 0 √t, wellPhase t k = n * π) ↔ n ≤ wellCount t := by
  constructor
  · rintro ⟨k, ⟨_, hkt⟩, hkeq⟩
    rw [le_wellCount_iff hn]
    have h := wellPhase_strictMono t hkt
    rw [hkeq, wellPhase_sqrt ht] at h
    linarith
  · intro hN
    obtain ⟨k, hk, hkeq⟩ := exists_wellPhase_eq ht hn hN
    exact ⟨k, Ioo_subset_Ico_self hk, hkeq⟩

theorem wellRoot_mem_Ioo {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    wellRoot t n ∈ Ioo (((n : ℝ) - 1) * π) (n * π) := by
  obtain ⟨heq, h0, h1⟩ := wellRoot_spec ht hn hN
  obtain ⟨hlo, hhi⟩ := wellPhase_mem h0 h1
  have he : ((n : ℝ) - 1) * π = n * π - π := by ring
  rw [he]
  constructor <;> linarith

theorem wellDepth_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    0 < wellDepth t n := by
  obtain ⟨_, h0, h1⟩ := wellRoot_spec ht hn hN
  have h := sq_lt_sq' (by linarith) h1
  rw [sq_sqrt ht.le] at h
  unfold wellDepth
  linarith

theorem wellDepth_lt {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    wellDepth t n < t := by
  obtain ⟨_, h0, _⟩ := wellRoot_spec ht hn hN
  have h : 0 < wellRoot t n ^ 2 := by positivity
  unfold wellDepth
  linarith

/-- The parametric form of a level: with `u = k_n / √t ∈ (0, 1)`,
`√t = (n π - 2 arcsin u) / u` and `d_n(t) = t (1 - u²)`. -/
theorem wellRoot_param {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    wellRoot t n / √t ∈ Ioo 0 1 ∧
      √t = (n * π - 2 * arcsin (wellRoot t n / √t)) / (wellRoot t n / √t) ∧
      wellDepth t n = t * (1 - (wellRoot t n / √t) ^ 2) := by
  obtain ⟨heq, h0, h1⟩ := wellRoot_spec ht hn hN
  have hs : 0 < √t := sqrt_pos.2 ht
  have hk : (n : ℝ) * π - 2 * arcsin (wellRoot t n / √t) = wellRoot t n := by
    rw [← heq, wellPhase]; ring
  refine ⟨⟨div_pos h0 hs, (div_lt_one hs).2 h1⟩, ?_, ?_⟩
  · rw [hk]
    field_simp
  · rw [wellDepth, div_pow, sq_sqrt ht.le]
    field_simp

/-- The converse parametrisation: for `u ∈ (0, 1)` with `2 arcsin u < n π` and
`t = ((n π - 2 arcsin u) / u)²`, the `n`-th root is `u √t`, the depth is `t (1 - u²)`, and the
level exists. -/
theorem wellRoot_of_param {n : ℕ} {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hlt : 2 * arcsin u < n * π) (ht : t = ((n * π - 2 * arcsin u) / u) ^ 2) :
    wellRoot t n = u * √t ∧ wellDepth t n = t * (1 - u ^ 2) ∧ 1 ≤ n ∧ n ≤ wellCount t := by
  have hspos : 0 < (n * π - 2 * arcsin u) / u := div_pos (by linarith) hu0
  have hsq : √t = (n * π - 2 * arcsin u) / u := by
    rw [ht, sqrt_sq hspos.le]
  have htpos : 0 < t := by rw [ht]; positivity
  have hphase : wellPhase t (u * √t) = n * π := by
    have hdiv : u * √t / √t = u := by
      field_simp
    rw [wellPhase, hdiv, hsq]
    field_simp
    ring
  have hroot : wellRoot t n = u * √t := by
    refine wellRoot_eq ⟨by positivity, ?_⟩ hphase
    nlinarith [sqrt_nonneg t]
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := arcsin_pos.2 hu0
      simp at hlt
      linarith
    · exact h
  refine ⟨hroot, ?_, hn, ?_⟩
  · rw [wellDepth, hroot, mul_pow, sq_sqrt htpos.le]
    ring
  · refine (exists_root_iff_le_wellCount htpos hn).1 ⟨u * √t, ⟨by positivity, ?_⟩, hphase⟩
    have hs : 0 < √t := sqrt_pos.2 htpos
    nlinarith

/-- The ground state in closed form: for `v ∈ (0, π/2)` and `t = (2 v / cos v)²`,
`k_1(t) = 2 v` and `d_1(t) = t sin² v = (2 v tan v)²`. -/
theorem wellGround {v : ℝ} (hv0 : 0 < v) (hv1 : v < π / 2) :
    wellRoot ((2 * v / cos v) ^ 2) 1 = 2 * v ∧
      wellDepth ((2 * v / cos v) ^ 2) 1 = (2 * v / cos v) ^ 2 * sin v ^ 2 := by
  have hc : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hc1 : cos v < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hv1.le hv0
  have harc : arcsin (cos v) = π / 2 - v := by
    rw [arcsin_eq_pi_div_two_sub_arccos, arccos_cos hv0.le (by linarith)]
  have hlt : 2 * arcsin (cos v) < ((1 : ℕ) : ℝ) * π := by
    rw [harc]; push_cast; linarith
  have ht : (2 * v / cos v) ^ 2 = ((((1 : ℕ) : ℝ) * π - 2 * arcsin (cos v)) / cos v) ^ 2 := by
    rw [harc]; push_cast; ring_nf
  obtain ⟨hroot, hdepth, _, _⟩ := wellRoot_of_param hc hc1 hlt ht
  have hsq : √((2 * v / cos v) ^ 2) = 2 * v / cos v := sqrt_sq (by positivity)
  refine ⟨?_, ?_⟩
  · rw [hroot, hsq]
    field_simp
  · rw [hdepth, ← sin_sq_add_cos_sq v]
    ring

/-- Every ground level is of this form: for `t > 0` there is `v ∈ (0, π/2)` with
`√t = 2 v / cos v`, `k_1(t) = 2 v` and `d_1(t) = t sin² v`. -/
theorem exists_wellGround {t : ℝ} (ht : 0 < t) :
    ∃ v ∈ Ioo 0 (π / 2), √t = 2 * v / cos v ∧ wellRoot t 1 = 2 * v ∧
      wellDepth t 1 = t * sin v ^ 2 := by
  have h1 : 1 ≤ wellCount t := one_le_wellCount ht
  obtain ⟨⟨hu0, hu1⟩, hsq, hdepth⟩ := wellRoot_param ht le_rfl h1
  obtain ⟨heq, _, _⟩ := wellRoot_spec ht le_rfl h1
  have hs : 0 < √t := sqrt_pos.2 ht
  have hcos : cos (arccos (wellRoot t 1 / √t)) = wellRoot t 1 / √t :=
    cos_arccos (by linarith) hu1.le
  have hk : wellRoot t 1 = 2 * arccos (wellRoot t 1 / √t) := by
    have h := heq
    rw [wellPhase, arcsin_eq_pi_div_two_sub_arccos] at h
    push_cast at h
    linarith
  refine ⟨arccos (wellRoot t 1 / √t), ⟨arccos_pos.2 hu1, arccos_lt_pi_div_two.2 hu0⟩,
    ?_, hk, ?_⟩
  · rw [hcos, ← hk]
    field_simp
  · rw [hdepth, sin_arccos, sq_sqrt (by nlinarith)]

/-- Weak coupling: `d_1(t) ≤ t² / 4` for every `t > 0`. -/
theorem wellDepth_one_le {t : ℝ} (ht : 0 < t) : wellDepth t 1 ≤ t ^ 2 / 4 := by
  obtain ⟨v, ⟨hv0, hv1⟩, hsq, _, hdepth⟩ := exists_wellGround ht
  have hc : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hsin0 : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv0.le (by linarith)
  have hsinv : sin v ≤ v := sin_le hv0.le
  have hcos1 : cos v ≤ 1 := cos_le_one v
  have hsc : sin v * cos v ≤ v := by nlinarith
  have hsc0 : 0 ≤ sin v * cos v := mul_nonneg hsin0 hc.le
  have hsc2 : (sin v * cos v) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hsc0 hsc 2
  have htt : t = 4 * v ^ 2 / cos v ^ 2 := by
    rw [← sq_sqrt ht.le, hsq]
    ring
  rw [hdepth, htt]
  have hc2 : 0 < cos v ^ 2 := by positivity
  have e : (4 * v ^ 2 / cos v ^ 2) ^ 2 / 4 - 4 * v ^ 2 / cos v ^ 2 * sin v ^ 2 =
      4 * v ^ 2 / (cos v ^ 2) ^ 2 * (v ^ 2 - (sin v * cos v) ^ 2) := by
    field_simp
  have hnn : 0 ≤ 4 * v ^ 2 / (cos v ^ 2) ^ 2 * (v ^ 2 - (sin v * cos v) ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

theorem sum_wellDepth_pos {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : ∀ d, 0 < d → 0 < f d) :
    0 < ∑ j ∈ Finset.Icc 1 (wellCount t), f (wellDepth t j) := by
  apply Finset.sum_pos
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact hf _ (wellDepth_pos ht hj.1 hj.2)
  · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, one_le_wellCount ht⟩⟩

/-- Non-degeneracy of the definitions: `B(g) > 0` for every `g > 0`. -/
theorem cubeLevelSum_pos {g : ℝ} (hg : 0 < g) : 0 < cubeLevelSum g :=
  sum_wellDepth_pos hg fun _ hd => sum_wellDepth_pos hd fun _ he =>
    sum_wellDepth_pos he fun _ hx => hx

theorem wellCount_eq_one {t : ℝ} (ht : 0 < t) (htp : t ≤ π ^ 2) : wellCount t = 1 := by
  refine le_antisymm ?_ (one_le_wellCount ht)
  rw [wellCount, Nat.ceil_le, Nat.cast_one, div_le_one pi_pos]
  calc √t ≤ √(π ^ 2) := sqrt_le_sqrt htp
    _ = π := sqrt_sq pi_pos.le

/-- For `0 < g ≤ π²` every level count is one and `B(g) = d_1(d_1(d_1(g)))`. -/
theorem cubeLevelSum_eq_of_le {g : ℝ} (hg : 0 < g) (hgp : g ≤ π ^ 2) :
    cubeLevelSum g = wellDepth (wellDepth (wellDepth g 1) 1) 1 := by
  have h1 : wellCount g = 1 := wellCount_eq_one hg hgp
  have hd1 : 0 < wellDepth g 1 := wellDepth_pos hg le_rfl h1.ge
  have hd1' : wellDepth g 1 < g := wellDepth_lt hg le_rfl h1.ge
  have h2 : wellCount (wellDepth g 1) = 1 := wellCount_eq_one hd1 (by linarith)
  have hd2 : 0 < wellDepth (wellDepth g 1) 1 := wellDepth_pos hd1 le_rfl h2.ge
  have hd2' : wellDepth (wellDepth g 1) 1 < wellDepth g 1 := wellDepth_lt hd1 le_rfl h2.ge
  have h3 : wellCount (wellDepth (wellDepth g 1) 1) = 1 := wellCount_eq_one hd2 (by linarith)
  rw [cubeLevelSum, h1, Finset.Icc_self, Finset.sum_singleton, h2, Finset.Icc_self,
    Finset.sum_singleton, h3, Finset.Icc_self, Finset.sum_singleton]

/-- The first range of the cube inequality: `B(g) ≤ g^(5/2) / (15 π²)` for `0 < g ≤ 2`. -/
theorem cubeLevelSum_le_of_le_two {g : ℝ} (hg : 0 < g) (hg2 : g ≤ 2) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hgp : g ≤ π ^ 2 := by nlinarith [pi_gt_three]
  rw [cubeLevelSum_eq_of_le hg hgp]
  have h1 : wellCount g = 1 := wellCount_eq_one hg hgp
  have hx0 : 0 < wellDepth g 1 := wellDepth_pos hg le_rfl h1.ge
  have hx1 : wellDepth g 1 ≤ g ^ 2 / 4 := wellDepth_one_le hg
  have hy0 : 0 < wellDepth (wellDepth g 1) 1 :=
    wellDepth_pos hx0 le_rfl (one_le_wellCount hx0)
  have hy1 : wellDepth (wellDepth g 1) 1 ≤ wellDepth g 1 ^ 2 / 4 := wellDepth_one_le hx0
  have hz1 : wellDepth (wellDepth (wellDepth g 1) 1) 1 ≤ wellDepth (wellDepth g 1) 1 ^ 2 / 4 :=
    wellDepth_one_le hy0
  have hxx : wellDepth g 1 ^ 2 ≤ (g ^ 2 / 4) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
  have hy2 : wellDepth (wellDepth g 1) 1 ≤ (g ^ 2 / 4) ^ 2 / 4 := by linarith
  have hyy : wellDepth (wellDepth g 1) 1 ^ 2 ≤ ((g ^ 2 / 4) ^ 2 / 4) ^ 2 :=
    pow_le_pow_left₀ hy0.le hy2 2
  have hB : wellDepth (wellDepth (wellDepth g 1) 1) 1 ≤ g ^ 8 / 16384 := by
    have he : ((g ^ 2 / 4) ^ 2 / 4) ^ 2 / 4 = g ^ 8 / 16384 := by ring
    linarith
  have hpow : g ^ ((5 : ℝ) / 2) = g ^ 2 * √g := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hg]
    norm_num
  rw [hpow]
  have hs0 : 0 < √g := sqrt_pos.2 hg
  have hsg : √g ^ 2 = g := sq_sqrt hg.le
  have hs2 : √g ≤ 3 / 2 := by nlinarith
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  rw [le_div_iff₀ (by positivity)]
  have hg8 : g ^ 8 = g ^ 2 * √g * √g ^ 11 := by
    rw [show g ^ 8 = g ^ 2 * (√g ^ 2) ^ 6 by rw [hsg]; ring]
    ring
  have h11 : √g ^ 11 ≤ (3 / 2) ^ 11 := pow_le_pow_left₀ hs0.le hs2 11
  have h150 : 15 * π ^ 2 ≤ 150 := by linarith
  have hprod : √g ^ 11 * (15 * π ^ 2) ≤ (3 / 2) ^ 11 * 150 :=
    mul_le_mul h11 h150 (by positivity) (by positivity)
  calc wellDepth (wellDepth (wellDepth g 1) 1) 1 * (15 * π ^ 2)
        ≤ g ^ 8 / 16384 * (15 * π ^ 2) := by gcongr
    _ = g ^ 2 * √g * (√g ^ 11 * (15 * π ^ 2) / 16384) := by rw [hg8]; ring
    _ ≤ g ^ 2 * √g * 1 := by
        gcongr
        rw [div_le_one (by norm_num)]
        linarith
    _ = g ^ 2 * √g := mul_one _

end LiebThirringSum
