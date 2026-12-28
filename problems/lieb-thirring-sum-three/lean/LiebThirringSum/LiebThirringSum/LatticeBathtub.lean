import Mathlib

/-!
# The bathtub over a lattice of momenta

For occupations `0 ≤ x_k ≤ c` of the momenta `h k`, `k ∈ ℤ`, with total `∑ x_k = m`, the kinetic
sum satisfies `∑ (h k)² x_k ≥ (h²/12) (m³/c² - m)`. Equality holds when `x = c` on a symmetric
block of `2p + 1` consecutive momenta, so the term `-(h²/12) m` is the exact price of the lattice
against the bathtub over the line.

* `cubicPrimitive_sub`: the cubic `R² t - t³/3` over `[a, b]`;
* `clampedPrimitive_mono`: the cubic at the clamp of `t` to `[-R, R]` is monotone;
* `excess_mono`: the clamped cubic minus the cubic is monotone;
* `cell_le`: `max (R² - 1/12 - k²) 0 ≤ F(k + 1/2) - F(k - 1/2)` for the clamped cubic `F`;
* `cell_sum_le`: `∑_{|k| ≤ K} max (R² - 1/12 - k²) 0 ≤ 4R³/3` for `R ≤ K`;
* `lattice_bathtub`.
-/

open Finset

namespace LiebThirringSum

/-- The cubic `R² t - t³/3`, a primitive of `R² - t²`. -/
noncomputable def cubicPrimitive (R t : ℝ) : ℝ := R ^ 2 * t - t ^ 3 / 3

/-- The cubic at the clamp of `t` to `[-R, R]`, a primitive of `max (R² - t²) 0`. -/
noncomputable def clampedPrimitive (R t : ℝ) : ℝ := cubicPrimitive R (max (-R) (min t R))

/-- The increment of the cubic over `[a, b]`. -/
theorem cubicPrimitive_sub (R a b : ℝ) :
    cubicPrimitive R b - cubicPrimitive R a = (b - a) * (R ^ 2 - (a ^ 2 + a * b + b ^ 2) / 3) := by
  unfold cubicPrimitive
  ring

/-- The cubic decreases on `[R, ∞)`. -/
theorem cubicPrimitive_anti_right {R a b : ℝ} (hR : 0 ≤ R) (ha : R ≤ a) (hab : a ≤ b) :
    cubicPrimitive R b ≤ cubicPrimitive R a := by
  have h := cubicPrimitive_sub R a b
  have h1 : R ^ 2 ≤ a ^ 2 := by nlinarith
  have h2 : R ^ 2 ≤ a * b := by nlinarith [mul_nonneg hR (by linarith : (0 : ℝ) ≤ a + b - 2 * R)]
  have h3 : R ^ 2 ≤ b ^ 2 := by nlinarith
  have h4 : (b - a) * (R ^ 2 - (a ^ 2 + a * b + b ^ 2) / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- The cubic decreases on `(-∞, -R]`. -/
theorem cubicPrimitive_anti_left {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) (hb : b ≤ -R) :
    cubicPrimitive R b ≤ cubicPrimitive R a := by
  have h := cubicPrimitive_sub R a b
  have h1 : R ^ 2 ≤ a ^ 2 := by nlinarith
  have h2 : R ^ 2 ≤ a * b := by
    nlinarith [mul_nonneg hR (by linarith : (0 : ℝ) ≤ -a - b - 2 * R)]
  have h3 : R ^ 2 ≤ b ^ 2 := by nlinarith
  have h4 : (b - a) * (R ^ 2 - (a ^ 2 + a * b + b ^ 2) / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- The cubic increases on `[-R, R]`. -/
theorem cubicPrimitive_mono_mid {R s t : ℝ} (hs : -R ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    cubicPrimitive R s ≤ cubicPrimitive R t := by
  have h := cubicPrimitive_sub R s t
  have h1 : s ^ 2 ≤ R ^ 2 := by nlinarith
  have h2 : s * t ≤ R ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ R - s) (by linarith : (0 : ℝ) ≤ R + t),
      mul_nonneg (by linarith : (0 : ℝ) ≤ R + s) (by linarith : (0 : ℝ) ≤ R - t)]
  have h3 : t ^ 2 ≤ R ^ 2 := by nlinarith
  have h4 : 0 ≤ (t - s) * (R ^ 2 - (s ^ 2 + s * t + t ^ 2) / 3) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- The clamp of `t ≤ -R` to `[-R, R]` is `-R`. -/
theorem clamp_of_le_neg {R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ -R) : max (-R) (min t R) = -R := by
  rw [min_eq_left (by linarith), max_eq_left ht]

/-- The clamp of `t ≥ R` to `[-R, R]` is `R`. -/
theorem clamp_of_ge {R t : ℝ} (hR : 0 ≤ R) (ht : R ≤ t) : max (-R) (min t R) = R := by
  rw [min_eq_right ht, max_eq_right (by linarith)]

/-- The clamp of `t ∈ [-R, R]` to `[-R, R]` is `t`. -/
theorem clamp_of_mem {R t : ℝ} (h1 : -R ≤ t) (h2 : t ≤ R) : max (-R) (min t R) = t := by
  rw [min_eq_left h2, max_eq_right h1]

/-- The clamped cubic is monotone. -/
theorem clampedPrimitive_mono {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) :
    clampedPrimitive R a ≤ clampedPrimitive R b := by
  unfold clampedPrimitive
  apply cubicPrimitive_mono_mid (le_max_left _ _)
    (max_le_max le_rfl (min_le_min hab le_rfl))
  exact max_le (by linarith) (min_le_right _ _)

/-- The clamped cubic minus the cubic is nonnegative on `[-R, ∞)`. -/
theorem excess_nonneg {R t : ℝ} (hR : 0 ≤ R) (ht : -R ≤ t) :
    0 ≤ clampedPrimitive R t - cubicPrimitive R t := by
  unfold clampedPrimitive
  rcases le_total t R with h | h
  · rw [clamp_of_mem ht h, sub_self]
  · rw [clamp_of_ge hR h]
    linarith [cubicPrimitive_anti_right hR le_rfl h]

/-- The clamped cubic minus the cubic is nonpositive on `(-∞, R]`. -/
theorem excess_nonpos {R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ R) :
    clampedPrimitive R t - cubicPrimitive R t ≤ 0 := by
  unfold clampedPrimitive
  rcases le_total (-R) t with h | h
  · rw [clamp_of_mem h ht, sub_self]
  · rw [clamp_of_le_neg hR h]
    linarith [cubicPrimitive_anti_left hR h le_rfl]

/-- The clamped cubic minus the cubic is monotone, since `max (R² - t²) 0 ≥ R² - t²`. -/
theorem excess_mono {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) :
    clampedPrimitive R a - cubicPrimitive R a ≤ clampedPrimitive R b - cubicPrimitive R b := by
  rcases le_or_gt b (-R) with hb | hb
  · unfold clampedPrimitive
    rw [clamp_of_le_neg hR (hab.trans hb), clamp_of_le_neg hR hb]
    linarith [cubicPrimitive_anti_left hR hab hb]
  · rcases le_or_gt a R with ha | ha
    · exact (excess_nonpos hR ha).trans (excess_nonneg hR hb.le)
    · unfold clampedPrimitive
      rw [clamp_of_ge hR ha.le, clamp_of_ge hR (ha.le.trans hab)]
      linarith [cubicPrimitive_anti_right hR ha.le hab]

/-- The cell law: `max (R² - 1/12 - k²) 0` is at most the increment of the clamped cubic over the
cell `[k - 1/2, k + 1/2]`. -/
theorem cell_le {R : ℝ} (hR : 0 ≤ R) (k : ℝ) :
    max (R ^ 2 - 1 / 12 - k ^ 2) 0
      ≤ clampedPrimitive R (k + 1 / 2) - clampedPrimitive R (k - 1 / 2) := by
  refine max_le ?_ (sub_nonneg.2 (clampedPrimitive_mono hR (by linarith)))
  have h := excess_mono hR (a := k - 1 / 2) (b := k + 1 / 2) (by linarith)
  have e : cubicPrimitive R (k + 1 / 2) - cubicPrimitive R (k - 1 / 2)
      = R ^ 2 - 1 / 12 - k ^ 2 := by
    unfold cubicPrimitive
    ring
  linarith

/-- The telescoped cell law: `∑_{|k| ≤ K} max (R² - 1/12 - k²) 0 ≤ 4R³/3` when `R ≤ K`. -/
theorem cell_sum_le {R : ℝ} (hR : 0 ≤ R) (K : ℕ) (hK : R ≤ K) :
    ∑ i ∈ range (2 * K + 1), max (R ^ 2 - 1 / 12 - ((i : ℝ) - K) ^ 2) 0 ≤ 4 * R ^ 3 / 3 := by
  set G : ℕ → ℝ := fun i ↦ clampedPrimitive R ((i : ℝ) - K - 1 / 2) with hG
  have hstep : ∀ i ∈ range (2 * K + 1),
      max (R ^ 2 - 1 / 12 - ((i : ℝ) - K) ^ 2) 0 ≤ G (i + 1) - G i := by
    intro i _
    have h := cell_le hR ((i : ℝ) - K)
    have e1 : ((i + 1 : ℕ) : ℝ) - K - 1 / 2 = (i : ℝ) - K + 1 / 2 := by push_cast; ring
    simp only [hG, e1]
    exact h
  calc ∑ i ∈ range (2 * K + 1), max (R ^ 2 - 1 / 12 - ((i : ℝ) - K) ^ 2) 0
      ≤ ∑ i ∈ range (2 * K + 1), (G (i + 1) - G i) := sum_le_sum hstep
    _ = G (2 * K + 1) - G 0 := sum_range_sub G _
    _ = 4 * R ^ 3 / 3 := by
        have e1 : ((2 * K + 1 : ℕ) : ℝ) - K - 1 / 2 = (K : ℝ) + 1 / 2 := by push_cast; ring
        have e2 : ((0 : ℕ) : ℝ) - K - 1 / 2 = -((K : ℝ) + 1 / 2) := by push_cast; ring
        simp only [hG, e1, e2]
        unfold clampedPrimitive
        rw [clamp_of_ge hR (by linarith), clamp_of_le_neg hR (by linarith)]
        unfold cubicPrimitive
        ring

/-- The bathtub over the lattice `h ℤ`: occupations `0 ≤ x_k ≤ c` with total `m` and a kinetic
sum `S` dominating `∑ (h k)² x_k` give `S ≥ (h²/12) (m³/c² - m)`. -/
theorem lattice_bathtub {h c m S : ℝ} {x D : ℤ → ℝ} (hc : 0 ≤ c) (hx0 : ∀ k, 0 ≤ x k)
    (hxc : ∀ k, x k ≤ c) (hm : HasSum x m) (hS : HasSum D S)
    (hD : ∀ k, (h * k) ^ 2 * x k ≤ D k) :
    h ^ 2 / 12 * (m ^ 3 / c ^ 2 - m) ≤ S := by
  have hD0 : ∀ k, 0 ≤ D k := fun k ↦ le_trans (mul_nonneg (sq_nonneg _) (hx0 k)) (hD k)
  have hS0 : 0 ≤ S := hasSum_le hD0 hasSum_zero hS
  have hm0 : 0 ≤ m := hasSum_le hx0 hasSum_zero hm
  rcases hc.eq_or_lt with hc0 | hcpos
  · have hx : x = fun _ ↦ 0 := funext fun k ↦ le_antisymm (hc0 ▸ hxc k) (hx0 k)
    have hm' : m = 0 := by
      rw [hx] at hm
      exact hm.unique hasSum_zero
    rw [hm', ← hc0]
    simpa using hS0
  · set R := m / (2 * c) with hRdef
    have hR : 0 ≤ R := by positivity
    set K := ⌈R⌉₊ with hKdef
    have hK : R ≤ K := Nat.le_ceil R
    set lam := R ^ 2 - 1 / 12 with hlam
    set s : Finset ℤ := (range (2 * K + 1)).image (fun i : ℕ ↦ (i : ℤ) - K) with hs
    have he : HasSum (fun k ↦ D k - h ^ 2 * lam * x k) (S - h ^ 2 * lam * m) :=
      hS.sub (hm.mul_left (h ^ 2 * lam))
    have hmem : ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ K → k ∈ s := by
      intro k h1 h2
      rw [hs, mem_image]
      have h0 : 0 ≤ k + K := by omega
      have e := Int.toNat_of_nonneg h0
      refine ⟨(k + K).toNat, ?_, ?_⟩
      · rw [mem_range]
        omega
      · omega
    have hout : ∀ k ∉ s, 0 ≤ D k - h ^ 2 * lam * x k := by
      intro k hk
      have hk2 : ((K : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rcases le_or_gt k (-(K : ℤ) - 1) with h1 | h1
        · have h1' : (k : ℝ) ≤ -(K : ℝ) - 1 := by exact_mod_cast h1
          nlinarith
        · rcases le_or_gt (K + 1 : ℤ) k with h2 | h2
          · have h2' : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
            nlinarith
          · exact absurd (hmem k (by omega) (by omega)) hk
      have hl : lam ≤ (k : ℝ) ^ 2 := by
        have : R ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
        rw [hlam]
        linarith
      have h3 : h ^ 2 * lam * x k ≤ (h * k) ^ 2 * x k := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (sq_nonneg h)) (hx0 k)
      linarith [hD k]
    have hin := sum_le_hasSum s hout he
    have hpt : ∀ k : ℤ,
        -(h ^ 2 * c * max (lam - (k : ℝ) ^ 2) 0) ≤ D k - h ^ 2 * lam * x k := by
      intro k
      have key : lam * x k - c * max (lam - (k : ℝ) ^ 2) 0 ≤ (k : ℝ) ^ 2 * x k := by
        rcases le_total lam ((k : ℝ) ^ 2) with hl | hl
        · rw [max_eq_right (by linarith)]
          nlinarith [hx0 k]
        · rw [max_eq_left (by linarith)]
          nlinarith [hxc k]
      have h1 := mul_le_mul_of_nonneg_left key (sq_nonneg h)
      have h2 := hD k
      rw [mul_pow] at h2
      nlinarith
    have hsum : ∑ k ∈ s, max (lam - (k : ℝ) ^ 2) 0 ≤ 4 * R ^ 3 / 3 := by
      rw [hs, sum_image (fun i _ j _ hij ↦ by simpa using hij)]
      refine le_trans (le_of_eq ?_) (cell_sum_le hR K hK)
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hlam]
      push_cast
      ring_nf
    have hlow : -(h ^ 2 * c * (4 * R ^ 3 / 3)) ≤ S - h ^ 2 * lam * m := by
      calc -(h ^ 2 * c * (4 * R ^ 3 / 3))
          ≤ -(h ^ 2 * c * ∑ k ∈ s, max (lam - (k : ℝ) ^ 2) 0) := by
            have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ h ^ 2 * c)
            linarith
        _ = ∑ k ∈ s, -(h ^ 2 * c * max (lam - (k : ℝ) ^ 2) 0) := by
            rw [mul_sum, sum_neg_distrib]
        _ ≤ ∑ k ∈ s, (D k - h ^ 2 * lam * x k) := sum_le_sum fun k _ ↦ hpt k
        _ ≤ S - h ^ 2 * lam * m := hin
    have hfinal : h ^ 2 / 12 * (m ^ 3 / c ^ 2 - m)
        = h ^ 2 * lam * m - h ^ 2 * c * (4 * R ^ 3 / 3) := by
      rw [hlam, hRdef]
      field_simp
      ring
    linarith

end LiebThirringSum
