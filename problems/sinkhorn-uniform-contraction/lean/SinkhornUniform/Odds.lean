import SinkhornUniform.Statement

set_option autoImplicit false

/-!
# The difference of two numbers with bounded odds ratios and a given integer sum
-/

namespace SinkhornUniform

/-- Birkhoff's bound. -/
theorem le_birkhoff {κ b d : ℝ} (hκ : 1 ≤ κ) (hd1 : d < 1)
    (h : d ≤ (κ - 1) * (b * (1 - b - d))) : d ≤ (√κ - 1) / (√κ + 1) := by
  have hs0 : 0 ≤ √κ := Real.sqrt_nonneg _
  have hs : √κ ^ 2 = κ := Real.sq_sqrt (by linarith)
  have h1 : b * (1 - b - d) ≤ (1 - d) ^ 2 / 4 := by nlinarith [sq_nonneg (b - (1 - d) / 2)]
  have h2 : 4 * d ≤ (κ - 1) * (1 - d) ^ 2 := by nlinarith
  have h3 : (1 + d) ^ 2 ≤ (√κ * (1 - d)) ^ 2 := by
    rw [mul_pow, hs]
    linarith
  have h4 : 1 + d ≤ √κ * (1 - d) :=
    (abs_le_of_sq_le_sq' h3 (mul_nonneg hs0 (by linarith))).2
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The bound for an odd number of rows and a sum at most `(n - 1) / 2`. -/
theorem le_root {n κ b d t : ℝ} (hn : 3 ≤ n) (hκ : 1 ≤ κ) (hreg : κ * (n - 3) ^ 2 < (n - 1) ^ 2)
    (ht0 : 0 ≤ t)
    (heq : κ * ((n - 1 - 2 * t) * (n + 1 - 2 * (n - 1) * t)) =
      (n - 1) * (1 + 2 * t) * (n + 1 + 2 * t))
    (hd1 : d < 1) (h : d ≤ (κ - 1) * (b * (1 - b - d))) (hb : n * b + d ≤ (n - 1) / 2) :
    d ≤ t := by
  by_contra hcon
  push Not at hcon
  have hη : 0 ≤ κ - 1 := by linarith
  rcases le_or_gt (d * (n - 2)) 1 with hc | hc
  · obtain ⟨B, hB⟩ : ∃ B, B = (n - 1 - 2 * d) / (2 * n) := ⟨_, rfl⟩
    have hBn : 2 * n * B = n - 1 - 2 * d := by
      rw [hB]
      field_simp
    have hbB : b ≤ B := by nlinarith
    have hB2 : 2 * B ≤ 1 - d := by nlinarith
    have h1 : b * (1 - b - d) ≤ B * (1 - B - d) := by nlinarith
    have h2 : 4 * n ^ 2 * (B * (1 - B - d)) = (n - 1 - 2 * d) * (n + 1 - 2 * (n - 1) * d) := by
      have : 2 * n * (1 - B - d) = n + 1 - 2 * (n - 1) * d := by linear_combination -hBn
      rw [← hBn, ← this]
      ring
    have p1 : 0 ≤ n - 1 - 2 * d := by nlinarith
    have p2 : 0 ≤ n + 1 - 2 * (n - 1) * d := by nlinarith
    have h3 : (n - 1 - 2 * d) * (n + 1 - 2 * (n - 1) * d) ≤
        (n - 1 - 2 * t) * (n + 1 - 2 * (n - 1) * t) :=
      mul_le_mul (by linarith) (by nlinarith) p2 (by linarith)
    have h4 : (κ - 1) * ((n - 1 - 2 * t) * (n + 1 - 2 * (n - 1) * t)) = 4 * n ^ 2 * t := by
      linear_combination heq
    have h5 : 4 * n ^ 2 * d ≤ 4 * n ^ 2 * t := by
      calc 4 * n ^ 2 * d ≤ 4 * n ^ 2 * ((κ - 1) * (B * (1 - B - d))) :=
            mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h1 hη)) (by positivity)
        _ = (κ - 1) * ((n - 1 - 2 * d) * (n + 1 - 2 * (n - 1) * d)) := by rw [← h2]; ring
        _ ≤ _ := by
            rw [← h4]
            exact mul_le_mul_of_nonneg_left h3 hη
    have hn2 : 0 < 4 * n ^ 2 := by positivity
    linarith [le_of_mul_le_mul_left h5 hn2]
  · have h1 : b * (1 - b - d) ≤ (1 - d) ^ 2 / 4 := by nlinarith [sq_nonneg (b - (1 - d) / 2)]
    have h2 : 4 * d ≤ (κ - 1) * (1 - d) ^ 2 := by nlinarith
    have h3 : (n - 2) * (1 - d) ≤ n - 3 := by linarith
    have h4 : ((n - 2) * (1 - d)) ^ 2 ≤ (n - 3) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h3 2
    have h5 : (n - 2) ^ 2 * (4 * d) ≤ (κ - 1) * (n - 3) ^ 2 := by
      calc (n - 2) ^ 2 * (4 * d) ≤ (n - 2) ^ 2 * ((κ - 1) * (1 - d) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (κ - 1) * ((n - 2) * (1 - d)) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hη
    have h6 : (n - 2) * (d * (n - 2)) < (n - 2) * 1 := by nlinarith
    have := lt_of_mul_lt_mul_left h6 (by linarith)
    linarith

/-- The bound for the difference of two members of a family with bounded odds ratios and an integer
sum. -/
theorem sub_le_factor {n : ℕ} {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t)
    {g : Fin n → ℝ} (h0 : ∀ i, 0 < g i) (h1 : ∀ i, g i < 1)
    (hodds : ∀ i j, g i * (1 - g j) ≤ κ * (g j * (1 - g i))) {q : ℕ} (hq : ∑ i, g i = q)
    (i j : Fin n) : g i - g j ≤ t := by
  have hd : ∀ i j, g i - g j ≤ (κ - 1) * (g j * (1 - g j - (g i - g j))) := fun i j => by
    linarith [hodds i j]
  rw [IsFactor] at ht
  split_ifs at ht with hreg
  · rw [ht]
    exact le_birkhoff hκ (by linarith [h0 j, h1 i]) (hd i j)
  · push Not at hreg
    obtain ⟨hodd, hreg⟩ := hreg
    obtain ⟨ht0, -, heq⟩ := ht
    have hodd' : Odd n := Nat.not_even_iff_odd.1 (by simpa using hodd)
    obtain ⟨m, hm⟩ := hodd'
    have hn3 : (3 : ℝ) ≤ n := by
      have : 3 ≤ n := by omega
      exact_mod_cast this
    have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    -- the bound for a family whose sum is at most `m`
    have key : ∀ f : Fin n → ℝ, (∀ i, 0 < f i) → (∀ i, f i < 1) →
        (∀ i j, f i - f j ≤ (κ - 1) * (f j * (1 - f j - (f i - f j)))) → ∑ i, f i ≤ m →
          ∀ i j, f i - f j ≤ t := by
      intro f f0 f1 fd fs i j
      obtain ⟨r, -, hr⟩ := Finset.exists_min_image Finset.univ f ⟨i, Finset.mem_univ i⟩
      have hsum : n * f r + (f i - f r) ≤ ∑ k, f k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h2 : ∑ k ∈ Finset.univ.erase i, f r ≤ ∑ k ∈ Finset.univ.erase i, f k :=
          Finset.sum_le_sum fun k _ => hr k (Finset.mem_univ k)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at h2
        push_cast at h2
        linarith
      have h3 := le_root hn3 hκ hreg ht0 heq (b := f r) (d := f i - f r)
        (by linarith [f0 r, f1 i]) (fd i r) (by rw [hnm] at hsum ⊢; linarith)
      linarith [hr j (Finset.mem_univ j)]
    rcases le_or_gt q m with hqm | hqm
    · exact key g h0 h1 hd (by rw [hq]; exact_mod_cast hqm) i j
    · have h2 := key (fun i => 1 - g i) (fun i => by linarith [h1 i]) (fun i => by linarith [h0 i])
        (fun i j => by linarith [hodds j i]) (by
          rw [Finset.sum_sub_distrib, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, hnm]
          have : (m : ℝ) + 1 ≤ q := by exact_mod_cast hqm
          linarith) j i
      linarith

end SinkhornUniform
