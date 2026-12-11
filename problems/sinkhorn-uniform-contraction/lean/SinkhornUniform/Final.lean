import SinkhornUniform.Main

set_option autoImplicit false

/-!
# The main theorem
-/

namespace SinkhornUniform

variable {n : ℕ}

/-- The extremal kernel for the local factor. -/
theorem exists_kernel {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Kernel n κ P ∧ localFactor P = t := by
  have ht0 := ht.nonneg hκ
  obtain ⟨hs1, hs2⟩ := sqrt_facts hκ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e0 : three i₀ i₁ = fun x₀ x₁ c => three i₀ i₁ x₀ x₁ c := rfl
  have v0 : ∀ x₀ x₁ c : ℝ, three i₀ i₁ x₀ x₁ c i₀ = x₀ := fun _ _ _ => by simp [three]
  have v1 : ∀ x₀ x₁ c : ℝ, three i₀ i₁ x₀ x₁ c i₁ = x₁ := fun _ _ _ => by simp [three, h01.symm]
  -- Birkhoff's case
  have birk : ∀ (q : ℕ) (c : ℝ), 0 < q → q < n → 1 / (√κ + 1) ≤ c → c ≤ √κ / (√κ + 1) →
      (q : ℝ) = 1 + (n - 2) * c → t = (√κ - 1) / (√κ + 1) →
        ∃ P : Matrix (Fin n) (Fin n) ℝ, Kernel n κ P ∧ localFactor P = t := by
    intro q c hq0 hqn hc1 hc2 hq htB
    have hp : 0 < √κ + 1 := by linarith
    have hα : √κ / (√κ + 1) ≤ 1 := by rw [div_le_one hp]; linarith
    have hodd : √κ / (√κ + 1) * (1 - 1 / (√κ + 1)) ≤
        κ * (1 / (√κ + 1) * (1 - √κ / (√κ + 1))) := by
      have e1 : 1 - 1 / (√κ + 1) = √κ / (√κ + 1) := by field_simp; ring
      have e2 : 1 - √κ / (√κ + 1) = 1 / (√κ + 1) := by field_simp; ring
      rw [e1, e2, div_mul_div_comm, Real.mul_self_sqrt (by linarith), one_div_mul_one_div,
        mul_one_div]
    have hlo : 1 / (√κ + 1) ≤ √κ / (√κ + 1) := div_le_div_of_nonneg_right (by linarith) hp.le
    have hmem := mem_three (i₀ := i₀) (i₁ := i₁) ⟨hlo, le_refl _⟩ ⟨le_refl _, hlo⟩ ⟨hc1, hc2⟩
    have hlo0 : 0 < 1 / (√κ + 1) := by positivity
    have hhi : √κ / (√κ + 1) < 1 := by rw [div_lt_one hp]; linarith
    obtain ⟨hK, hL⟩ := attain hn hκ ht ht0 hq0 hqn
      (g := three i₀ i₁ (√κ / (√κ + 1)) (1 / (√κ + 1)) c)
      (fun i => by linarith [(hmem i).1]) (fun i => by linarith [(hmem i).2])
      (fun i j => odds_of_mem (by linarith) hodd hlo0.le hα (hmem i) (hmem j))
      (by rw [sum_three h01, hq]; field_simp) (i := i₀) (j := i₁)
      (by rw [v0, v1, htB]; field_simp)
    exact ⟨_, hK, hL⟩
  by_cases hreg : Even n ∨ (n - 1 : ℝ) ^ 2 ≤ κ * (n - 3) ^ 2
  · have htB : t = (√κ - 1) / (√κ + 1) := by rw [IsFactor, if_pos hreg] at ht; exact ht
    rcases hreg with ⟨m, hm⟩ | hreg
    · -- even
      have hm1 : 1 ≤ m := by omega
      refine birk m (1 / 2) (by omega) (by omega) ?_ ?_ ?_ htB
      · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      · have : (n : ℝ) = m + m := by exact_mod_cast hm
        rw [this]; ring
    · -- odd, large ratio
      by_cases hev : Even n
      · obtain ⟨m, hm⟩ := hev
        refine birk m (1 / 2) (by omega) (by omega) ?_ ?_ ?_ htB
        · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        · have : (n : ℝ) = m + m := by exact_mod_cast hm
          rw [this]; ring
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hev
      have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
      have hm2 : 2 ≤ m := by
        by_contra h
        have : m = 1 := by omega
        rw [hnm, this] at hreg
        norm_num at hreg
      have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hsq : (n : ℝ) - 1 ≤ √κ * (n - 3) := by
        have h1 : ((n : ℝ) - 1) ^ 2 ≤ (√κ * (n - 3)) ^ 2 := by rw [mul_pow, hs2]; exact hreg
        exact (abs_le_of_sq_le_sq' h1 (mul_nonneg (by linarith) (by linarith))).2
      refine birk m ((n - 3) / (2 * (n - 2))) (by omega) (by omega) ?_ ?_ ?_ htB
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp
        rw [hnm]
        ring
  · rw [IsFactor, if_neg hreg] at ht
    obtain ⟨-, ht1, heq⟩ := ht
    have hev : ¬ Even n := fun h => hreg (Or.inl h)
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hev
    have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    have hm1 : 1 ≤ m := by omega
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have ht' : IsFactor n κ t := by rw [IsFactor, if_neg hreg]; exact ⟨ht0, ht1, heq⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (n - 1) * (1 + 2 * t) / (2 * n) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (n - 1 - 2 * t) / (2 * n) := ⟨_, rfl⟩
    have hn0 : (0 : ℝ) < 2 * n := by linarith
    have hab : a - b = t := by rw [ha, hb]; field_simp; ring
    have hb0 : 0 < b := by rw [hb]; apply div_pos _ hn0; nlinarith
    have ha1 : a < 1 := by rw [ha, div_lt_one hn0]; nlinarith
    have hodd : a * (1 - b) ≤ κ * (b * (1 - a)) := by
      apply le_of_eq
      rw [ha, hb]
      field_simp
      linear_combination -heq
    have hmem := mem_three (i₀ := i₀) (i₁ := i₁) (lo := b) (hi := a) ⟨by linarith, le_refl a⟩
      ⟨le_refl b, by linarith⟩ ⟨le_refl b, by linarith⟩
    obtain ⟨hK, hL⟩ := attain hn hκ ht' ht0 (q := m) (by omega) (by omega)
      (g := three i₀ i₁ a b b)
      (fun i => by linarith [(hmem i).1]) (fun i => by linarith [(hmem i).2])
      (fun i j => odds_of_mem (by linarith) hodd hb0.le ha1.le (hmem i) (hmem j))
      (by rw [sum_three h01, ha, hb, hnm]; field_simp; ring) (i := i₀) (j := i₁)
      (by rw [v0, v1, hab])
    exact ⟨_, hK, hL⟩

/-- The extremal kernel for the second singular value. -/
theorem exists_kernel_second {κ t : ℝ} (hn : 2 ≤ n) (hκ : 1 ≤ κ) (ht : IsFactor n κ t)
    (h : Even n ∨ n = 3) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Kernel n κ P ∧ secondValue P = t := by
  have ht0 := ht.nonneg hκ
  obtain ⟨hs1, hs2⟩ := sqrt_facts hκ
  rcases h with ⟨m, hm⟩ | rfl
  · have htB : t = (√κ - 1) / (√κ + 1) := by
      rw [IsFactor, if_pos (Or.inl ⟨m, hm⟩)] at ht
      exact ht
    have hnm : (n : ℝ) = m + m := by exact_mod_cast hm
    have hp : 0 < √κ + 1 := by linarith
    let g : Fin n → ℝ := fun i => if (i : ℕ) < m then √κ / (√κ + 1) else 1 / (√κ + 1)
    have hlo : 1 / (√κ + 1) ≤ √κ / (√κ + 1) := div_le_div_of_nonneg_right (by linarith) hp.le
    have hmem : ∀ i, 1 / (√κ + 1) ≤ g i ∧ g i ≤ √κ / (√κ + 1) := fun i => by
      simp only [g]
      split_ifs
      exacts [⟨hlo, le_refl _⟩, ⟨le_refl _, hlo⟩]
    have hα : √κ / (√κ + 1) ≤ 1 := by rw [div_le_one hp]; linarith
    have hhi : √κ / (√κ + 1) < 1 := by rw [div_lt_one hp]; linarith
    have hlo0 : 0 < 1 / (√κ + 1) := by positivity
    have hodd : √κ / (√κ + 1) * (1 - 1 / (√κ + 1)) ≤
        κ * (1 / (√κ + 1) * (1 - √κ / (√κ + 1))) := by
      have e1 : 1 - 1 / (√κ + 1) = √κ / (√κ + 1) := by field_simp; ring
      have e2 : 1 - √κ / (√κ + 1) = 1 / (√κ + 1) := by field_simp; ring
      rw [e1, e2, div_mul_div_comm, Real.mul_self_sqrt (by linarith), one_div_mul_one_div,
        mul_one_div]
    have hK := kernel_block (q := m) (g := g) (by omega) (by omega) hκ
      (fun i => by linarith [(hmem i).1]) (fun i => by linarith [(hmem i).2])
      (fun i j => odds_of_mem (by linarith) hodd hlo0.le hα (hmem i) (hmem j))
      (by
        simp only [g]
        rw [sum_split (by omega)]
        rw [hnm]
        field_simp
        ring)
    refine ⟨_, hK, le_secondValue_block hn hκ ht (by omega) (by omega) hK fun i => ?_⟩
    simp only [g]
    rw [htB, hnm]
    split_ifs
    · field_simp; ring
    · field_simp; ring
  · -- n = 3
    have hreg : ¬ (Even 3 ∨ ((3 : ℕ) - 1 : ℝ) ^ 2 ≤ κ * ((3 : ℕ) - 3) ^ 2) := by
      norm_num
    rw [IsFactor, if_neg hreg] at ht
    obtain ⟨-, ht1, heq⟩ := ht
    norm_num at ht1 heq
    have ht' : IsFactor 3 κ t := by
      rw [IsFactor, if_neg hreg]
      norm_num
      exact ⟨ht0, ht1, by linear_combination heq⟩
    let i₀ : Fin 3 := 0
    let i₁ : Fin 3 := 1
    have h01 : i₀ ≠ i₁ := by decide
    let g : Fin 3 → ℝ := three i₀ i₁ ((1 + 2 * t) / 3) ((1 - t) / 3) ((1 - t) / 3)
    have hmem : ∀ i, (1 - t) / 3 ≤ g i ∧ g i ≤ (1 + 2 * t) / 3 :=
      mem_three ⟨by linarith, le_refl _⟩ ⟨le_refl _, by linarith⟩ ⟨le_refl _, by linarith⟩
    have hodd : (1 + 2 * t) / 3 * (1 - (1 - t) / 3) ≤
        κ * ((1 - t) / 3 * (1 - (1 + 2 * t) / 3)) := by
      apply le_of_eq
      field_simp
      linear_combination (-1 / 4) * heq
    have hK := kernel_block (q := 1) (g := g) (by norm_num) (by norm_num) hκ
      (fun i => by linarith [(hmem i).1]) (fun i => by linarith [(hmem i).2])
      (fun i j => odds_of_mem (by linarith) hodd (by linarith) (by linarith) (hmem i) (hmem j))
      (by simp only [g]; rw [sum_three h01]; push_cast; ring)
    refine ⟨_, hK, le_secondValue_block hn hκ ht' (by norm_num) (by norm_num) hK fun i => ?_⟩
    fin_cases i <;> simp [g, three, i₀, i₁] <;> ring

/-- The sharp local contraction factor of Sinkhorn's half-step for uniform marginals. -/
theorem main : Statement := by
  intro n κ hn hκ
  obtain ⟨t, ht, huniq⟩ := exists_unique_factor hn hκ
  refine ⟨t, ht, huniq, ⟨exists_kernel hn hκ ht, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro c ⟨P, hP, rfl⟩
    exact localFactor_le_factor hn hκ ht hP
  · obtain ⟨P, hP, hL⟩ := exists_kernel_second hn hκ ht h
    exact ⟨P, hP, hL⟩
  · rintro c ⟨P, hP, rfl⟩
    exact secondValue_le_factor hn hκ ht hP

end SinkhornUniform
