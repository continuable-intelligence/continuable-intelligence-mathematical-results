import RootLines.Vectors

/-! # The ratio -/

set_option autoImplicit false

namespace RootLines

variable {k : ℕ}

theorem sum_range_sq (k : ℕ) :
    ∑ i ∈ Finset.range k, ((k : ℝ) - 1 - (i : ℝ)) ^ 2 =
      (k : ℝ) * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range k, (((k + 1 : ℕ) : ℝ) - 1 - ((i + 1 : ℕ) : ℝ)) ^ 2 =
        ∑ i ∈ Finset.range k, ((k : ℝ) - 1 - i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        push_cast
        ring
    rw [h1, ih]
    push_cast
    ring

/-- The value of equal signs. -/
theorem value_ones (t : ℝ) : ∑ l : Line k, ∑ m, F k t l m * 1 * 1 =
    k * (k - 1) * (2 * k - 1) / 3 - t * (k * (k - 1)) := by
  have h1 := bilin (k := k) t (fun _ => 1) fun _ => 1
  beta_reduce at h1
  rw [h1]
  have hα : IsSign (fun _ : Line k => (1 : ℤ)) := fun _ => Or.inl rfl
  have h2 : ∀ c : Fin k, comb (fun _ : Line k => (1 : ℝ)) c =
      (Real.sqrt 2)⁻¹ * (2 * ((k : ℝ) - 1 - c)) := by
    intro c
    have h3 := comb_tour hα c
    simp only [Int.cast_one] at h3
    rw [h3]
    have h4 : X (tour fun _ : Line k => (1 : ℤ)) c = ∑ j, if c < j then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy c j with h | h | h
      · rw [tour_lt h, if_pos h]
        norm_num
      · subst h
        simp [tour]
      · rw [tour_gt h, if_neg (not_lt.2 h.le)]
        norm_num
    have h5 : ∑ j, (if c < j then (1 : ℤ) else 0) = (k : ℤ) - 1 - c := by
      rw [Finset.sum_boole, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
      have := c.2
      omega
    rw [h4, h5]
    push_cast
    ring
  have h6 : inner ℝ (comb fun _ : Line k => (1 : ℝ)) (comb fun _ : Line k => (1 : ℝ)) =
      k * (k - 1) * (2 * k - 1) / 3 := by
    rw [inner_eq]
    have h7 : ∀ c : Fin k, comb (fun _ : Line k => (1 : ℝ)) c *
        comb (fun _ : Line k => (1 : ℝ)) c = 2 * ((k : ℝ) - 1 - (c : ℕ)) ^ 2 := by
      intro c
      rw [h2]
      linear_combination 4 * ((k : ℝ) - 1 - (c : ℕ)) ^ 2 * sq_inv_sqrt_two
    simp only [h7]
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 * ((k : ℝ) - 1 - i) ^ 2) k, ← Finset.mul_sum,
      sum_range_sq]
    ring
  rw [h6]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_line]

theorem inner_le_one {d : ℕ} {u w : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    inner ℝ u w ≤ (1 : ℝ) := by
  have := real_inner_le_norm u w
  rwa [hu, hw, one_mul] at this

/-- The classical value lies between the value of equal signs and any upper bound. -/
theorem classical_mem {t C : ℝ} (hC : ∀ a b : Line k → ℝ, (∀ l, a l = 1 ∨ a l = -1) →
    (∀ l, b l = 1 ∨ b l = -1) → ∑ l, ∑ m, F k t l m * a l * b m ≤ C) :
    k * (k - 1) * (2 * k - 1) / 3 - t * (k * (k - 1)) ≤ classical (F k t) ∧
      classical (F k t) ≤ C := by
  have hne : (k * (k - 1) * (2 * k - 1) / 3 - t * (k * (k - 1)) : ℝ) ∈
      {v | ∃ a b : Line k → ℝ, (∀ l, a l = 1 ∨ a l = -1) ∧ (∀ l, b l = 1 ∨ b l = -1) ∧
        v = ∑ l, ∑ m, F k t l m * a l * b m} :=
    ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, (value_ones t).symm⟩
  constructor
  · refine le_csSup ⟨C, ?_⟩ hne
    rintro v ⟨a, b, ha, hb, rfl⟩
    exact hC a b ha hb
  · refine csSup_le ⟨_, hne⟩ ?_
    rintro v ⟨a, b, ha, hb, rfl⟩
    exact hC a b ha hb

/-- The value of vector strategies of dimension `k`. -/
theorem vectorValue_eq (hk : 1 ≤ k) {t : ℝ} (ht : 2 * t ≤ k - 1) :
    vectorValue k (F k t) = (k * (k - 1)) * (k - 1 - t) := by
  have hne : ((k * (k - 1)) * (k - 1 - t) : ℝ) ∈
      {v | ∃ x y : Line k → EuclideanSpace ℝ (Fin k), (∀ l, ‖x l‖ = 1) ∧ (∀ l, ‖y l‖ = 1) ∧
        v = ∑ l, ∑ m, F k t l m * inner ℝ (x l) (y m)} :=
    ⟨line, line, norm_line, norm_line, (vector_lines t).symm⟩
  refine IsGreatest.csSup_eq ⟨hne, ?_⟩
  rintro v ⟨x, y, hx, hy, rfl⟩
  exact vector_le hk ht x y hx hy

theorem main : Statement := by
  intro k hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 2 * (2 / 3 : ℝ) ≤ k - 1 := by linarith
  have hcl : classical (F k (2 / 3)) = k * (k - 1) * (2 * k - 3) / 3 := by
    obtain ⟨h1, h2⟩ := classical_mem fun a b ha hb => classical_le (k := k) ha hb
    refine le_antisymm h2 (le_trans (le_of_eq ?_) h1)
    ring
  refine ⟨fun a b ha hb => classical_le ha hb, ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩,
    fun d x y hx hy => (vector_le (by omega) ht x y hx hy).trans (le_of_eq (by ring)),
    norm_line, ?_, ?_⟩
  · rw [value_ones]
    ring
  · rw [vector_lines]
    ring
  · rw [hcl, vectorValue_eq (by omega) ht]
    have h1 : (k : ℝ) * (k - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have h2 : (2 * k - 3 : ℝ) ≠ 0 := by linarith
    field_simp
    ring

theorem main_parameter : StatementParameter := by
  intro k hk
  have hk' : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 0 < (k : ℝ) * (k - 1) := mul_pos (by linarith) (by linarith)
  set K : ℝ := (k : ℝ) * (k - 1) with hKdef
  let ε : ℝ := 1 / (24 * K)
  have hε : 0 < ε := by positivity
  have hεK : 24 * (ε * K) = 1 := by
    simp only [ε]
    field_simp
  refine ⟨2 / 3 + ε, by linarith, ?_⟩
  have hε1 : ε ≤ 1 := by
    simp only [ε]
    rw [div_le_one (by positivity)]
    nlinarith
  have ht : 2 * (2 / 3 + ε) ≤ k - 1 := by linarith
  rw [vectorValue_eq (by omega) ht]
  obtain ⟨h1, h2⟩ := classical_mem fun a b ha hb => classical_le' (k := k) ha hb hε.le hεK.le
  have hpos : 0 < classical (F k (2 / 3 + ε)) := by
    refine lt_of_lt_of_le ?_ h1
    have : K * (2 * k - 1) / 3 - (2 / 3 + ε) * K = K * ((2 * k - 1) / 3 - (2 / 3 + ε)) := by ring
    rw [this]
    exact mul_pos hK (by linarith)
  have hd : (0 : ℝ) < 2 * k - 3 := by linarith
  rw [div_lt_div_iff₀ hd hpos]
  have h3 : (3 * (k : ℝ) - 5) * classical (F k (2 / 3 + ε)) ≤
      (3 * k - 5) * (K * (2 * k - 3) / 3 - ε * (K - 2 * k)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  refine lt_of_le_of_lt h3 ?_
  have h4 : K * (k - 1 - (2 / 3 + ε)) * (2 * k - 3) -
      (3 * k - 5) * (K * (2 * k - 3) / 3 - ε * (K - 2 * k)) =
      ε * (k * ((k : ℝ) ^ 2 - 9 * k + 12)) := by
    rw [hKdef]
    ring
  have h5 : 0 < ε * (k * ((k : ℝ) ^ 2 - 9 * k + 12)) := by
    refine mul_pos hε (mul_pos (by linarith) ?_)
    nlinarith
  linarith

end RootLines
