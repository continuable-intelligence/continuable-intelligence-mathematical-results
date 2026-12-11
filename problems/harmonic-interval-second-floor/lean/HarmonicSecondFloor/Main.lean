import HarmonicSecondFloor.Attached

set_option autoImplicit false

namespace HarmonicSecondFloor

/-- All but finitely many solutions come from a convergent of `coth (1 / 2)` and a convergent of
`sinh 1 / 6`. -/
theorem main_convergent : ConvergentStatement := by
  obtain ⟨n₀, h100, hn₀⟩ := exists_index
  refine (nearSolutions_finite n₀).subset ?_
  rintro x ⟨hx, hne⟩
  refine ⟨hx, ?_⟩
  by_contra hfar
  push Not at hfar
  obtain ⟨ha, hfar⟩ := hfar
  obtain ⟨n, hn⟩ := exists_conv hx ha
  have hnn : n₀ ≤ n := by
    by_contra hlt
    push Not at hlt
    exact hfar n hlt hn
  obtain ⟨j, hj⟩ := exists_second hx ha hn (h100.trans hnn) (hn₀ n hnn)
  refine hne ⟨n, j, ?_, ?_⟩
  · rw [← cothHalf_eq]
    have h1 : (ratio x.1 x.2 : ℚ) = cothHalf.convergent n := by
      have := hn.symm.trans (Real.convs_eq_convergent cothHalf n)
      exact_mod_cast this
    rw [← h1]
    have hab := hx.2.1
    unfold ratio
    rw [Nat.cast_sub (by omega)]
    push_cast
    congr 1
    ring
  · rw [← limitErr_eq]
    exact hj

theorem log_bound : 1 / 50 ≤ Real.log (Real.log 3) ∧ 1 < Real.log 3 := by
  have h1 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  norm_num at h3
  have h4 : 1.025 < Real.log 3 := by
    rw [h1]
    norm_num at h2 ⊢
    linarith
  have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log 3 by linarith)
  have h6 : (Real.log 3)⁻¹ ≤ 1 / 1.025 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4.le
  norm_num at h6
  constructor <;> linarith

/-- The index of the second convergent is at most `O (log log X)`. -/
theorem index_bound {X n j : ℕ} (hX : 3 ≤ X) (hn : (4 : ℝ) ^ n ≤ X)
    (hf : (Nat.fib (j + 1) : ℝ) ≤ 3 * (4 * n + 6)) (hn1 : 100 ≤ n) :
    (j : ℝ) ≤ 20 + 4 * Real.log (Real.log X) := by
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hn1R : (100 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hnl : (n : ℝ) ≤ Real.log X := by
    have h1 := Real.log_le_log (by positivity) hn
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, 2 * i ≤ j + 1 ∧ j ≤ 2 * i := ⟨(j + 1) / 2, by omega, by omega⟩
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · have : j = 0 := by omega
    subst this
    have h2 := log_bound
    have h3 : Real.log (Real.log 3) ≤ Real.log (Real.log X) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hXR)
    push_cast
    linarith
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have h1 : 2 ^ l ≤ Nat.fib (j + 1) :=
      (two_pow_le_fib l).trans (Nat.fib_mono (by omega))
    have h2 : (2 : ℝ) ^ l ≤ 2 ^ 4 * Real.log X := by
      have h3 : ((2 ^ l : ℕ) : ℝ) ≤ Nat.fib (j + 1) := Nat.cast_le.2 h1
      push_cast at h3
      linarith
    have hl0 : 0 < Real.log X := by linarith
    have h4 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) hl0.ne', Real.log_pow, Real.log_pow] at h4
    have h5 : (j : ℝ) ≤ 2 * l + 2 := by
      have : j ≤ 2 * l + 2 := by omega
      exact_mod_cast this
    have hL : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    have hl : (l : ℝ) * (1 / 2) ≤ l * Real.log 2 := by
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      gcongr
      linarith
    push_cast at h4
    linarith

/-- The number of solutions with right end at most `X` is `O (log log X)`. -/
theorem main : Statement := by
  obtain ⟨n₀, h100, hn₀⟩ := exists_index
  refine ⟨50 * ((nearSolutions n₀).ncard + 21) + 4, fun X hX => ?_⟩
  set S : Set (ℕ × ℕ) := {x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X} with hS
  set F : Set (ℕ × ℕ) := {x | x ∈ S ∧ x ∉ nearSolutions n₀} with hF
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hfar : ∀ x ∈ F, bigA ≤ x.1 := fun x hx => by
    by_contra h
    push Not at h
    exact hx.2 ⟨hx.1.1, Or.inl h⟩
  have hdata : ∀ x : ℕ × ℕ, ∃ n j : ℕ, x ∈ F →
      (GenContFract.of cothHalf).convs n = (ratio x.1 x.2 : ℚ) ∧ n₀ ≤ n ∧
        (divisor x : ℚ) ^ 2 / (4 * n + 6) = limitErr.convergent j := fun x => by
    by_cases hx : x ∈ F
    · obtain ⟨n, hn⟩ := exists_conv hx.1.1 (hfar x hx)
      have hnn : n₀ ≤ n := by
        by_contra hlt
        push Not at hlt
        exact hx.2 ⟨hx.1.1, Or.inr ⟨n, hlt, hn⟩⟩
      obtain ⟨j, hj⟩ := exists_second hx.1.1 (hfar x hx) hn (h100.trans hnn) (hn₀ n hnn)
      exact ⟨n, j, fun _ => ⟨hn, hnn, hj⟩⟩
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose n j hnj using hdata
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log (Real.log X) := ⟨_, rfl⟩
  have hy1 : 1 / 50 ≤ y := by
    obtain ⟨l1, l2⟩ := log_bound
    rw [hy]
    exact l1.trans (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hXR))
  have hinj : Set.InjOn j F := fun x hx z hz hxz => by
    obtain ⟨c1, i1, q1⟩ := hnj x hx
    obtain ⟨c2, i2, q2⟩ := hnj z hz
    rw [hxz, ← q2] at q1
    have he : (divisor x : ℝ) ^ 2 / (4 * n x + 6) = (divisor z : ℝ) ^ 2 / (4 * n z + 6) := by
      have h1 := congrArg (fun r : ℚ => (r : ℝ)) q1
      push_cast at h1
      exact h1
    exact eq_of_second hx.1.1 hz.1.1 (hfar x hx) (hfar z hz) c1 c2 (h100.trans i1)
      (hn₀ _ i1) (h100.trans i2) (hn₀ _ i2) he
  have hmap : ∀ x ∈ F, j x ∈ (Finset.range (⌊20 + 4 * y⌋₊ + 1) : Set ℕ) := fun x hx => by
    obtain ⟨c1, i1, q1⟩ := hnj x hx
    have hf := fib_le hx.1.1 (hfar x hx) c1 (h100.trans i1) (hn₀ _ i1) q1
    have hlen : (4 : ℝ) ^ n x ≤ X := by
      refine (pow_le_length hx.1.1 c1).trans ?_
      have h1 : 1 ≤ x.1 := hx.1.1.1
      have h2 : x.2 ≤ X := hx.1.2
      have : x.2 + 1 - x.1 ≤ X := by omega
      exact_mod_cast this
    have hb := index_bound hX hlen hf (h100.trans i1)
    rw [← hy] at hb
    rw [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.le_floor hb)
  have hcard : F.ncard ≤ ⌊20 + 4 * y⌋₊ + 1 := by
    have h1 := Set.ncard_le_ncard_of_injOn j hmap hinj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at h1
  have hFfin : F.Finite := Set.Finite.of_injOn hmap hinj (Finset.finite_toSet _)
  have hsub : S ⊆ nearSolutions n₀ ∪ F := fun x hx => by
    by_cases h : x ∈ nearSolutions n₀
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have htot : S.ncard ≤ (nearSolutions n₀).ncard + F.ncard :=
    (Set.ncard_le_ncard hsub ((nearSolutions_finite n₀).union hFfin)).trans
      (Set.ncard_union_le _ _)
  have htotR : (S.ncard : ℝ) ≤ (nearSolutions n₀).ncard + F.ncard := by exact_mod_cast htot
  have hcR : (F.ncard : ℝ) ≤ 20 + 4 * y + 1 := by
    have h1 : (F.ncard : ℝ) ≤ ((⌊20 + 4 * y⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.2 hcard
    push_cast at h1
    have h2 := Nat.floor_le (show 0 ≤ 20 + 4 * y by linarith)
    linarith
  rw [← hy]
  have h0 : (0 : ℝ) ≤ (nearSolutions n₀).ncard := Nat.cast_nonneg _
  nlinarith

end HarmonicSecondFloor
