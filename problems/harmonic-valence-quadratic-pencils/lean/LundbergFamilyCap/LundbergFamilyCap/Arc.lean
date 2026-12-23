import Mathlib

set_option autoImplicit false

/-!
# Equally spaced angles in an open half circle

`arc_count`: for `N ≥ 1` and every real `ψ`, at most `(N + 1) / 2` (natural division) of the angles
`2πk/N + ψ`, `k < N`, have negative cosine. No case is checked one by one: each such angle is
reduced into `(π/2, 3π/2)` by `toIcoMod`, which writes it as `2π z_k / N + ψ` with the integer
`z_k = k − N m_k`; the `z_k` are distinct (`z_k ≡ k (mod N)`) and lie in an open real interval of
length `N/2`, so they fit in `(N + 1) / 2` consecutive integers.
`arc_count_sign`: the same for `s · cos < 0` with a real `s ≠ 0` (`cos (x + π) = − cos x`).
-/

namespace LundbergFamilyCap

open Real

/-- An angle with negative cosine, reduced by `toIcoMod` into `[π/2, 5π/2)`, lies in
`(π/2, 3π/2)`. -/
theorem cos_neg_reduce (x : ℝ) (hx : cos x < 0) :
    π / 2 < x - toIcoDiv two_pi_pos (π / 2) x • (2 * π) ∧
      x - toIcoDiv two_pi_pos (π / 2) x • (2 * π) < 3 * π / 2 := by
  have hcos : cos (x - toIcoDiv two_pi_pos (π / 2) x • (2 * π)) = cos x := by
    rw [zsmul_eq_mul]
    exact cos_sub_int_mul_two_pi x _
  rw [self_sub_toIcoDiv_zsmul] at hcos ⊢
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico two_pi_pos (π / 2) x
  set y := toIcoMod two_pi_pos (π / 2) x
  constructor
  · rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, cos_pi_div_two] at hcos
      linarith
  · by_contra h
    push Not at h
    have h0 : 0 ≤ cos (y - 2 * π) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [cos_sub_two_pi] at h0
    linarith

/-- At most `(N + 1) / 2` of `N` equally spaced angles have negative cosine. -/
theorem arc_count (N : ℕ) (hN : 0 < N) (ψ : ℝ) :
    ((Finset.range N).filter (fun k : ℕ => cos (2 * π * k / N + ψ) < 0)).card ≤ (N + 1) / 2 := by
  set S := (Finset.range N).filter (fun k : ℕ => cos (2 * π * k / N + ψ) < 0) with hS
  set m : ℕ → ℤ := fun k => toIcoDiv two_pi_pos (π / 2) (2 * π * k / N + ψ) with hm
  set z : ℕ → ℤ := fun k => (k : ℤ) - N * m k with hz
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hred : ∀ k ∈ S,
      π / 2 < 2 * π * (z k : ℝ) / N + ψ ∧ 2 * π * (z k : ℝ) / N + ψ < 3 * π / 2 := by
    intro k hk
    have hc := (Finset.mem_filter.mp hk).2
    obtain ⟨h1, h2⟩ := cos_neg_reduce _ hc
    have e : 2 * π * (k : ℝ) / N + ψ - m k • (2 * π) = 2 * π * (z k : ℝ) / N + ψ := by
      simp only [hz, zsmul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  have hmod : ∀ k ∈ S, z k % (N : ℤ) = k := by
    intro k hk
    have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    simp only [hz]
    rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk1)
  have hinj : Set.InjOn z S := by
    intro k hk k' hk' h
    have : (k : ℤ) = k' := by rw [← hmod k hk, ← hmod k' hk', h]
    exact_mod_cast this
  have hspread : ∀ k ∈ S, ∀ k' ∈ S, 2 * (z k - z k') < N := by
    intro k hk k' hk'
    obtain ⟨a1, a2⟩ := hred k hk
    obtain ⟨b1, b2⟩ := hred k' hk'
    have h1 : 2 * π * (z k : ℝ) / N - 2 * π * (z k' : ℝ) / N < π := by linarith
    have h2 : 2 * π * ((z k : ℝ) - z k') < π * N := by
      rw [← sub_div, div_lt_iff₀ hNR] at h1
      linarith
    have h3 : 2 * ((z k : ℝ) - z k') < N := by nlinarith [pi_pos]
    exact_mod_cast h3
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image S z hne
  have hmaps : ∀ k ∈ S, (z k - z k₀).toNat ∈ Finset.range ((N + 1) / 2) := by
    intro k hk
    have := hspread k hk k₀ hk₀
    have := hmin k hk
    rw [Finset.mem_range]
    omega
  have hinj' : Set.InjOn (fun k => (z k - z k₀).toNat) S := by
    intro k hk k' hk' h
    have a := hmin k hk
    have b := hmin k' hk'
    simp only at h
    exact hinj hk hk' (by omega)
  have := Finset.card_le_card_of_injOn (fun k => (z k - z k₀).toNat) hmaps hinj'
  simpa using this

/-- With a sign: at most `(N + 1) / 2` indices `k < N` with `s · cos(2πk/N + ψ) < 0`. -/
theorem arc_count_sign (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ≠ 0) (ψ : ℝ) :
    ((Finset.range N).filter (fun k : ℕ => s * cos (2 * π * k / N + ψ) < 0)).card ≤
      (N + 1) / 2 := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine le_trans (Finset.card_le_card ?_) (arc_count N hN (ψ + π))
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h := pos_of_mul_neg_right hk.2 hneg.le
    have e : 2 * π * (k : ℝ) / N + (ψ + π) = (2 * π * k / N + ψ) + π := by ring
    rw [e, cos_add_pi]
    linarith
  · refine le_trans (Finset.card_le_card ?_) (arc_count N hN ψ)
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, neg_of_mul_neg_right hk.2 hpos.le⟩

end LundbergFamilyCap
