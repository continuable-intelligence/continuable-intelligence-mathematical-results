import BThreeBlockLaw.Statement

set_option autoImplicit false

namespace BThreeBlockLaw

open Finset Filter

/-! ### The normalised count of a `B₃` set is bounded

`sec`, `mem_sec`, `IsBThree.triple`, `IsBThree.unique`, `card_pow_le` and `ncard_eq` are copied
from the published note on the lower limit of a B3 set (library BThreeLowerLimit), with the
same definition of a `B₃` set; `isBoundedUnder_le` follows `isBoundedUnder` of the same published note. -/

open Classical in
/-- The elements of `A` between `1` and `N`. -/
noncomputable def sec (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (· ∈ A)

theorem mem_sec {A : Set ℕ} {N a : ℕ} : a ∈ sec A N ↔ (1 ≤ a ∧ a ≤ N) ∧ a ∈ A := by
  classical
  simp [sec]

/-- Equal sums of three elements have equal multisets of summands. -/
theorem IsBThree.triple {A : Set ℕ} (hA : IsBThree A) {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A) (h : a + b + c = d + e + f) :
    ({a, b, c} : Multiset ℕ) = {d, e, f} := by
  apply hA
  · simp [ha, hb, hc]
  · simp [hd, he, hf]
  · simp
  · simp
  · simpa [add_assoc] using h

/-- An integer has at most two representations `a + b - c` with `c` different from
`a` and `b`. -/
theorem IsBThree.unique {A : Set ℕ} (hA : IsBThree A) {a b c d e f : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A) (hca : c ≠ a) (hcb : c ≠ b)
    (h : a + b + f = d + e + c) : c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  have key := hA.triple ha hb hf hd he hc h
  have h1 : c ∈ ({a, b, f} : Multiset ℕ) := by rw [key]; simp
  have h2 : a ∈ ({d, e, c} : Multiset ℕ) := by rw [← key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
  omega

/-- A crude bound for the counting function of a `B₃` set: at most `27` ordered triples of
`A ∩ [1, N]` share a sum, and the sums lie in `[0, 3N]`. -/
theorem card_pow_le {A : Set ℕ} (hA : IsBThree A) (N : ℕ) :
    (sec A N).card ^ 3 ≤ 27 * (3 * N + 1) := by
  classical
  have e : (sec A N).card ^ 3 = (sec A N ×ˢ (sec A N ×ˢ sec A N)).card := by
    simp only [card_product]
    ring
  have e' : 3 * N + 1 = (range (3 * N + 1)).card := by simp
  rw [e, e']
  refine card_le_mul_card_image_of_maps_to (f := fun p => p.1 + p.2.1 + p.2.2) ?_ 27 ?_
  · rintro ⟨a, b, c⟩ hp
    simp only [mem_product] at hp
    have h1 := (mem_sec.1 hp.1).1.2
    have h2 := (mem_sec.1 hp.2.1).1.2
    have h3 := (mem_sec.1 hp.2.2).1.2
    simp only [mem_range]
    omega
  · intro s _
    set F := (sec A N ×ˢ (sec A N ×ˢ sec A N)).filter fun p => p.1 + p.2.1 + p.2.2 = s with hF
    rcases F.eq_empty_or_nonempty with h0 | ⟨⟨a, b, c⟩, hz⟩
    · simp [h0]
    · set E : Finset ℕ := {a, b, c} with hE
      have hsub : F ⊆ E ×ˢ (E ×ˢ E) := by
        rintro ⟨a', b', c'⟩ hz'
        simp only [hF, mem_filter, mem_product] at hz hz'
        have key := hA.triple (mem_sec.1 hz'.1.1).2 (mem_sec.1 hz'.1.2.1).2
          (mem_sec.1 hz'.1.2.2).2 (mem_sec.1 hz.1.1).2 (mem_sec.1 hz.1.2.1).2
          (mem_sec.1 hz.1.2.2).2 (hz'.2.trans hz.2.symm)
        have mem : ∀ x ∈ ({a', b', c'} : Multiset ℕ), x ∈ E := by
          intro x hx
          rw [key] at hx
          simpa [hE] using hx
        simp only [mem_product]
        exact ⟨mem _ (by simp), mem _ (by simp), mem _ (by simp)⟩
      have h3 : E.card ≤ 3 := card_le_three
      calc F.card ≤ (E ×ˢ (E ×ˢ E)).card := card_le_card hsub
        _ = E.card * (E.card * E.card) := by simp only [card_product]
        _ ≤ 3 * (3 * 3) := by gcongr
        _ = 27 := by norm_num

/-- The counting function of the statement as the cardinality of `sec`. -/
theorem ncard_eq (A : Set ℕ) (N : ℕ) : (A ∩ Set.Icc 1 N).ncard = (sec A N).card := by
  have e : A ∩ Set.Icc 1 N = (sec A N : Set ℕ) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, mem_sec]
    tauto
  rw [e, Set.ncard_coe_finset]

/-- The cube of a real cube root (nonnegative base). -/
theorem cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The block profile is nonnegative. -/
theorem profile_nonneg (r : ℝ) (i : ℕ) : 0 ≤ blockProfile r i :=
  le_max_left _ _

/-- The normalised count is nonnegative. -/
theorem ratio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ ratio A N :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Pointwise: the normalised count of a `B₃` set is at most `5` (since
`A(N) ^ 3 ≤ 27 (3 N + 1) ≤ 125 N`). -/
theorem ratio_le_five {A : Set ℕ} (hA : IsBThree A) {N : ℕ} (hN : 1 ≤ N) : ratio A N ≤ 5 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [ratio, ncard_eq, div_le_iff₀ hpos]
  refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
  have h : ((sec A N).card : ℝ) ^ 3 ≤ 27 * (3 * N + 1) := by exact_mod_cast card_pow_le hA N
  rw [mul_pow, cbrt_cube (by linarith)]
  linarith

/-- The normalised count of a `B₃` set is bounded above. -/
theorem isBoundedUnder_le {A : Set ℕ} (hA : IsBThree A) :
    IsBoundedUnder (· ≤ ·) atTop (ratio A) := by
  refine ⟨5, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact ratio_le_five hA hN

/-- The normalised count is bounded below (by `0`). -/
theorem isBoundedUnder_ge (A : Set ℕ) : IsBoundedUnder (· ≥ ·) atTop (ratio A) :=
  ⟨0, eventually_map.2 (Eventually.of_forall fun N => ratio_nonneg A N)⟩

/-- For a `B₃` set the lower limit is nonnegative. -/
theorem lowerLimit_nonneg {A : Set ℕ} (hA : IsBThree A) : 0 ≤ lowerLimit A :=
  le_liminf_of_le (isBoundedUnder_le hA).isCoboundedUnder_ge
    (Eventually.of_forall fun N => ratio_nonneg A N)

/-- For a `B₃` set the lower limit is at most the upper limit (both are genuine limits by U). -/
theorem lowerLimit_le_upperLimit {A : Set ℕ} (hA : IsBThree A) :
    lowerLimit A ≤ upperLimit A :=
  liminf_le_limsup (isBoundedUnder_le hA) (isBoundedUnder_ge A)

/-- For a `B₃` set the upper limit is at most `5`. -/
theorem upperLimit_le_five {A : Set ℕ} (hA : IsBThree A) : upperLimit A ≤ 5 :=
  limsup_le_of_le (isBoundedUnder_ge A).isCoboundedUnder_le
    (eventually_atTop.2 ⟨1, fun _ hN => ratio_le_five hA hN⟩)

end BThreeBlockLaw
