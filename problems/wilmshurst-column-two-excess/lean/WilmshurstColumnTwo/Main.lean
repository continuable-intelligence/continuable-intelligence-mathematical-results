import WilmshurstColumnTwo.Lines

set_option autoImplicit false

/-!
# Main theorem: Wilmshurst's value `3n` is exceeded by `2` in the column `m = 2` for `n ≡ 2 (mod 4)`

The family of `Lines.lean` (Lundberg's family `ε z^n + q + conj q`, with our `q`). For even `n`
every line carries two zeros and each good line (`ε(−1)^j a_j < 0`) two more. For `n = 2h` with
`h` odd the line `j + h` has the same sign `c_{j+h} = c_j` of `c_j = (−1)^j a_j` as the line `j`
(`pair_sign`): `2θ_{j+h} = 2θ_j + π` flips `a_j` and `(−1)^h = −1` flips the sign factor. The
sign of `ε` is the majority sign of `c_j` over the `h` lines `j < h`; since `h` is odd, the
majority has at least `(h + 1)/2` lines, and with their partners at least `h + 1 = n/2 + 1`
lines are good, which gives `2n + 2(n/2 + 1) = 3n + 2` zeros.
-/

namespace WilmshurstColumnTwo

open Polynomial Filter Topology

/-- The pairing of the lines `j` and `j + h`, `n = 2h`, `h` odd: equal signs `c_{j+h} = c_j`. -/
theorem pair_sign (n h j : ℕ) (hnh : n = 2 * h) (hodd : Odd h) :
    (-1 : ℝ) ^ (j + h) * lineA n (j + h) = (-1) ^ j * lineA n j := by
  have hh : h ≠ 0 := by rintro rfl; simp at hodd
  have hnR : (n : ℝ) ≠ 0 := by rw [hnh]; push_cast; positivity
  have hang : 2 * ang n (j + h) = 2 * ang n j + Real.pi := by
    unfold ang
    rw [hnh] at hnR ⊢
    push_cast at hnR ⊢
    field_simp
    ring
  have hA : lineA n (j + h) = -lineA n j := by
    unfold lineA
    rw [hang, Real.cos_add_pi]
    ring
  rw [hA, pow_add, hodd.neg_one_pow]
  ring

/-- The good lines `S ∪ (S + h)` for a set `S ⊆ {0, …, h−1}` of good lines. -/
theorem good_pairs (n h : ℕ) (hnh : n = 2 * h) (hodd : Odd h) (ε : ℝ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range h) (hgood : ∀ j ∈ S, ε * ((-1) ^ j * lineA n j) < 0) :
    ∃ G : Finset ℕ, G ⊆ Finset.range n ∧ G.card = 2 * S.card ∧
      ∀ j ∈ G, ε * (-1) ^ j * lineA n j < 0 := by
  refine ⟨S ∪ S.image (· + h), ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · have := Finset.mem_range.mp (hS hj); exact Finset.mem_range.mpr (by omega)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_range.mp (hS hi); exact Finset.mem_range.mpr (by omega)
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective h)]
    · ring
    · rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj'
      have := Finset.mem_range.mp (hS hj)
      omega
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · rw [mul_assoc]; exact hgood j hj
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [mul_assoc, pair_sign n h i hnh hodd]
      exact hgood i hi

/-- The hypothesis telescope of `main` is satisfiable (`n = 6`). -/
theorem hyp_telescope : ∃ n : ℕ, ∃ (_ : 3 ≤ n), ∃ (_ : n % 4 = 2), True :=
  ⟨6, by norm_num, by norm_num, trivial⟩

/-- Column `m = 2`: `N(n, 2) ≥ 3n + 2` for every `n ≥ 3` with `n ≡ 2 (mod 4)`. -/
theorem main : Statement := by
  intro n hn hmod
  have hw : wilmshurst n 2 + 2 = 3 * n + 2 := by unfold wilmshurst; omega
  rw [hw]
  obtain ⟨h, hnh⟩ : ∃ h, n = 2 * h := ⟨n / 2, by omega⟩
  have hodd : Odd h := ⟨h / 2, by omega⟩
  have heven : Even n := ⟨h, by omega⟩
  have hev := eventually_lines n hn
  have hc : ∀ j, (-1 : ℝ) ^ j * lineA n j ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (lineA_ne_zero n j (by omega))
  set P := (Finset.range h).filter (fun j => 0 < (-1 : ℝ) ^ j * lineA n j) with hP
  set N := (Finset.range h).filter (fun j => ¬ 0 < (-1 : ℝ) ^ j * lineA n j) with hN
  have hPN : P.card + N.card = h := by
    rw [hP, hN, Finset.card_filter_add_card_filter_not, Finset.card_range]
  by_cases hbig : h < 2 * P.card
  · -- `ε < 0`: the lines with `c_j > 0` and their partners are good
    have hmono : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_lt hx
    obtain ⟨ε, hlines, hεneg⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
    have hεneg' : ε < 0 := hεneg
    obtain ⟨G, hG, hGc, hgood⟩ := good_pairs n h hnh hodd ε P (Finset.filter_subset _ _)
      (fun j hj => mul_neg_of_neg_of_pos hεneg' (Finset.mem_filter.mp hj).2)
    obtain ⟨hp, hq, hfin, -, hcount⟩ := valence_lower n hn ε hεneg'.ne hlines G hG hgood
    exact ⟨pPoly n ε, qPoly n, hp, hq, hfin, by have := hcount heven; omega⟩
  · -- `ε > 0`: the lines with `c_j < 0` and their partners are good
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
    obtain ⟨ε, hlines, hεpos⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
    have hεpos' : 0 < ε := hεpos
    obtain ⟨G, hG, hGc, hgood⟩ := good_pairs n h hnh hodd ε N (Finset.filter_subset _ _)
      (fun j hj => mul_neg_of_pos_of_neg hεpos'
        (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (hc j)))
    obtain ⟨hp, hq, hfin, -, hcount⟩ := valence_lower n hn ε hεpos'.ne' hlines G hG hgood
    have hNbig : h < 2 * N.card := by
      rcases hodd with ⟨t, ht⟩
      omega
    exact ⟨pPoly n ε, qPoly n, hp, hq, hfin, by have := hcount heven; omega⟩

end WilmshurstColumnTwo
