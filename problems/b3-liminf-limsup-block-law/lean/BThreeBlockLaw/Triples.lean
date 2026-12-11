import BThreeBlockLaw.Bounded

set_option autoImplicit false

namespace BThreeBlockLaw

open Finset

/-! ### The block count of triples

For a block length `ℓ` let `n_i = |A ∩ [i ℓ, (i + 1) ℓ)|`. A triple `(a, b, c)` with `a` in block
`i ≥ 1`, `b` in block `j ≥ 1` and `c` in block `i + j` has `c > a`, `c > b` and
`a + b + ℓ - c ∈ [1, 3 ℓ - 1]`; by D0 (`IsBThree.unique`) at most two such triples share the value,
so `∑_{1 ≤ i, j ≤ K} n_i n_j n_{i+j} ≤ 6 ℓ`. Uniform in `ℓ` and `K`; no case check. -/

open Classical in
/-- The elements of `A` in the block `[i ℓ, (i + 1) ℓ)`. -/
noncomputable def blk (A : Set ℕ) (ℓ i : ℕ) : Finset ℕ :=
  (Ico (i * ℓ) ((i + 1) * ℓ)).filter (· ∈ A)

theorem mem_blk {A : Set ℕ} {ℓ i a : ℕ} :
    a ∈ blk A ℓ i ↔ (i * ℓ ≤ a ∧ a < (i + 1) * ℓ) ∧ a ∈ A := by
  classical
  simp [blk]

/-- Distinct blocks are disjoint. -/
theorem blk_disjoint (A : Set ℕ) (ℓ : ℕ) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (blk A ℓ i) (blk A ℓ i') := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  rw [mem_blk] at ha ha'
  have h1 : i < i' + 1 := Nat.lt_of_mul_lt_mul_right (ha.1.1.trans_lt ha'.1.2)
  have h2 : i' < i + 1 := Nat.lt_of_mul_lt_mul_right (ha'.1.1.trans_lt ha.1.2)
  omega

/-- The triples `(a, b, c)` with `a` in block `i`, `b` in block `j`, `c` in block `i + j`,
`1 ≤ i, j ≤ K`. -/
noncomputable def triples (A : Set ℕ) (ℓ K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 K ×ˢ Icc 1 K).biUnion fun p => blk A ℓ p.1 ×ˢ (blk A ℓ p.2 ×ˢ blk A ℓ (p.1 + p.2))

/-- The number of triples is the block sum `∑_{i, j} n_i n_j n_{i+j}`. -/
theorem card_triples (A : Set ℕ) (ℓ K : ℕ) :
    (triples A ℓ K).card = ∑ i ∈ Icc 1 K, ∑ j ∈ Icc 1 K,
      (blk A ℓ i).card * (blk A ℓ j).card * (blk A ℓ (i + j)).card := by
  rw [triples, card_biUnion, sum_product]
  · simp only [card_product, mul_assoc]
  · intro p _ q _ hpq
    simp only [Function.onFun]
    rw [disjoint_product]
    by_cases h1 : p.1 = q.1
    · right
      rw [disjoint_product]
      left
      exact blk_disjoint A ℓ fun h2 => hpq (Prod.ext h1 h2)
    · left
      exact blk_disjoint A ℓ h1

/-- The facts used about one triple. -/
theorem triple_facts {A : Set ℕ} {ℓ K a b c : ℕ} (h : (a, b, c) ∈ triples A ℓ K) :
    a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a < c ∧ b < c ∧ c < a + b + ℓ ∧ a + b < c + 2 * ℓ := by
  rw [triples, mem_biUnion] at h
  obtain ⟨⟨i, j⟩, hp, hz⟩ := h
  simp only [mem_product, mem_Icc] at hp hz
  rw [mem_blk, mem_blk, mem_blk] at hz
  obtain ⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩, ⟨⟨c1, c2⟩, hc⟩⟩ := hz
  have hi : ℓ ≤ i * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
  have hj : ℓ ≤ j * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
  have e1 : (i + 1) * ℓ = i * ℓ + ℓ := by ring
  have e2 : (j + 1) * ℓ = j * ℓ + ℓ := by ring
  have e3 : (i + j) * ℓ = i * ℓ + j * ℓ := by ring
  have e4 : (i + j + 1) * ℓ = i * ℓ + j * ℓ + ℓ := by ring
  rw [e1] at a2
  rw [e2] at b2
  rw [e3] at c1
  rw [e4] at c2
  refine ⟨ha, hb, hc, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The block count of triples: `∑_{1 ≤ i, j ≤ K} n_i n_j n_{i+j} ≤ 6 ℓ` for a `B₃` set. -/
theorem card_triples_le {A : Set ℕ} (hA : IsBThree A) (ℓ K : ℕ) :
    (triples A ℓ K).card ≤ 6 * ℓ := by
  classical
  have e : 6 * ℓ = 2 * (range (3 * ℓ)).card := by rw [card_range]; ring
  rw [e]
  refine card_le_mul_card_image_of_maps_to
    (f := fun z : ℕ × ℕ × ℕ => z.1 + z.2.1 + ℓ - z.2.2) ?_ 2 ?_
  · rintro ⟨a, b, c⟩ hz
    have := triple_facts hz
    simp only [mem_range]
    omega
  · intro w _
    set F := (triples A ℓ K).filter fun z => z.1 + z.2.1 + ℓ - z.2.2 = w with hF
    rcases F.eq_empty_or_nonempty with h0 | ⟨⟨a₀, b₀, c₀⟩, hz₀⟩
    · simp [h0]
    · have hsub : F ⊆ {(a₀, b₀, c₀), (b₀, a₀, c₀)} := by
        rintro ⟨a, b, c⟩ hz
        simp only [hF, mem_filter] at hz hz₀
        obtain ⟨ha, hb, hc, hac, hbc, hc1, -⟩ := triple_facts hz.1
        obtain ⟨ha₀, hb₀, hc₀, -, -, hc₀1, -⟩ := triple_facts hz₀.1
        have hsum : a + b + c₀ = a₀ + b₀ + c := by omega
        obtain ⟨rfl, h | h⟩ := hA.unique ha hb hc ha₀ hb₀ hc₀ hac.ne' hbc.ne' hsum
        · obtain ⟨rfl, rfl⟩ := h
          simp
        · obtain ⟨rfl, rfl⟩ := h
          simp
      calc F.card ≤ ({(a₀, b₀, c₀), (b₀, a₀, c₀)} : Finset (ℕ × ℕ × ℕ)).card :=
            card_le_card hsub
        _ ≤ ({(b₀, a₀, c₀)} : Finset (ℕ × ℕ × ℕ)).card + 1 := card_insert_le _ _
        _ = 2 := by rw [card_singleton]

/-- The block count of triples in real form. -/
theorem block_triples {A : Set ℕ} (hA : IsBThree A) (ℓ K : ℕ) :
    ∑ i ∈ Icc 1 K, ∑ j ∈ Icc 1 K,
      ((blk A ℓ i).card : ℝ) * (blk A ℓ j).card * (blk A ℓ (i + j)).card ≤ 6 * ℓ := by
  have h := card_triples_le hA ℓ K
  rw [card_triples] at h
  exact_mod_cast h

end BThreeBlockLaw
