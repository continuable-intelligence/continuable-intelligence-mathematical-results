import HadwigerAndPlane.CapChainStarts

set_option autoImplicit false

/-!
# Four starts on a coset and a chain that pays its closing planes

For a cap `S` in a finite
ZMod 2-module `V`, `T_e = S ∩ (S + e)`; a direction `e` is outer when `e ≠ 0` and `e ∉ S`.

* `exists_shift_direction`: a minimiser of `a ∑ᵢ |T_(d + cᵢ)| + g d` over the directions `d` off a
  set `X` with every `d + cᵢ` outer.
* `exists_insert_start_growth`, `sum_four_add_card_capPlanes_eq`: a clique start inserted into a
  pair family, with the growth record of the family.
* `card_mul_le_of_four_starts`: four starts in pairwise plane-free directions.
* `card_mul_le_of_three_starts_paid`: three starts whose closing pair pays its planes.
* `pair_products_le_of_four_halves`, `pair_products_le_of_three_halves`: the loss of exact starts.
* `le_cm_of_cap_of_coset`: the coset `d + {0, w, f, w + f}` with `w, w + f ∈ S` and `d, d + w`
  off the plane set of `f`; four plane-free starts and one numerical condition give
  `t ≤ cm (capGraph S)`.
* `le_cm_of_cap_of_paid_chain`: the chain `d, d + w, d + f` whose closing pair pays its planes,
  with no excluded set; one numerical condition gives `t ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_sixteen`, `two_pow_thirteen_le_cm_of_sixteen`,
  `two_pow_le_eight_mul_cm_of_le_sixteen`, `not_eight_mul_cm_add_four_lt_of_le_sixteen`,
  `card_le_eight_mul_cm_of_cap_quotient_of_le_sixteen`: every cap in a space of `2 ^ 16`
  elements has `2 ^ 16 ≤ 8 cm`.

No enumeration: every bound is a double count, a minimiser over a set of directions or of
translates, a split by one functional, or one linear inequality in `|S|` on each interval of a
fixed cover, checked by `omega` after a chord.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The shift minimiser: for shifts `c : Fin k → V`, a set `X`, a weight `a` and a cost `g`,
a direction `d ∉ X` with every `d + c i` outer and
`(a ∑ᵢ |T_(d + c i)| + g d) (|V| - k (|S| + 1) - |X|) ≤ a k |S|² + ∑ₑ g e`. -/
theorem exists_shift_direction [Fintype V] [DecidableEq V] (S X : Finset V) {k : ℕ}
    (c : Fin k → V) (a : ℕ) (g : V → ℕ)
    (hpos : k * (S.card + 1) + X.card < Fintype.card V) :
    ∃ d : V, d ∉ X ∧ (∀ i, d + c i ≠ 0 ∧ d + c i ∉ S) ∧
      (a * ∑ i, (S.filter fun x => x + (d + c i) ∈ S).card + g d) *
          (Fintype.card V - k * (S.card + 1) - X.card) ≤
        a * (k * (S.card * S.card)) + ∑ e : V, g e := by
  set Y := (univ : Finset (Fin k)).biUnion fun i => (insert 0 S).image fun x => x + c i
    with hY
  have hYc : Y.card ≤ k * (S.card + 1) := by
    have h1 : Y.card ≤ ∑ i : Fin k, ((insert 0 S).image fun x => x + c i).card := card_biUnion_le
    have h2 : ∑ i : Fin k, ((insert 0 S).image fun x => x + c i).card ≤
        ∑ _i : Fin k, (S.card + 1) :=
      sum_le_sum fun i _ => card_image_le.trans (card_insert_le 0 S)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hBc : (X ∪ Y).card ≤ X.card + k * (S.card + 1) := (card_union_le X Y).trans (by omega)
  have hAc : Fintype.card V - k * (S.card + 1) - X.card ≤ (X ∪ Y)ᶜ.card := by
    rw [card_compl]
    omega
  have hne : (X ∪ Y)ᶜ.Nonempty := card_pos.1 (by omega)
  set F : V → ℕ := fun e => a * ∑ i, (S.filter fun x => x + (e + c i) ∈ S).card + g e with hF
  obtain ⟨d, hdB, hdmin⟩ := exists_min_image (X ∪ Y)ᶜ F hne
  have hshift : ∀ i : Fin k, ∑ e : V, (S.filter fun x => x + (e + c i) ∈ S).card =
      S.card * S.card := by
    intro i
    rw [← sum_card_filter_add_mem S]
    exact Fintype.sum_equiv (Equiv.addRight (c i)) _ _ fun _ => rfl
  have hcomm : ∑ e : V, ∑ i, (S.filter fun x => x + (e + c i) ∈ S).card =
      k * (S.card * S.card) := by
    rw [sum_comm, sum_congr rfl fun i _ => hshift i, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hsum : ∑ e : V, F e = a * (k * (S.card * S.card)) + ∑ e : V, g e := by
    simp only [hF]
    rw [sum_add_distrib, ← mul_sum, hcomm]
  have hdn : d ∉ X ∪ Y := mem_compl.1 hdB
  refine ⟨d, fun h => hdn (mem_union_left _ h), fun i => ?_, ?_⟩
  · have hmem : ∀ y ∈ insert 0 S, d + c i = y → False := fun y hy h =>
      hdn (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _,
        mem_image.2 ⟨y, hy, by rw [← h, add_add_cancel_two]⟩⟩))
    exact ⟨fun h => hmem 0 (mem_insert_self _ _) h, fun h => hmem _ (mem_insert_of_mem h) rfl⟩
  · change F d * _ ≤ _
    calc F d * (Fintype.card V - k * (S.card + 1) - X.card)
        ≤ F d * (X ∪ Y)ᶜ.card := Nat.mul_le_mul_left _ hAc
      _ = ∑ _e ∈ (X ∪ Y)ᶜ, F d := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ (X ∪ Y)ᶜ, F e := sum_le_sum hdmin
      _ ≤ ∑ e : V, F e := sum_le_sum_of_subset (subset_univ _)
      _ = _ := hsum

/-- A clique start inserted into a pair family with its growth record: the new family contains
the old one, its new pairs lie in the direction `e`, it grows by at most `|R|`, and
`|V| (|P| + |R|) ≤ |V| |P'| + |R| ∑_{p ∈ P} (4 + |capPlanes S p.2 e|)`. -/
theorem exists_insert_start_growth [Fintype V] [DecidableEq V] {S D R : Finset V}
    {P : Finset (V × V)} {e : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hP : IsPairFamily S D P) (heD : e ∈ D) (hRS : R ⊆ S) (hRe : ∀ x ∈ R, x + e ∉ R) :
    ∃ P' : Finset (V × V), IsPairFamily S D P' ∧ P ⊆ P' ∧ (∀ p ∈ P', p ∉ P → p.2 = e) ∧
      P'.card ≤ P.card + R.card ∧
      Fintype.card V * (P.card + R.card) ≤
        Fintype.card V * P'.card + R.card * ∑ p ∈ P, (4 + (capPlanes S p.2 e).card) := by
  obtain ⟨R', a, hR'R, hP', hdisj, hmass⟩ := exists_insert_start hcap hP heD hRS hRe
  have hc : (P ∪ R'.image fun y => (y + a, e)).card = P.card + R'.card := by
    rw [card_union_of_disjoint hdisj,
      card_image_of_injective _ fun x y h => add_right_cancel (Prod.mk.inj h).1]
  have hR'c := card_le_card hR'R
  refine ⟨P ∪ R'.image fun y => (y + a, e), hP', subset_union_left, fun p hp hpP => ?_,
    by rw [hc]; omega, ?_⟩
  · rcases mem_union.1 hp with h | h
    · exact absurd h hpP
    · obtain ⟨y, -, rfl⟩ := mem_image.1 h
      rfl
  · rw [hc]
    linarith [hmass]

omit [Module (ZMod 2) V] in
/-- The cost of an insertion along `e` into a family whose directions carry no plane with `e`. -/
theorem sum_four_add_card_capPlanes_eq [DecidableEq V] {S : Finset V} (P : Finset (V × V))
    (e : V) (h : ∀ p ∈ P, capPlanes S p.2 e = ∅) :
    ∑ p ∈ P, (4 + (capPlanes S p.2 e).card) = 4 * P.card := by
  calc ∑ p ∈ P, (4 + (capPlanes S p.2 e).card) = ∑ _p ∈ P, 4 :=
        sum_congr rfl fun p hp => by rw [h p hp, card_empty, add_zero]
    _ = 4 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Four clique starts in pairwise plane-free outer directions:
`|V| (|R₁| + |R₂| + |R₃| + |R₄|) ≤ |V| cm + 4 ∑_{i < j} |Rᵢ| |Rⱼ|`. -/
theorem card_mul_le_of_four_starts [Fintype V] [DecidableEq V] {S R1 R2 R3 R4 : Finset V}
    {d1 d2 d3 d4 : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hd1 : d1 ≠ 0 ∧ d1 ∉ S) (hd2 : d2 ≠ 0 ∧ d2 ∉ S) (hd3 : d3 ≠ 0 ∧ d3 ∉ S)
    (hd4 : d4 ≠ 0 ∧ d4 ∉ S) (hR1S : R1 ⊆ S) (hR1d : ∀ x ∈ R1, x + d1 ∉ R1) (hR2S : R2 ⊆ S)
    (hR2d : ∀ x ∈ R2, x + d2 ∉ R2) (hR3S : R3 ⊆ S) (hR3d : ∀ x ∈ R3, x + d3 ∉ R3)
    (hR4S : R4 ⊆ S) (hR4d : ∀ x ∈ R4, x + d4 ∉ R4)
    (h12 : capPlanes S d1 d2 = ∅) (h13 : capPlanes S d1 d3 = ∅) (h14 : capPlanes S d1 d4 = ∅)
    (h23 : capPlanes S d2 d3 = ∅) (h24 : capPlanes S d2 d4 = ∅)
    (h34 : capPlanes S d3 d4 = ∅) :
    Fintype.card V * (R1.card + R2.card + R3.card + R4.card) ≤
      Fintype.card V * connectedMatchingNumber (capGraph S) +
        4 * (R1.card * R2.card + R1.card * R3.card + R1.card * R4.card + R2.card * R3.card +
          R2.card * R4.card + R3.card * R4.card) := by
  have hDo : ∀ e ∈ ({d1, d2, d3, d4} : Finset V), e ≠ 0 ∧ e ∉ S := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
  have h1D : d1 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have h2D : d2 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have h3D : d3 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have h4D : d4 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have hP0 : IsPairFamily S {d1, d2, d3, d4} (R1.image fun x => (x, d1)) :=
    isPairFamily_clique hcap hR1S hR1d h1D
  have hP0c : (R1.image fun x => (x, d1)).card = R1.card :=
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  have hP0d : ∀ p ∈ R1.image (fun x => (x, d1)), p.2 = d1 := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    rfl
  obtain ⟨P1, hP1, -, hP1n, hP1c, hm1⟩ := exists_insert_start_growth hcap hP0 h2D hR2S hR2d
  rw [sum_four_add_card_capPlanes_eq _ _ fun p hp => by rw [hP0d p hp]; exact h12, hP0c] at hm1
  rw [hP0c] at hP1c
  have hP1d : ∀ p ∈ P1, p.2 = d1 ∨ p.2 = d2 := fun p hp => by
    by_cases h : p ∈ R1.image fun x => (x, d1)
    · exact Or.inl (hP0d p h)
    · exact Or.inr (hP1n p hp h)
  have hf2 : ∀ p ∈ P1, capPlanes S p.2 d3 = ∅ := fun p hp => by
    rcases hP1d p hp with h | h
    · rw [h]; exact h13
    · rw [h]; exact h23
  obtain ⟨P2, hP2, -, hP2n, hP2c, hm2⟩ := exists_insert_start_growth hcap hP1 h3D hR3S hR3d
  rw [sum_four_add_card_capPlanes_eq _ _ hf2] at hm2
  have hP2d : ∀ p ∈ P2, p.2 = d1 ∨ p.2 = d2 ∨ p.2 = d3 := fun p hp => by
    by_cases h : p ∈ P1
    · rcases hP1d p h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (hP2n p hp h))
  have hf3 : ∀ p ∈ P2, capPlanes S p.2 d4 = ∅ := fun p hp => by
    rcases hP2d p hp with h | h | h
    · rw [h]; exact h14
    · rw [h]; exact h24
    · rw [h]; exact h34
  obtain ⟨P3, hP3, -, -, -, hm3⟩ := exists_insert_start_growth hcap hP2 h4D hR4S hR4d
  rw [sum_four_add_card_capPlanes_eq _ _ hf3] at hm3
  have hcm := Nat.mul_le_mul_left (Fintype.card V) (le_cm_of_pairFamily hDo hP3)
  have a1 := Nat.mul_le_mul_left R3.card hP1c
  have a2 : R4.card * P2.card ≤ R4.card * (R1.card + R2.card + R3.card) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith [hm1, hm2, hm3, a1, a2, hcm]

/-- Three clique starts along `d₁, d₂, d₃` with `(d₁, d₂)` and `(d₂, d₃)` plane-free; the pair
`(d₁, d₃)` pays its planes:
`|V| (|R₁| + |R₂| + |R₃|) ≤ |V| cm + 4 ∑_{i < j} |Rᵢ| |Rⱼ| + |R₁| |R₃| |capPlanes S d₁ d₃|`. -/
theorem card_mul_le_of_three_starts_paid [Fintype V] [DecidableEq V] {S R1 R2 R3 : Finset V}
    {d1 d2 d3 : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hd1 : d1 ≠ 0 ∧ d1 ∉ S) (hd2 : d2 ≠ 0 ∧ d2 ∉ S) (hd3 : d3 ≠ 0 ∧ d3 ∉ S)
    (hR1S : R1 ⊆ S) (hR1d : ∀ x ∈ R1, x + d1 ∉ R1) (hR2S : R2 ⊆ S)
    (hR2d : ∀ x ∈ R2, x + d2 ∉ R2) (hR3S : R3 ⊆ S) (hR3d : ∀ x ∈ R3, x + d3 ∉ R3)
    (h12 : capPlanes S d1 d2 = ∅) (h23 : capPlanes S d2 d3 = ∅) :
    Fintype.card V * (R1.card + R2.card + R3.card) ≤
      Fintype.card V * connectedMatchingNumber (capGraph S) +
        4 * (R1.card * R2.card + R1.card * R3.card + R2.card * R3.card) +
          R1.card * R3.card * (capPlanes S d1 d3).card := by
  have hDo : ∀ e ∈ ({d1, d2, d3} : Finset V), e ≠ 0 ∧ e ∉ S := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd3
  have h1D : d1 ∈ ({d1, d2, d3} : Finset V) := by simp
  have h2D : d2 ∈ ({d1, d2, d3} : Finset V) := by simp
  have h3D : d3 ∈ ({d1, d2, d3} : Finset V) := by simp
  have hinj1 : Set.InjOn (fun x : V => (x, d1)) R1 := fun x _ y _ hxy => (Prod.mk.inj hxy).1
  have hP0 : IsPairFamily S {d1, d2, d3} (R1.image fun x => (x, d1)) :=
    isPairFamily_clique hcap hR1S hR1d h1D
  have hP0c : (R1.image fun x => (x, d1)).card = R1.card :=
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  have hP0d : ∀ p ∈ R1.image (fun x => (x, d1)), p.2 = d1 := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    rfl
  obtain ⟨P1, hP1, hP01, hP1n, hP1c, hm1⟩ := exists_insert_start_growth hcap hP0 h2D hR2S hR2d
  rw [sum_four_add_card_capPlanes_eq _ _ fun p hp => by rw [hP0d p hp]; exact h12, hP0c] at hm1
  rw [hP0c] at hP1c
  have hpl : ∑ p ∈ P1, (capPlanes S p.2 d3).card =
      ∑ p ∈ R1.image (fun x => (x, d1)), (capPlanes S p.2 d3).card := by
    rw [← sum_sdiff hP01]
    have hz : ∑ p ∈ P1 \ R1.image (fun x => (x, d1)), (capPlanes S p.2 d3).card = 0 := by
      refine sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hp0⟩ := mem_sdiff.1 hp
      rw [hP1n p hp1 hp0, h23, card_empty]
    rw [hz, zero_add]
  have hsum : ∑ p ∈ P1, (4 + (capPlanes S p.2 d3).card) =
      4 * P1.card + R1.card * (capPlanes S d1 d3).card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hpl,
      sum_image_snd_eq hinj1 (fun _ _ => rfl) (fun e => (capPlanes S e d3).card)]
    ring
  obtain ⟨P2, hP2, -, -, -, hm2⟩ := exists_insert_start_growth hcap hP1 h3D hR3S hR3d
  rw [hsum] at hm2
  have hcm := Nat.mul_le_mul_left (Fintype.card V) (le_cm_of_pairFamily hDo hP2)
  have a1 := Nat.mul_le_mul_left R3.card hP1c
  nlinarith [hm1, hm2, a1, hcm]


/-- Four exact starts `rᵢ = s - lᵢ` with `2 lᵢ ≤ s`: `4 ∑_{i < j} rᵢ rⱼ + 9 s ∑ lᵢ ≤ 24 s²`, from
`4 lᵢ lⱼ ≤ s (lᵢ + lⱼ)`. -/
theorem pair_products_le_of_four_halves {s r1 r2 r3 r4 l1 l2 l3 l4 : ℕ} (e1 : r1 + l1 = s)
    (e2 : r2 + l2 = s) (e3 : r3 + l3 = s) (e4 : r4 + l4 = s) (b1 : 2 * l1 ≤ s)
    (b2 : 2 * l2 ≤ s) (b3 : 2 * l3 ≤ s) (b4 : 2 * l4 ≤ s) :
    4 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) +
      9 * s * (l1 + l2 + l3 + l4) ≤ 24 * (s * s) := by
  have z1 : (r1 : ℤ) = s - l1 := by omega
  have z2 : (r2 : ℤ) = s - l2 := by omega
  have z3 : (r3 : ℤ) = s - l3 := by omega
  have z4 : (r4 : ℤ) = s - l4 := by omega
  have k12 : (0 : ℤ) ≤ l1 * (s - 2 * l2) := mul_nonneg (by positivity) (by omega)
  have k13 : (0 : ℤ) ≤ l1 * (s - 2 * l3) := mul_nonneg (by positivity) (by omega)
  have k14 : (0 : ℤ) ≤ l1 * (s - 2 * l4) := mul_nonneg (by positivity) (by omega)
  have k21 : (0 : ℤ) ≤ l2 * (s - 2 * l1) := mul_nonneg (by positivity) (by omega)
  have k23 : (0 : ℤ) ≤ l2 * (s - 2 * l3) := mul_nonneg (by positivity) (by omega)
  have k24 : (0 : ℤ) ≤ l2 * (s - 2 * l4) := mul_nonneg (by positivity) (by omega)
  have k31 : (0 : ℤ) ≤ l3 * (s - 2 * l1) := mul_nonneg (by positivity) (by omega)
  have k32 : (0 : ℤ) ≤ l3 * (s - 2 * l2) := mul_nonneg (by positivity) (by omega)
  have k34 : (0 : ℤ) ≤ l3 * (s - 2 * l4) := mul_nonneg (by positivity) (by omega)
  have k41 : (0 : ℤ) ≤ l4 * (s - 2 * l1) := mul_nonneg (by positivity) (by omega)
  have k42 : (0 : ℤ) ≤ l4 * (s - 2 * l2) := mul_nonneg (by positivity) (by omega)
  have k43 : (0 : ℤ) ≤ l4 * (s - 2 * l3) := mul_nonneg (by positivity) (by omega)
  zify
  rw [z1, z2, z3, z4]
  linarith only [k12, k13, k14, k21, k23, k24, k31, k32, k34, k41, k42, k43]

/-- Three exact starts `rᵢ = s - lᵢ` with `2 lᵢ ≤ s`: `4 ∑_{i < j} rᵢ rⱼ + 6 s ∑ lᵢ ≤ 12 s²`. -/
theorem pair_products_le_of_three_halves {s r1 r2 r3 l1 l2 l3 : ℕ} (e1 : r1 + l1 = s)
    (e2 : r2 + l2 = s) (e3 : r3 + l3 = s) (b1 : 2 * l1 ≤ s) (b2 : 2 * l2 ≤ s)
    (b3 : 2 * l3 ≤ s) :
    4 * (r1 * r2 + r1 * r3 + r2 * r3) + 6 * s * (l1 + l2 + l3) ≤ 12 * (s * s) := by
  have z1 : (r1 : ℤ) = s - l1 := by omega
  have z2 : (r2 : ℤ) = s - l2 := by omega
  have z3 : (r3 : ℤ) = s - l3 := by omega
  have k12 : (0 : ℤ) ≤ l1 * (s - 2 * l2) := mul_nonneg (by positivity) (by omega)
  have k13 : (0 : ℤ) ≤ l1 * (s - 2 * l3) := mul_nonneg (by positivity) (by omega)
  have k21 : (0 : ℤ) ≤ l2 * (s - 2 * l1) := mul_nonneg (by positivity) (by omega)
  have k23 : (0 : ℤ) ≤ l2 * (s - 2 * l3) := mul_nonneg (by positivity) (by omega)
  have k31 : (0 : ℤ) ≤ l3 * (s - 2 * l1) := mul_nonneg (by positivity) (by omega)
  have k32 : (0 : ℤ) ≤ l3 * (s - 2 * l2) := mul_nonneg (by positivity) (by omega)
  zify
  rw [z1, z2, z3]
  linarith only [k12, k13, k21, k23, k31, k32]

/-- The coset law: `f` an outer direction of least `|T_f|`, `w` with `w, w + f ∈ S`, and the
coset `d + {0, w, f, w + f}` with `d` and `d + w` off the plane set of `f`: the six pairs carry
no plane, the exact starts `|Rᵢ| = |S| - |Lᵢ|` with `2 |Lᵢ| ≤ |S|` lose
`(|V| - 9 |S|) ∑ |Lᵢ|`, and one numerical condition gives `t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_coset [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t l κ : ℕ} (h2t : 2 * t ≤ Fintype.card V)
    (hl : S.card * S.card - S.card < 2 * (l + 1) * (Fintype.card V - 1 - S.card))
    (hpos : 4 * (S.card + 1) + 4 * (1 + l.choose 2) < Fintype.card V)
    (hκ : κ ≤ 9 * S.card)
    (hmain : 2 * t * Fintype.card V + 48 * (S.card * S.card) +
      (Fintype.card V - κ) * (4 * (S.card * S.card) /
        (Fintype.card V - 4 * (S.card + 1) - 4 * (1 + l.choose 2))) ≤
      8 * S.card * Fintype.card V) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hN : 0 < Fintype.card V := by omega
  obtain ⟨f, hf0, hfS, -, hfmass⟩ := exists_outer_of_mass (S := S) ∅
    (by rw [card_empty]; omega)
  rw [card_empty, Nat.sub_zero] at hfmass
  obtain ⟨L, -, -, -, -, hTL, hplanes⟩ := exists_half (S := S) hf0
  by_cases hT : (S.filter fun x => x + f ∈ S) = ∅
  · have := card_le_two_mul_cm_of_filter_eq_empty hf0 hfS hT
    omega
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hT
  obtain ⟨hwS, hwfS⟩ := mem_filter.1 hw
  have hLl : L.card ≤ l := by
    by_contra h
    have h1 : 2 * (l + 1) * (Fintype.card V - 1 - S.card) ≤
        2 * L.card * (Fintype.card V - 1 - S.card) := Nat.mul_le_mul_right _ (by omega)
    rw [hTL] at hfmass
    exact absurd (lt_of_lt_of_le hl (h1.trans hfmass)) (lt_irrefl _)
  set Z := ((L ×ˢ L).image fun p => p.1 + p.2) ∪ ((L ×ˢ L).image fun p => p.1 + p.2 + f)
    with hZ
  have hZc : Z.card ≤ 2 * (1 + l.choose 2) := by
    have h1 := card_image_add_le L
    have h2 : ((L ×ˢ L).image fun p => p.1 + p.2 + f).card ≤
        ((L ×ˢ L).image fun p => p.1 + p.2).card := by
      have himg : ((L ×ˢ L).image fun p => p.1 + p.2 + f) =
          ((L ×ˢ L).image fun p => p.1 + p.2).image (fun z => z + f) := by
        rw [image_image]
        rfl
      rw [himg]
      exact card_image_le
    have h3 := card_union_le ((L ×ˢ L).image fun p => p.1 + p.2)
      ((L ×ˢ L).image fun p => p.1 + p.2 + f)
    rw [← hZ] at h3
    have h4 : L.card.choose 2 ≤ l.choose 2 := Nat.choose_le_choose 2 hLl
    omega
  have hZf : ∀ e : V, e ∉ Z → capPlanes S f e = ∅ := fun e he =>
    eq_empty_of_forall_notMem fun a ha => by
      obtain ⟨u, hu, v, hv, h⟩ := hplanes e a ha
      rcases h with h | h
      · exact he (mem_union_left _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, h.symm⟩))
      · exact he (mem_union_right _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, h.symm⟩))
  have hXc : (Z ∪ Z.image fun z => z + w).card ≤ 4 * (1 + l.choose 2) := by
    have h1 := card_union_le Z (Z.image fun z => z + w)
    have h2 : (Z.image fun z => z + w).card ≤ Z.card := card_image_le
    omega
  obtain ⟨d, hdX, hout, hdmass⟩ := exists_shift_direction S (Z ∪ Z.image fun z => z + w)
    (![0, w, f, w + f] : Fin 4 → V) 1 (fun _ => 0) (by omega)
  have e0 : (![0, w, f, w + f] : Fin 4 → V) 0 = 0 := rfl
  have e1 : (![0, w, f, w + f] : Fin 4 → V) 1 = w := rfl
  have e2 : (![0, w, f, w + f] : Fin 4 → V) 2 = f := rfl
  have e3 : (![0, w, f, w + f] : Fin 4 → V) 3 = w + f := rfl
  have hd := hout 0
  have hdw := hout 1
  have hdf := hout 2
  have hdwf := hout 3
  rw [e0, add_zero] at hd
  rw [e1] at hdw
  rw [e2] at hdf
  rw [e3] at hdwf
  simp only [Fin.sum_univ_four, e0, e1, e2, e3, add_zero, one_mul, sum_const_zero] at hdmass
  have hdZ : d ∉ Z := fun h => hdX (mem_union_left _ h)
  have hdwZ : d + w ∉ Z := fun h =>
    hdX (mem_union_right _ (mem_image.2 ⟨d + w, h, add_add_cancel_two d w⟩))
  have h12 : capPlanes S d (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  have h13 : capPlanes S d (d + f) = ∅ := by
    rw [capPlanes_add_right_self, capPlanes_comm]
    exact hZf d hdZ
  have h14 : capPlanes S d (d + (w + f)) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwfS)
  have h23 : capPlanes S (d + w) (d + f) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_add_add_comm, add_self_zmod_two, zero_add]
    exact hwfS)
  have h24 : capPlanes S (d + w) (d + (w + f)) = ∅ := by
    rw [← add_assoc, capPlanes_add_right_self, capPlanes_comm]
    exact hZf (d + w) hdwZ
  have h34 : capPlanes S (d + f) (d + (w + f)) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_comm w f, ← add_assoc d f w, ← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  obtain ⟨L1, R1, hR1S, hR1d, hRL1, hTL1, -⟩ := exists_half (S := S) hd.1
  obtain ⟨L2, R2, hR2S, hR2d, hRL2, hTL2, -⟩ := exists_half (S := S) hdw.1
  obtain ⟨L3, R3, hR3S, hR3d, hRL3, hTL3, -⟩ := exists_half (S := S) hdf.1
  obtain ⟨L4, R4, hR4S, hR4d, hRL4, hTL4, -⟩ := exists_half (S := S) hdwf.1
  have hfour := card_mul_le_of_four_starts hcap hd hdw hdf hdwf hR1S hR1d hR2S hR2d hR3S hR3d
    hR4S hR4d h12 h13 h14 h23 h24 h34
  have b1 : 2 * L1.card ≤ S.card := by rw [← hTL1]; exact card_filter_le _ _
  have b2 : 2 * L2.card ≤ S.card := by rw [← hTL2]; exact card_filter_le _ _
  have b3 : 2 * L3.card ≤ S.card := by rw [← hTL3]; exact card_filter_le _ _
  have b4 : 2 * L4.card ≤ S.card := by rw [← hTL4]; exact card_filter_le _ _
  rw [hTL1, hTL2, hTL3, hTL4] at hdmass
  have hD : Fintype.card V - 4 * (S.card + 1) - 4 * (1 + l.choose 2) ≤
      Fintype.card V - 4 * (S.card + 1) - (Z ∪ Z.image fun z => z + w).card := by omega
  have hDpos : 0 < Fintype.card V - 4 * (S.card + 1) - 4 * (1 + l.choose 2) := by omega
  have hq : 2 * L1.card + 2 * L2.card + 2 * L3.card + 2 * L4.card ≤ 4 * (S.card * S.card) /
      (Fintype.card V - 4 * (S.card + 1) - 4 * (1 + l.choose 2)) :=
    (Nat.le_div_iff_mul_le hDpos).2 ((Nat.mul_le_mul_left _ hD).trans hdmass)
  generalize 4 * (S.card * S.card) /
    (Fintype.card V - 4 * (S.card + 1) - 4 * (1 + l.choose 2)) = Q at hq hmain
  have hE := pair_products_le_of_four_halves hRL1 hRL2 hRL3 hRL4 b1 b2 b3 b4
  obtain ⟨c, hc⟩ : ∃ c, c = Fintype.card V - κ := ⟨_, rfl⟩
  rw [← hc] at hmain
  have hcN : Fintype.card V ≤ c + 9 * S.card := by
    rw [hc]
    exact le_tsub_add.trans (Nat.add_le_add_left hκ _)
  have hNL := Nat.mul_le_mul_right (L1.card + L2.card + L3.card + L4.card) hcN
  have hcQ := Nat.mul_le_mul_left c hq
  have n1 : Fintype.card V * R1.card + Fintype.card V * L1.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL1]
  have n2 : Fintype.card V * R2.card + Fintype.card V * L2.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL2]
  have n3 : Fintype.card V * R3.card + Fintype.card V * L3.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL3]
  have n4 : Fintype.card V * R4.card + Fintype.card V * L4.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL4]
  have key : t * Fintype.card V ≤ connectedMatchingNumber (capGraph S) * Fintype.card V := by
    linarith only [hfour, hE, hNL, hcQ, hmain, n1, n2, n3, n4]
  exact Nat.le_of_mul_le_mul_right key hN

/-- The paid chain law: `f` an outer direction with `|T_f| ≤ τ` from the counting form,
`w` with `w, w + f ∈ S`, and the chain `d, d + w, d + f` from the weighted shift minimiser
with no excluded set: the pairs `(d, d + w)` and `(d + w, d + f)` carry no plane, the closing
pair pays `|capPlanes S f d|`, and one numerical condition gives `t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_paid_chain [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t τ κ : ℕ} (h2t : 2 * t ≤ Fintype.card V)
    (hτ : S.card * S.card - S.card < (τ + 1) * (Fintype.card V - 1 - S.card))
    (hpos : 3 * (S.card + 1) < Fintype.card V) (hκ : κ ≤ 6 * S.card)
    (hmain : 2 * t * Fintype.card V + 24 * (S.card * S.card) +
      S.card * S.card * (3 * (Fintype.card V - κ) + 2 * (τ * τ)) /
        (Fintype.card V - 3 * (S.card + 1)) ≤ 6 * S.card * Fintype.card V) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨f, hf0, hfS, -, hfmass⟩ := exists_outer_of_mass (S := S) ∅
    (by rw [card_empty]; omega)
  rw [card_empty, Nat.sub_zero] at hfmass
  by_cases hT : (S.filter fun x => x + f ∈ S) = ∅
  · have := card_le_two_mul_cm_of_filter_eq_empty hf0 hfS hT
    omega
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hT
  obtain ⟨hwS, hwfS⟩ := mem_filter.1 hw
  have hTτ : (S.filter fun x => x + f ∈ S).card ≤ τ := by
    by_contra h
    have h1 : (τ + 1) * (Fintype.card V - 1 - S.card) ≤
        (S.filter fun x => x + f ∈ S).card * (Fintype.card V - 1 - S.card) :=
      Nat.mul_le_mul_right _ (by omega)
    exact absurd (lt_of_lt_of_le hτ (h1.trans hfmass)) (lt_irrefl _)
  set c := Fintype.card V - κ with hc
  obtain ⟨d, -, hout, hdmass⟩ := exists_shift_direction S ∅ (![0, w, f] : Fin 3 → V) c
    (fun e => 2 * (S.card * S.card) * (capPlanes S f e).card) (by rw [card_empty]; omega)
  have e0 : (![0, w, f] : Fin 3 → V) 0 = 0 := rfl
  have e1 : (![0, w, f] : Fin 3 → V) 1 = w := rfl
  have e2 : (![0, w, f] : Fin 3 → V) 2 = f := rfl
  have hd := hout 0
  have hdw := hout 1
  have hdf := hout 2
  rw [e0, add_zero] at hd
  rw [e1] at hdw
  rw [e2] at hdf
  simp only [Fin.sum_univ_three, e0, e1, e2, add_zero, card_empty, Nat.sub_zero] at hdmass
  rw [← mul_sum, sum_card_capPlanes] at hdmass
  have h12 : capPlanes S d (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  have h23 : capPlanes S (d + w) (d + f) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_add_add_comm, add_self_zmod_two, zero_add]
    exact hwfS)
  have hπ : capPlanes S d (d + f) = capPlanes S f d := by
    rw [capPlanes_add_right_self, capPlanes_comm]
  obtain ⟨L1, R1, hR1S, hR1d, hRL1, hTL1, -⟩ := exists_half (S := S) hd.1
  obtain ⟨L2, R2, hR2S, hR2d, hRL2, hTL2, -⟩ := exists_half (S := S) hdw.1
  obtain ⟨L3, R3, hR3S, hR3d, hRL3, hTL3, -⟩ := exists_half (S := S) hdf.1
  have hthree := card_mul_le_of_three_starts_paid hcap hd hdw hdf hR1S hR1d hR2S hR2d hR3S hR3d
    h12 h23
  rw [hπ] at hthree
  have b1 : 2 * L1.card ≤ S.card := by rw [← hTL1]; exact card_filter_le _ _
  have b2 : 2 * L2.card ≤ S.card := by rw [← hTL2]; exact card_filter_le _ _
  have b3 : 2 * L3.card ≤ S.card := by rw [← hTL3]; exact card_filter_le _ _
  rw [hTL1, hTL2, hTL3] at hdmass
  have hTT := Nat.mul_le_mul hTτ hTτ
  have hR : c * (3 * (S.card * S.card)) + 2 * (S.card * S.card) *
      ((S.filter fun x => x + f ∈ S).card * (S.filter fun x => x + f ∈ S).card) ≤
      S.card * S.card * (3 * c + 2 * (τ * τ)) := by
    nlinarith [Nat.mul_le_mul_left (2 * (S.card * S.card)) hTT]
  have hDpos : 0 < Fintype.card V - 3 * (S.card + 1) := by omega
  have hG : c * (2 * L1.card + 2 * L2.card + 2 * L3.card) +
      2 * (S.card * S.card) * (capPlanes S f d).card ≤
      S.card * S.card * (3 * c + 2 * (τ * τ)) / (Fintype.card V - 3 * (S.card + 1)) :=
    (Nat.le_div_iff_mul_le hDpos).2 (hdmass.trans hR)
  generalize S.card * S.card * (3 * c + 2 * (τ * τ)) / (Fintype.card V - 3 * (S.card + 1)) = Q
    at hG hmain
  have hE := pair_products_le_of_three_halves hRL1 hRL2 hRL3 b1 b2 b3
  have hrr : R1.card * R3.card * (capPlanes S f d).card ≤
      S.card * S.card * (capPlanes S f d).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hcN : Fintype.card V ≤ c + 6 * S.card := by omega
  have hNL := Nat.mul_le_mul_right (L1.card + L2.card + L3.card) hcN
  have n1 : Fintype.card V * R1.card + Fintype.card V * L1.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL1]
  have n2 : Fintype.card V * R2.card + Fintype.card V * L2.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL2]
  have n3 : Fintype.card V * R3.card + Fintype.card V * L3.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL3]
  have hN : 0 < Fintype.card V := by omega
  have key : t * Fintype.card V ≤ connectedMatchingNumber (capGraph S) * Fintype.card V := by
    linarith only [hthree, hE, hrr, hNL, hG, hmain, n1, n2, n3]
  exact Nat.le_of_mul_le_mul_right key hN


/-- Every cap in a space of `2 ^ 16` elements has `2 ^ 16 ≤ 8 cm` (the greedy energy law up to
`2896`; the coset law with `l = 100`, `κ = 26073` on `2897 ≤ |S| ≤ 3539` and with `l = 141`,
`κ = 31860` on `3540 ≤ |S| ≤ 4174`; the paid chain law with `τ = 396`, `κ = 25050` on
`4175 ≤ |S| ≤ 4906` and with `τ = 433`, `κ = 29442` on `4907 ≤ |S| ≤ 5119`, each through the
chord of its interval; the band law from `5120`). -/
theorem two_pow_le_eight_mul_cm_of_sixteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 16) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 16 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV' : Fintype.card V = 65536 := by rw [hV]; norm_num
  by_cases h1 : S.card ≤ 2896
  · refine two_pow_le_eight_mul_cm_of_sq_le hV (by norm_num) (by omega) ?_
    have := Nat.mul_le_mul h1 h1
    norm_num
    omega
  by_cases h2 : S.card ≤ 3539
  · have hchord : S.card * S.card + 10252483 ≤ 6436 * S.card := by nlinarith
    have hc : Nat.choose 100 2 = 4950 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_coset (t := 8192) (l := 100) (κ := 26073) hcap (by omega) ?_ ?_
      (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc, show (65536 - 26073 : ℕ) = 39463 by norm_num]
      have hden : 31572 ≤ 65536 - 4 * (S.card + 1) - 4 * (1 + 4950) := by omega
      have hdiv := Nat.div_le_div_left (a := 4 * (S.card * S.card)) hden (by norm_num)
      generalize 4 * (S.card * S.card) / (65536 - 4 * (S.card + 1) - 4 * (1 + 4950)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h3 : S.card ≤ 4174
  · have hchord : S.card * S.card + 14775960 ≤ 7714 * S.card := by nlinarith
    have hc : Nat.choose 141 2 = 9870 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_coset (t := 8192) (l := 141) (κ := 31860) hcap (by omega) ?_ ?_
      (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc, show (65536 - 31860 : ℕ) = 33676 by norm_num]
      have hden : 9352 ≤ 65536 - 4 * (S.card + 1) - 4 * (1 + 9870) := by omega
      have hdiv := Nat.div_le_div_left (a := 4 * (S.card * S.card)) hden (by norm_num)
      generalize 4 * (S.card * S.card) / (65536 - 4 * (S.card + 1) - 4 * (1 + 9870)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h4 : S.card ≤ 4906
  · have hchord : S.card * S.card + 20482550 ≤ 9081 * S.card := by nlinarith
    have hcm := le_cm_of_cap_of_paid_chain (t := 8192) (τ := 396) (κ := 25050) hcap (by omega)
      ?_ (by omega) (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', show 3 * (65536 - 25050) + 2 * (396 * 396) = 435090 by norm_num]
      have hden : 50815 ≤ 65536 - 3 * (S.card + 1) := by omega
      have hdiv := Nat.div_le_div_left (a := S.card * S.card * 435090) hden (by norm_num)
      generalize S.card * S.card * 435090 / (65536 - 3 * (S.card + 1)) = Q at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h5 : S.card ≤ 5119
  · have hchord : S.card * S.card + 25118933 ≤ 10026 * S.card := by nlinarith
    have hcm := le_cm_of_cap_of_paid_chain (t := 8192) (τ := 433) (κ := 29442) hcap (by omega)
      ?_ (by omega) (by omega) ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', show 3 * (65536 - 29442) + 2 * (433 * 433) = 483260 by norm_num]
      have hden : 50176 ≤ 65536 - 3 * (S.card + 1) := by omega
      have hdiv := Nat.div_le_div_left (a := S.card * S.card * 483260) hden (by norm_num)
      generalize S.card * S.card * 483260 / (65536 - 3 * (S.card + 1)) = Q at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  exact two_pow_le_eight_mul_cm_of_five_mul_le hV (by norm_num) hcap (by norm_num; omega)

/-- Every cap in a space of `2 ^ 16` elements has `2 ^ 13 ≤ cm (capGraph S)`; in particular
every cap with `3488 ≤ |S| ≤ 5026` there has `8192 ≤ cm (capGraph S)`. -/
theorem two_pow_thirteen_le_cm_of_sixteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 16) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 13 ≤ connectedMatchingNumber (capGraph S) := by
  have h := two_pow_le_eight_mul_cm_of_sixteen hV hcap
  norm_num at h ⊢
  omega

/-- Every cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 16`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_sixteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 16)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  rcases (show n ≤ 15 ∨ n = 16 by omega) with h | rfl
  · exact two_pow_le_eight_mul_cm_of_le_fifteen hV hn3 h hcap
  · exact two_pow_le_eight_mul_cm_of_sixteen hV hcap

/-- No cap in a space of `2 ^ n` elements with `n ≤ 16` satisfies `8 cm + 4 < 2 ^ n`. -/
theorem not_eight_mul_cm_add_four_lt_of_le_sixteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : n ≤ 16) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ¬ 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by
  intro hlt
  by_cases hn3 : 3 ≤ n
  · have := two_pow_le_eight_mul_cm_of_le_sixteen hV hn3 hn hcap
    omega
  · have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

omit [Module (ZMod 2) V] in
/-- A cap whose image under a surjection onto a space of `2 ^ m` elements, `3 ≤ m ≤ 16`,
lies in a cap has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_cap_quotient_of_le_sixteen {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] (π : V →+ W) (hπ : Function.Surjective π)
    {S : Finset V} {S1 : Finset W} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m)
    (hm : m ≤ 16) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h0 : (0 : W) ∉ S1 := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  refine card_le_eight_mul_cm_of_lift π hπ h0 hS ?_
  rw [hW]
  exact two_pow_le_eight_mul_cm_of_le_sixteen hW hm3 hm hcap1

end HadwigerAndPlane
