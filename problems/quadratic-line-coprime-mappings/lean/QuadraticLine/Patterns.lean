import QuadraticLine.Degrees

/-!
# Small sifted densities near one half

The integers are divided by their marks for the primes `3` and `5`; in each class modulo `15` the
twelfth moment over the primes from `7` is used.
-/

set_option autoImplicit false

namespace QuadraticLine

open Finset

/-- A class modulo `m` in an interval of length `m k` has `k` elements. -/
theorem card_class_exact {m : ℕ} (hm : 0 < m) (k : ℕ) (r : ℤ) :
    #{x ∈ Ico (0 : ℤ) (m * k : ℕ) | x ≡ r [ZMOD m]} = k := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h := Int.Ico_filter_modEq_card (0 : ℤ) ((m * k : ℕ) : ℤ) hm' r
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  have e : ((((m * k : ℕ) : ℤ) : ℚ) - r) / ((m : ℤ) : ℚ)
      = (((0 : ℤ) : ℚ) - r) / ((m : ℤ) : ℚ) + (k : ℤ) := by
    push_cast
    field_simp
    ring
  rw [e, Int.ceil_add_intCast] at h
  have h2 : max (⌈(((0 : ℤ) : ℚ) - r) / ((m : ℤ) : ℚ)⌉ + (k : ℤ)
      - ⌈(((0 : ℤ) : ℚ) - r) / ((m : ℤ) : ℚ)⌉) 0 = k := by
    rw [add_sub_cancel_left]
    exact max_eq_left (by positivity)
  rw [h2] at h
  exact_mod_cast h

theorem marked_congr {R : ℕ → Finset ℤ} {p : ℕ} {m x r : ℤ} (hp : (p : ℤ) ∣ m)
    (h : x ≡ r [ZMOD m]) : Marked R p x ↔ Marked R p r := by
  have h' : x ≡ r [ZMOD p] := h.of_dvd hp
  exact ⟨fun ⟨s, hs, hxs⟩ => ⟨s, hs, h'.symm.trans hxs⟩, fun ⟨s, hs, hxs⟩ => ⟨s, hs, h'.trans hxs⟩⟩

open Classical in
theorem card_marked_three {R : ℕ → Finset ℤ} (hR : ∀ p, #(R p) ≤ 2) :
    #{r ∈ Ico (0 : ℤ) 15 | Marked R 3 r} ≤ 10 := by
  have hsub : ({r ∈ Ico (0 : ℤ) 15 | Marked R 3 r} : Finset ℤ) ⊆
      (R 3).biUnion fun s => {r ∈ Ico (0 : ℤ) (3 * 5 : ℕ) | r ≡ s [ZMOD (3 : ℕ)]} := by
    intro r hr
    obtain ⟨h1, s, hs, h2⟩ := mem_filter.1 hr
    exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨by simpa using h1, h2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun s _ => card_class_exact (by norm_num : 0 < 3) 5 s, sum_const,
    smul_eq_mul]
  have := hR 3
  omega

open Classical in
theorem card_marked_both {R : ℕ → Finset ℤ} (hR : ∀ p, #(R p) ≤ 2) :
    #{r ∈ Ico (0 : ℤ) 15 | Marked R 3 r ∧ Marked R 5 r} ≤ 4 := by
  choose c hc using fun s t : ℤ => crt (m := 3) (p := 5) (by norm_num) s t
  have hsub : ({r ∈ Ico (0 : ℤ) 15 | Marked R 3 r ∧ Marked R 5 r} : Finset ℤ) ⊆
      (R 3 ×ˢ R 5).biUnion fun u =>
        {r ∈ Ico (0 : ℤ) (15 * 1 : ℕ) | r ≡ c u.1 u.2 [ZMOD (15 : ℕ)]} := by
    intro r hr
    obtain ⟨h1, ⟨s, hs, h2⟩, t, ht, h3⟩ := mem_filter.1 hr
    exact mem_biUnion.2 ⟨(s, t), mem_product.2 ⟨hs, ht⟩,
      mem_filter.2 ⟨by simpa using h1, (hc s t r).1 ⟨h2, h3⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun u _ => card_class_exact (by norm_num : 0 < 15) 1 _, sum_const,
    smul_eq_mul, card_product, mul_one]
  calc #(R 3) * #(R 5) ≤ 2 * 2 := Nat.mul_le_mul (hR 3) (hR 5)
    _ = 4 := rfl

open Classical in
theorem rho_split {z : ℕ} (hz : 6 ≤ z) (R : ℕ → Finset ℤ) (x : ℤ) :
    rho 3 z R x = (if Marked R 3 x then 2 / 3 else 1) * ((if Marked R 5 x then 4 / 5 else 1)
      * rho 7 z R x) := by
  have e : bigPrimes 3 z = insert 3 (insert 5 (bigPrimes 7 z)) := by
    ext p
    simp only [mem_insert, mem_bigPrimes]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      by_cases h7 : 7 ≤ p
      · exact Or.inr (Or.inr ⟨⟨h1, h2, h3⟩, h7⟩)
      · have h8 : p ≠ 4 := by rintro rfl; norm_num at h2
        have h9 : p ≠ 6 := by rintro rfl; norm_num at h2
        omega
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact ⟨⟨by omega, by norm_num, by norm_num⟩, le_rfl⟩
      · exact ⟨⟨by omega, by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨h1, by omega⟩
  have h3 : 3 ∉ insert 5 (bigPrimes 7 z) := by simp [mem_bigPrimes]
  have h5 : 5 ∉ bigPrimes 7 z := by simp [mem_bigPrimes]
  unfold rho
  rw [e, prod_insert h3, prod_insert h5]
  norm_num

open Classical in
/-- At most `0.388 N + O(1)` integers have sifted density at most `401/800`. -/
theorem pattern_count {N z : ℕ} (hz : 6 ≤ z) (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ 2)
    (hN : (16 : ℝ) ^ z ≤ N / 1000) :
    (#{x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 800} : ℝ) ≤ 388 / 1000 * N + 16 ^ z + 5 := by
  set S : Finset ℤ := {x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 800} with hS
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h16 : (0 : ℝ) < 16 ^ z := by positivity
  set err : ℝ := N / 15 * (82 / 10) + 16 ^ z + 1 with herr
  set β₁ : ℝ := N / 15 + 1 with hβ₁
  set β₂ : ℝ := err / (296 / 10) with hβ₂
  set β₃ : ℝ := err / 272 with hβ₃
  have herr0 : 0 ≤ err := by positivity
  have hβ12 : 0 ≤ β₁ - β₂ := by
    rw [hβ₁, hβ₂, sub_nonneg, div_le_iff₀ (by norm_num)]
    linarith
  have hβ23 : 0 ≤ β₂ - β₃ := by
    rw [hβ₂, hβ₃, sub_nonneg]
    gcongr
    norm_num
  have hβ₂0 : 0 ≤ β₂ := by positivity
  have hcls : ∀ r ∈ Ico (0 : ℤ) 15, (#{x ∈ S | x % 15 = r} : ℝ)
      ≤ β₃ + ((if Marked R 3 r then β₂ - β₃ else 0)
        + if Marked R 3 r ∧ Marked R 5 r then β₁ - β₂ else 0) := by
    intro r _
    set I : Finset ℤ := {x ∈ Ico (0 : ℤ) N | x ≡ r [ZMOD (15 : ℕ)]} with hI
    have hc15 : (N : ℝ) / ((15 : ℕ) : ℝ) = N / 15 := by norm_num
    have hcard : -1 ≤ (#I : ℝ) - N / 15 ∧ (#I : ℝ) - N / 15 ≤ 1 := by
      have := abs_le.1 (card_class N (by norm_num : 0 < 15) r)
      rwa [hc15] at this
    have hmod : ∀ x ∈ ({x ∈ S | x % 15 = r} : Finset ℤ), x ≡ r [ZMOD (15 : ℕ)] := by
      intro x hx
      have := (mem_filter.1 hx).2
      rw [← this]
      exact (Int.mod_modEq x 15).symm
    have hsub : ({x ∈ S | x % 15 = r} : Finset ℤ) ⊆ I := fun x hx =>
      mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hx).1).1, hmod x hx⟩
    have hmom : ∑ x ∈ I, weight 12 7 z R x ≤ N / ((15 : ℕ) : ℝ) * (92 / 10) + 16 ^ z :=
      moment_weight (k := 12) (lo := 7) (z := z) (N := N) (m := 15) (by norm_num) r R hR
      (fun p hp h7 _ => by
        have h15 : (15 : ℕ) = 3 * 5 := by norm_num
        rw [h15]
        exact Nat.Coprime.mul_right
          ((Nat.coprime_primes hp (by norm_num)).2 (by omega))
          ((Nat.coprime_primes hp (by norm_num)).2 (by omega)))
      (prod_twelve z) (fun p _ h7 => gain_twelve_le h7)
    have hmarkov : ∀ c : ℝ, (∀ x ∈ ({x ∈ S | x % 15 = r} : Finset ℤ), c ≤ weight 12 7 z R x - 1) →
        (#{x ∈ S | x % 15 = r} : ℝ) * c ≤ err := by
      intro c hc
      calc (#{x ∈ S | x % 15 = r} : ℝ) * c = ∑ _x ∈ {x ∈ S | x % 15 = r}, c := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ {x ∈ S | x % 15 = r}, (weight 12 7 z R x - 1) := sum_le_sum hc
        _ ≤ ∑ x ∈ I, (weight 12 7 z R x - 1) :=
            sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by
              linarith [one_le_weight 12 7 z R x]
        _ = ∑ x ∈ I, weight 12 7 z R x - #I := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ err := by
            rw [hc15] at hmom
            linarith [hcard.1]
    have hρ : ∀ x ∈ ({x ∈ S | x % 15 = r} : Finset ℤ), rho 3 z R x ≤ 401 / 800 := fun x hx =>
      (mem_filter.1 (mem_filter.1 hx).1).2
    have h3 : ∀ x ∈ ({x ∈ S | x % 15 = r} : Finset ℤ), (Marked R 3 x ↔ Marked R 3 r) :=
      fun x hx => marked_congr (by norm_num) (hmod x hx)
    have h5 : ∀ x ∈ ({x ∈ S | x % 15 = r} : Finset ℤ), (Marked R 5 x ↔ Marked R 5 r) :=
      fun x hx => marked_congr (by norm_num) (hmod x hx)
    by_cases m3 : Marked R 3 r
    · by_cases m5 : Marked R 5 r
      · rw [if_pos m3, if_pos ⟨m3, m5⟩]
        have : (#{x ∈ S | x % 15 = r} : ℝ) ≤ #I := by exact_mod_cast card_le_card hsub
        linarith [hcard.2]
      · rw [if_pos m3, if_neg (fun h => m5 h.2)]
        have := hmarkov (296 / 10) (fun x hx => by
          have hx1 := hρ x hx
          rw [rho_split hz, if_pos ((h3 x hx).2 m3), if_neg (fun h => m5 ((h5 x hx).1 h))] at hx1
          have hx2 : rho 7 z R x ≤ 1203 / 1600 := by linarith
          have hx3 := weight_mul_rho 12 7 z R x
          have hx4 := pow_le_pow_left₀ (rho_pos 7 z R x).le hx2 12
          have hx5 := one_le_weight 12 7 z R x
          have hx6 : weight 12 7 z R x * rho 7 z R x ^ 12
              ≤ weight 12 7 z R x * (1203 / 1600) ^ 12 := by gcongr
          rw [hx3] at hx6
          norm_num at hx6 ⊢
          linarith)
        have h' : (#{x ∈ S | x % 15 = r} : ℝ) ≤ β₂ := by
          rw [hβ₂, le_div_iff₀ (by norm_num)]
          exact this
        linarith
    · rw [if_neg m3, if_neg (fun h => m3 h.1)]
      have := hmarkov 272 (fun x hx => by
        have hx1 := hρ x hx
        rw [rho_split hz, if_neg (fun h => m3 ((h3 x hx).1 h))] at hx1
        have hx0 := rho_pos 7 z R x
        have hx2 : rho 7 z R x ≤ 401 / 640 := by
          split_ifs at hx1 <;> linarith
        have hx3 := weight_mul_rho 12 7 z R x
        have hx4 := pow_le_pow_left₀ hx0.le hx2 12
        have hx5 := one_le_weight 12 7 z R x
        have hx6 : weight 12 7 z R x * rho 7 z R x ^ 12
            ≤ weight 12 7 z R x * (401 / 640) ^ 12 := by gcongr
        rw [hx3] at hx6
        norm_num at hx6 ⊢
        linarith)
      have h' : (#{x ∈ S | x % 15 = r} : ℝ) ≤ β₃ := by
        rw [hβ₃, le_div_iff₀ (by norm_num)]
        exact this
      linarith
  have hpart : (#S : ℝ) = ∑ r ∈ Ico (0 : ℤ) 15, (#{x ∈ S | x % 15 = r} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := fun x : ℤ => x % 15) (s := S)
      (t := Ico (0 : ℤ) 15) (fun x _ => mem_coe.2 (mem_Ico.2
        ⟨Int.emod_nonneg x (by norm_num), Int.emod_lt_of_pos x (by norm_num)⟩))
  have c3 : (#{r ∈ Ico (0 : ℤ) 15 | Marked R 3 r} : ℝ) ≤ 10 := by
    exact_mod_cast card_marked_three hR
  have c5 : (#{r ∈ Ico (0 : ℤ) 15 | Marked R 3 r ∧ Marked R 5 r} : ℝ) ≤ 4 := by
    exact_mod_cast card_marked_both hR
  have h15 : #(Ico (0 : ℤ) 15) = 15 := by decide
  rw [hpart]
  calc _ ≤ _ := sum_le_sum hcls
    _ = 15 * β₃ + (#{r ∈ Ico (0 : ℤ) 15 | Marked R 3 r} * (β₂ - β₃)
          + #{r ∈ Ico (0 : ℤ) 15 | Marked R 3 r ∧ Marked R 5 r} * (β₁ - β₂)) := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
          sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, h15]
        norm_num
    _ ≤ 15 * β₃ + (10 * (β₂ - β₃) + 4 * (β₁ - β₂)) := by gcongr
    _ ≤ _ := by
        rw [hβ₁, hβ₂, hβ₃, herr]
        linarith

end QuadraticLine
