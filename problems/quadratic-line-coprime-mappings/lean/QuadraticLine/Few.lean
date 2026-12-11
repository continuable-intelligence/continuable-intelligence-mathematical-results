import QuadraticLine.Patterns

/-!
# Few vertices have a small degree
-/

set_option autoImplicit false

namespace QuadraticLine

open Finset

open Classical in
/-- Small sifted densities, by the second moment. -/
theorem second_moment_count {N z : ℕ} (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ 2) (v : ℝ) :
    (#{x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ v} : ℝ) * (1 - v ^ 2)
      ≤ v ^ 2 * (193 / 100 * N + 16 ^ z) := by
  set I := Ico (0 : ℤ) N with hI
  have hIcard : (#I : ℝ) = N := by simp [hI]
  have h := moment_weight (k := 2) (lo := 3) (z := z) (N := N) (m := 1) one_pos 0 R hR
    (fun p _ _ _ => Nat.coprime_one_right p) (prod_two z) (fun p h3 _ => gain_two_le h3)
  have h' : ∑ x ∈ I, weight 2 3 z R x ≤ N * (293 / 100) + 16 ^ z := by
    simpa [Int.modEq_one] using h
  calc _ = ∑ x ∈ I with rho 3 z R x ≤ v, (1 - v ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ I with rho 3 z R x ≤ v, v ^ 2 * (weight 2 3 z R x - 1) := by
        refine sum_le_sum fun x hx => ?_
        have h1 := (mem_filter.1 hx).2
        have h2 := weight_mul_rho 2 3 z R x
        have h3 := rho_pos 3 z R x
        have h4 : weight 2 3 z R x * rho 3 z R x ^ 2 ≤ weight 2 3 z R x * v ^ 2 := by
          have := one_le_weight 2 3 z R x
          gcongr
        linarith
    _ ≤ ∑ x ∈ I, v ^ 2 * (weight 2 3 z R x - 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
          mul_nonneg (sq_nonneg _) (by linarith [one_le_weight 2 3 z R x])
    _ = v ^ 2 * (∑ x ∈ I, weight 2 3 z R x - N) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hIcard]
    _ ≤ _ := by
        gcongr
        linarith

open Classical in
/-- The share of small sifted densities is below the threshold. -/
theorem rho_count {N z t : ℕ} (hz : 6 ≤ z) (R : ℕ → Finset ℤ) (hR : ∀ p, #(R p) ≤ 2)
    (C3 : (16 : ℝ) ^ z + 5 ≤ N / 1000) (ht : 2 * t < N) :
    (#{x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 400 * (t / N)} : ℝ) ≤ 98 / 100 * t := by
  have h16 : (0 : ℝ) < 16 ^ z := by positivity
  have htN : 2 * (t : ℝ) < N := by exact_mod_cast ht
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set u : ℝ := (t : ℝ) / N with hu
  have hu0 : 0 ≤ u := by positivity
  have htu : (t : ℝ) = u * N := (div_mul_cancel₀ _ hN0.ne').symm
  rcases le_or_gt u (41 / 100) with h41 | h41
  · have h := second_moment_count (N := N) (z := z) R hR (401 / 400 * u)
    set c : ℝ := (#{x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 400 * u} : ℝ) with hc
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hv : (401 / 400 * u) ^ 2 ≤ 41206 / 100000 * u := by nlinarith
    have hv2 : (401 / 400 * u) ^ 2 ≤ 1690 / 10000 := by linarith
    have h1 : c * (831 / 1000) ≤ c * (1 - (401 / 400 * u) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have h2 : (401 / 400 * u) ^ 2 * (193 / 100 * N + 16 ^ z)
        ≤ 41206 / 100000 * u * (1931 / 1000 * N) :=
      mul_le_mul hv (by linarith) (by positivity) (by positivity)
    rw [htu]
    nlinarith
  · have h := pattern_count hz R hR (by linarith : (16 : ℝ) ^ z ≤ N / 1000)
    have hu2 : u ≤ 1 / 2 := by
      rw [hu, div_le_iff₀ hN0]
      linarith
    have hsub : ({x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 400 * u} : Finset ℤ) ⊆
        {x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 800} := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, by linarith⟩
    have hle : (#{x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 400 * u} : ℝ)
        ≤ #{x ∈ Ico (0 : ℤ) N | rho 3 z R x ≤ 401 / 800} := by
      exact_mod_cast card_le_card hsub
    have h3 : 41 / 100 * (N : ℝ) ≤ t := by
      rw [htu]
      gcongr
    linarith

open Classical in
/-- Few vertices have a small degree. -/
theorem few_small_degrees {N z L : ℕ} (hz : 6 ≤ z) (R : ℕ → Finset ℤ)
    (hR : ∀ p, #(R p) ≤ 2) (f : ℤ → ℕ) (e : ℤ → ℤ) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (h1 : ∀ x ∈ Ico (0 : ℤ) N, m₀ ≤ f x)
    (h2 : ∀ x ∈ Ico (0 : ℤ) N, #{y ∈ Ico (0 : ℤ) N |
      ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e x + 2 * y} ≤ f x)
    (C1 : 1000000 * (20 * N / (z : ℝ) ^ 2 + 4 * harm L ^ 2 + 2) ≤ m₀ / 100)
    (C2 : 100000 * (2 ^ z * (N + 2 * N * harm L + 2 * L)) ≤ m₀ ^ 2)
    (C3 : (16 : ℝ) ^ z + 5 ≤ N / 1000) (t : ℕ) (ht : 2 * t < N) :
    #{x ∈ Ico (0 : ℤ) N | f x ≤ t} ≤ t := by
  rcases lt_or_ge (t : ℝ) m₀ with htm | htm
  · have : ({x ∈ Ico (0 : ℤ) N | f x ≤ t} : Finset ℤ) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx hle
      have hle' : (f x : ℝ) ≤ t := by exact_mod_cast hle
      linarith [h1 x hx]
    simp [this]
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hm₀ htm
  have htN : 2 * (t : ℝ) < N := by exact_mod_cast ht
  have hN0 : (0 : ℝ) < N := by linarith
  set I := Ico (0 : ℤ) N with hI
  have hIcard : (#I : ℝ) = N := by simp [hI]
  set S1 : Finset ℤ := {x ∈ I | 1 / 1000 ≤ recip z L R x} with hS1
  set S2 : Finset ℤ := {x ∈ I | (t : ℝ) / 1000 ≤ 2 ^ z * (1 + omega z L R x)} with hS2
  set S3 : Finset ℤ := {x ∈ I | rho 3 z R x ≤ 401 / 400 * (t / N)} with hS3
  have hsub : ({x ∈ I | f x ≤ t} : Finset ℤ) ⊆ S1 ∪ S2 ∪ S3 := by
    intro x hx
    obtain ⟨hxI, hxt⟩ := mem_filter.1 hx
    by_cases hx1 : 1 / 1000 ≤ recip z L R x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hxI, hx1⟩))
    by_cases hx2 : (t : ℝ) / 1000 ≤ 2 ^ z * (1 + omega z L R x)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hxI, hx2⟩))
    refine mem_union_right _ (mem_filter.2 ⟨hxI, ?_⟩)
    push Not at hx1 hx2
    have hρd := degree_bound N z L R x (e x)
    have hρ0 := rho_pos 3 z R x
    have hd : (#{y ∈ Ico (0 : ℤ) N |
      ∀ p ∈ oddPrimes L, Marked R p x → ¬ (p : ℤ) ∣ e x + 2 * y} : ℝ) ≤ t := by
      exact_mod_cast (h2 x hxI).trans hxt
    have hNρ : (N : ℝ) * rho 3 z R x * (999 / 1000) ≤ 1001 / 1000 * t := by
      have : 0 < (N : ℝ) * rho 3 z R x := by positivity
      nlinarith
    have : N * rho 3 z R x ≤ N * (401 / 400 * (t / N)) := by
      have e1 : (N : ℝ) * (401 / 400 * (t / N)) = 401 / 400 * t := by field_simp
      rw [e1]
      linarith
    exact le_of_mul_le_mul_left this hN0
  have hS1c : (#S1 : ℝ) ≤ t / 100 := by
    have h := moment_recip N (by omega : 2 ≤ z) L R hR
    have hle : (#S1 : ℝ) * (1 / 1000000) ≤ ∑ x ∈ I, recip z L R x ^ 2 := by
      calc (#S1 : ℝ) * (1 / 1000000) = ∑ _x ∈ S1, (1 / 1000000 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S1, recip z L R x ^ 2 := by
            refine sum_le_sum fun x hx => ?_
            have := (mem_filter.1 hx).2
            nlinarith
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h' : ∑ x ∈ I, recip z L R x ^ 2 ≤ 20 * N / (z : ℝ) ^ 2 + 4 * harm L ^ 2 + 2 := h
    linarith
  have hS2c : (#S2 : ℝ) ≤ t / 100 := by
    have h := moment_omega N z L R hR
    have h' : ∑ x ∈ I, (omega z L R x : ℝ) ≤ 2 * N * harm L + 2 * L := h
    have hle : (#S2 : ℝ) * (t / 1000) ≤ 2 ^ z * (N + 2 * N * harm L + 2 * L) := by
      calc (#S2 : ℝ) * (t / 1000) = ∑ _x ∈ S2, (t / 1000 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S2, 2 ^ z * (1 + (omega z L R x : ℝ)) :=
            sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x ∈ I, 2 ^ z * (1 + (omega z L R x : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = 2 ^ z * (N + ∑ x ∈ I, (omega z L R x : ℝ)) := by
            rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hIcard]
        _ ≤ _ := by
            rw [add_assoc]
            gcongr
    have hm2 : m₀ ^ 2 ≤ (t : ℝ) ^ 2 := by gcongr
    have : (#S2 : ℝ) * (t / 1000) ≤ t / 100 * (t / 1000) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hS3c : (#S3 : ℝ) ≤ 98 / 100 * t := rho_count hz R hR C3 ht
  have htot : (#{x ∈ I | f x ≤ t} : ℝ) ≤ #S1 + #S2 + #S3 := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have : (#{x ∈ I | f x ≤ t} : ℝ) ≤ t := by linarith
  exact_mod_cast this

end QuadraticLine
