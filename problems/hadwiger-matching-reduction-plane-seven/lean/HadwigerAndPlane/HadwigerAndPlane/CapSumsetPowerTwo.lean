import HadwigerAndPlane.CapBlockingCubic

set_option autoImplicit false

/-!
# Sumsets of a power-of-two size and the outer band at n = 18, 19

In a `ZMod 2`-module, nonempty `A`, `B` with `2 ^ k < |A| + |B|` have `2 ^ k ≤ |A + B|`. This is
the form of Kneser's bound `|A + B| ≥ |A + H| + |B + H| - |H|` (`H` the stabilizer of `A + B`, a
subspace, so `|H|` is a power of two) that the outer band needs. The proof splits `A` and `B`
along a functional nonconstant on both: the even half of `A + B` contains `A₀ + B₀` and
`A₁ + B₁`, the odd half `A₀ + B₁` and `A₁ + B₀`, and in each pair one sumset has more than
`2 ^ (k - 1)` points in its two summands.

* `two_pow_le_card_add_of_lt`: the power-of-two sumset law.
* `hundred_twenty_eight_le_card_add_of_saturated`: on the class every outer direction `d` has
  `128 ≤ |T_d + T_d|`, from `68 ≤ |T_d|`.
* `hundred_twenty_eight_le_of_saturated`: every bound `M` of the outer sumsets on the class has
  `128 ≤ M`.
* `not_band_of_floor`: the outer band premise at index `2 ^ (i + 3)` fails when `34 ≤ N`,
  `s ≤ N`, `68 N ≤ s² + 67 s + 68` and `59 N + 68 ≤ 243840 (M + 1)`.
* `not_band_eighteen`, `not_band_nineteen`: the instances `N = 2 ^ 18` with `68 ≤ M` and
  `N = 2 ^ 19` with `128 ≤ M`.

No enumeration: induction on `k` and three closed cases of the index.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section SumsetPowerTwo

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A nonzero element of `ZMod 2` is `1`. -/
theorem eq_one_of_ne_zero_of_zmod_two {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod_two_cases x with h | h
  · exact absurd h hx
  · calc x = x + 1 + 1 := by rw [add_assoc, add_self_zmod_two, add_zero]
      _ = 1 := by rw [h, zero_add]

/-- Two nonzero vectors have a common functional equal to `1` at both. -/
theorem exists_dual_eq_one_eq_one {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ φ : Module.Dual (ZMod 2) V, φ x = 1 ∧ φ y = 1 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hx
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hy
  by_cases h1 : φ y = 0
  · by_cases h2 : ψ x = 0
    · refine ⟨φ + ψ, ?_, ?_⟩
      · rw [LinearMap.add_apply, hφ, h2, add_zero]
      · rw [LinearMap.add_apply, h1, hψ, zero_add]
    · exact ⟨ψ, eq_one_of_ne_zero_of_zmod_two h2, hψ⟩
  · exact ⟨φ, hφ, eq_one_of_ne_zero_of_zmod_two h1⟩

/-- A functional equal to `1` at `a + a'` with `a, a' ∈ A` splits `A` into two nonempty
halves. -/
theorem filter_dual_nonempty_of_eq_one {A : Finset V} {φ : Module.Dual (ZMod 2) V} {a a' : V}
    (ha : a ∈ A) (ha' : a' ∈ A) (h : φ (a + a') = 1) :
    (A.filter fun v => φ v = 0).Nonempty ∧ (A.filter fun v => ¬ φ v = 0).Nonempty := by
  rw [map_add] at h
  by_cases h0 : φ a = 0
  · refine ⟨⟨a, mem_filter.2 ⟨ha, h0⟩⟩, ⟨a', mem_filter.2 ⟨ha', ?_⟩⟩⟩
    rw [h0, zero_add] at h
    rw [h]
    exact one_ne_zero
  · refine ⟨⟨a', mem_filter.2 ⟨ha', ?_⟩⟩, ⟨a, mem_filter.2 ⟨ha, h0⟩⟩⟩
    rw [eq_one_of_ne_zero_of_zmod_two h0] at h
    calc φ a' = 1 + 1 + φ a' := by rw [add_self_zmod_two, zero_add]
      _ = 1 + (1 + φ a') := by rw [add_assoc]
      _ = 0 := by rw [h, add_self_zmod_two]

/-- Distinct vectors have a nonzero sum. -/
theorem add_ne_zero_of_ne {a a' : V} (h : a ≠ a') : a + a' ≠ 0 := fun h0 => h (by
  calc a = a + a' + a' := by rw [add_assoc, add_self_zmod_two, add_zero]
    _ = a' := by rw [h0, zero_add])

/-- The power-of-two sumset law: nonempty `A`, `B` in a `ZMod 2`-module with
`2 ^ k < |A| + |B|` have `2 ^ k ≤ |A + B|`. -/
theorem two_pow_le_card_add_of_lt [DecidableEq V] (k : ℕ) {A B : Finset V} (hA : A.Nonempty)
    (hB : B.Nonempty) (hk : 2 ^ k < A.card + B.card) : 2 ^ k ≤ (A + B).card := by
  induction k generalizing A B with
  | zero => exact (hA.add hB).card_pos
  | succ j ih =>
    have hAle : A.card ≤ (A + B).card := card_le_card_add_right hB
    have hBle : B.card ≤ (A + B).card := card_le_card_add_left hA
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    rcases Nat.lt_or_ge 1 A.card with hA2 | hA1
    · rcases Nat.lt_or_ge 1 B.card with hB2 | hB1
      · obtain ⟨a, ha, a', ha', haa⟩ := one_lt_card.1 hA2
        obtain ⟨b, hb, b', hb', hbb⟩ := one_lt_card.1 hB2
        obtain ⟨φ, hφa, hφb⟩ := exists_dual_eq_one_eq_one (add_ne_zero_of_ne haa)
          (add_ne_zero_of_ne hbb)
        obtain ⟨hA0, hA1'⟩ := filter_dual_nonempty_of_eq_one ha ha' hφa
        obtain ⟨hB0, hB1'⟩ := filter_dual_nonempty_of_eq_one hb hb' hφb
        have hcA := card_filter_add_card_filter_not (s := A) (fun v => φ v = 0)
        have hcB := card_filter_add_card_filter_not (s := B) (fun v => φ v = 0)
        have hcS := card_filter_add_card_filter_not (s := A + B) (fun v => φ v = 0)
        have hone : ∀ x : ZMod 2, ¬ x = 0 → ∀ y : ZMod 2, ¬ y = 0 → x + y = 0 := by
          intro x hx y hy
          rw [eq_one_of_ne_zero_of_zmod_two hx, eq_one_of_ne_zero_of_zmod_two hy]
          exact add_self_zmod_two 1
        have hE00 : A.filter (fun v => φ v = 0) + B.filter (fun v => φ v = 0) ⊆
            (A + B).filter fun v => φ v = 0 := add_subset_iff.2 fun x hx y hy =>
          mem_filter.2 ⟨add_mem_add (mem_filter.1 hx).1 (mem_filter.1 hy).1, by
            rw [map_add, (mem_filter.1 hx).2, (mem_filter.1 hy).2, add_zero]⟩
        have hE11 : A.filter (fun v => ¬ φ v = 0) + B.filter (fun v => ¬ φ v = 0) ⊆
            (A + B).filter fun v => φ v = 0 := add_subset_iff.2 fun x hx y hy =>
          mem_filter.2 ⟨add_mem_add (mem_filter.1 hx).1 (mem_filter.1 hy).1, by
            rw [map_add]
            exact hone _ (mem_filter.1 hx).2 _ (mem_filter.1 hy).2⟩
        have hO01 : A.filter (fun v => φ v = 0) + B.filter (fun v => ¬ φ v = 0) ⊆
            (A + B).filter fun v => ¬ φ v = 0 := add_subset_iff.2 fun x hx y hy =>
          mem_filter.2 ⟨add_mem_add (mem_filter.1 hx).1 (mem_filter.1 hy).1, by
            rw [map_add, (mem_filter.1 hx).2, zero_add]
            exact (mem_filter.1 hy).2⟩
        have hO10 : A.filter (fun v => ¬ φ v = 0) + B.filter (fun v => φ v = 0) ⊆
            (A + B).filter fun v => ¬ φ v = 0 := add_subset_iff.2 fun x hx y hy =>
          mem_filter.2 ⟨add_mem_add (mem_filter.1 hx).1 (mem_filter.1 hy).1, by
            rw [map_add, (mem_filter.1 hy).2, add_zero]
            exact (mem_filter.1 hx).2⟩
        have hE : 2 ^ j ≤ ((A + B).filter fun v => φ v = 0).card := by
          rcases Nat.lt_or_ge (2 ^ j)
              ((A.filter fun v => φ v = 0).card + (B.filter fun v => φ v = 0).card) with h | h
          · exact (ih hA0 hB0 h).trans (card_le_card hE00)
          · exact (ih hA1' hB1' (by omega)).trans (card_le_card hE11)
        have hO : 2 ^ j ≤ ((A + B).filter fun v => ¬ φ v = 0).card := by
          rcases Nat.lt_or_ge (2 ^ j)
              ((A.filter fun v => φ v = 0).card + (B.filter fun v => ¬ φ v = 0).card) with h | h
          · exact (ih hA0 hB1' h).trans (card_le_card hO01)
          · exact (ih hA1' hB0 (by omega)).trans (card_le_card hO10)
        omega
      · have : B.card = 1 := le_antisymm hB1 (card_pos.2 hB)
        omega
    · have : A.card = 1 := le_antisymm hA1 (card_pos.2 hA)
      omega

end SumsetPowerTwo

section OuterBandFloor

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- On the class every outer direction `d` has `128 ≤ |T_d + T_d|`: `68 ≤ |T_d|` and the
power-of-two sumset law at `k = 7`. -/
theorem hundred_twenty_eight_le_card_add_of_saturated [Fintype V] [DecidableEq V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    128 ≤ ((S.filter fun a => a + d ∈ S) + (S.filter fun a => a + d ∈ S)).card := by
  have h68 := sixty_eight_le_card_filter_of_saturated hcap hcm hsat hd0 hdS
  have hne : (S.filter fun a => a + d ∈ S).Nonempty := card_pos.1 (by omega)
  have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
  have h := two_pow_le_card_add_of_lt 7 hne hne (by rw [h7]; omega)
  rwa [h7] at h

/-- On the class with `2 < |V|` every bound `M` of `|T_e + T_e|` over the outer directions has
`128 ≤ M`; the outer direction is `a + a'` for distinct `a, a' ∈ S`. -/
theorem hundred_twenty_eight_le_of_saturated [Fintype V] [DecidableEq V] {S : Finset V} {M : ℕ}
    (hV : 2 < Fintype.card V) (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    128 ≤ M := by
  have hsq := sixty_eight_mul_card_le_sq_of_saturated hcap hcm hsat
  have hS2 : 1 < S.card := by
    by_contra h
    have h1 : S.card ≤ 1 := by omega
    have h11 := Nat.mul_le_mul h1 h1
    generalize S.card * S.card = Q at hsq h11
    omega
  obtain ⟨a, ha, a', ha', haa⟩ := one_lt_card.1 hS2
  exact (hundred_twenty_eight_le_card_add_of_saturated hcap hcm hsat (add_ne_zero_of_ne haa)
    (hcap a ha a' ha')).trans (hM _ (add_ne_zero_of_ne haa) (hcap a ha a' ha'))

end OuterBandFloor

section OuterBandArithmetic

/-- The outer band premise of `card_le_eight_mul_cm_of_sq_add_lt_outer` at index `2 ^ (i + 3)`
fails on the floors `34 ≤ N`, `s ≤ N`, `68 N ≤ s² + 67 s + 68` and
`59 N + 68 ≤ 243840 (M + 1)`: index at most `64` by the quadratic floor, index `128` by the
floor on `M`, index at least `256` by `N ≤ 7936 (M + 1)`. -/
theorem not_band_of_floor {N s M : ℕ} (i : ℕ) (hN : 34 ≤ N) (hsN : s ≤ N)
    (h68 : 68 * N ≤ s * s + 67 * s + 68) (hM : 59 * N + 68 ≤ 243840 * (M + 1)) :
    ¬ (s * s + 2 ^ (i + 3) * s + 2 ^ (i + 3) * (2 ^ (i + 3) - 1) * ((2 ^ i - 1) * (M + 1)) <
      (2 ^ (i + 3) - 1) * N) := by
  intro hband
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ i = k + 1 :=
    ⟨2 ^ i - 1, by have := Nat.one_le_two_pow (n := i); omega⟩
  have hm : 2 ^ (i + 3) = 8 * (k + 1) := by rw [pow_add, hk]; ring
  have hm1 : 2 ^ (i + 3) - 1 = 8 * k + 7 := by omega
  have hk1 : 2 ^ i - 1 = k := by omega
  rw [hm1, hk1, hm] at hband
  rcases Nat.lt_or_ge i 4 with hi | hi
  · have hk7 : k ≤ 7 := by
      have : 2 ^ i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdrop : s * s + 8 * (k + 1) * s < (8 * k + 7) * N :=
      lt_of_le_of_lt (Nat.le_add_right _ _) hband
    have h1 : ((s : ℤ) * s + 8 * (k + 1) * s) < (8 * k + 7) * N := by exact_mod_cast hdrop
    have h2 : (68 : ℤ) * N ≤ s * s + 67 * s + 68 := by exact_mod_cast h68
    have hp : (0 : ℤ) ≤ (7 - (k : ℤ)) * ((N : ℤ) - s) := mul_nonneg (by omega) (by omega)
    have hN' : (34 : ℤ) ≤ N := by exact_mod_cast hN
    have hsN' : (s : ℤ) ≤ N := by exact_mod_cast hsN
    nlinarith
  · rcases Nat.eq_or_lt_of_le hi with h4 | h5
    · subst h4
      have hk15 : k = 15 := by norm_num at hk; omega
      subst hk15
      have h1 : ((s : ℤ) * s + 8 * (15 + 1) * s + 8 * (15 + 1) * (8 * 15 + 7) * (15 * (M + 1))) <
          (8 * 15 + 7) * N := by exact_mod_cast hband
      have h2 : (68 : ℤ) * N ≤ s * s + 67 * s + 68 := by exact_mod_cast h68
      have h3 : (59 : ℤ) * N + 68 ≤ 243840 * (M + 1) := by exact_mod_cast hM
      have h0 : (0 : ℤ) ≤ s := by positivity
      linarith
    · have hk31 : 32 ≤ k + 1 := by
        have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hN7 : N ≤ 7936 * (M + 1) := by omega
      have hkk : 7936 ≤ 8 * (k + 1) * k := by nlinarith
      have hprod : N ≤ 8 * (k + 1) * k * (M + 1) :=
        le_trans hN7 (Nat.mul_le_mul_right _ hkk)
      have hlow : (8 * k + 7) * N ≤ 8 * (k + 1) * (8 * k + 7) * (k * (M + 1)) := by
        calc (8 * k + 7) * N ≤ (8 * k + 7) * (8 * (k + 1) * k * (M + 1)) :=
              Nat.mul_le_mul_left _ hprod
          _ = 8 * (k + 1) * (8 * k + 7) * (k * (M + 1)) := by ring
      have h3 : 8 * (k + 1) * (8 * k + 7) * (k * (M + 1)) ≤
          s * s + 8 * (k + 1) * s + 8 * (k + 1) * (8 * k + 7) * (k * (M + 1)) :=
        Nat.le_add_left _ _
      exact absurd (lt_of_le_of_lt (hlow.trans h3) hband) (lt_irrefl _)

/-- The outer band is empty on the floors at `n = 18`: `N = 2 ^ 18`, `68 N ≤ s² + 67 s + 68` and
`68 ≤ M`. -/
theorem not_band_eighteen {N s M : ℕ} (i : ℕ) (hN : N = 2 ^ 18) (hsN : s ≤ N)
    (h68 : 68 * N ≤ s * s + 67 * s + 68) (hM : 68 ≤ M) :
    ¬ (s * s + 2 ^ (i + 3) * s + 2 ^ (i + 3) * (2 ^ (i + 3) - 1) * ((2 ^ i - 1) * (M + 1)) <
      (2 ^ (i + 3) - 1) * N) := by
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  rw [h18] at hN
  exact not_band_of_floor i (by omega) hsN h68 (by omega)

/-- The outer band is empty on the floors at `n = 19`: `N = 2 ^ 19`, `68 N ≤ s² + 67 s + 68` and
`128 ≤ M`. -/
theorem not_band_nineteen {N s M : ℕ} (i : ℕ) (hN : N = 2 ^ 19) (hsN : s ≤ N)
    (h68 : 68 * N ≤ s * s + 67 * s + 68) (hM : 128 ≤ M) :
    ¬ (s * s + 2 ^ (i + 3) * s + 2 ^ (i + 3) * (2 ^ (i + 3) - 1) * ((2 ^ i - 1) * (M + 1)) <
      (2 ^ (i + 3) - 1) * N) := by
  have h19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  rw [h19] at hN
  exact not_band_of_floor i (by omega) hsN h68 (by omega)

end OuterBandArithmetic

end HadwigerAndPlane
