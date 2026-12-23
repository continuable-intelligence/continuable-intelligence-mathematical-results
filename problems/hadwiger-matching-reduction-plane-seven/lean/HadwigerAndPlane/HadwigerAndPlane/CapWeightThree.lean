import HadwigerAndPlane.CapThresholdUnion

set_option autoImplicit false

/-!
# Codimension-three top direction law for weight caps

The top direction law of `CapWeight.lean` with one more coordinate condition: for `d` the indicator
of a `t`-set `A`, an element `u` of `S ∩ (S + d)` with `u j1 = u j2 = 0` (`j1 ≠ j2 ∉ A`) has
`wt u + wt (u + d) ≤ (n - 2) + (n - t - 2)`, below `2t + 2` once `2n ≤ 3t + 5`; so the subgroup
`{x i0 = x j1 = x j2 = 0}` (`i0 ∈ A`) of order `2 ^ (n - 3)` avoids `S ∩ (S + d)` and `d`, and the
coset law gives `2 ^ n ≤ 8 cm`.

* `two_pow_le_eight_mul_cm_of_weight`: all weights of `S` above `t`, `1 ≤ t`, `t + 2 ≤ n`,
  `2n ≤ 3t + 5` give `2 ^ n ≤ 8 cm` (no cap hypothesis).
* `two_pow_le_eight_mul_cm_of_threshold_subset`: a cap containing every vector of weight
  `> t` with `3t + 1 ≤ 2n ≤ 3t + 2` and `2 ≤ t < n` (threshold excess `3t + 2 - 2n ≤ 1`) gives
  `2 ^ n ≤ 8 cm`, through `le_weight_of_threshold_subset`.
-/

namespace HadwigerAndPlane

open Finset

variable {n : ℕ}

/-- Codimension-three top direction law: if every `s ∈ S` has more than `t` nonzero coordinates,
`1 ≤ t`, `t + 2 ≤ n` and `2n ≤ 3t + 5`, then `2 ^ n ≤ 8 cm (capGraph S)`. -/
theorem two_pow_le_eight_mul_cm_of_weight {t : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ s ∈ S, t < (univ.filter fun i => s i ≠ 0).card) (ht1 : 1 ≤ t) (htn : t + 2 ≤ n)
    (ht : 2 * n ≤ 3 * t + 5) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨i0, hi0⟩ : A.Nonempty := card_pos.1 (by omega)
  have hAc : (univ \ A).card = n - t := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA]
  obtain ⟨j1, hj1, j2, hj2, hj12⟩ := one_lt_card.1 (show 1 < (univ \ A).card by omega)
  have hj1A : j1 ∉ A := (mem_sdiff.1 hj1).2
  have hj2A : j2 ∉ A := (mem_sdiff.1 hj2).2
  set d : Fin n → ZMod 2 := fun i => if i ∈ A then 1 else 0 with hd
  set p0 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj j1 with hp0
  set p2 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj j2 with hp2
  set p1 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i0 with hp1
  set U1 := (univ : Finset (Fin n → ZMod 2)).filter fun x => p0 x = 0 with hU1
  set U2 := U1.filter fun x => p2 x = 0 with hU2
  set U := U2.filter fun x => p1 x = 0 with hU
  have hmemU : ∀ x, x ∈ U ↔ x j1 = 0 ∧ x j2 = 0 ∧ x i0 = 0 := fun x => by
    simp [hU, hU2, hU1, hp0, hp1, hp2, and_assoc]
  have hU1add : ∀ x ∈ U1, ∀ y ∈ U1, x + y ∈ U1 := fun x hx y hy => by
    simp only [hU1, mem_filter, mem_univ, true_and, map_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  have hU2add : ∀ x ∈ U2, ∀ y ∈ U2, x + y ∈ U2 := fun x hx y hy => by
    simp only [hU2, hU1, mem_filter, mem_univ, true_and, map_add] at hx hy ⊢
    exact ⟨by rw [hx.1, hy.1, add_zero], by rw [hx.2, hy.2, add_zero]⟩
  have hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U := fun x hx y hy => by
    rw [hmemU] at hx hy ⊢
    simp [hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
  have hcov : 2 ^ n ≤ 8 * U.card := by
    have h1 := card_le_two_mul_card_filter (U := (univ : Finset (Fin n → ZMod 2)))
      (fun x _ y _ => mem_univ _) p0
    have h2 := card_le_two_mul_card_filter hU1add p2
    have h3 := card_le_two_mul_card_filter hU2add p1
    rw [card_univ, card_zmod_two_fun] at h1
    rw [← hU1] at h1
    rw [← hU2] at h2
    rw [← hU] at h3
    omega
  have hwd : (univ.filter fun i => d i ≠ 0) = A := by
    ext i
    by_cases hi : i ∈ A <;> simp [hd, hi]
  have hdS : d ∉ S := fun h => by
    have := hS d h
    rw [hwd, hA] at this
    omega
  have hdU : d ∉ U := fun h => by
    have := ((hmemU d).1 h).2.2
    simp [hd, hi0] at this
  have hT : ∀ u ∈ U, ¬ (u ∈ S ∧ u + d ∈ S) := by
    rintro u hu ⟨huS, hudS⟩
    obtain ⟨hu1, hu2, -⟩ := (hmemU u).1 hu
    set Su := univ.filter fun i => u i ≠ 0 with hSu
    set Sv := univ.filter fun i => (u + d) i ≠ 0 with hSv
    have hunion : Su ∪ Sv ⊆ (univ.erase j1).erase j2 := by
      intro i hi
      have hne : ∀ j, j ∉ A → u j = 0 → i ≠ j := fun j hjA huj hij => by
        subst hij
        rcases mem_union.1 hi with h | h
        · exact (mem_filter.1 h).2 huj
        · exact (mem_filter.1 h).2 (by simp [hd, hjA, huj])
      exact mem_erase.2 ⟨hne j2 hj2A hu2, mem_erase.2 ⟨hne j1 hj1A hu1, mem_univ _⟩⟩
    have hinter : Su ∩ Sv ⊆ ((univ \ A).erase j1).erase j2 := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_inter.1 hi
      have h1' := (mem_filter.1 h1).2
      have h2' := (mem_filter.1 h2).2
      have hiA : i ∉ A := fun hiA => by
        rcases zmod_two_cases (u i) with h | h
        · exact h1' h
        · exact h2' (by simp [hd, hiA, h])
      refine mem_erase.2 ⟨fun hij => h1' (by rw [hij]; exact hu2),
        mem_erase.2 ⟨fun hij => h1' (by rw [hij]; exact hu1), mem_sdiff.2 ⟨mem_univ _, hiA⟩⟩⟩
    have e1 := card_le_card hunion
    have e2 := card_le_card hinter
    have e3 := card_union_add_card_inter Su Sv
    rw [card_erase_of_mem (mem_erase.2 ⟨hj12.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at e1
    rw [card_erase_of_mem (mem_erase.2 ⟨hj12.symm, hj2⟩), card_erase_of_mem hj1, hAc] at e2
    have w1 := hS u huS
    have w2 := hS (u + d) hudS
    rw [← hSu] at w1
    rw [← hSv] at w2
    omega
  have hcm := card_le_cm_of_coset ((hmemU 0).2 ⟨rfl, rfl, rfl⟩) hUadd hdS hdU hT
  omega

/-- Threshold excess at most one: a cap containing every vector of weight `> t` with
`3t + 1 ≤ 2n ≤ 3t + 2` and `2 ≤ t < n` gives `2 ^ n ≤ 8 cm` (its weights exceed
`2n - 2t - 2` by `le_weight_of_threshold_subset`). -/
theorem two_pow_le_eight_mul_cm_of_threshold_subset {t : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hT : ∀ x : Fin n → ZMod 2, t < (univ.filter fun i => x i ≠ 0).card → x ∈ S)
    (ht2 : 2 ≤ t) (htn : t < n) (hlo : 3 * t + 1 ≤ 2 * n) (hhi : 2 * n ≤ 3 * t + 2) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) :=
  two_pow_le_eight_mul_cm_of_weight (t := 2 * n - 2 * t - 2) (fun s hs => by
    have := le_weight_of_threshold_subset hcap hT htn hs
    omega) (by omega) (by omega) (by omega)

end HadwigerAndPlane
