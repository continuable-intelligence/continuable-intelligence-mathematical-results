import HadwigerAndPlane.CapGraph

set_option autoImplicit false

/-!
# Weight classes of caps in `(ZMod 2)ⁿ`: parity and threshold

Two classes of caps defined by Hamming weight are closed for the decisive inequality
`8 cm + 4 < 2ⁿ`:

* `two_pow_le_four_mul_cm_of_odd`: caps of odd-weight vectors (`∑ i, s i = 1`) lie in an affine
  hyperplane complement, so `2ⁿ ≤ 4 cm`. A weight window around `n/2` meets this class: two
  vectors of one even weight `w ≤ 2n/3` overlapping in `w/2` places sum to weight `w`.
* `two_pow_le_four_mul_cm_of_weight` (top direction law): if every `s ∈ S` has weight `> t` and
  `2n ≤ 3t + 2` (the threshold caps; at `n = 3k + 1`, `t = 2k` the cap `{wt > 2k}` is complete),
  then for `d` the indicator of a `t`-set `A` every `u` with `u ∈ S` and `u + d ∈ S` is `1` on
  all of `Aᶜ`, so the subgroup `{x | x i₀ = 0 ∧ x j₀ = 0}` (`i₀ ∈ A`, `j₀ ∉ A`) avoids
  `S ∩ (S + d)` and `d`, and `card_le_cm_of_coset` gives `2ⁿ ≤ 4 cm`.

Helper: `card_le_two_mul_card_filter` (a set closed under addition keeps at least half of its
elements in the kernel of a functional).
-/

namespace HadwigerAndPlane

open Finset

section Halving

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A finset closed under addition keeps at least half of its elements in the kernel of a
functional. -/
theorem card_le_two_mul_card_filter {U : Finset V} (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U)
    (φ : V →ₗ[ZMod 2] ZMod 2) : U.card ≤ 2 * (U.filter fun x => φ x = 0).card := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  by_cases h : ∃ v ∈ U, φ v = 1
  · obtain ⟨v, hvU, hv1⟩ := h
    have hsub : U ⊆ (U.filter fun x => φ x = 0) ∪
        (U.filter fun x => φ x = 0).image (fun x => x + v) := by
      intro x hx
      rcases zmod_two_cases (φ x) with h0 | h1
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h0⟩)
      · refine mem_union_right _ (mem_image.2 ⟨x + v, mem_filter.2 ⟨hUadd x hx v hvU, ?_⟩, ?_⟩)
        · rw [map_add, hv1]
          exact h1
        · rw [add_assoc, add_self_zmod_two, add_zero]
    have h1 := card_le_card hsub
    have h2 := card_union_le (U.filter fun x => φ x = 0)
      ((U.filter fun x => φ x = 0).image (fun x => x + v))
    have h3 : ((U.filter fun x => φ x = 0).image (fun x => x + v)).card ≤
        (U.filter fun x => φ x = 0).card := card_image_le
    omega
  · push Not at h
    have hU : U.filter (fun x => φ x = 0) = U := by
      refine filter_true_of_mem fun x hx => ?_
      rcases zmod_two_cases (φ x) with h0 | h1
      · exact h0
      · exact absurd (by linear_combination h1 - c2) (h x hx)
    rw [hU]
    omega

end Halving

section Weight

variable {n : ℕ}

/-- The number of vectors in `(ZMod 2)ⁿ`. -/
theorem card_zmod_two_fun : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

/-- Caps of odd-weight vectors: `2ⁿ ≤ 4 cm`. -/
theorem two_pow_le_four_mul_cm_of_odd {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ s ∈ S, ∑ i, s i = 1) (hSne : S.Nonempty) (h2 : 2 ≤ n) :
    2 ^ n ≤ 4 * connectedMatchingNumber (capGraph S) := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ i, x i
      map_add' := fun x y => by simp [sum_add_distrib]
      map_smul' := fun a x => by simp [mul_sum] }
  have h4 : 4 ≤ Fintype.card (Fin n → ZMod 2) := by
    rw [card_zmod_two_fun]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2
  have := card_le_four_mul_cm_of_affine φ (fun s hs => hS s hs) hSne h4
  rwa [card_zmod_two_fun] at this

/-- Top direction law for threshold caps: if every `s ∈ S` has more than `t` nonzero
coordinates, `1 ≤ t < n` and `2n ≤ 3t + 2`, then `2ⁿ ≤ 4 cm(capGraph S)`. -/
theorem two_pow_le_four_mul_cm_of_weight {t : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ s ∈ S, t < (univ.filter fun i => s i ≠ 0).card) (ht1 : 1 ≤ t) (htn : t < n)
    (ht : 2 * n ≤ 3 * t + 2) :
    2 ^ n ≤ 4 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨i0, hi0⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨j0, hj0⟩ : ∃ j, j ∉ A := by
    by_contra h
    push Not at h
    have hAu : A = univ := eq_univ_of_forall h
    rw [hAu, card_univ, Fintype.card_fin] at hA
    omega
  set d : Fin n → ZMod 2 := fun i => if i ∈ A then 1 else 0 with hd
  set p0 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj j0 with hp0
  set p1 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i0 with hp1
  set U1 := (univ : Finset (Fin n → ZMod 2)).filter fun x => p0 x = 0 with hU1
  set U := U1.filter fun x => p1 x = 0 with hU
  have hmemU : ∀ x, x ∈ U ↔ x j0 = 0 ∧ x i0 = 0 := fun x => by
    simp [hU, hU1, hp0, hp1]
  have hU1add : ∀ x ∈ U1, ∀ y ∈ U1, x + y ∈ U1 := fun x hx y hy => by
    simp only [hU1, mem_filter, mem_univ, true_and, map_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  have hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U := fun x hx y hy => by
    rw [hmemU] at hx hy ⊢
    simp [hx.1, hy.1, hx.2, hy.2]
  have hcov : 2 ^ n ≤ 4 * U.card := by
    have h1 := card_le_two_mul_card_filter (U := (univ : Finset (Fin n → ZMod 2)))
      (fun x _ y _ => mem_univ _) p0
    have h2 := card_le_two_mul_card_filter hU1add p1
    rw [card_univ, card_zmod_two_fun] at h1
    rw [← hU1] at h1
    rw [← hU] at h2
    omega
  have hwd : (univ.filter fun i => d i ≠ 0) = A := by
    ext i
    by_cases hi : i ∈ A <;> simp [hd, hi]
  have hdS : d ∉ S := fun h => by
    have := hS d h
    rw [hwd, hA] at this
    omega
  have hdU : d ∉ U := fun h => by
    have := ((hmemU d).1 h).2
    simp [hd, hi0] at this
  have hT : ∀ u ∈ U, ¬ (u ∈ S ∧ u + d ∈ S) := by
    rintro u hu ⟨huS, hudS⟩
    have hu0 := ((hmemU u).1 hu).1
    set Su := univ.filter fun i => u i ≠ 0 with hSu
    set Sv := univ.filter fun i => (u + d) i ≠ 0 with hSv
    have hunion : Su ∪ Sv ⊆ univ.erase j0 := by
      intro i hi
      refine mem_erase.2 ⟨fun hij => ?_, mem_univ _⟩
      subst hij
      rcases mem_union.1 hi with h | h
      · exact (mem_filter.1 h).2 hu0
      · exact (mem_filter.1 h).2 (by simp [hd, hj0, hu0])
    have hinter : Su ∩ Sv ⊆ (univ \ A).erase j0 := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_inter.1 hi
      have h1' := (mem_filter.1 h1).2
      have h2' := (mem_filter.1 h2).2
      refine mem_erase.2 ⟨fun hij => h1' (by rw [hij]; exact hu0),
        mem_sdiff.2 ⟨mem_univ _, fun hiA => ?_⟩⟩
      rcases zmod_two_cases (u i) with h | h
      · exact h1' h
      · exact h2' (by simp [hd, hiA, h])
    have e1 := card_le_card hunion
    have e2 := card_le_card hinter
    have e3 := card_union_add_card_inter Su Sv
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at e1
    rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hj0⟩),
      card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA] at e2
    have w1 := hS u huS
    have w2 := hS (u + d) hudS
    rw [← hSu] at w1
    rw [← hSv] at w2
    omega
  have hcm := card_le_cm_of_coset ((hmemU 0).2 ⟨rfl, rfl⟩) hUadd hdS hdU hT
  omega

end Weight

end HadwigerAndPlane
