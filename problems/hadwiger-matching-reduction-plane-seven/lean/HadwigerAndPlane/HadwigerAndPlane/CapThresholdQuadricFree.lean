import HadwigerAndPlane.CapQuadricDoubling
import HadwigerAndPlane.CapWeight

set_option autoImplicit false

/-!
# A complete aperiodic cap on no quadric, in every dimension 3k + 1

* `eq_zero_of_const_of_ball` (information-set law): if a set `S` contains `a`, every `a + g i`
  and every `a + g i + g j` (`i ≠ j`) for a family `g` whose subset sums cover `V`, then every
  quadratic function `Q` (`Q (x + y) = Q x + Q y + B x y`, `B` bilinear) constant on `S` vanishes
  identically. The polar form vanishes on the family, hence everywhere, and `Q` is then additive
  and zero on the family.
* Weight-threshold caps `S = {x ∈ (ZMod 2)ⁿ | w ≤ wt x}` with `3w = 2n + 1`:
  `weight_add_add_le` (`wt (x + y) + wt x + wt y ≤ 2n`), `weight_one_add`
  (`wt (1 + z) = n - wt z`), `cap_of_threshold` (a cap when `2n < 3w`), `complete_of_threshold`
  (every vector of weight `k ≤ 2(n - w)` is `(1 + y) + (1 + y + x)` with `y` the restriction of `x`
  to `⌊k/2⌋` of its coordinates), `aperiodic_of_threshold` (a nonzero `f` moves `1` or
  `1 + 1_B`, `B` a set of `n - w` zeros of `f`, out of `S`), `quadric_free_of_threshold`
  (`S ⊇ 1 + {0, e_i, e_i + e_j}` when `w + 2 ≤ n`).
* `exists_complete_aperiodic_cap_on_no_quadric`: for every `k ≥ 2` the cap `{wt ≥ 2k + 1}` of
  `(ZMod 2)^(3k + 1)` is complete, has no nonzero period, lies on no quadric, and has
  `2^(3k + 1) ≤ 4 cm` by the top direction law `two_pow_le_four_mul_cm_of_weight`. So the class
  of complete aperiodic caps on no quadric is not empty, and its threshold members satisfy the
  bound.
-/

namespace HadwigerAndPlane

open Finset

section Ball

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Information-set law: a quadratic function constant on a set containing `a`, `a + g i` and
`a + g i + g j` (`i ≠ j`), for a family `g` whose subset sums cover `V`, vanishes identically. -/
theorem eq_zero_of_const_of_ball {ι : Type} (Q : V → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y)
    {S : Finset V} (ε : ZMod 2) (hS : ∀ s ∈ S, Q s = ε) (a : V) (g : ι → V)
    (hspan : ∀ v : V, ∃ I : Finset ι, ∑ i ∈ I, g i = v) (ha : a ∈ S)
    (hg1 : ∀ i, a + g i ∈ S) (hg2 : ∀ i j, i ≠ j → a + g i + g j ∈ S) (v : V) : Q v = 0 := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hQa := hS a ha
  have hQg : ∀ i, Q (g i) = B a (g i) := by
    intro i
    have h := hQ a (g i)
    rw [hS _ (hg1 i), hQa] at h
    linear_combination -h - B a (g i) * c2
  have hBg : ∀ i j, B (g i) (g j) = 0 := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
      exact (quadratic_zero_and_polar_self Q B hQ (g j)).2
    · have h := hQ (a + g i) (g j)
      rw [hS _ (hg2 i j hij), hS _ (hg1 i), hQg j, map_add, LinearMap.add_apply] at h
      linear_combination -h - B a (g j) * c2
  have hB0 : ∀ u w : V, B u w = 0 := by
    intro u w
    obtain ⟨I, rfl⟩ := hspan u
    obtain ⟨J, rfl⟩ := hspan w
    rw [LinearMap.BilinForm.sum_left]
    refine sum_eq_zero fun i _ => ?_
    rw [LinearMap.BilinForm.sum_right]
    exact sum_eq_zero fun j _ => hBg i j
  have hadd : ∀ x y, Q (x + y) = Q x + Q y := fun x y => by rw [hQ, hB0, add_zero]
  have hQ0 : Q 0 = 0 := (quadratic_zero_and_polar_self Q B hQ 0).1
  have hsum : ∀ I : Finset ι, Q (∑ i ∈ I, g i) = 0 := by
    intro I
    induction I using Finset.induction_on with
    | empty => rw [sum_empty, hQ0]
    | insert i I hi ih => rw [sum_insert hi, hadd, ih, hQg, hB0, add_zero]
  obtain ⟨I, rfl⟩ := hspan v
  exact hsum I

end Ball

section Threshold

variable {n : ℕ}

/-- `wt (x + y) + wt x + wt y ≤ 2n`: a coordinate where both `x` and `y` are nonzero is a zero of
`x + y`. -/
theorem weight_add_add_le (x y : Fin n → ZMod 2) :
    (univ.filter fun i => (x + y) i ≠ 0).card + (univ.filter fun i => x i ≠ 0).card +
      (univ.filter fun i => y i ≠ 0).card ≤ 2 * n := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hsub : (univ.filter fun i => (x + y) i ≠ 0) ⊆
      (univ.filter fun i => x i = 0) ∪ (univ.filter fun i => y i = 0) := by
    intro i hi
    rw [mem_filter] at hi
    by_cases hx : x i = 0
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ i, hx⟩)
    · by_cases hy : y i = 0
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hy⟩)
      · exfalso
        apply hi.2
        have hx1 := (zmod_two_cases (x i)).resolve_left hx
        have hy1 := (zmod_two_cases (y i)).resolve_left hy
        rw [Pi.add_apply]
        linear_combination hx1 + hy1 - c2
  have h1 := card_le_card hsub
  have h2 := card_union_le (univ.filter fun i => x i = 0) (univ.filter fun i => y i = 0)
  have hx := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => x i = 0
  have hy := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => y i = 0
  rw [card_univ, Fintype.card_fin] at hx hy
  have ex : (univ.filter fun i => ¬ x i = 0) = univ.filter fun i => x i ≠ 0 := rfl
  have ey : (univ.filter fun i => ¬ y i = 0) = univ.filter fun i => y i ≠ 0 := rfl
  rw [ex] at hx
  rw [ey] at hy
  omega

/-- The weight of `1 + z` is `n - wt z`. -/
theorem weight_one_add (z : Fin n → ZMod 2) :
    (univ.filter fun i => (1 + z) i ≠ 0).card = n - (univ.filter fun i => z i ≠ 0).card := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have he : (univ.filter fun i => (1 + z) i ≠ 0) = univ.filter fun i => z i = 0 := by
    ext i
    rw [mem_filter, mem_filter, Pi.add_apply, Pi.one_apply]
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · by_contra hz
      apply h.2
      linear_combination (zmod_two_cases (z i)).resolve_left hz
    · rw [h.2, add_zero]
      exact one_ne_zero
  have hz := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => z i = 0
  rw [card_univ, Fintype.card_fin] at hz
  have ez : (univ.filter fun i => ¬ z i = 0) = univ.filter fun i => z i ≠ 0 := rfl
  rw [ez] at hz
  rw [he]
  omega

/-- The weight is at most `n`. -/
theorem weight_le (z : Fin n → ZMod 2) : (univ.filter fun i => z i ≠ 0).card ≤ n := by
  have := card_le_univ (univ.filter fun i => z i ≠ 0)
  rwa [Fintype.card_fin] at this

/-- A weight-threshold set `{w ≤ wt x}` with `2n < 3w` is a cap. -/
theorem cap_of_threshold {w : ℕ} (hw : 2 * n < 3 * w) {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ x, x ∈ S ↔ w ≤ (univ.filter fun i => x i ≠ 0).card) :
    ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S := by
  intro x hx y hy hxy
  rw [hS] at hx hy hxy
  have := weight_add_add_le x y
  omega

/-- A weight-threshold set `{w ≤ wt x}` with `3w ≤ 2n + 1` is complete: every vector of weight
`k < w` is `(1 + y) + (1 + y + x)` with `y` the restriction of `x` to `⌊k/2⌋` of its
coordinates. -/
theorem complete_of_threshold {w : ℕ} (hw : 3 * w ≤ 2 * n + 1) {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ x, x ∈ S ↔ w ≤ (univ.filter fun i => x i ≠ 0).card) :
    ∀ x : Fin n → ZMod 2, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x := by
  intro x _
  by_cases hxS : x ∈ S
  · exact Or.inl hxS
  right
  rw [hS, not_le] at hxS
  set A := univ.filter fun i => x i ≠ 0 with hA
  obtain ⟨A1, hA1, hA1c⟩ := exists_subset_card_eq (s := A) (n := A.card / 2) (Nat.div_le_self _ _)
  set y : Fin n → ZMod 2 := fun i => if i ∈ A1 then x i else 0 with hy
  have hwy : (univ.filter fun i => y i ≠ 0).card ≤ A1.card := by
    refine card_le_card fun i hi => ?_
    rw [mem_filter] at hi
    by_contra h
    exact hi.2 (by rw [hy]; simp only [h, if_false])
  have hwyx : (univ.filter fun i => (y + x) i ≠ 0).card ≤ (A \ A1).card := by
    refine card_le_card fun i hi => ?_
    rw [mem_filter, Pi.add_apply] at hi
    rw [mem_sdiff, hA, mem_filter]
    by_cases h1 : i ∈ A1
    · exfalso
      apply hi.2
      rw [hy]
      simp only [h1, if_true]
      exact add_self_zmod_two (x i)
    · refine ⟨⟨mem_univ i, fun hx0 => hi.2 ?_⟩, h1⟩
      rw [hy]
      simp only [h1, if_false, hx0, add_zero]
  have hsd := card_sdiff_add_card_eq_card hA1
  have hwa := weight_one_add y
  have hwb := weight_one_add (y + x)
  have hle := weight_le y
  have hle' := weight_le (y + x)
  refine ⟨1 + y, (hS _).2 (by omega), 1 + y + x, (hS _).2 ?_, ?_⟩
  · rw [add_assoc]
    omega
  · rw [← add_assoc, add_self_zmod_two, zero_add]

/-- A weight-threshold set `{w ≤ wt x}` with `2n < 3w` and `w ≤ n` has no nonzero period. -/
theorem aperiodic_of_threshold {w : ℕ} (hw : 2 * n < 3 * w) (hwn : w ≤ n)
    {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ x, x ∈ S ↔ w ≤ (univ.filter fun i => x i ≠ 0).card) :
    ∀ f : Fin n → ZMod 2, (∀ s ∈ S, s + f ∈ S) → f = 0 := by
  intro f hf
  by_contra hf0
  have hpos : 0 < (univ.filter fun i => f i ≠ 0).card := by
    refine card_pos.2 ?_
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    exact hf0 (funext fun i => by simpa using hemp (mem_univ i))
  have h1 : (1 : Fin n → ZMod 2) ∈ S := by
    rw [hS]
    have := weight_one_add (0 : Fin n → ZMod 2)
    rw [add_zero] at this
    rw [this]
    have h0 : (univ.filter fun i => (0 : Fin n → ZMod 2) i ≠ 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i _
      simp
    rw [h0, card_empty]
    omega
  by_cases hbig : n - w < (univ.filter fun i => f i ≠ 0).card
  · have h := (hS _).1 (hf 1 h1)
    rw [weight_one_add f] at h
    omega
  · push Not at hbig
    set Z := univ.filter fun i => f i = 0 with hZ
    have hZc : Z.card + (univ.filter fun i => f i ≠ 0).card = n := by
      have hz := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => f i = 0
      rw [card_univ, Fintype.card_fin] at hz
      exact hz
    obtain ⟨B, hBZ, hBc⟩ := exists_subset_card_eq (s := Z) (n := n - w) (by omega)
    set y : Fin n → ZMod 2 := fun i => if i ∈ B then 1 else 0 with hy
    have hwy : (univ.filter fun i => y i ≠ 0).card ≤ B.card := by
      refine card_le_card fun i hi => ?_
      rw [mem_filter] at hi
      by_contra h
      exact hi.2 (by rw [hy]; simp only [h, if_false])
    have hdisj : Disjoint B (univ.filter fun i => f i ≠ 0) := by
      refine disjoint_left.2 fun i hiB hif => ?_
      have := mem_filter.1 (hBZ hiB)
      exact (mem_filter.1 hif).2 this.2
    have hsup : B ∪ (univ.filter fun i => f i ≠ 0) ⊆
        univ.filter fun i => (y + f) i ≠ 0 := by
      intro i hi
      rw [mem_filter, Pi.add_apply]
      refine ⟨mem_univ i, ?_⟩
      rcases mem_union.1 hi with hiB | hif
      · have hfi : f i = 0 := (mem_filter.1 (hBZ hiB)).2
        rw [hfi, add_zero, hy]
        simp only [hiB, if_true]
        exact one_ne_zero
      · have hiB : i ∉ B := fun hiB => disjoint_left.1 hdisj hiB hif
        rw [hy]
        simp only [hiB, if_false, zero_add]
        exact (mem_filter.1 hif).2
    have hcu := card_union_of_disjoint hdisj
    have h2 := card_le_card hsup
    have hwa := weight_one_add y
    have hs : 1 + y ∈ S := by
      rw [hS, hwa]
      omega
    have h := (hS _).1 (hf _ hs)
    rw [add_assoc, weight_one_add] at h
    have hle := weight_le (y + f)
    omega

/-- The standard basis vectors span: every vector is the sum of the basis vectors on its
support. -/
theorem sum_single_support (v : Fin n → ZMod 2) :
    ∑ i ∈ univ.filter (fun i => v i ≠ 0), Pi.single i (1 : ZMod 2) = v := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [sum_ite_eq]
  by_cases hj : v j = 0
  · have hnot : j ∉ univ.filter (fun i => v i ≠ 0) := fun h => (mem_filter.1 h).2 hj
    rw [if_neg hnot, hj]
  · rw [if_pos (mem_filter.2 ⟨mem_univ j, hj⟩)]
    linear_combination -((zmod_two_cases (v j)).resolve_left hj) + c2

/-- A weight-threshold set `{w ≤ wt x}` with `w + 2 ≤ n` lies on no quadric: it contains
`1 + {0, e_i, e_i + e_j}`. -/
theorem quadric_free_of_threshold {w : ℕ} (hw2 : w + 2 ≤ n) {S : Finset (Fin n → ZMod 2)}
    (hS : ∀ x, x ∈ S ↔ w ≤ (univ.filter fun i => x i ≠ 0).card)
    (Q : (Fin n → ZMod 2) → ZMod 2) (B : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2))
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + B x y) (ε : ZMod 2) (hQS : ∀ s ∈ S, Q s = ε)
    (v : Fin n → ZMod 2) : Q v = 0 := by
  have hmem : ∀ z : Fin n → ZMod 2, (univ.filter fun i => z i ≠ 0).card ≤ 2 → 1 + z ∈ S := by
    intro z hz
    rw [hS, weight_one_add]
    omega
  refine eq_zero_of_const_of_ball Q B hQ ε hQS 1 (fun i => Pi.single i (1 : ZMod 2))
    (fun v => ⟨_, sum_single_support v⟩) ?_ (fun i => hmem _ ?_) (fun i j _ => ?_) v
  · have := hmem 0 (by simp)
    rwa [add_zero] at this
  · refine le_trans (card_le_card (t := {i}) fun j hj => ?_) (by rw [card_singleton]; omega)
    rw [mem_filter, Pi.single_apply] at hj
    rw [mem_singleton]
    by_contra h
    exact hj.2 (if_neg h)
  · rw [add_assoc]
    refine hmem _ (le_trans (card_le_card (t := {i, j}) fun k hk => ?_) (card_le_two))
    rw [mem_filter, Pi.add_apply, Pi.single_apply, Pi.single_apply] at hk
    rw [mem_insert, mem_singleton]
    by_contra h
    push Not at h
    exact hk.2 (by rw [if_neg h.1, if_neg h.2, add_zero])

/-- For every `k ≥ 2` the weight-threshold cap `{wt ≥ 2k + 1}` of `(ZMod 2)^(3k + 1)` is
complete, has no nonzero period, lies on no quadric, and satisfies `2^(3k + 1) ≤ 4 cm`. -/
theorem exists_complete_aperiodic_cap_on_no_quadric (k : ℕ) (hk : 2 ≤ k) :
    ∃ S : Finset (Fin (3 * k + 1) → ZMod 2), (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧
      (∀ x : Fin (3 * k + 1) → ZMod 2, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) ∧
      (∀ f : Fin (3 * k + 1) → ZMod 2, (∀ s ∈ S, s + f ∈ S) → f = 0) ∧
      (∀ (Q : (Fin (3 * k + 1) → ZMod 2) → ZMod 2)
        (B : LinearMap.BilinForm (ZMod 2) (Fin (3 * k + 1) → ZMod 2)),
        (∀ x y, Q (x + y) = Q x + Q y + B x y) → ∀ ε : ZMod 2, (∀ s ∈ S, Q s = ε) →
          ∀ v, Q v = 0) ∧
      2 ^ (3 * k + 1) ≤ 4 * connectedMatchingNumber (capGraph S) := by
  set S := (univ : Finset (Fin (3 * k + 1) → ZMod 2)).filter
    fun x => 2 * k + 1 ≤ (univ.filter fun i => x i ≠ 0).card with hSdef
  have hS : ∀ x, x ∈ S ↔ 2 * k + 1 ≤ (univ.filter fun i => x i ≠ 0).card := fun x => by
    rw [hSdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩
  refine ⟨S, cap_of_threshold (by omega) hS, complete_of_threshold (by omega) hS,
    aperiodic_of_threshold (by omega) (by omega) hS,
    fun Q B hQ ε hQS v => quadric_free_of_threshold (by omega) hS Q B hQ ε hQS v, ?_⟩
  exact two_pow_le_four_mul_cm_of_weight (t := 2 * k) (fun s hs => by rw [hS] at hs; omega)
    (by omega) (by omega) (by omega)

end Threshold

end HadwigerAndPlane
