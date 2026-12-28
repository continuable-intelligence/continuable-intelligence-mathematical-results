import HadwigerAndPlane.CapDimensionThirteen

set_option autoImplicit false

/-!
# Two clique starts on translates and caps in dimension thirteen

For a cap
`S` in a finite ZMod 2-module `V`, `T_e = S ∩ (S + e)`, and `capPlanes S d e` is the set of
bases `a` with `a, a + d, a + e, a + d + e ∈ S` (`CapGreedy.lean`).

* `sum_card_filter_add_mem_eq`: `∑ a, |A ∩ (B + a)| = |A| |B|`.
* `isPairFamily_two_starts`: for outer `d, d'` with no plane in the directions `d, d'`,
  `R, R' ⊆ S` with `x + d ∉ R` on `R`, `y + d' ∉ R'` on `R'`, and a translate `a` with
  `y + a ∉ {x, x + d, x + d', x + d + d'}`, the pairs `{x, x + d}` and `{y + a, y + a + d'}` form a
  pair family: inside one start two pairs touch through the clique `S` or `S + a`, across the
  starts they touch because `x + y + a` lies in no plane.
* `card_mul_add_le_of_two_starts`: the translate of least overlap gives
  `|V| (|R| + |R'|) ≤ |V| cm + 4 |R| |R'|`.
* `exists_outer_of_mass`: an outer direction off a set `X` with
  `|T_e| (|V| - 1 - |S| - |X|) ≤ |S|² - |S|`.
* `le_cm_of_cap_of_two_bounds`: the counting form with two starts.
* `le_cm_of_thirteen_of_le_card`: every cap with `798 ≤ |S| ≤ 1023` in a space of `2 ^ 13`
  elements has `1024 ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_thirteen`, `two_pow_le_eight_mul_cm_of_le_thirteen`,
  `not_eight_mul_cm_add_four_lt_of_le_thirteen`,
  `card_le_eight_mul_cm_of_cap_quotient_of_le_thirteen`: every cap with `3 ≤ n ≤ 13` has
  `2 ^ n ≤ 8 cm`, and the quotient form.

No enumeration: every bound is a double count, a minimiser, a split by one functional, or one
linear inequality in `|S|` on one interval, checked by `omega` after the chord.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Translate count: `∑ a, |A.filter (· + a ∈ B)| = |A| |B|`. -/
theorem sum_card_filter_add_mem_eq [Fintype V] [DecidableEq V] (A B : Finset V) :
    ∑ a : V, (A.filter fun y => y + a ∈ B).card = A.card * B.card := by
  have h : ∀ y : V, ((univ : Finset V).filter fun a => y + a ∈ B).card = B.card := by
    intro y
    refine card_bij (fun a _ => y + a) (fun a ha => (mem_filter.1 ha).2)
      (fun a1 _ a2 _ h => add_left_cancel h) (fun t ht => ⟨y + t, ?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, by rw [add_add_self_left]; exact ht⟩
    · exact add_add_self_left y t
  calc ∑ a : V, (A.filter fun y => y + a ∈ B).card
      = ∑ a : V, ∑ y ∈ A, if y + a ∈ B then 1 else 0 := by simp only [card_filter]
    _ = ∑ y ∈ A, ∑ a : V, if y + a ∈ B then 1 else 0 := sum_comm
    _ = ∑ _y ∈ A, B.card := sum_congr rfl fun y _ => by rw [← card_filter]; exact h y
    _ = A.card * B.card := by rw [sum_const, smul_eq_mul]

/-- Two clique starts on translates: the pairs `(x, d)`, `x ∈ R`, and `(y + a, d')`,
`y ∈ R'`, form a pair family over `{d, d'}`. -/
theorem isPairFamily_two_starts [DecidableEq V] {S R R' : Finset V} {d d' a : V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hRS : R ⊆ S) (hRd : ∀ x ∈ R, x + d ∉ R)
    (hR'S : R' ⊆ S) (hR'd : ∀ y ∈ R', y + d' ∉ R') (hpl : capPlanes S d d' = ∅)
    (hsep : ∀ x ∈ R, ∀ y ∈ R', y + a ∉ ({x, x + d, x + d', x + d + d'} : Finset V)) :
    IsPairFamily S {d, d'}
      (R.image (fun x => (x, d)) ∪ R'.image (fun y => (y + a, d'))) := by
  have h1 := isPairFamily_clique hcap hRS hRd (mem_insert_self d ({d'} : Finset V))
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases mem_union.1 hp with hp | hp
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      exact mem_insert_self _ _
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hp
      exact mem_insert_of_mem (mem_singleton_self _)
  · rcases mem_union.1 hp with hp' | hp' <;> rcases mem_union.1 hq with hq' | hq'
    · exact h1.2 p hp' q hq' hpq
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hq'
      refine ⟨hsep x hx y hy, ?_⟩
      change x + (y + a) ∉ capPlanes S d d'
      rw [hpl]
      exact notMem_empty _
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hq'
      refine ⟨notMem_quad_symm (hsep x hx y hy), ?_⟩
      change y + a + x ∉ capPlanes S d' d
      rw [capPlanes_comm, hpl]
      exact notMem_empty _
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hq'
      have hyy : y ≠ y' := fun h => hpq (h ▸ rfl)
      change y' + a ∉ ({y + a, y + a + d', y + a + d', y + a + d' + d'} : Finset V) ∧
        y + a + (y' + a) ∉ capPlanes S d' d'
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h | h
        · exact hyy (add_right_cancel h).symm
        · rw [add_right_comm] at h
          have h2 : y' = y + d' := add_right_cancel h
          exact hR'd y hy (by rw [← h2]; exact hy')
        · rw [add_right_comm] at h
          have h2 : y' = y + d' := add_right_cancel h
          exact hR'd y hy (by rw [← h2]; exact hy')
        · rw [add_add_cancel_two] at h
          exact hyy (add_right_cancel h).symm
      · have hsum : y + a + (y' + a) = y + y' := by
          rw [add_add_add_comm, add_self_zmod_two, add_zero]
        rw [hsum] at h
        simp only [capPlanes, mem_filter] at h
        exact hcap y (hR'S hy) y' (hR'S hy') h.1

/-- Two starts with a separating translate: `|R| + |R'| ≤ cm (capGraph S)`. -/
theorem card_add_card_le_cm_of_two_starts [Finite V] [DecidableEq V] {S R R' : Finset V}
    {d d' a : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hd0' : d' ≠ 0) (hdS' : d' ∉ S) (hRS : R ⊆ S) (hRd : ∀ x ∈ R, x + d ∉ R)
    (hR'S : R' ⊆ S) (hR'd : ∀ y ∈ R', y + d' ∉ R') (hpl : capPlanes S d d' = ∅)
    (hsep : ∀ x ∈ R, ∀ y ∈ R', y + a ∉ ({x, x + d, x + d', x + d + d'} : Finset V)) :
    R.card + R'.card ≤ connectedMatchingNumber (capGraph S) := by
  have hP := isPairFamily_two_starts hcap hRS hRd hR'S hR'd hpl hsep
  have hD : ∀ e ∈ ({d, d'} : Finset V), e ≠ 0 ∧ e ∉ S := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact ⟨hd0, hdS⟩
    · rw [mem_singleton.1 he]
      exact ⟨hd0', hdS'⟩
  have hcm := le_cm_of_pairFamily hD hP
  have hdisj : Disjoint (R.image fun x => (x, d)) (R'.image fun y => (y + a, d')) := by
    refine disjoint_left.2 fun p hp hq => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hq
    have h1 : y + a = x := (Prod.mk.inj hyx).1
    exact hsep x hx y hy (by rw [h1]; exact mem_insert_self _ _)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ fun x y h => (Prod.mk.inj h).1,
    card_image_of_injective _ fun x y h => add_right_cancel (Prod.mk.inj h).1] at hcm
  exact hcm

/-- Mass form of two starts in plane-free outer directions:
`|V| (|R| + |R'|) ≤ |V| cm + 4 |R| |R'|`; the translate is the one of least overlap with
`R + {0, d, d', d + d'}`. -/
theorem card_mul_add_le_of_two_starts [Fintype V] [DecidableEq V] {S R R' : Finset V}
    {d d' : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hd0' : d' ≠ 0) (hdS' : d' ∉ S) (hRS : R ⊆ S) (hRd : ∀ x ∈ R, x + d ∉ R)
    (hR'S : R' ⊆ S) (hR'd : ∀ y ∈ R', y + d' ∉ R') (hpl : capPlanes S d d' = ∅) :
    Fintype.card V * (R.card + R'.card) ≤
      Fintype.card V * connectedMatchingNumber (capGraph S) + 4 * R.card * R'.card := by
  have hcard4 : ∀ a b c e : V, ({a, b, c, e} : Finset V).card ≤ 4 := by
    intro a b c e
    have h1 := card_insert_le a ({b, c, e} : Finset V)
    have h2 := card_insert_le b ({c, e} : Finset V)
    have h3 := card_insert_le c ({e} : Finset V)
    rw [card_singleton] at h3
    omega
  set Q := R.biUnion fun x => ({x, x + d, x + d', x + d + d'} : Finset V) with hQ
  have hQc : Q.card ≤ 4 * R.card := by
    calc Q.card ≤ ∑ x ∈ R, ({x, x + d, x + d', x + d + d'} : Finset V).card := card_biUnion_le
      _ ≤ ∑ _x ∈ R, 4 := sum_le_sum fun x _ => hcard4 _ _ _ _
      _ = 4 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨a, -, hamin⟩ := exists_min_image (univ : Finset V)
    (fun b => (R'.filter fun y => y + b ∈ Q).card) univ_nonempty
  have hmass : Fintype.card V * (R'.filter fun y => y + a ∈ Q).card ≤ R'.card * Q.card := by
    calc Fintype.card V * (R'.filter fun y => y + a ∈ Q).card
        = ∑ _b : V, (R'.filter fun y => y + a ∈ Q).card := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ b : V, (R'.filter fun y => y + b ∈ Q).card :=
          sum_le_sum fun b _ => hamin b (mem_univ b)
      _ = R'.card * Q.card := sum_card_filter_add_mem_eq R' Q
  have hsplit : (R'.filter fun y => y + a ∈ Q).card + (R'.filter fun y => ¬ y + a ∈ Q).card =
      R'.card := card_filter_add_card_filter_not _
  have hcm := card_add_card_le_cm_of_two_starts (R' := R'.filter fun y => ¬ y + a ∈ Q) (a := a)
    hcap hd0 hdS hd0' hdS' hRS hRd ((filter_subset _ _).trans hR'S)
    (fun y hy hyd => hR'd y (mem_filter.1 hy).1 (mem_filter.1 hyd).1) hpl
    (fun x hx y hy hmem => (mem_filter.1 hy).2 (mem_biUnion.2 ⟨x, hx, hmem⟩))
  have h4 : R'.card * Q.card ≤ 4 * R.card * R'.card := by
    calc R'.card * Q.card ≤ R'.card * (4 * R.card) := Nat.mul_le_mul_left _ hQc
      _ = 4 * R.card * R'.card := by ring
  have e1 := Nat.mul_le_mul_left (Fintype.card V) hcm
  calc Fintype.card V * (R.card + R'.card)
      = Fintype.card V * (R.card + (R'.filter fun y => ¬ y + a ∈ Q).card) +
          Fintype.card V * (R'.filter fun y => y + a ∈ Q).card := by
        rw [← hsplit]; ring
    _ ≤ Fintype.card V * connectedMatchingNumber (capGraph S) + R'.card * Q.card :=
        Nat.add_le_add e1 hmass
    _ ≤ Fintype.card V * connectedMatchingNumber (capGraph S) + 4 * R.card * R'.card :=
        Nat.add_le_add_left h4 _

/-- An outer direction off `X` with `|T_e| (|V| - 1 - |S| - |X|) ≤ |S|² - |S|`. -/
theorem exists_outer_of_mass [Fintype V] [DecidableEq V] {S : Finset V} (X : Finset V)
    (hpos : S.card + 1 + X.card < Fintype.card V) :
    ∃ e : V, e ≠ 0 ∧ e ∉ S ∧ e ∉ X ∧
      (S.filter fun x => x + e ∈ S).card * (Fintype.card V - 1 - S.card - X.card) ≤
        S.card * S.card - S.card := by
  set O := (univ : Finset V).filter fun e => e ≠ 0 ∧ e ∉ S ∧ e ∉ X with hO
  have hOc : Fintype.card V ≤ O.card + 1 + S.card + X.card := by
    have hsub : (univ : Finset V) ⊆ O ∪ insert 0 S ∪ X := by
      intro e _
      by_cases he0 : e = 0
      · exact mem_union_left _ (mem_union_right _ (he0 ▸ mem_insert_self _ _))
      · by_cases heS : e ∈ S
        · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem heS))
        · by_cases heX : e ∈ X
          · exact mem_union_right _ heX
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, he0, heS, heX⟩))
    have h1 := card_le_card hsub
    rw [card_univ] at h1
    have h2 := card_union_le (O ∪ insert 0 S) X
    have h3 := card_union_le O (insert 0 S)
    have h4 := card_insert_le (0 : V) S
    omega
  have h0O : (0 : V) ∉ O := fun h => (mem_filter.1 h).2.1 rfl
  have hT0 : (S.filter fun x => x + 0 ∈ S) = S := filter_true_of_mem fun x hx => by
    rw [add_zero]; exact hx
  have hsumO : ∑ e ∈ O, (S.filter fun x => x + e ∈ S).card ≤ S.card * S.card - S.card := by
    have h1 := sum_le_sum_of_subset (f := fun e => (S.filter fun x => x + e ∈ S).card)
      (subset_univ (insert 0 O))
    rw [sum_insert h0O, hT0, sum_card_filter_add_mem S] at h1
    omega
  have hOne : O.Nonempty := card_pos.1 (by omega)
  obtain ⟨e, heO, hemin⟩ :=
    exists_min_image O (fun e => (S.filter fun x => x + e ∈ S).card) hOne
  obtain ⟨he0, heS, heX⟩ := (mem_filter.1 heO).2
  refine ⟨e, he0, heS, heX, ?_⟩
  calc (S.filter fun x => x + e ∈ S).card * (Fintype.card V - 1 - S.card - X.card)
      ≤ (S.filter fun x => x + e ∈ S).card * O.card := Nat.mul_le_mul_left _ (by omega)
    _ = ∑ _e' ∈ O, (S.filter fun x => x + e ∈ S).card := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e' ∈ O, (S.filter fun x => x + e' ∈ S).card := sum_le_sum hemin
    _ ≤ S.card * S.card - S.card := hsumO

/-- Counting form of two starts: the outer direction `d` of least `|T_d|`, the outer
direction `d'` of least `|T_d'|` off the plane set of `d`, and one numerical condition give
`t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_two_bounds [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t l l' : ℕ} (h4 : 4 * S.card ≤ Fintype.card V)
    (hl : S.card * S.card - S.card < 2 * (l + 1) * (Fintype.card V - 1 - S.card))
    (hl' : S.card * S.card - S.card <
      2 * (l' + 1) * (Fintype.card V - 1 - S.card - 2 * (1 + l.choose 2)))
    (hmain : t * Fintype.card V + 4 * (S.card - l) * (S.card - l') ≤
      Fintype.card V * (S.card - l + (S.card - l'))) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hpos1 : S.card + 1 + (∅ : Finset V).card < Fintype.card V := by
    rw [card_empty]
    by_contra h
    have h0 : Fintype.card V - 1 - S.card = 0 := by omega
    rw [h0, mul_zero] at hl
    exact Nat.not_lt_zero _ hl
  obtain ⟨d, hd0, hdS, -, hdm⟩ := exists_outer_of_mass (S := S) ∅ hpos1
  rw [card_empty, Nat.sub_zero] at hdm
  obtain ⟨L, R, hRS, hRd, hRL, hTL, hplanes⟩ := exists_half (S := S) hd0
  have hLl : L.card ≤ l := by
    by_contra h
    have h1 : 2 * (l + 1) * (Fintype.card V - 1 - S.card) ≤
        2 * L.card * (Fintype.card V - 1 - S.card) := Nat.mul_le_mul_right _ (by omega)
    rw [hTL] at hdm
    exact absurd (lt_of_lt_of_le hl (h1.trans hdm)) (lt_irrefl _)
  set Z := ((L ×ˢ L).image fun p => p.1 + p.2) ∪ ((L ×ˢ L).image fun p => p.1 + p.2 + d)
    with hZ
  have hZc : Z.card ≤ 2 * (1 + l.choose 2) := by
    have h1 := card_image_add_le L
    have h2 : ((L ×ˢ L).image fun p => p.1 + p.2 + d).card ≤
        ((L ×ˢ L).image fun p => p.1 + p.2).card := by
      have himg : ((L ×ˢ L).image fun p => p.1 + p.2 + d) =
          ((L ×ˢ L).image fun p => p.1 + p.2).image (fun z => z + d) := by
        rw [image_image]
        rfl
      rw [himg]
      exact card_image_le
    have h3 := card_union_le ((L ×ˢ L).image fun p => p.1 + p.2)
      ((L ×ˢ L).image fun p => p.1 + p.2 + d)
    rw [← hZ] at h3
    have h4 : L.card.choose 2 ≤ l.choose 2 := Nat.choose_le_choose 2 hLl
    omega
  have hpos2 : S.card + 1 + Z.card < Fintype.card V := by
    by_contra h
    have h0 : Fintype.card V - 1 - S.card - 2 * (1 + l.choose 2) = 0 := by omega
    rw [h0, mul_zero] at hl'
    exact Nat.not_lt_zero _ hl'
  obtain ⟨d', hd0', hdS', hdZ, hdm'⟩ := exists_outer_of_mass (S := S) Z hpos2
  obtain ⟨L', R', hR'S, hR'd, hRL', hTL', -⟩ := exists_half (S := S) hd0'
  have hLl' : L'.card ≤ l' := by
    by_contra h
    have h1 : 2 * (l' + 1) * (Fintype.card V - 1 - S.card - 2 * (1 + l.choose 2)) ≤
        2 * L'.card * (Fintype.card V - 1 - S.card - Z.card) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [hTL'] at hdm'
    exact absurd (lt_of_lt_of_le hl' (h1.trans hdm')) (lt_irrefl _)
  have hpl : capPlanes S d d' = ∅ := by
    refine eq_empty_of_forall_notMem fun a ha => hdZ ?_
    obtain ⟨u, hu, v, hv, huv⟩ := hplanes d' a ha
    rcases huv with h | h
    · exact mem_union_left _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, h.symm⟩)
    · exact mem_union_right _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, h.symm⟩)
  have hmass := card_mul_add_le_of_two_starts hcap hd0 hdS hd0' hdS' hRS hRd hR'S hR'd hpl
  have hNpos : 0 < Fintype.card V := by omega
  obtain ⟨u, hu⟩ : ∃ u, R.card = S.card - l + u := ⟨R.card - (S.card - l), by omega⟩
  obtain ⟨u', hu'⟩ : ∃ u', R'.card = S.card - l' + u' := ⟨R'.card - (S.card - l'), by omega⟩
  have k1 : 4 * R'.card * u ≤ Fintype.card V * u := Nat.mul_le_mul_right _ (by omega)
  have k2 : 4 * (S.card - l) * u' ≤ Fintype.card V * u' := Nat.mul_le_mul_right _ (by omega)
  have e : R.card * R'.card =
      (S.card - l) * (S.card - l') + (S.card - l) * u' + R'.card * u := by
    rw [hu, hu']; ring
  have key : t * Fintype.card V ≤ connectedMatchingNumber (capGraph S) * Fintype.card V := by
    nlinarith [hmass, hmain, k1, k2, e, hu, hu']
  exact Nat.le_of_mul_le_mul_right key hNpos

/-- Every cap with `798 ≤ |S| ≤ 1023` in a space of `2 ^ 13` elements has
`1024 ≤ cm (capGraph S)` (two starts with `l = 72`, `l' = 254` and the chord
`|S| ^ 2 + 816354 ≤ 1821 |S|`). -/
theorem le_cm_of_thirteen_of_le_card [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 13) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlo : 798 ≤ S.card) (hhi : S.card ≤ 1023) :
    1024 ≤ connectedMatchingNumber (capGraph S) := by
  have hV' : Fintype.card V = 8192 := by rw [hV]; norm_num
  have hchord : S.card * S.card + 816354 ≤ 1821 * S.card := by nlinarith
  have hc : Nat.choose 72 2 = 2556 := by rw [Nat.choose_two_right]
  refine le_cm_of_cap_of_two_bounds (l := 72) (l' := 254) hcap (by omega) ?_ ?_ ?_
  · rw [hV']
    generalize S.card * S.card = q at hchord ⊢
    omega
  · rw [hV', hc]
    generalize S.card * S.card = q at hchord ⊢
    omega
  · rw [hV']
    obtain ⟨u, hu⟩ : ∃ u, S.card = 798 + u := ⟨S.card - 798, by omega⟩
    have hu225 : u ≤ 225 := by omega
    rw [hu, show 798 + u - 72 = 726 + u by omega, show 798 + u - 254 = 544 + u by omega]
    have hu2 : u * u ≤ 225 * u := Nat.mul_le_mul_right u hu225
    nlinarith [hu2]

/-- Every cap in a space of `2 ^ 13` elements has `2 ^ 13 ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_thirteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 13) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 13 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_cases hs : S.card ≤ 797
  · exact two_pow_le_eight_mul_cm_of_thirteen_of_card_le hV hcap hs
  by_cases hS : 2 ^ (13 - 3) ≤ S.card
  · exact two_pow_le_eight_mul_cm_of_card hV (by norm_num) hcap hS
  have hhi : S.card ≤ 1023 := by norm_num at hS; omega
  have h := le_cm_of_thirteen_of_le_card hV hcap (by omega) hhi
  norm_num
  omega

/-- Every cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 13`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_thirteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 13)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  rcases (show n ≤ 12 ∨ n = 13 by omega) with h | rfl
  · exact two_pow_le_eight_mul_cm_of_le_twelve hV hn3 h hcap
  · exact two_pow_le_eight_mul_cm_of_thirteen hV hcap

/-- No cap in a space of `2 ^ n` elements with `n ≤ 13` satisfies `8 cm + 4 < 2 ^ n`. -/
theorem not_eight_mul_cm_add_four_lt_of_le_thirteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : n ≤ 13) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ¬ 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by
  intro hlt
  by_cases hn3 : 3 ≤ n
  · have := two_pow_le_eight_mul_cm_of_le_thirteen hV hn3 hn hcap
    omega
  · have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

omit [Module (ZMod 2) V] in
/-- A cap whose image under a surjection onto a space of `2 ^ m` elements, `3 ≤ m ≤ 13`,
lies in a cap has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_cap_quotient_of_le_thirteen {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] (π : V →+ W) (hπ : Function.Surjective π)
    {S : Finset V} {S1 : Finset W} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m)
    (hm : m ≤ 13) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h0 : (0 : W) ∉ S1 := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  refine card_le_eight_mul_cm_of_lift π hπ h0 hS ?_
  rw [hW]
  exact two_pow_le_eight_mul_cm_of_le_thirteen hW hm3 hm hcap1

end HadwigerAndPlane
