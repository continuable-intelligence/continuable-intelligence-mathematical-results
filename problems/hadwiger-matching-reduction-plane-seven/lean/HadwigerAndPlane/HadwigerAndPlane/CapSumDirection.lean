import HadwigerAndPlane.CapTranslatedStart

set_option autoImplicit false

/-!
# Sum directions: two clique starts in a plane-free pair chosen jointly

For a cap `S` in a finite
ZMod 2-module `V`, `T_e = S ∩ (S + e)`; a direction `e` is outer when `e ≠ 0` and `e ∉ S`.

* `capPlanes_eq_empty_of_add_mem`: `d + e ∈ S` leaves no plane of `S` in the directions `d, e`.
* `exists_sum_direction`: among the pairs `(d, w)` with `d` outer, `w ∈ S` and `d + w ∉ S`, a
  minimiser of `|T_d| + |T_(d + w)|` has `(|T_d| + |T_(d + w)|) (|V| - 2 |S|) ≤ 2 (|S|² - |S|)`.
* `le_cm_of_sum_direction`: two starts in the directions `d` and `d + w`; the counting form
  `|S|² - |S| < (m + 1) (|V| - 2 |S|)`, `4 |S| ≤ |V|` and `t |V| + y² ≤ |V| y` with
  `y = 2 |S| - m` gives `t ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_five_mul_le`: for every `n ≥ 6`, a cap with `5 * 2 ^ n ≤ 64 |S|`
  in a space of `2 ^ n` elements has `2 ^ n ≤ 8 cm`.
* `two_pow_le_eight_mul_cm_of_fourteen_of_card_le`: the range `|S| ≤ 1279` in dimension fourteen
  (greedy energy law, one clique start).
* `two_pow_le_eight_mul_cm_of_fourteen`, `two_pow_eleven_le_cm_of_fourteen`: every cap in a space
  of `2 ^ 14` elements has `2 ^ 11 ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_le_fourteen`, `not_eight_mul_cm_add_four_lt_of_le_fourteen`,
  `card_le_eight_mul_cm_of_cap_quotient_of_le_fourteen`,
  `sixty_four_mul_card_lt_of_eight_mul_cm_add_four_lt`.

No enumeration: every bound is a double count, a minimiser over a set of pairs, a split by one
functional, or one inequality in `|S|` on one interval.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A plane of a cap in the directions `d, e` puts `d + e` outside the cap. -/
theorem capPlanes_eq_empty_of_add_mem [DecidableEq V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {d e : V} (hde : d + e ∈ S) :
    capPlanes S d e = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨haS, -, -, hade⟩ := by simpa only [capPlanes, mem_filter] using ha
  have h : a + (a + d + e) = d + e := by rw [add_assoc a d e, add_add_self_left]
  exact hcap a haS _ hade (by rw [h]; exact hde)

/-- A joint minimiser over the pairs `(d, w)`, `d` outer, `w ∈ S`, `d + w ∉ S`:
`(|T_d| + |T_(d + w)|) (|V| - 2 |S|) ≤ 2 (|S|² - |S|)`. -/
theorem exists_sum_direction [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) (h2 : 2 * S.card < Fintype.card V) :
    ∃ d w : V, d ≠ 0 ∧ d ∉ S ∧ w ∈ S ∧ d + w ∉ S ∧
      ((S.filter fun x => x + d ∈ S).card + (S.filter fun x => x + (d + w) ∈ S).card) *
        (Fintype.card V - 2 * S.card) ≤ 2 * (S.card * S.card - S.card) := by
  set O := (univ : Finset V).filter fun e => e ≠ 0 ∧ e ∉ S with hO
  have hOc : Fintype.card V ≤ O.card + 1 + S.card := by
    have hsub : (univ : Finset V) ⊆ O ∪ insert 0 S := by
      intro e _
      by_cases he0 : e = 0
      · exact mem_union_right _ (he0 ▸ mem_insert_self _ _)
      · by_cases heS : e ∈ S
        · exact mem_union_right _ (mem_insert_of_mem heS)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, he0, heS⟩)
    have h1 := card_le_card hsub
    rw [card_univ] at h1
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
  set P := (O ×ˢ S).filter fun p : V × V => p.1 + p.2 ∉ S with hP
  have hsplit : ∀ d : V, (S.filter fun w => d + w ∉ S).card +
      (S.filter fun x => x + d ∈ S).card = S.card := by
    intro d
    have h := card_filter_add_card_filter_not (s := S) (fun w => d + w ∉ S)
    have he : (S.filter fun w => ¬ (d + w ∉ S)) = S.filter fun x => x + d ∈ S := by
      ext x
      simp only [mem_filter, not_not, add_comm d x]
    rw [he] at h
    exact h
  have hPsum : P.card = ∑ d ∈ O, (S.filter fun w => d + w ∉ S).card := by
    rw [hP, card_filter, sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [card_filter]
  have hcount : O.card * S.card =
      P.card + ∑ d ∈ O, (S.filter fun x => x + d ∈ S).card := by
    rw [hPsum, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun d _ => (hsplit d).symm
  have hS1 : 1 ≤ S.card := hS.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = 2 * S.card + k :=
    ⟨Fintype.card V - 2 * S.card, by omega⟩
  have hPc : S.card * k ≤ P.card := by
    have e1 : S.card + k ≤ O.card + 1 := by omega
    have e2 := Nat.mul_le_mul_left S.card e1
    have e4 : ∑ e ∈ O, (S.filter fun x => x + e ∈ S).card + S.card ≤ S.card * S.card := by
      have := Nat.le_mul_self S.card
      omega
    nlinarith [e2, e4, hcount]
  have hOS : ∑ q ∈ O ×ˢ S, (S.filter fun x => x + q.1 ∈ S).card ≤
      S.card * (S.card * S.card - S.card) := by
    calc ∑ q ∈ O ×ˢ S, (S.filter fun x => x + q.1 ∈ S).card
        = ∑ d ∈ O, ∑ _w ∈ S, (S.filter fun x => x + d ∈ S).card := sum_product _ _ _
      _ = ∑ d ∈ O, S.card * (S.filter fun x => x + d ∈ S).card := by
          refine sum_congr rfl fun d _ => ?_
          rw [sum_const, smul_eq_mul]
      _ = S.card * ∑ d ∈ O, (S.filter fun x => x + d ∈ S).card := by rw [mul_sum]
      _ ≤ S.card * (S.card * S.card - S.card) := Nat.mul_le_mul_left _ hsumO
  have hsum1 : ∑ p ∈ P, (S.filter fun x => x + p.1 ∈ S).card ≤
      S.card * (S.card * S.card - S.card) :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans hOS
  have himg : P.image (fun p : V × V => (p.1 + p.2, p.2)) ⊆ O ×ˢ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨hpOS, hpS⟩ := mem_filter.1 hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hpOS
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun h0 => ?_, hpS⟩, hp2⟩
    have h0' : p.1 + p.2 = 0 := h0
    have hpp : p.1 = p.2 := by
      calc p.1 = p.1 + p.2 + p.2 := (add_add_cancel_two _ _).symm
        _ = p.2 := by rw [h0', zero_add]
    exact (mem_filter.1 hp1).2.2 (by rw [hpp]; exact hp2)
  have hsum2 : ∑ p ∈ P, (S.filter fun x => x + (p.1 + p.2) ∈ S).card ≤
      S.card * (S.card * S.card - S.card) := by
    have hinj : Set.InjOn (fun p : V × V => (p.1 + p.2, p.2)) P := by
      intro p _ q _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h1' : p.1 = q.1 := by
        rw [h2] at h1
        exact add_right_cancel h1
      exact Prod.ext h1' h2
    calc ∑ p ∈ P, (S.filter fun x => x + (p.1 + p.2) ∈ S).card
        = ∑ q ∈ P.image (fun p : V × V => (p.1 + p.2, p.2)),
            (S.filter fun x => x + q.1 ∈ S).card :=
          (sum_image (f := fun q : V × V => (S.filter fun x => x + q.1 ∈ S).card) hinj).symm
      _ ≤ ∑ q ∈ O ×ˢ S, (S.filter fun x => x + q.1 ∈ S).card := sum_le_sum_of_subset himg
      _ ≤ S.card * (S.card * S.card - S.card) := hOS
  have hPne : P.Nonempty := by
    rw [← card_pos]
    have : 0 < S.card * k := Nat.mul_pos hS1 (by omega)
    omega
  set g : V × V → ℕ := fun p => (S.filter fun x => x + p.1 ∈ S).card +
    (S.filter fun x => x + (p.1 + p.2) ∈ S).card with hg
  obtain ⟨p, hp, hpmin⟩ := exists_min_image P g hPne
  obtain ⟨hpOS, hpS⟩ := mem_filter.1 hp
  obtain ⟨hp1, hp2⟩ := mem_product.1 hpOS
  obtain ⟨-, hd0, hdS⟩ := mem_filter.1 hp1
  refine ⟨p.1, p.2, hd0, hdS, hp2, hpS, ?_⟩
  have hmass : g p * P.card ≤ 2 * (S.card * (S.card * S.card - S.card)) := by
    calc g p * P.card = ∑ _q ∈ P, g p := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ P, g q := sum_le_sum hpmin
      _ = ∑ q ∈ P, (S.filter fun x => x + q.1 ∈ S).card +
            ∑ q ∈ P, (S.filter fun x => x + (q.1 + q.2) ∈ S).card := sum_add_distrib
      _ ≤ S.card * (S.card * S.card - S.card) + S.card * (S.card * S.card - S.card) :=
          Nat.add_le_add hsum1 hsum2
      _ = 2 * (S.card * (S.card * S.card - S.card)) := by ring
  have h3 := Nat.mul_le_mul_left (g p) hPc
  have hfin : g p * (Fintype.card V - 2 * S.card) ≤ 2 * (S.card * S.card - S.card) := by
    rw [hk, Nat.add_sub_cancel_left]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < S.card by omega)
    calc S.card * (g p * k) = g p * (S.card * k) := by ring
      _ ≤ g p * P.card := h3
      _ ≤ 2 * (S.card * (S.card * S.card - S.card)) := hmass
      _ = S.card * (2 * (S.card * S.card - S.card)) := by ring
  exact hfin

/-- Two clique starts in the directions `d` and `d + w` of the joint minimiser: the
counting form `|S|² - |S| < (m + 1) (|V| - 2 |S|)`, `4 |S| ≤ |V|` and `t |V| + y² ≤ |V| y`
with `y = 2 |S| - m` give `t ≤ cm (capGraph S)`. -/
theorem le_cm_of_sum_direction [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hS : S.Nonempty) {t m : ℕ}
    (h4 : 4 * S.card ≤ Fintype.card V)
    (hm : S.card * S.card - S.card < (m + 1) * (Fintype.card V - 2 * S.card))
    (hmS : m ≤ 2 * S.card)
    (hmain : t * Fintype.card V + (2 * S.card - m) * (2 * S.card - m) ≤
      Fintype.card V * (2 * S.card - m)) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hs1 : 0 < S.card := hS.card_pos
  have h2 : 2 * S.card < Fintype.card V := by omega
  obtain ⟨d, w, hd0, hdS, hwS, hdw, hmin⟩ := exists_sum_direction hS h2
  have hdw0 : d + w ≠ 0 := by
    intro h
    have hdw' : d = w := by
      calc d = d + w + w := (add_add_cancel_two d w).symm
        _ = w := by rw [h, zero_add]
    exact hdS (by rw [hdw']; exact hwS)
  have hpl : capPlanes S d (d + w) = ∅ := by
    refine capPlanes_eq_empty_of_add_mem hcap ?_
    rw [add_add_self_left]
    exact hwS
  obtain ⟨L, R, hRS, hRd, hRL, hTL, -⟩ := exists_half (S := S) hd0
  obtain ⟨L', R', hR'S, hR'd, hRL', hTL', -⟩ := exists_half (S := S) hdw0
  have hmass := card_mul_add_le_of_two_starts hcap hd0 hdS hdw0 hdw hRS hRd hR'S hR'd hpl
  rw [hTL, hTL'] at hmin
  have hLm : L.card + L'.card ≤ m := by
    by_contra h
    have h1 : 2 * (m + 1) * (Fintype.card V - 2 * S.card) ≤
        (2 * L.card + 2 * L'.card) * (Fintype.card V - 2 * S.card) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * (S.card * S.card - S.card) <
        2 * (m + 1) * (Fintype.card V - 2 * S.card) := by
      rw [mul_assoc]
      omega
    exact absurd (lt_of_lt_of_le h3 (h1.trans hmin)) (lt_irrefl _)
  set y := 2 * S.card - m with hy
  obtain ⟨u, hu⟩ : ∃ u, R.card + R'.card = y + u := ⟨R.card + R'.card - y, by omega⟩
  have hsum : 2 * y + u ≤ Fintype.card V := by omega
  have h4RR : 4 * R.card * R'.card ≤ (y + u) * (y + u) := by
    rw [← hu]
    nlinarith [sq_nonneg ((R.card : ℤ) - R'.card)]
  have hN : 0 < Fintype.card V := by omega
  have e1 : t * Fintype.card V + (y + u) * (y + u) ≤ Fintype.card V * (y + u) := by
    have := Nat.mul_le_mul_left u hsum
    nlinarith [hmain, this]
  rw [hu] at hmass
  have key : t * Fintype.card V ≤ connectedMatchingNumber (capGraph S) * Fintype.card V := by
    nlinarith [hmass, h4RR, e1]
  exact Nat.le_of_mul_le_mul_right key hN

/-- The band law in every dimension: a cap with `5 * 2 ^ n ≤ 64 |S|` in a space of `2 ^ n`
elements, `n ≥ 6`, has `2 ^ n ≤ 8 cm` (two starts with `m = |S| / 10` when
`12 |S| ≤ 2 ^ n`, with `m = |S| / 6` below `2 ^ (n - 3)`, the clique law above). -/
theorem two_pow_le_eight_mul_cm_of_five_mul_le [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 6 ≤ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (h5 : 5 * 2 ^ n ≤ 64 * S.card) : 2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_cases hbig : 2 ^ (n - 3) ≤ S.card
  · exact two_pow_le_eight_mul_cm_of_card hV (by omega) hcap hbig
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have p6 : (2 : ℕ) ^ (k + 6) = 64 * 2 ^ k := by rw [pow_add]; ring
  have p3 : (2 : ℕ) ^ (k + 6 - 3) = 8 * 2 ^ k := by
    rw [show k + 6 - 3 = k + 3 by omega, pow_add]; ring
  rw [p3] at hbig
  rw [p6] at hV h5 ⊢
  have ha : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ k = a at hV h5 hbig ha ⊢
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hs0 : 0 < S.card := card_pos.2 hSne
  suffices h : 8 * a ≤ connectedMatchingNumber (capGraph S) by omega
  have ha' : (0 : ℤ) ≤ a := by positivity
  by_cases hc : 12 * S.card ≤ 64 * a
  · refine le_cm_of_sum_direction (m := S.card / 10) hcap hSne (by omega) ?_ (by omega) ?_
    · rw [hV]
      have e1 : S.card < 10 * (S.card / 10 + 1) := by omega
      have e2 : 10 * S.card ≤ 64 * a - 2 * S.card := by omega
      calc S.card * S.card - S.card ≤ S.card * S.card := Nat.sub_le _ _
        _ < 10 * (S.card / 10 + 1) * S.card := Nat.mul_lt_mul_of_pos_right e1 hs0
        _ = (S.card / 10 + 1) * (10 * S.card) := by ring
        _ ≤ (S.card / 10 + 1) * (64 * a - 2 * S.card) := Nat.mul_le_mul_left _ e2
    · rw [hV]
      obtain ⟨y, hy⟩ : ∃ y, y = 2 * S.card - S.card / 10 := ⟨_, rfl⟩
      rw [← hy]
      have h1 : 19 * a ≤ 2 * y := by omega
      have h2 : 6 * y ≤ 64 * a := by omega
      have h1' : (19 * a : ℤ) ≤ 2 * y := by exact_mod_cast h1
      have h2' : (6 * y : ℤ) ≤ 64 * a := by exact_mod_cast h2
      have key : (8 * a * (64 * a) + y * y : ℤ) ≤ 64 * a * y := by
        nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2'),
          mul_nonneg ha' (sub_nonneg.2 h1'), sq_nonneg (a : ℤ)]
      exact_mod_cast key
  · refine le_cm_of_sum_direction (m := S.card / 6) hcap hSne (by omega) ?_ (by omega) ?_
    · rw [hV]
      have e1 : S.card < 6 * (S.card / 6 + 1) := by omega
      have e2 : 6 * S.card ≤ 64 * a - 2 * S.card := by omega
      calc S.card * S.card - S.card ≤ S.card * S.card := Nat.sub_le _ _
        _ < 6 * (S.card / 6 + 1) * S.card := Nat.mul_lt_mul_of_pos_right e1 hs0
        _ = (S.card / 6 + 1) * (6 * S.card) := by ring
        _ ≤ (S.card / 6 + 1) * (64 * a - 2 * S.card) := Nat.mul_le_mul_left _ e2
    · rw [hV]
      obtain ⟨y, hy⟩ : ∃ y, y = 2 * S.card - S.card / 6 := ⟨_, rfl⟩
      rw [← hy]
      have h1 : 704 * a ≤ 72 * y := by omega
      have h2 : 4 * y ≤ 64 * a := by omega
      have h1' : (704 * a : ℤ) ≤ 72 * y := by exact_mod_cast h1
      have h2' : (4 * y : ℤ) ≤ 64 * a := by exact_mod_cast h2
      have key : (8 * a * (64 * a) + y * y : ℤ) ≤ 64 * a * y := by
        nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2'),
          mul_nonneg ha' (sub_nonneg.2 h1'), sq_nonneg (a : ℤ)]
      exact_mod_cast key

/-- Every cap with at most `1279` elements in a space of `2 ^ 14` elements has
`2 ^ 14 ≤ 8 cm` (the greedy energy law up to `1024`, then one clique start with `β = 200`,
`|L| ≤ 54` and the chord `|S| ^ 2 + 1310975 ≤ 2304 |S|` of `1025 ≤ |S| ≤ 1279`). -/
theorem two_pow_le_eight_mul_cm_of_fourteen_of_card_le [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 14) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hs : S.card ≤ 1279) :
    2 ^ 14 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV' : Fintype.card V = 16384 := by rw [hV]; norm_num
  by_cases hA : S.card ≤ 1024
  · refine two_pow_le_eight_mul_cm_of_sq_le hV (by norm_num) (by omega) ?_
    have := Nat.mul_le_mul hA hA
    norm_num
    omega
  · have hchord : S.card * S.card + 1310975 ≤ 2304 * S.card := by nlinarith
    have hc : Nat.choose 54 2 = 1431 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_bounds (t := 2048) (β := 200) (l := 54)
      (b := (S.card * S.card - S.card) / 201) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hchord ⊢
      omega

/-- Every cap in a space of `2 ^ 14` elements has `2 ^ 14 ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_fourteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 14) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 14 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_cases hs : S.card ≤ 1279
  · exact two_pow_le_eight_mul_cm_of_fourteen_of_card_le hV hcap hs
  · exact two_pow_le_eight_mul_cm_of_five_mul_le hV (by norm_num) hcap (by norm_num; omega)

/-- Every cap in a space of `2 ^ 14` elements has `2 ^ 11 ≤ cm (capGraph S)`; in particular
every cap with `1838 ≤ |S| ≤ 2047` there has `2048 ≤ cm (capGraph S)`. -/
theorem two_pow_eleven_le_cm_of_fourteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 14) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 11 ≤ connectedMatchingNumber (capGraph S) := by
  have h := two_pow_le_eight_mul_cm_of_fourteen hV hcap
  norm_num at h ⊢
  omega

/-- Every cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 14`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_fourteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 14)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  rcases (show n ≤ 13 ∨ n = 14 by omega) with h | rfl
  · exact two_pow_le_eight_mul_cm_of_le_thirteen hV hn3 h hcap
  · exact two_pow_le_eight_mul_cm_of_fourteen hV hcap

/-- No cap in a space of `2 ^ n` elements with `n ≤ 14` satisfies `8 cm + 4 < 2 ^ n`. -/
theorem not_eight_mul_cm_add_four_lt_of_le_fourteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : n ≤ 14) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ¬ 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by
  intro hlt
  by_cases hn3 : 3 ≤ n
  · have := two_pow_le_eight_mul_cm_of_le_fourteen hV hn3 hn hcap
    omega
  · have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- A cap with `8 cm + 4 < 2 ^ n` in a space of `2 ^ n` elements, `n ≥ 6`, has
`64 |S| < 5 * 2 ^ n`. -/
theorem sixty_four_mul_card_lt_of_eight_mul_cm_add_four_lt [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 6 ≤ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    64 * S.card < 5 * 2 ^ n := by
  by_contra h
  have := two_pow_le_eight_mul_cm_of_five_mul_le hV hn hcap (by omega)
  omega

omit [Module (ZMod 2) V] in
/-- A cap whose image under a surjection onto a space of `2 ^ m` elements, `3 ≤ m ≤ 14`,
lies in a cap has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_cap_quotient_of_le_fourteen {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] (π : V →+ W) (hπ : Function.Surjective π)
    {S : Finset V} {S1 : Finset W} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m)
    (hm : m ≤ 14) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h0 : (0 : W) ∉ S1 := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  refine card_le_eight_mul_cm_of_lift π hπ h0 hS ?_
  rw [hW]
  exact two_pow_le_eight_mul_cm_of_le_fourteen hW hm3 hm hcap1

end HadwigerAndPlane
