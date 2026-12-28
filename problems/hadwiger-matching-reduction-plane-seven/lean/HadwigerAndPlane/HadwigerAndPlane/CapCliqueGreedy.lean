import HadwigerAndPlane.CapLift

set_option autoImplicit false

/-!
# Clique start for the greedy energy law and caps in dimensions eleven and twelve

For a cap
`S` in a finite ZMod 2-module `V`, `T_e = S ∩ (S + e)` and `capPlanes S d e`
(`CapGreedy.lean`) is the set of bases `a` with `a, a + d, a + e, a + d + e ∈ S`.

* `exists_insert_pairFamily_of_mass`: the greedy step of `CapGreedy.lean` with the plane mass
  of the family on the new directions as hypothesis.
* `isPairFamily_clique`: for `R ⊆ S` with `x + d ∉ R` on `R`, the pairs `{x, x + d}`,
  `x ∈ R`, are a pair family (two of them touch through the clique `S`).
* `card_add_le_cm_of_clique_directions`: the clique start has no plane conflict with the
  directions `e` where `capPlanes S d e = ∅`; on such directions with `|T_e| ^ 2 ≤ B`,
  `k B + 4 (|R| + k) |D| ≤ |V| |D|` gives `|R| + k ≤ cm`.
* `exists_half`: a functional `ψ` with `ψ d = 1` splits `T_d` into halves `L`
  (`ψ = 0`) and `L + d`; `R = S \ (L + d)` has `|R| + |L| = |S|`, and
  `capPlanes S d e ≠ ∅` puts `e` into `(L + L) ∪ (L + L + d)`.
* `card_image_add_le`: `|L + L| ≤ 1 + C(|L|, 2)` (a sum of two distinct elements is the sum
  of a two-element subset, a sum of equal ones is `0`).
* `le_cm_of_cap_of_bounds`: the outer direction `d` of least `|T_d|`, Markov on
  `|T_e| > β`, and one numerical condition give `t ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_eleven`, `two_pow_le_eight_mul_cm_of_twelve`,
  `two_pow_le_eight_mul_cm_of_le_twelve`: every cap in a space of `2 ^ n` elements,
  `3 ≤ n ≤ 12`, has `2 ^ n ≤ 8 cm`; `not_eight_mul_cm_add_four_lt_of_le_twelve`: no cap with
  `n ≤ 12` satisfies `8 cm + 4 < 2 ^ n`.
* `card_le_eight_mul_cm_of_cap_quotient`: a cap whose image under a surjection onto a space of
  `2 ^ m` elements, `3 ≤ m ≤ 12`, lies in a cap has `|V| ≤ 8 cm`.

No enumeration: every bound is a double count, a minimiser, a split by one functional, or one
linear inequality in `|S|` on each of four intervals of a fixed cover.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Greedy step with the plane mass on the new directions `D ⊆ D₀` as hypothesis. -/
theorem exists_insert_pairFamily_of_mass [Fintype V] [DecidableEq V] {S D0 D : Finset V}
    {P : Finset (V × V)} (hP : IsPairFamily S D0 P) (hDD : D ⊆ D0) (hDne : D.Nonempty)
    (hlt : ∑ e ∈ D, ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * P.card * D.card <
      Fintype.card V * D.card) :
    ∃ x : V, ∃ e ∈ D, (x, e) ∉ P ∧ IsPairFamily S D0 (insert (x, e) P) := by
  obtain ⟨e, heD, hemin⟩ :=
    exists_min_image D (fun e => ∑ p ∈ P, (capPlanes S p.2 e).card) hDne
  have hmin : D.card * ∑ p ∈ P, (capPlanes S p.2 e).card ≤
      ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card := by
    calc D.card * ∑ p ∈ P, (capPlanes S p.2 e).card
        = ∑ _e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e).card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card := sum_le_sum fun e' he' => hemin e' he'
  have hcard4 : ∀ a b c d : V, ({a, b, c, d} : Finset V).card ≤ 4 := by
    intro a b c d
    have h1 := card_insert_le a ({b, c, d} : Finset V)
    have h2 := card_insert_le b ({c, d} : Finset V)
    have h3 := card_insert_le c ({d} : Finset V)
    rw [card_singleton] at h3
    omega
  have hFb : (P.biUnion fun p => (capPlanes S p.2 e).image (fun a => a + p.1) ∪
      ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card ≤
      ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * P.card := by
    calc (P.biUnion fun p => (capPlanes S p.2 e).image (fun a => a + p.1) ∪
          ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card
        ≤ ∑ p ∈ P, ((capPlanes S p.2 e).image (fun a => a + p.1) ∪
          ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card := card_biUnion_le
      _ ≤ ∑ p ∈ P, ((capPlanes S p.2 e).card + 4) := sum_le_sum fun p _ =>
          (card_union_le _ _).trans (Nat.add_le_add card_image_le (hcard4 _ _ _ _))
      _ = ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * P.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hFblt : (P.biUnion fun p => (capPlanes S p.2 e).image (fun a => a + p.1) ∪
      ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V)).card < (univ : Finset V).card := by
    rw [card_univ]
    by_contra hge
    rw [not_lt] at hge
    have h := Nat.mul_le_mul_right D.card (hge.trans hFb)
    nlinarith [hmin, hlt, h]
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hFblt
  have key : ∀ p ∈ P, x ∉ ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V) ∧
      p.1 + x ∉ capPlanes S p.2 e := by
    intro p hp
    refine ⟨fun h => hx (mem_biUnion.2 ⟨p, hp, mem_union_right _ h⟩), fun h => hx ?_⟩
    refine mem_biUnion.2 ⟨p, hp, mem_union_left _ (mem_image.2 ⟨p.1 + x, h, ?_⟩)⟩
    rw [add_comm p.1 x, add_add_cancel_two]
  refine ⟨x, e, heD, fun hq => hx (mem_biUnion.2 ⟨(x, e), hq, mem_union_right _
    (mem_insert_self _ _)⟩), fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases mem_insert.1 hp with rfl | hp
    · exact hDD heD
    · exact hP.1 p hp
  · rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
    · exact absurd rfl hpq
    · obtain ⟨h1, h2⟩ := key q hq'
      refine ⟨notMem_quad_symm h1, ?_⟩
      rwa [capPlanes_comm, add_comm]
    · exact key p hp'
    · exact hP.2 p hp' q hq' hpq

/-- Clique start: `R ⊆ S` with `x + d ∉ R` on `R` gives the pair family `(x, d)`, `x ∈ R`. -/
theorem isPairFamily_clique [DecidableEq V] {S R D0 : Finset V} {d : V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hRS : R ⊆ S) (hRd : ∀ x ∈ R, x + d ∉ R)
    (hdD : d ∈ D0) : IsPairFamily S D0 (R.image fun x => (x, d)) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    exact hdD
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    have hxy : x ≠ y := fun h => hpq (h ▸ rfl)
    refine ⟨fun h => ?_, fun h => hcap x (hRS hx) y (hRS hy) (mem_filter.1 h).1⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h | h
    · exact hxy h.symm
    · exact hRd x hx (by rw [← h]; exact hy)
    · exact hRd x hx (by rw [← h]; exact hy)
    · rw [add_add_cancel_two] at h
      exact hxy h.symm

/-- Clique start and greedy energy law: on outer directions `D` with no plane in direction
`d` and `|T_e| ^ 2 ≤ B`, the condition `k B + 4 (|R| + k) |D| ≤ |V| |D|` gives
`|R| + k ≤ cm (capGraph S)`. -/
theorem card_add_le_cm_of_clique_directions [Fintype V] [DecidableEq V] {S R D : Finset V}
    {d : V} {B k : ℕ} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hRS : R ⊆ S) (hRd : ∀ x ∈ R, x + d ∉ R) (hD : ∀ e ∈ D, e ≠ 0 ∧ e ∉ S)
    (hDd : ∀ e ∈ D, capPlanes S d e = ∅) (hDne : D.Nonempty)
    (hB : ∀ e ∈ D,
      (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card ≤ B)
    (hk : k * B + 4 * (R.card + k) * D.card ≤ Fintype.card V * D.card) :
    R.card + k ≤ connectedMatchingNumber (capGraph S) := by
  have hDpos : 0 < D.card := card_pos.2 hDne
  have hstep : ∀ i, i ≤ k → ∃ P : Finset (V × V), IsPairFamily S (insert d D) P ∧
      P.card = R.card + i ∧ ∑ e ∈ D, ∑ p ∈ P, (capPlanes S p.2 e).card ≤ i * B := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨R.image fun x => (x, d),
        isPairFamily_clique hcap hRS hRd (mem_insert_self _ _), ?_, ?_⟩
      · rw [card_image_of_injective _ fun x y h => (Prod.mk.inj h).1, add_zero]
      · rw [zero_mul]
        refine le_of_eq (sum_eq_zero fun e he => sum_eq_zero fun p hp => ?_)
        obtain ⟨x, -, rfl⟩ := mem_image.1 hp
        rw [hDd e he, card_empty]
    | succ i ih =>
      intro hi
      obtain ⟨P, hP, hPc, hPm⟩ := ih (Nat.le_of_succ_le hi)
      have h1 : i * B ≤ k * B := Nat.mul_le_mul_right B (by omega)
      have h2 : 4 * (R.card + i) * D.card + 4 * D.card ≤ 4 * (R.card + k) * D.card := by
        have h3 : 4 * (R.card + i) + 4 ≤ 4 * (R.card + k) := by omega
        calc 4 * (R.card + i) * D.card + 4 * D.card = (4 * (R.card + i) + 4) * D.card := by ring
          _ ≤ 4 * (R.card + k) * D.card := Nat.mul_le_mul_right _ h3
      have hlt : ∑ e ∈ D, ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * P.card * D.card <
          Fintype.card V * D.card := by
        rw [hPc]
        calc ∑ e ∈ D, ∑ p ∈ P, (capPlanes S p.2 e).card + 4 * (R.card + i) * D.card
            ≤ k * B + 4 * (R.card + i) * D.card := Nat.add_le_add_right (hPm.trans h1) _
          _ < k * B + 4 * (R.card + i) * D.card + 4 * D.card := by omega
          _ ≤ k * B + 4 * (R.card + k) * D.card := by omega
          _ ≤ Fintype.card V * D.card := hk
      obtain ⟨x, e, heD, hxP, hP'⟩ :=
        exists_insert_pairFamily_of_mass hP (subset_insert _ _) hDne hlt
      refine ⟨insert (x, e) P, hP', by rw [card_insert_of_notMem hxP, hPc]; ring, ?_⟩
      have hTe : ∑ e' ∈ D, (capPlanes S e e').card ≤ B :=
        calc ∑ e' ∈ D, (capPlanes S e e').card ≤ ∑ e' : V, (capPlanes S e e').card :=
              sum_le_sum_of_subset (subset_univ D)
          _ = (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card :=
              sum_card_capPlanes S e
          _ ≤ B := hB e heD
      calc ∑ e' ∈ D, ∑ p ∈ insert (x, e) P, (capPlanes S p.2 e').card
          = ∑ e' ∈ D, ((capPlanes S e e').card + ∑ p ∈ P, (capPlanes S p.2 e').card) :=
            sum_congr rfl fun e' _ => sum_insert hxP
        _ = ∑ e' ∈ D, (capPlanes S e e').card +
              ∑ e' ∈ D, ∑ p ∈ P, (capPlanes S p.2 e').card := sum_add_distrib
        _ ≤ B + i * B := Nat.add_le_add hTe hPm
        _ = (i + 1) * B := by ring
  obtain ⟨P, hP, hPc, -⟩ := hstep k le_rfl
  rw [← hPc]
  refine le_cm_of_pairFamily (fun e he => ?_) hP
  rcases mem_insert.1 he with rfl | he
  · exact ⟨hd0, hdS⟩
  · exact hD e he

/-- Split of `T_d` by a functional `ψ` with `ψ d = 1`: halves `L` and `L + d`, the start
set `R = S \ (L + d)`, and the planes in direction `d` inside `(L + L) ∪ (L + L + d)`. -/
theorem exists_half [DecidableEq V] {S : Finset V} {d : V} (hd0 : d ≠ 0) :
    ∃ L R : Finset V, R ⊆ S ∧ (∀ x ∈ R, x + d ∉ R) ∧ R.card + L.card = S.card ∧
      (S.filter fun s => s + d ∈ S).card = 2 * L.card ∧
      ∀ e a : V, a ∈ capPlanes S d e → ∃ u ∈ L, ∃ v ∈ L, e = u + v ∨ e = u + v + d := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨ψ, hψ, -⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod 2) (p := ⊥)
    (v := d) (by simpa using hd0)
  have hψ1 : ψ d = 1 := by
    rcases zmod_two_cases (ψ d) with h | h
    · exact absurd h hψ
    · linear_combination h - c2
  have hflip : ∀ x, ¬ ψ x = 0 → ψ (x + d) = 0 := by
    intro x hx
    rw [map_add, hψ1]
    rcases zmod_two_cases (ψ x) with h | h
    · exact absurd h hx
    · exact h
  have hflip' : ∀ x, ψ x = 0 → ¬ ψ (x + d) = 0 := by
    intro x hx
    rw [map_add, hψ1, hx, zero_add]
    exact one_ne_zero
  set L := S.filter fun x => x + d ∈ S ∧ ψ x = 0 with hL
  set Hh := S.filter fun x => x + d ∈ S ∧ ¬ ψ x = 0 with hHh
  set R := S.filter fun x => ¬ (x + d ∈ S ∧ ¬ ψ x = 0) with hR
  have hHL : Hh.card = L.card := by
    refine card_bij (fun x _ => x + d) (fun x hx => ?_) (fun x _ y _ h => add_right_cancel h)
      (fun y hy => ⟨y + d, ?_, add_add_cancel_two y d⟩)
    · obtain ⟨hxS, hxd, hψx⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxd, by rw [add_add_cancel_two]; exact hxS, hflip x hψx⟩
    · obtain ⟨hyS, hyd, hψy⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hyd, by rw [add_add_cancel_two]; exact hyS, hflip' y hψy⟩
  have hcover : ∀ t, t ∈ S → t + d ∈ S → ∃ u ∈ L, t = u ∨ t = u + d := by
    intro t ht htd
    by_cases h : ψ t = 0
    · exact ⟨t, mem_filter.2 ⟨ht, htd, h⟩, Or.inl rfl⟩
    · refine ⟨t + d, mem_filter.2 ⟨htd, by rw [add_add_cancel_two]; exact ht, hflip t h⟩,
        Or.inr (add_add_cancel_two t d).symm⟩
  refine ⟨L, R, filter_subset _ _, fun x hx hxd => ?_, ?_, ?_, fun e a ha => ?_⟩
  · obtain ⟨hxS, hx2⟩ := mem_filter.1 hx
    obtain ⟨hxdS, hxd2⟩ := mem_filter.1 hxd
    by_cases h : ψ x = 0
    · exact hxd2 ⟨by rw [add_add_cancel_two]; exact hxS, hflip' x h⟩
    · exact hx2 ⟨hxdS, h⟩
  · have h1 : Hh.card + R.card = S.card := card_filter_add_card_filter_not _
    omega
  · have h2 := card_filter_add_card_filter_not (s := S.filter fun s => s + d ∈ S)
      (fun x => ψ x = 0)
    rw [filter_filter, filter_filter] at h2
    rw [← h2]
    change L.card + Hh.card = 2 * L.card
    omega
  · obtain ⟨haS, had, hae, hade⟩ := by simpa only [capPlanes, mem_filter] using ha
    obtain ⟨u, hu, hau⟩ := hcover a haS had
    obtain ⟨v, hv, hav⟩ := hcover (a + e) hae (by rw [add_right_comm]; exact hade)
    have he : e = a + (a + e) := by rw [← add_assoc, add_self_zmod_two, zero_add]
    refine ⟨u, hu, v, hv, ?_⟩
    rcases hau with hau | hau <;> rcases hav with hav | hav
    · left
      rw [he, hav, hau]
    · right
      rw [he, hav, hau, add_assoc]
    · right
      rw [he, hav, hau, add_right_comm]
    · left
      calc e = a + (a + e) := he
        _ = u + v + (d + d) := by rw [hav, hau]; abel
        _ = u + v := by rw [add_self_zmod_two, add_zero]

/-- `|L + L| ≤ 1 + C(|L|, 2)` over ZMod 2. -/
theorem card_image_add_le [DecidableEq V] (L : Finset V) :
    ((L ×ˢ L).image fun p => p.1 + p.2).card ≤ 1 + L.card.choose 2 := by
  calc ((L ×ˢ L).image fun p => p.1 + p.2).card
      ≤ (insert 0 ((L.powersetCard 2).image fun t => ∑ x ∈ t, x)).card := by
        refine card_le_card fun z hz => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
        obtain ⟨h1, h2⟩ := mem_product.1 hp
        by_cases h : p.1 = p.2
        · rw [h, add_self_zmod_two]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_image.2 ⟨{p.1, p.2}, mem_powersetCard.2 ⟨?_, card_pair h⟩,
            sum_pair h⟩)
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h1
          · exact h2
    _ ≤ ((L.powersetCard 2).image fun t => ∑ x ∈ t, x).card + 1 := card_insert_le _ _
    _ ≤ (L.powersetCard 2).card + 1 := Nat.add_le_add_right card_image_le _
    _ = 1 + L.card.choose 2 := by rw [card_powersetCard, add_comm]

/-- Counting form: the outer direction of least `|T_d|`, its split, Markov on `|T_e| > β`
and one numerical condition give `t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_bounds [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t β l b : ℕ} (hst : S.card ≤ t)
    (h4t : 4 * t ≤ Fintype.card V)
    (hl : S.card * S.card - S.card < 2 * (l + 1) * (Fintype.card V - 1 - S.card))
    (hb : S.card * S.card - S.card < (β + 1) * (b + 1))
    (hpos : S.card + 1 + 2 * (1 + l.choose 2) + b < Fintype.card V)
    (hmain : (t + l - S.card) * (β * β) ≤
      (Fintype.card V - 4 * t) * (Fintype.card V - 1 - S.card - 2 * (1 + l.choose 2) - b)) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have h0 : (0 : V) ∉ S := fun h => hcap 0 h 0 h (by rw [add_zero]; exact h)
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
    have h2 := card_union_le O (insert 0 S)
    have h3 := card_insert_le (0 : V) S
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
  obtain ⟨d, hdO, hdmin⟩ := exists_min_image O (fun e => (S.filter fun x => x + e ∈ S).card) hOne
  have hdmass : (S.filter fun x => x + d ∈ S).card * O.card ≤ S.card * S.card - S.card := by
    calc (S.filter fun x => x + d ∈ S).card * O.card
        = ∑ _e ∈ O, (S.filter fun x => x + d ∈ S).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ O, (S.filter fun x => x + e ∈ S).card := sum_le_sum hdmin
      _ ≤ S.card * S.card - S.card := hsumO
  obtain ⟨hd0, hdS⟩ := (mem_filter.1 hdO).2
  obtain ⟨L, R, hRS, hRd, hRL, hTL, hplanes⟩ := exists_half (S := S) hd0
  have hLl : L.card ≤ l := by
    by_contra h
    have h1 : 2 * (l + 1) * (Fintype.card V - 1 - S.card) ≤ 2 * L.card * O.card :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [hTL] at hdmass
    exact absurd (lt_of_lt_of_le hl (h1.trans hdmass)) (lt_irrefl _)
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
  set D := O.filter fun e => e ∉ Z ∧ (S.filter fun x => x + e ∈ S).card ≤ β with hD
  set Bad := O.filter fun e => ¬ (S.filter fun x => x + e ∈ S).card ≤ β with hBad
  have hBadc : Bad.card ≤ b := by
    have h1 : (β + 1) * Bad.card ≤ S.card * S.card - S.card := by
      calc (β + 1) * Bad.card = ∑ _e ∈ Bad, (β + 1) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ Bad, (S.filter fun x => x + e ∈ S).card := sum_le_sum fun e he => by
            have := (mem_filter.1 he).2
            omega
        _ ≤ ∑ e ∈ O, (S.filter fun x => x + e ∈ S).card :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ S.card * S.card - S.card := hsumO
    have h2 := lt_of_le_of_lt h1 hb
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h2)
  have hODB : O.card ≤ D.card + Z.card + Bad.card := by
    have hsub : O ⊆ D ∪ Z ∪ Bad := by
      intro e he
      by_cases hb' : (S.filter fun x => x + e ∈ S).card ≤ β
      · by_cases hz : e ∈ Z
        · exact mem_union_left _ (mem_union_right _ hz)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, hz, hb'⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨he, hb'⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (D ∪ Z) Bad
    have h3 := card_union_le D Z
    omega
  have hDlo : Fintype.card V - 1 - S.card - 2 * (1 + l.choose 2) - b ≤ D.card := by omega
  have hDne : D.Nonempty := card_pos.1 (by omega)
  have hRc : R.card + (t - R.card) = t := by omega
  have hcm := card_add_le_cm_of_clique_directions (D := D) (B := β * β) (k := t - R.card)
    hcap hd0 hdS hRS hRd (fun e he => (mem_filter.1 (mem_filter.1 he).1).2)
    (fun e he => ?_) hDne (fun e he => ?_) ?_
  · rwa [hRc] at hcm
  · refine eq_empty_of_forall_notMem fun a ha => (mem_filter.1 he).2.1 ?_
    obtain ⟨u, hu, v, hv, huv⟩ := hplanes e a ha
    rcases huv with rfl | rfl
    · exact mem_union_left _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, rfl⟩)
  · have h := (mem_filter.1 he).2.2
    exact Nat.mul_le_mul h h
  · rw [hRc]
    have e2 : (t - R.card) * (β * β) ≤ (t + l - S.card) * (β * β) :=
      Nat.mul_le_mul_right _ (by omega)
    have e3 : (Fintype.card V - 4 * t) * (Fintype.card V - 1 - S.card - 2 * (1 + l.choose 2) - b)
        ≤ (Fintype.card V - 4 * t) * D.card := Nat.mul_le_mul_left _ hDlo
    have e4 : (Fintype.card V - 4 * t) * D.card + 4 * t * D.card = Fintype.card V * D.card := by
      rw [← add_mul, Nat.sub_add_cancel h4t]
    calc (t - R.card) * (β * β) + 4 * t * D.card
        ≤ (Fintype.card V - 4 * t) * D.card + 4 * t * D.card :=
          Nat.add_le_add_right (e2.trans (hmain.trans e3)) _
      _ = Fintype.card V * D.card := e4

/-- Every cap in a space of `2 ^ 11` elements has `2 ^ 11 ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_eleven [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 11) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 11 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  by_cases hS : 2 ^ (11 - 3) ≤ S.card
  · exact two_pow_le_eight_mul_cm_of_card hV (by norm_num) hcap hS
  · have hs : S.card ≤ 255 := by norm_num at hS; omega
    have hq : S.card * S.card ≤ 255 * S.card := Nat.mul_le_mul_right _ hs
    have hc : Nat.choose 18 2 = 153 := by rw [Nat.choose_two_right]
    have hV' : Fintype.card V = 2048 := by rw [hV]; norm_num
    have hcm := le_cm_of_cap_of_bounds (t := 256) (β := 64) (l := 18)
      (b := (S.card * S.card - S.card) / 65) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hq ⊢
      omega
    · generalize S.card * S.card = q at hq ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hq ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hq ⊢
      omega

/-- Every cap in a space of `2 ^ 12` elements has `2 ^ 12 ≤ 8 cm`. The cover of `|S|`:
up to `362` the greedy energy law, `363..440` and `441..511` the clique start with
`|L| ≤ 26` and `|L| ≤ 36`, from `512` the clique law. -/
theorem two_pow_le_eight_mul_cm_of_twelve [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 12) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 12 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV' : Fintype.card V = 4096 := by rw [hV]; norm_num
  by_cases hS : 2 ^ (12 - 3) ≤ S.card
  · exact two_pow_le_eight_mul_cm_of_card hV (by norm_num) hcap hS
  have hs : S.card ≤ 511 := by norm_num at hS; omega
  by_cases hA : S.card ≤ 362
  · refine two_pow_le_eight_mul_cm_of_sq_le hV (by norm_num) (by omega) ?_
    have := Nat.mul_le_mul hA hA
    norm_num
    omega
  by_cases hB : S.card ≤ 440
  · have hq : S.card * S.card ≤ 440 * S.card := Nat.mul_le_mul_right _ hB
    have hc : Nat.choose 26 2 = 325 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_bounds (t := 512) (β := 128) (l := 26)
      (b := (S.card * S.card - S.card) / 129) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hq ⊢
      omega
    · generalize S.card * S.card = q at hq ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hq ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hq ⊢
      omega
  · have hchord : S.card * S.card + 225351 ≤ 952 * S.card := by nlinarith
    have hc : Nat.choose 36 2 = 630 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_bounds (t := 512) (β := 128) (l := 36)
      (b := (S.card * S.card - S.card) / 129) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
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

/-- Every cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 12`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_twelve [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 12)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  rcases (show n ≤ 10 ∨ n = 11 ∨ n = 12 by omega) with h | rfl | rfl
  · exact two_pow_le_eight_mul_cm_of_le_ten hV hn3 h hcap
  · exact two_pow_le_eight_mul_cm_of_eleven hV hcap
  · exact two_pow_le_eight_mul_cm_of_twelve hV hcap

/-- No cap in a space of `2 ^ n` elements with `n ≤ 12` satisfies `8 cm + 4 < 2 ^ n`. -/
theorem not_eight_mul_cm_add_four_lt_of_le_twelve [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : n ≤ 12) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ¬ 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by
  intro hlt
  by_cases hn3 : 3 ≤ n
  · have := two_pow_le_eight_mul_cm_of_le_twelve hV hn3 hn hcap
    omega
  · have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

omit [Module (ZMod 2) V] in
/-- A cap whose image under a surjection onto a space of `2 ^ m` elements, `3 ≤ m ≤ 12`,
lies in a cap has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_cap_quotient {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype V] [Fintype W] (π : V →+ W) (hπ : Function.Surjective π) {S : Finset V}
    {S1 : Finset W} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) (hS : ∀ s ∈ S, π s ∈ S1)
    {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m) (hm : m ≤ 12) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h0 : (0 : W) ∉ S1 := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  refine card_le_eight_mul_cm_of_lift π hπ h0 hS ?_
  rw [hW]
  exact two_pow_le_eight_mul_cm_of_le_twelve hW hm3 hm hcap1

end HadwigerAndPlane
