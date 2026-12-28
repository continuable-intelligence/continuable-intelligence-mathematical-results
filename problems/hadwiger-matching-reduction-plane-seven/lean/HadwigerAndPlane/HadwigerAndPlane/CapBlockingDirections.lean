import HadwigerAndPlane.CapSaturatedDirections

set_option autoImplicit false

/-!
# Saturated caps: the blocking law of a direction

For `S : Finset V` in a finite ZMod 2-module `V` and an outer direction `d` (`d ≠ 0`, `d ∉ S`),
`T_d = {a ∈ S | a + d ∈ S}`. Saturation at every subgroup of index `16` (the premise of
`fifteen_le_card_filter_of_saturated`) says at `e = d` that every such subgroup without `d`
meets `T_d`.

* `card_le_succ_mul_of_cosets`: if every coset `v + P` off a subgroup `P` meets `A`, then
  `|V| ≤ (|A| + 1) |P|` (`V = P ∪ (A + P)`).
* `exists_closed_avoid_cosets`: for `0 ∉ A` a subgroup `P` of largest size avoiding `A`; each
  coset `v + P` with `v ∉ P` meets `A`, since `P ∪ (v + P)` is a larger subgroup.
* `card_le_or_eq_or_ge_of_closed`: the index of a subgroup is a power of two, so
  `|V| ≤ 8 |P|`, `|V| = 16 |P|` or `32 |P| ≤ |V|`.
* `thirty_two_mul_card_le_of_avoid`: on the class (`8 cm < |V|`, saturation at index `16`) every
  subgroup `P` with `d ∉ P` and no point of `T_d` has index at least `32`.
* `thirty_le_card_filter_of_saturated`: on the class every outer `d` has `30 ≤ |T_d|`: a
  subgroup of largest size avoiding `T_d ∪ {d}` has index at least `32`, and each of its other
  cosets meets `T_d ∪ {d}`.
* `thirty_mul_card_le_sq_of_saturated`: a cap of the class has `30 |V| ≤ |S|² + 29 |S| + 30`.
* `le_card_of_saturated_of_band_thirty`: with `64 |S| < 5 |V|` and `|V| = 2 ^ n` a nonempty cap
  of the class has `482 ≤ |S|` and `13 ≤ n`.

No enumeration: one subgroup of largest size, one cover by sums, Lagrange's theorem, the coset law
and the count of `exists_light_of_sq_lt`.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section BlockingDirections

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- If every coset `v + P` with `v ∉ P` meets `A`, then `|V| ≤ (|A| + 1) |P|`. -/
theorem card_le_succ_mul_of_cosets [Fintype V] {A P : Finset V}
    (h : ∀ v : V, v ∉ P → ∃ a ∈ A, a + v ∈ P) :
    Fintype.card V ≤ (A.card + 1) * P.card := by
  classical
  have hcov : (univ : Finset V) ⊆ P ∪ (A + P) := by
    intro v _
    by_cases hv : v ∈ P
    · exact mem_union_left _ hv
    · obtain ⟨a, ha, hav⟩ := h v hv
      exact mem_union_right _ (Finset.mem_add.2 ⟨a, ha, a + v, hav, add_add_self_left a v⟩)
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 : (A + P).card ≤ A.card * P.card := Finset.card_add_le
  rw [card_univ] at h1
  rw [add_mul, one_mul]
  generalize A.card * P.card = M at h2 ⊢
  omega

/-- For `0 ∉ A` some subgroup `P` avoids `A` and every coset `v + P` with `v ∉ P` meets `A`. -/
theorem exists_closed_avoid_cosets [Finite V] {A : Finset V}
    (hA0 : (0 : V) ∉ A) :
    ∃ P : Finset V, (0 : V) ∈ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ (∀ a ∈ A, a ∉ P) ∧
      ∀ v : V, v ∉ P → ∃ a ∈ A, a + v ∈ P := by
  classical
  have := Fintype.ofFinite V
  set F := (univ : Finset (Finset V)).filter fun P : Finset V =>
    (0 : V) ∈ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ ∀ a ∈ A, a ∉ P with hF
  have h0 : ({0} : Finset V) ∈ F := by
    rw [hF, mem_filter]
    refine ⟨mem_univ _, mem_singleton_self _, fun x hx y hy => ?_, fun a ha h => ?_⟩
    · rw [mem_singleton] at hx hy ⊢
      rw [hx, hy, add_zero]
    · rw [mem_singleton] at h
      exact hA0 (h ▸ ha)
  obtain ⟨P, hP, hmax⟩ := exists_max_image F card ⟨_, h0⟩
  rw [hF, mem_filter] at hP
  obtain ⟨-, hP0, hPadd, hPA⟩ := hP
  refine ⟨P, hP0, hPadd, hPA, fun v hv => ?_⟩
  have hvv : ∀ p : V, v + p + v = p := fun p => by
    calc v + p + v = (v + v) + p := by abel
      _ = p := by rw [add_self_zmod_two, zero_add]
  have hdisj : Disjoint P (P.image fun p => v + p) := by
    refine disjoint_left.2 fun x hxP hxI => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hxI
    have h := hPadd _ hxP p hp
    rw [add_assoc, add_self_zmod_two, add_zero] at h
    exact hv h
  have hcardI : (P.image fun p => v + p).card = P.card :=
    card_image_of_injective _ (add_right_injective v)
  have hcardQ : (P ∪ P.image fun p => v + p).card = 2 * P.card := by
    rw [card_union_of_disjoint hdisj, hcardI, two_mul]
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  by_contra hno
  push Not at hno
  have hQ : (P ∪ P.image fun p => v + p) ∈ F := by
    rw [hF, mem_filter]
    refine ⟨mem_univ _, mem_union_left _ hP0, fun x hx y hy => ?_, fun a ha haQ => ?_⟩
    · rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact mem_union_left _ (hPadd x hx y hy)
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
        exact mem_union_right _ (mem_image.2 ⟨x + q, hPadd x hx q hq, by abel⟩)
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        exact mem_union_right _ (mem_image.2 ⟨p + y, hPadd p hp y hy, by abel⟩)
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
        refine mem_union_left _ ?_
        have hpq : v + p + (v + q) = p + q := by
          calc v + p + (v + q) = (v + v) + (p + q) := by abel
            _ = p + q := by rw [add_self_zmod_two, zero_add]
        rw [hpq]
        exact hPadd p hp q hq
    · rcases mem_union.1 haQ with h | h
      · exact hPA a ha h
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
        apply hno _ ha
        rw [hvv]
        exact hp
  have := hmax _ hQ
  omega

/-- The index of a subgroup is a power of two: `|V| ≤ 8 |P|`, `|V| = 16 |P|` or `32 |P| ≤ |V|`. -/
theorem card_le_or_eq_or_ge_of_closed [Fintype V] {P : Finset V} (hP0 : (0 : V) ∈ P)
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) :
    Fintype.card V ≤ 8 * P.card ∨ Fintype.card V = 16 * P.card ∨
      32 * P.card ≤ Fintype.card V := by
  classical
  let P' : AddSubgroup V :=
    { carrier := (P : Set V)
      add_mem' := fun {x y} hx hy => hPadd x hx y hy
      zero_mem' := hP0
      neg_mem' := fun {x} hx => by
        have h : -x = x := neg_eq_of_add_eq_zero_left (add_self_zmod_two x)
        rw [h]
        exact hx }
  have hcard : Nat.card P' = P.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)
  have hdvd : P.card ∣ Fintype.card V := by
    have h := AddSubgroup.card_addSubgroup_dvd_card P'
    rwa [hcard, Nat.card_eq_fintype_card] at h
  have hV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card]
  rw [hV] at hdvd ⊢
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rw [ha]
  generalize Module.finrank (ZMod 2) V = n
  rcases Nat.lt_or_ge n (a + 4) with h | h
  · left
    calc 2 ^ n ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 * 2 ^ a := by rw [pow_add]; ring
  · rcases Nat.eq_or_lt_of_le h with h | h
    · right; left
      rw [← h, pow_add]
      ring
    · right; right
      calc 32 * 2 ^ a = 2 ^ (a + 5) := by rw [pow_add]; ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Index law: on the class (`8 cm (capGraph S) < |V|`, saturation at every subgroup of index
`16`) a subgroup `P` with `d ∉ P` and no point of `T_d` has `32 |P| ≤ |V|`. -/
theorem thirty_two_mul_card_le_of_avoid [Fintype V] {S : Finset V}
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hdS : d ∉ S) {P : Finset V} (hP0 : (0 : V) ∈ P)
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) (hdP : d ∉ P)
    (hT : ∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S)) :
    32 * P.card ≤ Fintype.card V := by
  rcases card_le_or_eq_or_ge_of_closed hP0 hPadd with h8 | h16 | h32
  · have := card_le_cm_of_coset hP0 hPadd hdS hdP hT
    omega
  · obtain ⟨u, hu, huS, hud⟩ := hsat P hP0 hPadd h16 d hdP hdS
    exact absurd ⟨huS, hud⟩ (hT u hu)
  · exact h32

/-- Blocking law: on the class (`0 ∉ S`, `8 cm (capGraph S) < |V|`, saturation at every subgroup
of index `16`) every outer direction `d` has `30 ≤ |T_d|`. -/
theorem thirty_le_card_filter_of_saturated [Fintype V] [DecidableEq V] {S : Finset V}
    (hS0 : (0 : V) ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    30 ≤ (S.filter fun a => a + d ∈ S).card := by
  have hA0 : (0 : V) ∉ insert d (S.filter fun a => a + d ∈ S) := by
    rw [mem_insert, not_or]
    exact ⟨fun h => hd0 h.symm, fun h => hS0 (mem_filter.1 h).1⟩
  obtain ⟨P, hP0, hPadd, hPA, hcos⟩ := exists_closed_avoid_cosets hA0
  have hdP : d ∉ P := hPA d (mem_insert_self _ _)
  have hT : ∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S) := fun u hu h =>
    hPA u (mem_insert_of_mem (mem_filter.2 h)) hu
  have h32 := thirty_two_mul_card_le_of_avoid hcm hsat hdS hP0 hPadd hdP hT
  have hcov := card_le_succ_mul_of_cosets hcos
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  have hAc := card_insert_le d (S.filter fun a => a + d ∈ S)
  have h31 : 32 ≤ (insert d (S.filter fun a => a + d ∈ S)).card + 1 :=
    Nat.le_of_mul_le_mul_right (h32.trans hcov) hPpos
  omega

/-- On the same class a cap has `30 |V| ≤ |S|² + 29 |S| + 30`. -/
theorem thirty_mul_card_le_sq_of_saturated [Fintype V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    30 * Fintype.card V ≤ S.card * S.card + 29 * S.card + 30 := by
  classical
  have hS0 : (0 : V) ∉ S := fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h : S.card * S.card + 29 * S.card < (29 + 1) * (Fintype.card V - 1) := by
    generalize S.card * S.card = Q at hlt ⊢
    omega
  obtain ⟨d, hd0, hdS, hd⟩ := exists_light_of_sq_lt hcap 29 h
  have h30 := thirty_le_card_filter_of_saturated hS0 hcm hsat hd0 hdS
  omega

/-- With `64 |S| < 5 |V|`, `|V| = 2 ^ n` and `S` nonempty, a cap of the class has `482 ≤ |S|` and
`13 ≤ n`. -/
theorem le_card_of_saturated_of_band_thirty [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hne : S.Nonempty)
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hband : 64 * S.card < 5 * Fintype.card V)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    482 ≤ S.card ∧ 13 ≤ n := by
  have h := thirty_mul_card_le_sq_of_saturated hcap hcm hsat
  have hs1 : 1 ≤ S.card := card_pos.2 hne
  have hs355 : 355 ≤ S.card := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have p1 : S.card * S.card ≤ 354 * S.card := Nat.mul_le_mul_right _ (by omega)
    have hs30 : S.card < 30 := by
      generalize S.card * S.card = Q at h p1
      omega
    have p2 : S.card * S.card ≤ 29 * S.card := Nat.mul_le_mul_right _ (by omega)
    generalize S.card * S.card = Q at h p2
    omega
  have hn : 13 ≤ n := by
    by_contra hn
    replace hn := not_le.1 hn
    have hp : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← hV] at hp
    norm_num at hp
    omega
  refine ⟨?_, hn⟩
  have hp : 2 ^ 13 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rw [← hV] at hp
  norm_num at hp
  by_contra hlt
  replace hlt := not_le.1 hlt
  have p1 : S.card * S.card ≤ 481 * S.card := Nat.mul_le_mul_right _ (by omega)
  generalize S.card * S.card = Q at h p1
  omega

end BlockingDirections

end HadwigerAndPlane
