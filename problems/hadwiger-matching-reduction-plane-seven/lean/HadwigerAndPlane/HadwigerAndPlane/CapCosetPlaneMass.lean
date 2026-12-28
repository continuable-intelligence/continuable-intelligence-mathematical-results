import HadwigerAndPlane.CapCosetStarts

set_option autoImplicit false

/-!
# Four starts on a coset whose two `f`-pairs pay the plane mass of `f`

For a cap `S` in a finite
ZMod 2-module `V`, `T_e = S ∩ (S + e)`; a direction `e` is outer when `e ≠ 0` and `e ∉ S`.

* `mem_filter_of_mem_capPlanes_add`: a plane through `f` in the direction `e` has its base `a`
  and `a + e` in `T_f`, so `e = a + (a + e) ∈ T_f + T_f`.
* `card_mul_le_of_four_starts_two_paid`: four starts, four plane-free pairs, two paid pairs.
* `le_cm_of_cap_of_coset_mass`: the coset `d + {0, f, w, w + f}` with `d` off `X ∪ (X + w)`; the
  two pairs with the sum `f` pay the plane mass of `f` off `X`; one numerical condition gives
  `t ≤ cm (capGraph S)`, in every dimension.
* `le_cm_of_cap_of_coset_sumset`: `X ⊇ T_f + T_f`, no plane is paid, window
  `|V| > 4 (|S| + 1) + 2 |X|`.
* `le_cm_of_cap_of_paid_coset`: `X = ∅`, `f` the outer direction of least `|T_f|`, the whole
  plane mass `|T_f|²` paid.
* `two_pow_fourteen_le_cm_of_seventeen_of_band`: every cap in a space of `2 ^ 17` elements with
  `7146 ≤ |S| ≤ 8107` has `2 ^ 14 ≤ cm (capGraph S)`.

No enumeration: every bound is a double count, a minimiser over a set of translates of
directions, a split by one functional, or one linear inequality in `|S|` on one interval after
its chord, checked by `omega`.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- A plane through `f` in the direction `e` has its base `a` and `a + e` in `T_f`. -/
theorem mem_filter_of_mem_capPlanes_add [DecidableEq V] {S : Finset V} {f e a : V}
    (h : a ∈ capPlanes S f e) :
    a ∈ S.filter (fun x => x + f ∈ S) ∧ a + e ∈ S.filter (fun x => x + f ∈ S) := by
  obtain ⟨haS, haf, hae, hafe⟩ := by simpa only [capPlanes, mem_filter] using h
  exact ⟨mem_filter.2 ⟨haS, haf⟩, mem_filter.2 ⟨hae, by rw [add_right_comm]; exact hafe⟩⟩

/-- Off a set containing the sumset `T_f + T_f` there is no plane through `f`. -/
theorem capPlanes_eq_empty_of_notMem_sumset [DecidableEq V] {S X : Finset V} {f e : V}
    (hX : ∀ a ∈ S.filter (fun x => x + f ∈ S), ∀ b ∈ S.filter (fun x => x + f ∈ S), a + b ∈ X)
    (he : e ∉ X) : capPlanes S f e = ∅ :=
  eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨h1, h2⟩ := mem_filter_of_mem_capPlanes_add ha
    have h3 := hX a h1 _ h2
    rw [add_add_self_left] at h3
    exact he h3

/-- Four clique starts along `d₁, d₂, d₃, d₄` (inserted in this order) with the pairs
`(1, 3), (1, 4), (2, 3), (2, 4)` plane-free; the pairs `(1, 2)` and `(3, 4)` pay their planes:
`|V| ∑ |Rᵢ| ≤ |V| cm + 4 ∑_{i < j} |Rᵢ| |Rⱼ| + |R₁| |R₂| |capPlanes S d₁ d₂| +
|R₃| |R₄| |capPlanes S d₃ d₄|`. -/
theorem card_mul_le_of_four_starts_two_paid [Fintype V] [DecidableEq V]
    {S R1 R2 R3 R4 : Finset V} {d1 d2 d3 d4 : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hd1 : d1 ≠ 0 ∧ d1 ∉ S) (hd2 : d2 ≠ 0 ∧ d2 ∉ S) (hd3 : d3 ≠ 0 ∧ d3 ∉ S)
    (hd4 : d4 ≠ 0 ∧ d4 ∉ S) (hR1S : R1 ⊆ S) (hR1d : ∀ x ∈ R1, x + d1 ∉ R1) (hR2S : R2 ⊆ S)
    (hR2d : ∀ x ∈ R2, x + d2 ∉ R2) (hR3S : R3 ⊆ S) (hR3d : ∀ x ∈ R3, x + d3 ∉ R3)
    (hR4S : R4 ⊆ S) (hR4d : ∀ x ∈ R4, x + d4 ∉ R4)
    (h13 : capPlanes S d1 d3 = ∅) (h14 : capPlanes S d1 d4 = ∅)
    (h23 : capPlanes S d2 d3 = ∅) (h24 : capPlanes S d2 d4 = ∅) :
    Fintype.card V * (R1.card + R2.card + R3.card + R4.card) ≤
      Fintype.card V * connectedMatchingNumber (capGraph S) +
        4 * (R1.card * R2.card + R1.card * R3.card + R1.card * R4.card + R2.card * R3.card +
          R2.card * R4.card + R3.card * R4.card) +
        R1.card * R2.card * (capPlanes S d1 d2).card +
        R3.card * R4.card * (capPlanes S d3 d4).card := by
  have hDo : ∀ e ∈ ({d1, d2, d3, d4} : Finset V), e ≠ 0 ∧ e ∉ S := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
  have h1D : d1 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have h2D : d2 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have h3D : d3 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have h4D : d4 ∈ ({d1, d2, d3, d4} : Finset V) := by simp
  have hP0 : IsPairFamily S {d1, d2, d3, d4} (R1.image fun x => (x, d1)) :=
    isPairFamily_clique hcap hR1S hR1d h1D
  have hP0c : (R1.image fun x => (x, d1)).card = R1.card :=
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  have hP0d : ∀ p ∈ R1.image (fun x => (x, d1)), p.2 = d1 := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    rfl
  obtain ⟨P1, hP1, -, hP1n, hP1c, hm1⟩ := exists_insert_start_growth hcap hP0 h2D hR2S hR2d
  have hs1 : ∑ p ∈ R1.image (fun x => (x, d1)), (4 + (capPlanes S p.2 d2).card) =
      ∑ _p ∈ R1.image (fun x => (x, d1)), (4 + (capPlanes S d1 d2).card) :=
    sum_congr rfl fun p hp => by rw [hP0d p hp]
  rw [hs1, sum_const, smul_eq_mul, hP0c] at hm1
  rw [hP0c] at hP1c
  have hP1d : ∀ p ∈ P1, p.2 = d1 ∨ p.2 = d2 := fun p hp => by
    by_cases h : p ∈ R1.image fun x => (x, d1)
    · exact Or.inl (hP0d p h)
    · exact Or.inr (hP1n p hp h)
  have hf2 : ∀ p ∈ P1, capPlanes S p.2 d3 = ∅ := fun p hp => by
    rcases hP1d p hp with h | h
    · rw [h]; exact h13
    · rw [h]; exact h23
  obtain ⟨P2, hP2, hP12, hP2n, hP2c, hm2⟩ := exists_insert_start_growth hcap hP1 h3D hR3S hR3d
  rw [sum_four_add_card_capPlanes_eq _ _ hf2] at hm2
  have hz : ∑ p ∈ P1, (capPlanes S p.2 d4).card = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rcases hP1d p hp with h | h
    · rw [h, h14, card_empty]
    · rw [h, h24, card_empty]
  have hs3' : ∑ p ∈ P2 \ P1, (capPlanes S p.2 d4).card =
      ∑ _p ∈ P2 \ P1, (capPlanes S d3 d4).card :=
    sum_congr rfl fun p hp => by rw [hP2n p (mem_sdiff.1 hp).1 (mem_sdiff.1 hp).2]
  have hs3 : ∑ p ∈ P2, (4 + (capPlanes S p.2 d4).card) =
      4 * P2.card + (P2 \ P1).card * (capPlanes S d3 d4).card := by
    have hsplit : ∑ p ∈ P2, (capPlanes S p.2 d4).card =
        ∑ p ∈ P2 \ P1, (capPlanes S p.2 d4).card + ∑ p ∈ P1, (capPlanes S p.2 d4).card :=
      (sum_sdiff hP12).symm
    rw [sum_add_distrib, hsplit, hz, add_zero, hs3', sum_const, sum_const, smul_eq_mul,
      smul_eq_mul]
    ring
  obtain ⟨P3, hP3, -, -, -, hm3⟩ := exists_insert_start_growth hcap hP2 h4D hR4S hR4d
  rw [hs3] at hm3
  have hsd : (P2 \ P1).card + P1.card = P2.card := card_sdiff_add_card_eq_card hP12
  have hcm := Nat.mul_le_mul_left (Fintype.card V) (le_cm_of_pairFamily hDo hP3)
  have a1 := Nat.mul_le_mul_left R3.card hP1c
  have a2 : R4.card * P2.card ≤ R4.card * (R1.card + R2.card + R3.card) :=
    Nat.mul_le_mul_left _ (by omega)
  have a3 : R4.card * ((P2 \ P1).card * (capPlanes S d3 d4).card) ≤
      R4.card * (R3.card * (capPlanes S d3 d4).card) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  nlinarith [hm1, hm2, hm3, a1, a2, a3, hcm]

/-- The coset law with plane mass: `w, w + f ∈ S`, the four starts on `d + {0, f, w, w + f}`
from the weighted shift minimiser over the directions `d` off `X ∪ (X + w)`; the pairs with the
sums `w, w + f` carry no plane, the two pairs with the sum `f` pay `|capPlanes S f d|` and
`|capPlanes S f (d + w)|`, and the plane mass of `f` off `X` is at most `ρ`:
one numerical condition gives `t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_coset_mass [Fintype V] [DecidableEq V] {S X : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {f w : V} (hwS : w ∈ S) (hwfS : w + f ∈ S)
    {t ρ κ : ℕ} (hX : ∑ e ∈ Xᶜ, (capPlanes S f e).card ≤ ρ)
    (hpos : 4 * (S.card + 1) + 2 * X.card < Fintype.card V) (hκ : κ ≤ 9 * S.card)
    (hmain : 2 * t * Fintype.card V + 48 * (S.card * S.card) +
      S.card * S.card * (4 * (Fintype.card V - κ) + 4 * ρ) /
        (Fintype.card V - 4 * (S.card + 1) - 2 * X.card) ≤ 8 * S.card * Fintype.card V) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  have hN : 0 < Fintype.card V := by omega
  set X' := X ∪ X.image (fun z => z + w) with hX'
  have hX'c : X'.card ≤ 2 * X.card := by
    have h1 : X'.card ≤ X.card + (X.image fun z => z + w).card := card_union_le _ _
    have h2 : (X.image fun z => z + w).card ≤ X.card := card_image_le
    omega
  set h : V → ℕ := fun e => if e ∈ X then 0 else (capPlanes S f e).card with hh
  have hsumh : ∑ e : V, h e ≤ ρ := by
    rw [← sum_compl_add_sum X h]
    have h0 : ∑ e ∈ X, h e = 0 := sum_eq_zero fun e he => by simp only [hh, if_pos he]
    have h1 : ∑ e ∈ Xᶜ, h e = ∑ e ∈ Xᶜ, (capPlanes S f e).card :=
      sum_congr rfl fun e he => by simp only [hh, if_neg (mem_compl.1 he)]
    rw [h0, h1, add_zero]
    exact hX
  have hsumw : ∑ e : V, h (e + w) = ∑ e : V, h e :=
    Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ => rfl
  have hg : ∑ e : V, 2 * (S.card * S.card) * (h e + h (e + w)) ≤
      4 * (S.card * S.card) * ρ := by
    rw [← mul_sum, sum_add_distrib, hsumw]
    nlinarith [Nat.mul_le_mul_left (2 * (S.card * S.card)) (Nat.add_le_add hsumh hsumh)]
  set c := Fintype.card V - κ with hc
  obtain ⟨d, hdX, hout, hdmass⟩ := exists_shift_direction S X' (![0, f, w, w + f] : Fin 4 → V) c
    (fun e => 2 * (S.card * S.card) * (h e + h (e + w))) (by omega)
  have e0 : (![0, f, w, w + f] : Fin 4 → V) 0 = 0 := rfl
  have e1 : (![0, f, w, w + f] : Fin 4 → V) 1 = f := rfl
  have e2 : (![0, f, w, w + f] : Fin 4 → V) 2 = w := rfl
  have e3 : (![0, f, w, w + f] : Fin 4 → V) 3 = w + f := rfl
  have hd := hout 0
  have hdf := hout 1
  have hdw := hout 2
  have hdwf := hout 3
  rw [e0, add_zero] at hd
  rw [e1] at hdf
  rw [e2] at hdw
  rw [e3] at hdwf
  simp only [Fin.sum_univ_four, e0, e1, e2, e3, add_zero] at hdmass
  have hdX1 : d ∉ X := fun hm => hdX (mem_union_left _ hm)
  have hdX2 : d + w ∉ X := fun hm =>
    hdX (mem_union_right _ (mem_image.2 ⟨d + w, hm, add_add_cancel_two d w⟩))
  have hgd : h d + h (d + w) = (capPlanes S f d).card + (capPlanes S f (d + w)).card := by
    simp only [hh, if_neg hdX1, if_neg hdX2]
  rw [hgd] at hdmass
  have h13 : capPlanes S d (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  have h14 : capPlanes S d (d + (w + f)) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwfS)
  have h23 : capPlanes S (d + f) (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_add_add_comm, add_self_zmod_two, zero_add, add_comm f w]
    exact hwfS)
  have h24 : capPlanes S (d + f) (d + (w + f)) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_comm w f, ← add_assoc d f w, ← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  have hπ1 : capPlanes S d (d + f) = capPlanes S f d := by
    rw [capPlanes_add_right_self, capPlanes_comm]
  have hπ2 : capPlanes S (d + w) (d + (w + f)) = capPlanes S f (d + w) := by
    rw [← add_assoc, capPlanes_add_right_self, capPlanes_comm]
  obtain ⟨L1, R1, hR1S, hR1d, hRL1, hTL1, -⟩ := exists_half (S := S) hd.1
  obtain ⟨L2, R2, hR2S, hR2d, hRL2, hTL2, -⟩ := exists_half (S := S) hdf.1
  obtain ⟨L3, R3, hR3S, hR3d, hRL3, hTL3, -⟩ := exists_half (S := S) hdw.1
  obtain ⟨L4, R4, hR4S, hR4d, hRL4, hTL4, -⟩ := exists_half (S := S) hdwf.1
  have hfour := card_mul_le_of_four_starts_two_paid hcap hd hdf hdw hdwf hR1S hR1d hR2S hR2d
    hR3S hR3d hR4S hR4d h13 h14 h23 h24
  rw [hπ1, hπ2] at hfour
  have b1 : 2 * L1.card ≤ S.card := by rw [← hTL1]; exact card_filter_le _ _
  have b2 : 2 * L2.card ≤ S.card := by rw [← hTL2]; exact card_filter_le _ _
  have b3 : 2 * L3.card ≤ S.card := by rw [← hTL3]; exact card_filter_le _ _
  have b4 : 2 * L4.card ≤ S.card := by rw [← hTL4]; exact card_filter_le _ _
  rw [hTL1, hTL2, hTL3, hTL4] at hdmass
  have hD : Fintype.card V - 4 * (S.card + 1) - 2 * X.card ≤
      Fintype.card V - 4 * (S.card + 1) - X'.card := by omega
  have hDpos : 0 < Fintype.card V - 4 * (S.card + 1) - 2 * X.card := by omega
  have hq : c * (2 * L1.card + 2 * L2.card + 2 * L3.card + 2 * L4.card) +
      2 * (S.card * S.card) * ((capPlanes S f d).card + (capPlanes S f (d + w)).card) ≤
      S.card * S.card * (4 * c + 4 * ρ) /
        (Fintype.card V - 4 * (S.card + 1) - 2 * X.card) := by
    rw [Nat.le_div_iff_mul_le hDpos]
    calc _ ≤ (c * (2 * L1.card + 2 * L2.card + 2 * L3.card + 2 * L4.card) +
          2 * (S.card * S.card) * ((capPlanes S f d).card + (capPlanes S f (d + w)).card)) *
            (Fintype.card V - 4 * (S.card + 1) - X'.card) := Nat.mul_le_mul_left _ hD
      _ ≤ c * (4 * (S.card * S.card)) +
          ∑ e : V, 2 * (S.card * S.card) * (h e + h (e + w)) := hdmass
      _ ≤ c * (4 * (S.card * S.card)) + 4 * (S.card * S.card) * ρ := Nat.add_le_add_left hg _
      _ = S.card * S.card * (4 * c + 4 * ρ) := by ring
  generalize S.card * S.card * (4 * c + 4 * ρ) /
    (Fintype.card V - 4 * (S.card + 1) - 2 * X.card) = Q at hq hmain
  have hE := pair_products_le_of_four_halves hRL1 hRL2 hRL3 hRL4 b1 b2 b3 b4
  have hcN : Fintype.card V ≤ c + 9 * S.card := by
    rw [hc]
    exact le_tsub_add.trans (Nat.add_le_add_left hκ _)
  have hNL := Nat.mul_le_mul_right (L1.card + L2.card + L3.card + L4.card) hcN
  have hr1 : R1.card * R2.card * (capPlanes S f d).card ≤
      S.card * S.card * (capPlanes S f d).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hr2 : R3.card * R4.card * (capPlanes S f (d + w)).card ≤
      S.card * S.card * (capPlanes S f (d + w)).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have n1 : Fintype.card V * R1.card + Fintype.card V * L1.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL1]
  have n2 : Fintype.card V * R2.card + Fintype.card V * L2.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL2]
  have n3 : Fintype.card V * R3.card + Fintype.card V * L3.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL3]
  have n4 : Fintype.card V * R4.card + Fintype.card V * L4.card = Fintype.card V * S.card := by
    rw [← mul_add, hRL4]
  have key : t * Fintype.card V ≤ connectedMatchingNumber (capGraph S) * Fintype.card V := by
    linarith only [hfour, hE, hNL, hq, hmain, hr1, hr2, n1, n2, n3, n4]
  exact Nat.le_of_mul_le_mul_right key hN

/-- The coset law on a set `X` containing the sumset `T_f + T_f`: no plane through `f` lies off
`X`, so nothing is paid and the window is `|V| > 4 (|S| + 1) + 2 |X|`. Here `f` and `w` are
arguments: any `w` with `w, w + f ∈ S`. -/
theorem le_cm_of_cap_of_coset_sumset [Fintype V] [DecidableEq V] {S X : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {f w : V} (hwS : w ∈ S) (hwfS : w + f ∈ S)
    (hX : ∀ a ∈ S.filter (fun x => x + f ∈ S), ∀ b ∈ S.filter (fun x => x + f ∈ S), a + b ∈ X)
    {t κ : ℕ} (hpos : 4 * (S.card + 1) + 2 * X.card < Fintype.card V) (hκ : κ ≤ 9 * S.card)
    (hmain : 2 * t * Fintype.card V + 48 * (S.card * S.card) +
      S.card * S.card * (4 * (Fintype.card V - κ)) /
        (Fintype.card V - 4 * (S.card + 1) - 2 * X.card) ≤ 8 * S.card * Fintype.card V) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  refine le_cm_of_cap_of_coset_mass (ρ := 0) hcap hwS hwfS ?_ hpos hκ ?_
  · exact (sum_eq_zero fun e he => by
      rw [capPlanes_eq_empty_of_notMem_sumset hX (mem_compl.1 he), card_empty]).le
  · simpa only [mul_zero, add_zero] using hmain

/-- The paid coset law: `f` the outer direction of least `|T_f|`, `|T_f| ≤ τ` by the counting
form, `X = ∅` and the whole plane mass `|T_f|² ≤ τ²` paid; no excluded set. -/
theorem le_cm_of_cap_of_paid_coset [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t τ κ : ℕ} (h2t : 2 * t ≤ Fintype.card V)
    (hτ : S.card * S.card - S.card < (τ + 1) * (Fintype.card V - 1 - S.card))
    (hpos : 4 * (S.card + 1) < Fintype.card V) (hκ : κ ≤ 9 * S.card)
    (hmain : 2 * t * Fintype.card V + 48 * (S.card * S.card) +
      S.card * S.card * (4 * (Fintype.card V - κ) + 4 * (τ * τ)) /
        (Fintype.card V - 4 * (S.card + 1)) ≤ 8 * S.card * Fintype.card V) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨f, hf0, hfS, -, hfmass⟩ := exists_outer_of_mass (S := S) ∅
    (by rw [card_empty]; omega)
  rw [card_empty, Nat.sub_zero] at hfmass
  by_cases hT : (S.filter fun x => x + f ∈ S) = ∅
  · have := card_le_two_mul_cm_of_filter_eq_empty hf0 hfS hT
    omega
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hT
  obtain ⟨hwS, hwfS⟩ := mem_filter.1 hw
  have hTτ : (S.filter fun x => x + f ∈ S).card ≤ τ := by
    by_contra hlt
    have h1 : (τ + 1) * (Fintype.card V - 1 - S.card) ≤
        (S.filter fun x => x + f ∈ S).card * (Fintype.card V - 1 - S.card) :=
      Nat.mul_le_mul_right _ (by omega)
    exact absurd (lt_of_lt_of_le hτ (h1.trans hfmass)) (lt_irrefl _)
  refine le_cm_of_cap_of_coset_mass (X := ∅) (ρ := τ * τ) hcap hwS hwfS ?_
    (by rw [card_empty]; omega) hκ ?_
  · rw [compl_empty, sum_card_capPlanes]
    exact Nat.mul_le_mul hTτ hTτ
  · simpa only [card_empty, mul_zero, Nat.sub_zero] using hmain

/-- Every cap in a space of `2 ^ 17` elements with `7146 ≤ |S| ≤ 8107` has
`2 ^ 14 ≤ cm (capGraph S)` (the paid coset law with `τ = 534`, `κ = 64314` through the chord of
the interval). -/
theorem two_pow_fourteen_le_cm_of_seventeen_of_band [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 17) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (h1 : 7146 ≤ S.card) (h2 : S.card ≤ 8107) :
    2 ^ 14 ≤ connectedMatchingNumber (capGraph S) := by
  have hV' : Fintype.card V = 131072 := by rw [hV]; norm_num
  have hchord : S.card * S.card + 57932622 ≤ 15253 * S.card := by nlinarith
  have hcm := le_cm_of_cap_of_paid_coset (t := 16384) (τ := 534) (κ := 64314) hcap (by omega)
    ?_ (by omega) (by omega) ?_
  · norm_num
    omega
  · rw [hV']
    generalize S.card * S.card = q at hchord ⊢
    omega
  · rw [hV', show 4 * (131072 - 64314) + 4 * (534 * 534) = 1407656 by norm_num]
    have hden : 98640 ≤ 131072 - 4 * (S.card + 1) := by omega
    have hdiv := Nat.div_le_div_left (a := S.card * S.card * 1407656) hden (by norm_num)
    generalize S.card * S.card * 1407656 / (131072 - 4 * (S.card + 1)) = Q at hdiv ⊢
    generalize S.card * S.card = q at hchord hdiv ⊢
    omega

/-- Every cap in a space of `2 ^ 17` elements with `7146 ≤ |S| ≤ 8107` has `2 ^ 17 ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_seventeen_of_band [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 17) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (h1 : 7146 ≤ S.card) (h2 : S.card ≤ 8107) :
    2 ^ 17 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := two_pow_fourteen_le_cm_of_seventeen_of_band hV hcap h1 h2
  norm_num at h ⊢
  omega

end HadwigerAndPlane
