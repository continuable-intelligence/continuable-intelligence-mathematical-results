import HadwigerAndPlane.CapSumDirection

set_option autoImplicit false

/-!
# Three clique starts along a chain of sum directions

For a cap `S` in a finite
ZMod 2-module `V`, `T_e = S ∩ (S + e)`; a direction `e` is outer when `e ≠ 0` and `e ∉ S`.

* `capPlanes_add_right_self`: the planes in the directions `d, d + e` are those in `d, e`.
* `card_le_two_mul_cm_of_filter_eq_empty`: an outer `f` with `T_f = ∅` gives `|V| ≤ 2 cm`.
* `exists_insert_start`: a clique start inserted into a pair family on the translate of
  least overlap with the forbidden set of the family.
* `exists_three_starts`, `card_mul_add_add_le_of_three_starts`: three starts in pairwise
  plane-free outer directions, in sequential and in summed form.
* `exists_chain_direction`: a minimiser of `|T_d| + |T_(d + w)| + |T_(d + f)|` off a set `Z`.
* `le_cm_of_cap_of_chain`: the chain `d, d + w, d + f` with `w, w + f ∈ S`, `f` of least
  `|T_f|` and `d` off the plane set of `f`; three plane-free starts and one numerical condition
  give `t ≤ cm (capGraph S)`.
* `two_pow_le_eight_mul_cm_of_fifteen`, `two_pow_twelve_le_cm_of_fifteen`,
  `two_pow_le_eight_mul_cm_of_le_fifteen`,
  `not_eight_mul_cm_add_four_lt_of_le_fifteen`,
  `card_le_eight_mul_cm_of_cap_quotient_of_le_fifteen`: every cap in a space of `2 ^ 15`
  elements has `2 ^ 15 ≤ 8 cm`.

No enumeration: every bound is a double count, a minimiser over a set of directions or of
translates, a split by one functional, or one linear inequality in `|S|` on each interval of a
fixed cover, checked by `omega` after a chord.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The planes of `S` in the directions `d, d + e` are its planes in the directions `d, e`. -/
theorem capPlanes_add_right_self [DecidableEq V] (S : Finset V) (d e : V) :
    capPlanes S d (d + e) = capPlanes S d e := by
  ext a
  simp only [capPlanes, mem_filter]
  rw [← add_assoc a d e, ← add_assoc (a + d) d e, add_add_cancel_two]
  tauto

omit [Module (ZMod 2) V] in
/-- A base of a plane in the directions `d, e` lies in `T_d`. -/
theorem mem_filter_of_mem_capPlanes [DecidableEq V] {S : Finset V} {d e a : V}
    (h : a ∈ capPlanes S d e) : a ∈ S.filter fun x => x + d ∈ S := by
  simp only [capPlanes, mem_filter] at h
  exact mem_filter.2 ⟨h.1, h.2.1⟩

/-- An outer direction `f` with `T_f = ∅`: the pairs `{x, x + f}` over a half of `V` touch
pairwise, so `|V| ≤ 2 cm (capGraph S)`. -/
theorem card_le_two_mul_cm_of_filter_eq_empty [Fintype V] [DecidableEq V] {S : Finset V}
    {f : V} (hf0 : f ≠ 0) (hfS : f ∉ S) (hT : (S.filter fun x => x + f ∈ S) = ∅) :
    Fintype.card V ≤ 2 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨L, R, -, hRd, hRL, hTL, -⟩ := exists_half (S := (univ : Finset V)) hf0
  have hU : ((univ : Finset V).filter fun x => x + f ∈ (univ : Finset V)) = univ :=
    filter_true_of_mem fun x _ => mem_univ _
  rw [hU, card_univ] at hTL
  rw [card_univ] at hRL
  have hP : IsPairFamily S {f} (R.image fun x => (x, f)) := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      exact mem_singleton_self _
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      have hxy : x ≠ y := fun h => hpq (h ▸ rfl)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h | h
        · exact hxy h.symm
        · exact hRd x hx (by rw [← h]; exact hy)
        · exact hRd x hx (by rw [← h]; exact hy)
        · rw [add_add_cancel_two] at h
          exact hxy h.symm
      · have hm : x + y ∈ S.filter fun z => z + f ∈ S := mem_filter_of_mem_capPlanes h
        rw [hT] at hm
        exact notMem_empty _ hm
  have hcm := le_cm_of_pairFamily (D := {f})
    (fun e he => by rw [mem_singleton.1 he]; exact ⟨hf0, hfS⟩) hP
  rw [card_image_of_injective _ fun x y h => (Prod.mk.inj h).1] at hcm
  omega

/-- A clique start `R ⊆ S` along `e` inserted into a pair family `P`: on the translate of
least overlap with the forbidden set `⋃_{p ∈ P} p.1 + ({0, p.2, e, p.2 + e} ∪ capPlanes S p.2 e)`,
`|V| |R| ≤ |V| |R'| + |R| ∑_{p ∈ P} (4 + |capPlanes S p.2 e|)`. -/
theorem exists_insert_start [Fintype V] [DecidableEq V] {S D R : Finset V}
    {P : Finset (V × V)} {e : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hP : IsPairFamily S D P) (heD : e ∈ D) (hRS : R ⊆ S) (hRe : ∀ x ∈ R, x + e ∉ R) :
    ∃ R' : Finset V, ∃ a : V, R' ⊆ R ∧
      IsPairFamily S D (P ∪ R'.image fun y => (y + a, e)) ∧
      Disjoint P (R'.image fun y => (y + a, e)) ∧
      Fintype.card V * R.card ≤
        Fintype.card V * R'.card + R.card * ∑ p ∈ P, (4 + (capPlanes S p.2 e).card) := by
  have hcard4 : ∀ a b c d : V, ({a, b, c, d} : Finset V).card ≤ 4 := by
    intro a b c d
    have h1 := card_insert_le a ({b, c, d} : Finset V)
    have h2 := card_insert_le b ({c, d} : Finset V)
    have h3 := card_insert_le c ({d} : Finset V)
    rw [card_singleton] at h3
    omega
  set F := P.biUnion fun p => ({p.1, p.1 + p.2, p.1 + e, p.1 + p.2 + e} : Finset V) ∪
    (capPlanes S p.2 e).image fun c => c + p.1 with hF
  have hFc : F.card ≤ ∑ p ∈ P, (4 + (capPlanes S p.2 e).card) :=
    card_biUnion_le.trans (sum_le_sum fun p _ =>
      (card_union_le _ _).trans (Nat.add_le_add (hcard4 _ _ _ _) card_image_le))
  obtain ⟨a, -, hamin⟩ := exists_min_image (univ : Finset V)
    (fun b => (R.filter fun y => y + b ∈ F).card) univ_nonempty
  have hmass : Fintype.card V * (R.filter fun y => y + a ∈ F).card ≤ R.card * F.card := by
    calc Fintype.card V * (R.filter fun y => y + a ∈ F).card
        = ∑ _b : V, (R.filter fun y => y + a ∈ F).card := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ b : V, (R.filter fun y => y + b ∈ F).card :=
          sum_le_sum fun b _ => hamin b (mem_univ b)
      _ = R.card * F.card := sum_card_filter_add_mem_eq R F
  have hsplit : (R.filter fun y => y + a ∈ F).card + (R.filter fun y => ¬ y + a ∈ F).card =
      R.card := card_filter_add_card_filter_not _
  refine ⟨R.filter fun y => ¬ y + a ∈ F, a, filter_subset _ _,
    ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩, ?_, ?_⟩
  · rcases mem_union.1 hp with hp | hp
    · exact hP.1 p hp
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hp
      exact heD
  · rcases mem_union.1 hp with hp' | hp' <;> rcases mem_union.1 hq with hq' | hq'
    · exact hP.2 p hp' q hq' hpq
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hq'
      have hyF : ¬ y + a ∈ F := (mem_filter.1 hy).2
      refine ⟨fun h => hyF (mem_biUnion.2 ⟨p, hp', mem_union_left _ h⟩), fun h => hyF
        (mem_biUnion.2 ⟨p, hp', mem_union_right _ (mem_image.2 ⟨p.1 + (y + a), h, ?_⟩)⟩)⟩
      rw [add_comm p.1 (y + a), add_add_cancel_two]
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      have hyF : ¬ y + a ∈ F := (mem_filter.1 hy).2
      refine ⟨notMem_quad_symm fun h => hyF (mem_biUnion.2 ⟨q, hq', mem_union_left _ h⟩),
        fun h => hyF (mem_biUnion.2 ⟨q, hq', mem_union_right _
          (mem_image.2 ⟨y + a + q.1, ?_, add_add_cancel_two _ _⟩)⟩)⟩
      rw [capPlanes_comm]
      exact h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hq'
      have hyR := (mem_filter.1 hy).1
      have hy'R := (mem_filter.1 hy').1
      have hyy : y ≠ y' := fun h => hpq (h ▸ rfl)
      change y' + a ∉ ({y + a, y + a + e, y + a + e, y + a + e + e} : Finset V) ∧
        y + a + (y' + a) ∉ capPlanes S e e
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h | h
        · exact hyy (add_right_cancel h).symm
        · rw [add_right_comm] at h
          have h2 : y' = y + e := add_right_cancel h
          exact hRe y hyR (by rw [← h2]; exact hy'R)
        · rw [add_right_comm] at h
          have h2 : y' = y + e := add_right_cancel h
          exact hRe y hyR (by rw [← h2]; exact hy'R)
        · rw [add_add_cancel_two] at h
          exact hyy (add_right_cancel h).symm
      · have hsum : y + a + (y' + a) = y + y' := by
          rw [add_add_add_comm, add_self_zmod_two, add_zero]
        rw [hsum] at h
        simp only [capPlanes, mem_filter] at h
        exact hcap y (hRS hyR) y' (hRS hy'R) h.1
  · refine disjoint_left.2 fun p hp hq => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    exact (mem_filter.1 hy).2 (mem_biUnion.2 ⟨_, hp, mem_union_left _ (mem_insert_self _ _)⟩)
  · calc Fintype.card V * R.card
        = Fintype.card V * (R.filter fun y => ¬ y + a ∈ F).card +
            Fintype.card V * (R.filter fun y => y + a ∈ F).card := by
          rw [← hsplit]
          ring
      _ ≤ Fintype.card V * (R.filter fun y => ¬ y + a ∈ F).card + R.card * F.card :=
          Nat.add_le_add_left hmass _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hFc) _

/-- A sum over the image of a set under an injective map with a constant second coordinate. -/
theorem sum_image_snd_eq {α : Type} [DecidableEq α] {R : Finset α} {h : α → α × α}
    (hinj : Set.InjOn h R) {d : α} (hd : ∀ y ∈ R, (h y).2 = d) (g : α → ℕ) :
    ∑ p ∈ R.image h, g p.2 = R.card * g d := by
  rw [sum_image hinj]
  calc ∑ y ∈ R, g (h y).2 = ∑ _y ∈ R, g d := sum_congr rfl fun y hy => by rw [hd y hy]
    _ = R.card * g d := by rw [sum_const, smul_eq_mul]

/-- Three clique starts in pairwise plane-free outer directions, sequential form: a family of
`m` pairs from the first two starts with `|V| (|R₁| + |R₂|) ≤ |V| m + 4 |R₁| |R₂|`, and
`|V| (m + |R₃|) ≤ |V| cm + 4 |R₃| m`. -/
theorem exists_three_starts [Fintype V] [DecidableEq V] {S R1 R2 R3 : Finset V}
    {d1 d2 d3 : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hd1 : d1 ≠ 0 ∧ d1 ∉ S) (hd2 : d2 ≠ 0 ∧ d2 ∉ S) (hd3 : d3 ≠ 0 ∧ d3 ∉ S)
    (hR1S : R1 ⊆ S) (hR1d : ∀ x ∈ R1, x + d1 ∉ R1) (hR2S : R2 ⊆ S)
    (hR2d : ∀ x ∈ R2, x + d2 ∉ R2) (hR3S : R3 ⊆ S) (hR3d : ∀ x ∈ R3, x + d3 ∉ R3)
    (h12 : capPlanes S d1 d2 = ∅) (h13 : capPlanes S d1 d3 = ∅)
    (h23 : capPlanes S d2 d3 = ∅) :
    ∃ m : ℕ, m ≤ R1.card + R2.card ∧
      Fintype.card V * (R1.card + R2.card) ≤ Fintype.card V * m + 4 * R1.card * R2.card ∧
      Fintype.card V * (m + R3.card) ≤
        Fintype.card V * connectedMatchingNumber (capGraph S) + 4 * R3.card * m := by
  have hDo : ∀ e ∈ ({d1, d2, d3} : Finset V), e ≠ 0 ∧ e ∉ S := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd3
  have h1D : d1 ∈ ({d1, d2, d3} : Finset V) := mem_insert_self _ _
  have h2D : d2 ∈ ({d1, d2, d3} : Finset V) := mem_insert_of_mem (mem_insert_self _ _)
  have h3D : d3 ∈ ({d1, d2, d3} : Finset V) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hinj1 : Set.InjOn (fun x : V => (x, d1)) R1 := fun x _ y _ hxy => (Prod.mk.inj hxy).1
  have hP0 : IsPairFamily S {d1, d2, d3} (R1.image fun x => (x, d1)) :=
    isPairFamily_clique hcap hR1S hR1d h1D
  have hP0c : (R1.image fun x => (x, d1)).card = R1.card :=
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  obtain ⟨R2', a2, hR2'R2, hP1, hdisj1, hmass1⟩ := exists_insert_start hcap hP0 h2D hR2S hR2d
  have hs1 : ∑ p ∈ R1.image (fun x => (x, d1)), (4 + (capPlanes S p.2 d2).card) =
      R1.card * 4 := by
    rw [sum_image_snd_eq hinj1 (fun _ _ => rfl) (fun e => 4 + (capPlanes S e d2).card), h12,
      card_empty]
  rw [hs1] at hmass1
  have hinj2 : Set.InjOn (fun y : V => (y + a2, d2)) R2' :=
    fun x _ y _ hxy => add_right_cancel (Prod.mk.inj hxy).1
  have hP1c : ((R1.image fun x => (x, d1)) ∪ R2'.image fun y => (y + a2, d2)).card =
      R1.card + R2'.card := by
    rw [card_union_of_disjoint hdisj1, hP0c,
      card_image_of_injective _ fun x y h => add_right_cancel (Prod.mk.inj h).1]
  obtain ⟨R3', a3, -, hP2, hdisj2, hmass2⟩ := exists_insert_start hcap hP1 h3D hR3S hR3d
  have hs2 : ∑ p ∈ (R1.image fun x => (x, d1)) ∪ R2'.image (fun y => (y + a2, d2)),
      (4 + (capPlanes S p.2 d3).card) = R1.card * 4 + R2'.card * 4 := by
    rw [sum_union hdisj1,
      sum_image_snd_eq hinj1 (fun _ _ => rfl) (fun e => 4 + (capPlanes S e d3).card),
      sum_image_snd_eq hinj2 (fun _ _ => rfl) (fun e => 4 + (capPlanes S e d3).card), h13,
      h23, card_empty]
  rw [hs2] at hmass2
  have hP2c : (((R1.image fun x => (x, d1)) ∪ R2'.image fun y => (y + a2, d2)) ∪
      R3'.image fun y => (y + a3, d3)).card = R1.card + R2'.card + R3'.card := by
    rw [card_union_of_disjoint hdisj2, hP1c,
      card_image_of_injective _ fun x y h => add_right_cancel (Prod.mk.inj h).1]
  have hcm := le_cm_of_pairFamily hDo hP2
  rw [hP2c] at hcm
  have hR2c := card_le_card hR2'R2
  refine ⟨R1.card + R2'.card, by omega, ?_, ?_⟩
  · nlinarith [hmass1]
  · nlinarith [hmass2, Nat.mul_le_mul_left (Fintype.card V) hcm]

/-- Three clique starts in pairwise plane-free outer directions, summed form:
`|V| (|R₁| + |R₂| + |R₃|) ≤ |V| cm + 4 (|R₁| |R₂| + |R₁| |R₃| + |R₂| |R₃|)`. -/
theorem card_mul_add_add_le_of_three_starts [Fintype V] [DecidableEq V]
    {S R1 R2 R3 : Finset V} {d1 d2 d3 : V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hd1 : d1 ≠ 0 ∧ d1 ∉ S) (hd2 : d2 ≠ 0 ∧ d2 ∉ S) (hd3 : d3 ≠ 0 ∧ d3 ∉ S)
    (hR1S : R1 ⊆ S) (hR1d : ∀ x ∈ R1, x + d1 ∉ R1) (hR2S : R2 ⊆ S)
    (hR2d : ∀ x ∈ R2, x + d2 ∉ R2) (hR3S : R3 ⊆ S) (hR3d : ∀ x ∈ R3, x + d3 ∉ R3)
    (h12 : capPlanes S d1 d2 = ∅) (h13 : capPlanes S d1 d3 = ∅)
    (h23 : capPlanes S d2 d3 = ∅) :
    Fintype.card V * (R1.card + R2.card + R3.card) ≤
      Fintype.card V * connectedMatchingNumber (capGraph S) +
        4 * (R1.card * R2.card + R1.card * R3.card + R2.card * R3.card) := by
  obtain ⟨m, hm, h1, h2⟩ := exists_three_starts hcap hd1 hd2 hd3 hR1S hR1d hR2S hR2d hR3S
    hR3d h12 h13 h23
  nlinarith [Nat.mul_le_mul_left (4 * R3.card) hm]

/-- The chain minimiser: off the sets `{0} ∪ S`, `w + ({0} ∪ S)`, `f + ({0} ∪ S)` and `Z`, a
direction `d` with `(|T_d| + |T_(d + w)| + |T_(d + f)|) (|V| - 3 (|S| + 1) - |Z|) ≤ 3 |S|²`. -/
theorem exists_chain_direction [Fintype V] [DecidableEq V] (S Z : Finset V) (w f : V)
    (hpos : 3 * (S.card + 1) + Z.card < Fintype.card V) :
    ∃ d : V, d ≠ 0 ∧ d ∉ S ∧ d + w ≠ 0 ∧ d + w ∉ S ∧ d + f ≠ 0 ∧ d + f ∉ S ∧ d ∉ Z ∧
      ((S.filter fun x => x + d ∈ S).card + (S.filter fun x => x + (d + w) ∈ S).card +
        (S.filter fun x => x + (d + f) ∈ S).card) *
          (Fintype.card V - 3 * (S.card + 1) - Z.card) ≤ 3 * (S.card * S.card) := by
  set B := insert 0 S ∪ (insert 0 S).image (fun x => x + w) ∪
    (insert 0 S).image (fun x => x + f) ∪ Z with hB
  have hBc : B.card ≤ 3 * (S.card + 1) + Z.card := by
    have h1 := card_union_le (insert 0 S ∪ (insert 0 S).image (fun x => x + w) ∪
      (insert 0 S).image (fun x => x + f)) Z
    rw [← hB] at h1
    have h2 := card_union_le (insert 0 S ∪ (insert 0 S).image (fun x => x + w))
      ((insert 0 S).image (fun x => x + f))
    have h3 := card_union_le (insert 0 S) ((insert 0 S).image (fun x => x + w))
    have h4 := card_insert_le (0 : V) S
    have h5 : ((insert 0 S).image (fun x => x + w)).card ≤ (insert 0 S).card := card_image_le
    have h6 : ((insert 0 S).image (fun x => x + f)).card ≤ (insert 0 S).card := card_image_le
    omega
  have hAc : Fintype.card V - 3 * (S.card + 1) - Z.card ≤ Bᶜ.card := by
    rw [card_compl]
    omega
  have hne : Bᶜ.Nonempty := card_pos.1 (by omega)
  obtain ⟨d, hdB, hdmin⟩ := exists_min_image Bᶜ (fun e => (S.filter fun x => x + e ∈ S).card +
    (S.filter fun x => x + (e + w) ∈ S).card + (S.filter fun x => x + (e + f) ∈ S).card) hne
  have hw : ∑ e : V, (S.filter fun x => x + (e + w) ∈ S).card = S.card * S.card := by
    rw [← sum_card_filter_add_mem S]
    exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ => rfl
  have hf : ∑ e : V, (S.filter fun x => x + (e + f) ∈ S).card = S.card * S.card := by
    rw [← sum_card_filter_add_mem S]
    exact Fintype.sum_equiv (Equiv.addRight f) _ _ fun _ => rfl
  have hsum : ∑ e : V, ((S.filter fun x => x + e ∈ S).card +
      (S.filter fun x => x + (e + w) ∈ S).card + (S.filter fun x => x + (e + f) ∈ S).card) =
      3 * (S.card * S.card) := by
    rw [sum_add_distrib, sum_add_distrib, sum_card_filter_add_mem S, hw, hf]
    ring
  have hdn : d ∉ B := mem_compl.1 hdB
  have hm0 : ∀ y ∈ insert 0 S, y ∉ B → False := fun y hy hyB =>
    hyB (mem_union_left _ (mem_union_left _ (mem_union_left _ hy)))
  have hmw : ∀ y ∈ insert 0 S, y + w ∉ B → False := fun y hy hyB =>
    hyB (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hy))))
  have hmf : ∀ y ∈ insert 0 S, y + f ∉ B → False := fun y hy hyB =>
    hyB (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hy)))
  have hdw : d + w + w = d := add_add_cancel_two d w
  have hdf : d + f + f = d := add_add_cancel_two d f
  refine ⟨d, fun h => hm0 d (by rw [h]; exact mem_insert_self _ _) hdn,
    fun h => hm0 d (mem_insert_of_mem h) hdn,
    fun h => hmw (d + w) (by rw [h]; exact mem_insert_self _ _) (by rw [hdw]; exact hdn),
    fun h => hmw (d + w) (mem_insert_of_mem h) (by rw [hdw]; exact hdn),
    fun h => hmf (d + f) (by rw [h]; exact mem_insert_self _ _) (by rw [hdf]; exact hdn),
    fun h => hmf (d + f) (mem_insert_of_mem h) (by rw [hdf]; exact hdn),
    fun h => hdn (mem_union_right _ h), ?_⟩
  calc ((S.filter fun x => x + d ∈ S).card + (S.filter fun x => x + (d + w) ∈ S).card +
        (S.filter fun x => x + (d + f) ∈ S).card) *
          (Fintype.card V - 3 * (S.card + 1) - Z.card)
      ≤ ((S.filter fun x => x + d ∈ S).card + (S.filter fun x => x + (d + w) ∈ S).card +
          (S.filter fun x => x + (d + f) ∈ S).card) * Bᶜ.card := Nat.mul_le_mul_left _ hAc
    _ = ∑ _e ∈ Bᶜ, ((S.filter fun x => x + d ∈ S).card +
          (S.filter fun x => x + (d + w) ∈ S).card + (S.filter fun x => x + (d + f) ∈ S).card) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ Bᶜ, ((S.filter fun x => x + e ∈ S).card +
          (S.filter fun x => x + (e + w) ∈ S).card + (S.filter fun x => x + (e + f) ∈ S).card) :=
        sum_le_sum hdmin
    _ ≤ ∑ e : V, ((S.filter fun x => x + e ∈ S).card +
          (S.filter fun x => x + (e + w) ∈ S).card + (S.filter fun x => x + (e + f) ∈ S).card) :=
        sum_le_sum_of_subset (subset_univ _)
    _ = 3 * (S.card * S.card) := hsum

/-- The chain law: `f` an outer direction with `|T_f| (|V| - 1 - |S|) ≤ |S|² - |S|`, `w` with
`w, w + f ∈ S`, and the chain `d, d + w, d + f` off the plane set of `f` from the chain minimiser:
the three pairs of the chain carry no plane, and three clique starts give `t ≤ cm (capGraph S)`
under one numerical condition. -/
theorem le_cm_of_cap_of_chain [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {t l : ℕ} (h2t : 2 * t ≤ Fintype.card V)
    (hl : S.card * S.card - S.card < 2 * (l + 1) * (Fintype.card V - 1 - S.card))
    (hpos : 3 * (S.card + 1) + 2 * (1 + l.choose 2) < Fintype.card V)
    (hmain : 2 * t * Fintype.card V + 24 * (S.card * S.card) +
      Fintype.card V * (3 * (S.card * S.card) /
        (Fintype.card V - 3 * (S.card + 1) - 2 * (1 + l.choose 2))) ≤
      6 * S.card * Fintype.card V) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨f, hf0, hfS, -, hfmass⟩ := exists_outer_of_mass (S := S) ∅
    (by rw [card_empty]; omega)
  rw [card_empty, Nat.sub_zero] at hfmass
  obtain ⟨L, -, -, -, -, hTL, hplanes⟩ := exists_half (S := S) hf0
  by_cases hT : (S.filter fun x => x + f ∈ S) = ∅
  · have := card_le_two_mul_cm_of_filter_eq_empty hf0 hfS hT
    omega
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hT
  obtain ⟨hwS, hwfS⟩ := mem_filter.1 hw
  have hLl : L.card ≤ l := by
    by_contra h
    have h1 : 2 * (l + 1) * (Fintype.card V - 1 - S.card) ≤
        2 * L.card * (Fintype.card V - 1 - S.card) := Nat.mul_le_mul_right _ (by omega)
    rw [hTL] at hfmass
    exact absurd (lt_of_lt_of_le hl (h1.trans hfmass)) (lt_irrefl _)
  set Z := ((L ×ˢ L).image fun p => p.1 + p.2) ∪ ((L ×ˢ L).image fun p => p.1 + p.2 + f)
    with hZ
  have hZc : Z.card ≤ 2 * (1 + l.choose 2) := by
    have h1 := card_image_add_le L
    have h2 : ((L ×ˢ L).image fun p => p.1 + p.2 + f).card ≤
        ((L ×ˢ L).image fun p => p.1 + p.2).card := by
      have himg : ((L ×ˢ L).image fun p => p.1 + p.2 + f) =
          ((L ×ˢ L).image fun p => p.1 + p.2).image (fun z => z + f) := by
        rw [image_image]
        rfl
      rw [himg]
      exact card_image_le
    have h3 := card_union_le ((L ×ˢ L).image fun p => p.1 + p.2)
      ((L ×ˢ L).image fun p => p.1 + p.2 + f)
    rw [← hZ] at h3
    have h4 : L.card.choose 2 ≤ l.choose 2 := Nat.choose_le_choose 2 hLl
    omega
  have hZf : ∀ e : V, e ∉ Z → capPlanes S f e = ∅ := fun e he =>
    eq_empty_of_forall_notMem fun a ha => by
      obtain ⟨u, hu, v, hv, h⟩ := hplanes e a ha
      rcases h with h | h
      · exact he (mem_union_left _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, h.symm⟩))
      · exact he (mem_union_right _ (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, h.symm⟩))
  obtain ⟨d, hd0, hdS, hdw0, hdwS, hdf0, hdfS, hdZ, hdmass⟩ :=
    exists_chain_direction S Z w f (by omega)
  have h12 : capPlanes S d (d + w) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [← add_assoc, add_self_zmod_two, zero_add]
    exact hwS)
  have h23 : capPlanes S (d + w) (d + f) = ∅ := capPlanes_eq_empty_of_add_mem hcap (by
    rw [add_add_add_comm, add_self_zmod_two, zero_add]
    exact hwfS)
  have h13 : capPlanes S d (d + f) = ∅ := by
    rw [capPlanes_add_right_self, capPlanes_comm]
    exact hZf d hdZ
  obtain ⟨L1, R1, hR1S, hR1d, hRL1, hTL1, -⟩ := exists_half (S := S) hd0
  obtain ⟨L2, R2, hR2S, hR2d, hRL2, hTL2, -⟩ := exists_half (S := S) hdw0
  obtain ⟨L3, R3, hR3S, hR3d, hRL3, hTL3, -⟩ := exists_half (S := S) hdf0
  have hthree := card_mul_add_add_le_of_three_starts hcap ⟨hd0, hdS⟩ ⟨hdw0, hdwS⟩
    ⟨hdf0, hdfS⟩ hR1S hR1d hR2S hR2d hR3S hR3d h12 h13 h23
  rw [hTL1, hTL2, hTL3] at hdmass
  have hD : Fintype.card V - 3 * (S.card + 1) - 2 * (1 + l.choose 2) ≤
      Fintype.card V - 3 * (S.card + 1) - Z.card := by omega
  have hDpos : 0 < Fintype.card V - 3 * (S.card + 1) - 2 * (1 + l.choose 2) := by omega
  have hq : 2 * L1.card + 2 * L2.card + 2 * L3.card ≤ 3 * (S.card * S.card) /
      (Fintype.card V - 3 * (S.card + 1) - 2 * (1 + l.choose 2)) :=
    (Nat.le_div_iff_mul_le hDpos).2 ((Nat.mul_le_mul_left _ hD).trans hdmass)
  generalize 3 * (S.card * S.card) /
    (Fintype.card V - 3 * (S.card + 1) - 2 * (1 + l.choose 2)) = Q at hq hmain
  have hprod : R1.card * R2.card + R1.card * R3.card + R2.card * R3.card ≤
      3 * (S.card * S.card) := by
    have a1 := Nat.mul_le_mul (show R1.card ≤ S.card by omega) (show R2.card ≤ S.card by omega)
    have a2 := Nat.mul_le_mul (show R1.card ≤ S.card by omega) (show R3.card ≤ S.card by omega)
    have a3 := Nat.mul_le_mul (show R2.card ≤ S.card by omega) (show R3.card ≤ S.card by omega)
    omega
  have hNq := Nat.mul_le_mul_left (Fintype.card V) hq
  have e1 : Fintype.card V * R1.card + Fintype.card V * L1.card =
      Fintype.card V * S.card := by rw [← mul_add, hRL1]
  have e2 : Fintype.card V * R2.card + Fintype.card V * L2.card =
      Fintype.card V * S.card := by rw [← mul_add, hRL2]
  have e3 : Fintype.card V * R3.card + Fintype.card V * L3.card =
      Fintype.card V * S.card := by rw [← mul_add, hRL3]
  have hN : 0 < Fintype.card V := by omega
  have key : t * Fintype.card V ≤ connectedMatchingNumber (capGraph S) * Fintype.card V := by
    linarith [hthree, hprod, hmain, hNq, e1, e2, e3]
  exact Nat.le_of_mul_le_mul_right key hN

/-- Every cap in a space of `2 ^ 15` elements has `2 ^ 15 ≤ 8 cm` (the greedy energy law up to
`1448`, one clique start with `β = 300`, `|L| ≤ 58` on `1449 ≤ |S| ≤ 1900`, the chain law with
`|L_f| ≤ 72` on `1901 ≤ |S| ≤ 2110` and with `|L_f| ≤ 108` on `2111 ≤ |S| ≤ 2559`, each through
the chord of its interval, and the band law from `2560`). -/
theorem two_pow_le_eight_mul_cm_of_fifteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 15) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 15 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV' : Fintype.card V = 32768 := by rw [hV]; norm_num
  by_cases h1 : S.card ≤ 1448
  · refine two_pow_le_eight_mul_cm_of_sq_le hV (by norm_num) (by omega) ?_
    have := Nat.mul_le_mul h1 h1
    norm_num
    omega
  by_cases h2 : S.card ≤ 1900
  · have hchord : S.card * S.card + 2753100 ≤ 3349 * S.card := by nlinarith
    have hc : Nat.choose 58 2 = 1653 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_bounds (t := 4096) (β := 300) (l := 58)
      (b := (S.card * S.card - S.card) / 301) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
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
  by_cases h3 : S.card ≤ 2110
  · have hchord : S.card * S.card + 4011110 ≤ 4011 * S.card := by nlinarith
    have hc : Nat.choose 72 2 = 2556 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_chain (t := 4096) (l := 72) hcap (by omega) ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc]
      have hden : 21321 ≤ 32768 - 3 * (S.card + 1) - 2 * (1 + 2556) := by omega
      have hdiv := Nat.div_le_div_left (a := 3 * (S.card * S.card)) hden (by norm_num)
      generalize 3 * (S.card * S.card) / (32768 - 3 * (S.card + 1) - 2 * (1 + 2556)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  by_cases h4 : S.card ≤ 2559
  · have hchord : S.card * S.card + 5402049 ≤ 4670 * S.card := by nlinarith
    have hc : Nat.choose 108 2 = 5778 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_chain (t := 4096) (l := 108) hcap (by omega) ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      omega
    · rw [hV', hc]
      have hden : 13530 ≤ 32768 - 3 * (S.card + 1) - 2 * (1 + 5778) := by omega
      have hdiv := Nat.div_le_div_left (a := 3 * (S.card * S.card)) hden (by norm_num)
      generalize 3 * (S.card * S.card) / (32768 - 3 * (S.card + 1) - 2 * (1 + 5778)) = Q
        at hdiv ⊢
      generalize S.card * S.card = q at hchord hdiv ⊢
      omega
  exact two_pow_le_eight_mul_cm_of_five_mul_le hV (by norm_num) hcap (by norm_num; omega)

/-- Every cap in a space of `2 ^ 15` elements has `2 ^ 12 ≤ cm (capGraph S)`; in particular
every cap with `2111 ≤ |S| ≤ 2512` there has `4096 ≤ cm (capGraph S)`. -/
theorem two_pow_twelve_le_cm_of_fifteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 15) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ 12 ≤ connectedMatchingNumber (capGraph S) := by
  have h := two_pow_le_eight_mul_cm_of_fifteen hV hcap
  norm_num at h ⊢
  omega

/-- Every cap in a space of `2 ^ n` elements, `3 ≤ n ≤ 15`, has `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_le_fifteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hn : n ≤ 15)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  rcases (show n ≤ 14 ∨ n = 15 by omega) with h | rfl
  · exact two_pow_le_eight_mul_cm_of_le_fourteen hV hn3 h hcap
  · exact two_pow_le_eight_mul_cm_of_fifteen hV hcap

/-- No cap in a space of `2 ^ n` elements with `n ≤ 15` satisfies `8 cm + 4 < 2 ^ n`. -/
theorem not_eight_mul_cm_add_four_lt_of_le_fifteen [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : n ≤ 15) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ¬ 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by
  intro hlt
  by_cases hn3 : 3 ≤ n
  · have := two_pow_le_eight_mul_cm_of_le_fifteen hV hn3 hn hcap
    omega
  · have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

omit [Module (ZMod 2) V] in
/-- A cap whose image under a surjection onto a space of `2 ^ m` elements, `3 ≤ m ≤ 15`,
lies in a cap has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_cap_quotient_of_le_fifteen {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] (π : V →+ W) (hπ : Function.Surjective π)
    {S : Finset V} {S1 : Finset W} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1)
    (hS : ∀ s ∈ S, π s ∈ S1) {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m)
    (hm : m ≤ 15) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h0 : (0 : W) ∉ S1 := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  refine card_le_eight_mul_cm_of_lift π hπ h0 hS ?_
  rw [hW]
  exact two_pow_le_eight_mul_cm_of_le_fifteen hW hm3 hm hcap1

end HadwigerAndPlane
