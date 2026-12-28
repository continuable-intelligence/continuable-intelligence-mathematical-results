import HadwigerAndPlane.CapLayerMatchings

set_option autoImplicit false

/-!
# Averaging over the perfect matchings of a cap graph along a subgroup

For a ZMod 2-module `W`, a finset `A ⊆ W`, a set `U ∋ 0` closed under `+` and a nonempty
`D ⊆ U \ (A ∪ {0})`, write `T_d = {a ∈ A | a + d ∈ A}` and
`P(d, e) = {s ∈ A | s + d, s + e, s + d + e ∈ A}`, and for `δ : W → W` let `N(δ)` be the set of
pairs `(v, w)` with `v + w`, `v + w + δ v`, `v + w + δ w` and `v + w + δ v + δ w` in `A`.

* `exists_subset_pairwise_not_of_card`: one member deleted per unordered pair in relation.
* `card_sq_mul_card_filter_piFinset_eq_eq`, `card_mul_card_filter_piFinset_apply`,
  `card_sq_mul_card_filter_piFinset_apply₂`: counts of maps with one or two prescribed values.
* `exists_choice_card_conflict_le`: for `κ : W → Q` with `κ x = κ y ↔ x + y ∈ U` some
  `g : Q → D` has `|D|² |N(g ∘ κ)| ≤ |W| (|D| Σ_d |T_d ∩ U| + Σ_{d, e} |P(d, e) \ U|)`.
* `exists_touching_matching_of_directions`: the orbits `{x, x + δ x}` of an involution along
  directions `δ x ∉ A ∪ {0}` contain a touching matching `M` with `4 |W| ≤ 8 |M| + |N(δ)|`.
* `card_le_four_mul_cm_of_average`: `|D| Σ_d |T_d ∩ U| + Σ_{d, e} |P(d, e) \ U| ≤ 2 |D|²` gives
  `|W| ≤ 4 cm (capGraph A)`.
* `two_mul_card_le_eight_mul_cm_twoLayer_of_average`: the same averaging on the two layers of
  `twoLayer A B`, with `β d e = 1` on `D₀ × D₁`.
* `average_condition_ovoidFour`, `card_le_four_mul_cm_ovoidFour_of_average`: the condition holds
  on the fixed complete cap `ovoidFour`.

No enumeration: counts of maps with prescribed values, a translation of pairs and a deletion by
induction on a finset; `decide` only on the fixed sets `ovoidFour`, `ovoidFourSubgroup` and
`ovoidFourDirections`.
-/

namespace HadwigerAndPlane

open Finset

/-- Deletion: for a symmetric relation `R` and a finset `E` holding every ordered pair of distinct
members of `M` in relation, some `M' ⊆ M` has no two distinct members in relation and
`2 |M| ≤ 2 |M'| + |E|`. -/
theorem exists_subset_pairwise_not_of_card {α : Type} (R : α → α → Prop)
    (hR : ∀ x y, R x y → R y x) (M : Finset α) (E : Finset (α × α))
    (hE : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → R x y → (x, y) ∈ E) :
    ∃ M' ⊆ M, (∀ e ∈ M', ∀ f ∈ M', e ≠ f → ¬ R e f) ∧ 2 * M.card ≤ 2 * M'.card + E.card := by
  classical
  induction M using Finset.strongInduction generalizing E with
  | H M ih =>
    by_cases hex : ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ R x y
    · obtain ⟨x, hx, y, hy, hxy, hrel⟩ := hex
      have hxyE : (x, y) ∈ E := hE x hx y hy hxy hrel
      have hyxE : (y, x) ∈ E.erase (x, y) :=
        mem_erase.2 ⟨fun h => hxy (congrArg Prod.snd h), hE y hy x hx (fun h => hxy h.symm)
          (hR x y hrel)⟩
      obtain ⟨M', hM', hpw, hc⟩ := ih (M.erase x) (erase_ssubset hx) ((E.erase (x, y)).erase (y, x))
        (fun a ha b hb hab hr => mem_erase.2 ⟨fun h => (mem_erase.1 hb).1 (congrArg Prod.snd h),
          mem_erase.2 ⟨fun h => (mem_erase.1 ha).1 (congrArg Prod.fst h),
            hE a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab hr⟩⟩)
      refine ⟨M', hM'.trans (erase_subset x M), hpw, ?_⟩
      rw [card_erase_of_mem hyxE, card_erase_of_mem hxyE, card_erase_of_mem hx] at hc
      have hpos := card_pos.2 ⟨_, hyxE⟩
      rw [card_erase_of_mem hxyE] at hpos
      have hMpos := card_pos.2 ⟨x, hx⟩
      omega
    · push Not at hex
      exact ⟨M, subset_refl M, hex, by omega⟩

section PiCount

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Maps with two prescribed values: for `i ≠ j` and `a, b ∈ s`,
`|s|² |{f ∈ s ^ ι | f i = a, f j = b}| = |s| ^ |ι|`. -/
theorem card_sq_mul_card_filter_piFinset_eq_eq [DecidableEq κ] (s : Finset κ) {i j : ι}
    (hij : i ≠ j) {a b : κ} (ha : a ∈ s) (hb : b ∈ s) :
    s.card ^ 2 * ((Fintype.piFinset fun _ : ι => s).filter fun f => f i = a ∧ f j = b).card =
      s.card ^ Fintype.card ι := by
  have h1 : ((Fintype.piFinset fun _ : ι => s).filter fun f => f i = a ∧ f j = b) =
      (Fintype.piFinset (Function.update (fun _ : ι => s) i {a})).filter fun f => f j = b := by
    rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq _ _ ha, filter_filter]
  have hbj : b ∈ Function.update (fun _ : ι => s) i {a} j := by
    rw [Function.update_of_ne hij.symm]
    exact hb
  rw [h1, Fintype.card_filter_piFinset_eq_of_mem _ _ hbj]
  have h2 : ∀ k ∈ univ.erase j, (Function.update (fun _ : ι => s) i {a} k).card =
      Function.update (fun _ : ι => s.card) i 1 k := by
    intro k _
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Function.update_self, card_singleton]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have hi : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ i⟩
  have hpos : 0 < (univ.erase j : Finset ι).card := card_pos.2 ⟨i, hi⟩
  rw [prod_congr rfl h2, prod_update_of_mem hi, one_mul, prod_const, sdiff_singleton_eq_erase,
    card_erase_of_mem hi, ← pow_add]
  rw [card_erase_of_mem (mem_univ j), card_univ] at hpos ⊢
  congr 1
  omega

/-- Maps with one value in a set: `|s| |{f ∈ s ^ ι | P (f i)}| = |s ^ ι| |{a ∈ s | P a}|`. -/
theorem card_mul_card_filter_piFinset_apply (s : Finset κ) (i : ι) (P : κ → Prop)
    [DecidablePred P] :
    s.card * ((Fintype.piFinset fun _ : ι => s).filter fun f => P (f i)).card =
      (Fintype.piFinset fun _ : ι => s).card * (s.filter P).card := by
  have h : ∑ g ∈ Fintype.piFinset (fun _ : ι => s), (if P (g i) then 1 else 0) =
      s.card ^ (Fintype.card ι - 1) • ∑ b ∈ s, (if P b then (1 : ℕ) else 0) :=
    Fintype.sum_piFinset_apply (fun b => if P b then (1 : ℕ) else 0) s i
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [card_filter, card_filter, h, smul_eq_mul, Fintype.card_piFinset, prod_const, card_univ,
    ← mul_assoc, ← pow_succ']
  congr 2
  omega

/-- Maps with two values in a relation: for `i ≠ j`,
`|s|² |{f ∈ s ^ ι | P (f i) (f j)}| = |s ^ ι| |{(a, b) ∈ s × s | P a b}|`. -/
theorem card_sq_mul_card_filter_piFinset_apply₂ (s : Finset κ) {i j : ι} (hij : i ≠ j)
    (P : κ → κ → Prop) [∀ a b, Decidable (P a b)] :
    s.card ^ 2 * ((Fintype.piFinset fun _ : ι => s).filter fun f => P (f i) (f j)).card =
      (Fintype.piFinset fun _ : ι => s).card * ((s ×ˢ s).filter fun p => P p.1 p.2).card := by
  classical
  have hmaps : (((Fintype.piFinset fun _ : ι => s).filter fun f => P (f i) (f j) :
      Finset (ι → κ)) : Set (ι → κ)).MapsTo (fun f => (f i, f j))
      ((s ×ˢ s).filter fun p => P p.1 p.2) := by
    intro f hf
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hf
    exact mem_filter.2 ⟨mem_product.2 ⟨hf.1 i, hf.1 j⟩, hf.2⟩
  rw [card_eq_sum_card_fiberwise hmaps, mul_sum]
  have hfib : ∀ p ∈ (s ×ˢ s).filter (fun p => P p.1 p.2),
      s.card ^ 2 * (((Fintype.piFinset fun _ : ι => s).filter fun f => P (f i) (f j)).filter
        fun f => (f i, f j) = p).card = (Fintype.piFinset fun _ : ι => s).card := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    have heq : (((Fintype.piFinset fun _ : ι => s).filter fun f => P (f i) (f j)).filter
        fun f => (f i, f j) = p) =
        (Fintype.piFinset fun _ : ι => s).filter fun f => f i = p.1 ∧ f j = p.2 := by
      rw [filter_filter]
      refine filter_congr fun f _ => ?_
      constructor
      · rintro ⟨-, h⟩
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Prod.ext h1 h2⟩
        rw [h1, h2]
        exact hp.2
    rw [heq, card_sq_mul_card_filter_piFinset_eq_eq s hij hp.1.1 hp.1.2, Fintype.card_piFinset,
      prod_const, card_univ]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

end PiCount

/-- Exchange of a double count: `Σ_{a ∈ S} |{b ∈ T | φ a b}| = Σ_{b ∈ T} |{a ∈ S | φ a b}|`. -/
theorem sum_card_filter_comm {α β : Type} (S : Finset α) (T : Finset β) (φ : α → β → Prop)
    [∀ a b, Decidable (φ a b)] :
    ∑ a ∈ S, (T.filter fun b => φ a b).card = ∑ b ∈ T, (S.filter fun a => φ a b).card := by
  simp only [card_filter]
  exact sum_comm

/-- Sums of a function of `x + y` over all pairs: `Σ_{(x, y)} F (x + y) = |W| Σ_s F s`. -/
theorem sum_add_pairs {W : Type} [AddCommGroup W] [Fintype W] (F : W → ℕ) :
    ∑ p : W × W, F (p.1 + p.2) = Fintype.card W * ∑ s : W, F s := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : W, ∑ y : W, F (x + y) = ∑ s : W, F s := fun x => Equiv.sum_comp (Equiv.addLeft x) F
  simp only [h, sum_const, card_univ, smul_eq_mul]

section Average

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- The count over maps for one pair: with `G = D ^ Q`,
`|D|² |{g ∈ G | s, s + g q, s + g q', s + g q + g q' ∈ A}|` equals
`|G| |D| |{d ∈ D | s, s + d ∈ A}|` when `q = q'` and
`|G| |{(d, e) ∈ D × D | s, s + d, s + e, s + d + e ∈ A}|` when `q ≠ q'`. -/
theorem card_sq_mul_card_filter_choice {Q : Type} [Fintype Q] [DecidableEq Q] (A D : Finset W)
    (s : W) (q q' : Q) :
    D.card ^ 2 * ((Fintype.piFinset fun _ : Q => D).filter fun g =>
        s ∈ A ∧ s + g q ∈ A ∧ s + g q' ∈ A ∧ s + g q + g q' ∈ A).card =
      (Fintype.piFinset fun _ : Q => D).card * (if q = q' then
        D.card * (D.filter fun d => s ∈ A ∧ s + d ∈ A).card else
        ((D ×ˢ D).filter fun r => s ∈ A ∧ s + r.1 ∈ A ∧ s + r.2 ∈ A ∧ s + r.1 + r.2 ∈ A).card) := by
  by_cases hq : q = q'
  · subst hq
    rw [if_pos rfl]
    have h1 := card_mul_card_filter_piFinset_apply D q fun d => s ∈ A ∧ s + d ∈ A
    have heq : ((Fintype.piFinset fun _ : Q => D).filter fun g =>
        s ∈ A ∧ s + g q ∈ A ∧ s + g q ∈ A ∧ s + g q + g q ∈ A) =
        (Fintype.piFinset fun _ : Q => D).filter fun g => s ∈ A ∧ s + g q ∈ A := by
      refine filter_congr fun g _ => ?_
      rw [add_assoc s (g q) (g q), add_self_zmod_two, add_zero]
      tauto
    rw [heq, sq, mul_assoc, h1]
    ring
  · rw [if_neg hq]
    exact card_sq_mul_card_filter_piFinset_apply₂ D hq fun a b =>
      s ∈ A ∧ s + a ∈ A ∧ s + b ∈ A ∧ s + a + b ∈ A

/-- Average over the maps `g : Q → D`: for `κ : W → Q` with `κ x = κ y ↔ x + y ∈ U` some
`g` has `|D|² |N(g ∘ κ)| ≤ |W| (|D| Σ_d |T_d ∩ U| + Σ_{d, e} |P(d, e) \ U|)`. -/
theorem exists_choice_card_conflict_le {Q : Type} [Fintype Q] [DecidableEq Q] (κ : W → Q)
    {A U D : Finset W} (hκ : ∀ x y, κ x = κ y ↔ x + y ∈ U) (hD : D.Nonempty) :
    ∃ g ∈ Fintype.piFinset (fun _ : Q => D),
      D.card ^ 2 * ((univ : Finset (W × W)).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + p.2 + g (κ p.1) ∈ A ∧ p.1 + p.2 + g (κ p.2) ∈ A ∧
          p.1 + p.2 + g (κ p.1) + g (κ p.2) ∈ A).card ≤
      Fintype.card W * (D.card * ∑ d ∈ D, ((A.filter fun a => a + d ∈ A).filter
          fun a => a ∈ U).card +
        ∑ d ∈ D, ∑ e ∈ D, (A.filter fun s =>
          s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U).card) := by
  classical
  set G := Fintype.piFinset (fun _ : Q => D) with hG
  set X := D.card * ∑ d ∈ D, ((A.filter fun a => a + d ∈ A).filter fun a => a ∈ U).card +
    ∑ d ∈ D, ∑ e ∈ D, (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U).card
    with hX
  set F : W → ℕ := fun s => if s ∈ U then D.card * (D.filter fun d => s ∈ A ∧ s + d ∈ A).card
    else ((D ×ˢ D).filter fun r => s ∈ A ∧ s + r.1 ∈ A ∧ s + r.2 ∈ A ∧ s + r.1 + r.2 ∈ A).card
    with hF
  have hGne : G.Nonempty := by
    obtain ⟨d, hd⟩ := hD
    exact ⟨fun _ => d, Fintype.mem_piFinset.2 fun _ => hd⟩
  have hpt : ∀ p : W × W, D.card ^ 2 * (G.filter fun g =>
      p.1 + p.2 ∈ A ∧ p.1 + p.2 + g (κ p.1) ∈ A ∧ p.1 + p.2 + g (κ p.2) ∈ A ∧
        p.1 + p.2 + g (κ p.1) + g (κ p.2) ∈ A).card = G.card * F (p.1 + p.2) := by
    intro p
    rw [card_sq_mul_card_filter_choice A D (p.1 + p.2) (κ p.1) (κ p.2)]
    congr 1
    by_cases hp : p.1 + p.2 ∈ U
    · rw [if_pos ((hκ _ _).2 hp)]
      exact (if_pos hp).symm
    · rw [if_neg fun h => hp ((hκ _ _).1 h)]
      exact (if_neg hp).symm
  have hsplit : ∑ s : W, F s = X := by
    rw [hF, hX, sum_ite, ← mul_sum]
    congr 1
    · congr 1
      rw [sum_card_filter_comm]
      refine sum_congr rfl fun d _ => ?_
      congr 1
      ext a
      simp only [mem_filter, mem_univ, true_and]
      tauto
    · rw [sum_card_filter_comm, sum_product]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      congr 1
      ext a
      simp only [mem_filter, mem_univ, true_and]
      tauto
  have htot : D.card ^ 2 * ∑ g ∈ G, ((univ : Finset (W × W)).filter fun p =>
      p.1 + p.2 ∈ A ∧ p.1 + p.2 + g (κ p.1) ∈ A ∧ p.1 + p.2 + g (κ p.2) ∈ A ∧
        p.1 + p.2 + g (κ p.1) + g (κ p.2) ∈ A).card = G.card * (Fintype.card W * X) := by
    rw [sum_card_filter_comm G (univ : Finset (W × W)) fun g p =>
      p.1 + p.2 ∈ A ∧ p.1 + p.2 + g (κ p.1) ∈ A ∧ p.1 + p.2 + g (κ p.2) ∈ A ∧
        p.1 + p.2 + g (κ p.1) + g (κ p.2) ∈ A]
    rw [mul_sum, sum_congr rfl fun p _ => hpt p, ← mul_sum, sum_add_pairs F, hsplit]
  by_contra hno
  push Not at hno
  have hlt := sum_lt_sum_of_nonempty hGne hno
  rw [sum_const, smul_eq_mul, ← mul_sum, htot] at hlt
  exact lt_irrefl _ hlt

/-- Orbits along directions: for `δ` with `δ x ≠ 0`, `δ x ∉ A` and `δ (x + δ x) = δ x`, the
pairs `{x, x + δ x}` contain a touching matching `M` of `capGraph A` with
`4 |W| ≤ 8 |M| + |N(δ)|`. -/
theorem exists_touching_matching_of_directions {A : Finset W} (δ : W → W)
    (hδ0 : ∀ x, δ x ≠ 0) (hδA : ∀ x, δ x ∉ A) (hδδ : ∀ x, δ (x + δ x) = δ x) :
    ∃ M : Finset (Finset W), IsTouchingMatching (capGraph A) M ∧
      (∀ e ∈ M, ∃ x, e = {x, x + δ x}) ∧
      4 * Fintype.card W ≤ 8 * M.card + ((univ : Finset (W × W)).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + p.2 + δ p.1 ∈ A ∧ p.1 + p.2 + δ p.2 ∈ A ∧
          p.1 + p.2 + δ p.1 + δ p.2 ∈ A).card := by
  classical
  have hpair : ∀ x v, v ∈ ({x, x + δ x} : Finset W) →
      ({v, v + δ v} : Finset W) = {x, x + δ x} ∧ δ v = δ x := by
    intro x v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨rfl, rfl⟩
    · rw [mem_singleton] at hv
      subst hv
      refine ⟨?_, hδδ x⟩
      rw [hδδ x, add_assoc, add_self_zmod_two, add_zero, pair_comm]
  have hcard2 : ∀ x, ({x, x + δ x} : Finset W).card = 2 :=
    fun x => card_pair (ne_add_of_ne_zero (hδ0 x) x)
  set M0 := (univ : Finset W).image fun x => ({x, x + δ x} : Finset W) with hM0
  have hmemM0 : ∀ e ∈ M0, ∃ x, e = {x, x + δ x} := by
    intro e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact ⟨x, rfl⟩
  have hdisj : ∀ e ∈ M0, ∀ f ∈ M0, e ≠ f → Disjoint e f := by
    intro e he f hf hef
    obtain ⟨x, rfl⟩ := hmemM0 e he
    obtain ⟨y, rfl⟩ := hmemM0 f hf
    refine disjoint_left.2 fun z hzx hzy => hef ?_
    rw [← (hpair x z hzx).1, (hpair y z hzy).1]
  have hcov : Fintype.card W ≤ 2 * M0.card := by
    refine card_le_mul_card_image (univ : Finset W) 2 fun e he => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    refine (card_le_card fun y hy => ?_).trans (hcard2 x).le
    have hy' := (mem_filter.1 hy).2
    rw [← hy']
    exact mem_insert_self _ _
  set E := (M0 ×ˢ M0).filter fun p : Finset W × Finset W =>
    p.1 ≠ p.2 ∧ ∀ v ∈ p.1, ∀ w ∈ p.2, ¬ (capGraph A).Adj v w with hE
  obtain ⟨M, hMsub, hMpw, hMcard⟩ := exists_subset_pairwise_not_of_card
    (fun e f : Finset W => ∀ v ∈ e, ∀ w ∈ f, ¬ (capGraph A).Adj v w)
    (fun e f h w hw v hv hvw => h v hv w hw hvw.symm) M0 E
    (fun e he f hf hef hR => mem_filter.2 ⟨mem_product.2 ⟨he, hf⟩, hef, hR⟩)
  have hEN : 4 * E.card ≤ ((univ : Finset (W × W)).filter fun p =>
      p.1 + p.2 ∈ A ∧ p.1 + p.2 + δ p.1 ∈ A ∧ p.1 + p.2 + δ p.2 ∈ A ∧
        p.1 + p.2 + δ p.1 + δ p.2 ∈ A).card := by
    have hpd : (E : Set (Finset W × Finset W)).PairwiseDisjoint fun p => p.1 ×ˢ p.2 := by
      intro p hp p' hp' hne
      have h1 := (mem_product.1 (mem_filter.1 (mem_coe.1 hp)).1)
      have h2 := (mem_product.1 (mem_filter.1 (mem_coe.1 hp')).1)
      by_cases hfst : p.1 = p'.1
      · have hsnd : p.2 ≠ p'.2 := fun h => hne (Prod.ext hfst h)
        exact disjoint_product.2 (Or.inr (hdisj _ h1.2 _ h2.2 hsnd))
      · exact disjoint_product.2 (Or.inl (hdisj _ h1.1 _ h2.1 hfst))
    have hsub : E.biUnion (fun p => p.1 ×ˢ p.2) ⊆ (univ : Finset (W × W)).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + p.2 + δ p.1 ∈ A ∧ p.1 + p.2 + δ p.2 ∈ A ∧
          p.1 + p.2 + δ p.1 + δ p.2 ∈ A := by
      intro r hr
      obtain ⟨p, hp, hrp⟩ := mem_biUnion.1 hr
      rw [hE, mem_filter, mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hne, hR⟩ := hp
      rw [mem_product] at hrp
      obtain ⟨x, hx⟩ := hmemM0 _ hp1
      obtain ⟨y, hy⟩ := hmemM0 _ hp2
      have hv := hpair x r.1 (hx ▸ hrp.1)
      have hw := hpair y r.2 (hy ▸ hrp.2)
      have hin : ∀ v ∈ p.1, ∀ w ∈ p.2, v + w ∈ A := by
        intro v hv' w hw'
        by_contra hvw
        refine hR v hv' w hw' (capGraph_adj.2 ⟨fun h => ?_, hvw⟩)
        rw [h] at hv'
        exact disjoint_left.1 (hdisj _ hp1 _ hp2 hne) hv' hw'
      have hv1 : r.1 + δ r.1 ∈ p.1 := by
        rw [hx, ← hv.1]
        exact mem_insert_of_mem (mem_singleton_self _)
      have hw1 : r.2 + δ r.2 ∈ p.2 := by
        rw [hy, ← hw.1]
        exact mem_insert_of_mem (mem_singleton_self _)
      have e1 : r.1 + δ r.1 + r.2 = r.1 + r.2 + δ r.1 := by abel
      have e2 : r.1 + (r.2 + δ r.2) = r.1 + r.2 + δ r.2 := by abel
      have e3 : r.1 + δ r.1 + (r.2 + δ r.2) = r.1 + r.2 + δ r.1 + δ r.2 := by abel
      refine mem_filter.2 ⟨mem_univ _, hin _ hrp.1 _ hrp.2, ?_, ?_, ?_⟩
      · rw [← e1]
        exact hin _ hv1 _ hrp.2
      · rw [← e2]
        exact hin _ hrp.1 _ hw1
      · rw [← e3]
        exact hin _ hv1 _ hw1
    have hc := card_le_card hsub
    rw [card_biUnion hpd] at hc
    have h4 : ∀ p ∈ E, (p.1 ×ˢ p.2).card = 4 := by
      intro p hp
      rw [hE, mem_filter, mem_product] at hp
      obtain ⟨x, hx⟩ := hmemM0 _ hp.1.1
      obtain ⟨y, hy⟩ := hmemM0 _ hp.1.2
      rw [card_product, hx, hy, hcard2, hcard2]
    rw [sum_congr rfl h4, sum_const, smul_eq_mul] at hc
    omega
  refine ⟨M, ⟨fun e he => ?_, fun e he f hf hef => hdisj e (hMsub he) f (hMsub hf) hef,
    fun e he f hf hef => ?_⟩, fun e he => hmemM0 e (hMsub he), by omega⟩
  · obtain ⟨x, rfl⟩ := hmemM0 e (hMsub he)
    refine ⟨hcard2 x, ?_⟩
    rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h =>
      capGraph_adj.2 ⟨h, by rw [add_add_self_left]; exact hδA x⟩
  · have h := hMpw e he f hf hef
    push Not at h
    exact h

/-- Matching law along directions: `δ x ≠ 0`, `δ x ∉ A`, `δ (x + δ x) = δ x` and
`|N(δ)| ≤ 2 |W|` give `|W| ≤ 4 cm (capGraph A)`. -/
theorem card_le_four_mul_cm_of_directions {A : Finset W} (δ : W → W)
    (hδ0 : ∀ x, δ x ≠ 0) (hδA : ∀ x, δ x ∉ A) (hδδ : ∀ x, δ (x + δ x) = δ x)
    (hN : ((univ : Finset (W × W)).filter fun p =>
      p.1 + p.2 ∈ A ∧ p.1 + p.2 + δ p.1 ∈ A ∧ p.1 + p.2 + δ p.2 ∈ A ∧
        p.1 + p.2 + δ p.1 + δ p.2 ∈ A).card ≤ 2 * Fintype.card W) :
    Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph A) := by
  obtain ⟨M, hM, -, h4⟩ := exists_touching_matching_of_directions δ hδ0 hδA hδδ
  have := card_le_connectedMatchingNumber hM
  omega

/-- Averaged matchings along a subgroup: for `U ∋ 0` closed under `+` and a nonempty
`D ⊆ U \ (A ∪ {0})` there is a touching matching `M` of `capGraph A`, each pair of which
sums to a point of `D`, with
`|D|² 4 |W| ≤ |D|² 8 |M| + |W| (|D| Σ_d |T_d ∩ U| + Σ_{d, e} |P(d, e) \ U|)`. -/
theorem exists_touching_matching_of_average {A U D : Finset W} (hU0 : (0 : W) ∈ U)
    (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hDU : ∀ d ∈ D, d ∈ U ∧ d ≠ 0 ∧ d ∉ A)
    (hD : D.Nonempty) :
    ∃ M : Finset (Finset W), IsTouchingMatching (capGraph A) M ∧
      (∀ e ∈ M, ∀ x ∈ e, ∀ x' ∈ e, x ≠ x' → x + x' ∈ D) ∧
      D.card ^ 2 * (4 * Fintype.card W) ≤ D.card ^ 2 * (8 * M.card) +
        Fintype.card W * (D.card * ∑ d ∈ D, ((A.filter fun a => a + d ∈ A).filter
          fun a => a ∈ U).card +
        ∑ d ∈ D, ∑ e ∈ D, (A.filter fun s =>
          s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U).card) := by
  classical
  let H : AddSubgroup W :=
    { carrier := (U : Set W)
      add_mem' := fun {a b} ha hb => hUadd a ha b hb
      zero_mem' := hU0
      neg_mem' := fun {x} hx => by
        rw [neg_eq_of_add_eq_zero_right (add_self_zmod_two x)]
        exact hx }
  have hκ : ∀ x y : W, (QuotientAddGroup.mk x : W ⧸ H) = QuotientAddGroup.mk y ↔ x + y ∈ U := by
    intro x y
    rw [QuotientAddGroup.eq, neg_eq_of_add_eq_zero_right (add_self_zmod_two x)]
    exact Iff.rfl
  have : Fintype (W ⧸ H) := Fintype.ofFinite _
  obtain ⟨g, hg, hN⟩ := exists_choice_card_conflict_le (A := A)
    (fun x => (QuotientAddGroup.mk x : W ⧸ H)) hκ hD
  rw [Fintype.mem_piFinset] at hg
  have hδδ : ∀ x : W, g (QuotientAddGroup.mk (x + g (QuotientAddGroup.mk x)) : W ⧸ H) =
      g (QuotientAddGroup.mk x) := by
    intro x
    congr 1
    refine (hκ _ _).2 ?_
    rw [add_right_comm, add_self_zmod_two, zero_add]
    exact (hDU _ (hg _)).1
  obtain ⟨M, hM, hMpairs, h4⟩ := exists_touching_matching_of_directions
    (fun x => g (QuotientAddGroup.mk x : W ⧸ H)) (fun x => (hDU _ (hg _)).2.1)
    (fun x => (hDU _ (hg _)).2.2) hδδ
  refine ⟨M, hM, fun e he x hx x' hx' hne => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hMpairs e he
    rw [add_eq_of_mem_pair hx hx' hne]
    exact hg _
  · calc D.card ^ 2 * (4 * Fintype.card W)
        ≤ D.card ^ 2 * (8 * M.card) + D.card ^ 2 * ((univ : Finset (W × W)).filter fun p =>
          p.1 + p.2 ∈ A ∧ p.1 + p.2 + g (QuotientAddGroup.mk p.1) ∈ A ∧
            p.1 + p.2 + g (QuotientAddGroup.mk p.2) ∈ A ∧
            p.1 + p.2 + g (QuotientAddGroup.mk p.1) + g (QuotientAddGroup.mk p.2) ∈ A).card := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left _ h4
      _ ≤ _ := Nat.add_le_add_left hN _

/-- Averaging law: for `U ∋ 0` closed under `+` and a nonempty `D ⊆ U \ (A ∪ {0})`,
`|D| Σ_{d ∈ D} |T_d ∩ U| + Σ_{d, e ∈ D} |P(d, e) \ U| ≤ 2 |D|²` gives `|W| ≤ 4 cm (capGraph A)`. -/
theorem card_le_four_mul_cm_of_average {A U D : Finset W} (hU0 : (0 : W) ∈ U)
    (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hDU : ∀ d ∈ D, d ∈ U ∧ d ≠ 0 ∧ d ∉ A)
    (hD : D.Nonempty)
    (h : D.card * ∑ d ∈ D, ((A.filter fun a => a + d ∈ A).filter fun a => a ∈ U).card +
        ∑ d ∈ D, ∑ e ∈ D, (A.filter fun s =>
          s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U).card ≤ 2 * D.card ^ 2) :
    Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph A) := by
  obtain ⟨M, hM, -, h4⟩ := exists_touching_matching_of_average hU0 hUadd hDU hD
  have hcm := card_le_connectedMatchingNumber hM
  have hpos : 0 < D.card ^ 2 := pow_pos (card_pos.2 hD) 2
  have h2 := Nat.mul_le_mul_left (Fintype.card W) h
  have key : D.card ^ 2 * (2 * Fintype.card W) ≤ D.card ^ 2 * (8 * M.card) := by nlinarith
  have := Nat.le_of_mul_le_mul_left key hpos
  omega

/-- Two layers: for `B ⊆ {Q = 0}`, directions `D₀ ⊆ U₀ \ (A ∪ {0})` and `D₁ ⊆ U₁ \ (A ∪ {0})`
with `β d e = 1` on `D₀ × D₁` and `|D₁|² L₀ + |D₀|² L₁ ≤ 6 |D₀|² |D₁|²`, where
`Lᵢ = |Dᵢ| Σ_{d ∈ Dᵢ} |T_d ∩ Uᵢ| + Σ_{d, e ∈ Dᵢ} |P(d, e) \ Uᵢ|`, give
`2 |W| ≤ 8 cm (capGraph (twoLayer A B))`. -/
theorem two_mul_card_le_eight_mul_cm_twoLayer_of_average (Q : W → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) W) (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y)
    {A B U₀ U₁ D₀ D₁ : Finset W} (hB : ∀ b ∈ B, Q b = 0)
    (hU₀0 : (0 : W) ∈ U₀) (hU₀add : ∀ x ∈ U₀, ∀ y ∈ U₀, x + y ∈ U₀)
    (hU₁0 : (0 : W) ∈ U₁) (hU₁add : ∀ x ∈ U₁, ∀ y ∈ U₁, x + y ∈ U₁)
    (hD₀U : ∀ d ∈ D₀, d ∈ U₀ ∧ d ≠ 0 ∧ d ∉ A) (hD₁U : ∀ d ∈ D₁, d ∈ U₁ ∧ d ≠ 0 ∧ d ∉ A)
    (hD₀ : D₀.Nonempty) (hD₁ : D₁.Nonempty) (hdual : ∀ d ∈ D₀, ∀ e ∈ D₁, β d e = 1)
    (h : D₁.card ^ 2 * (D₀.card * ∑ d ∈ D₀, ((A.filter fun a => a + d ∈ A).filter
          fun a => a ∈ U₀).card + ∑ d ∈ D₀, ∑ e ∈ D₀, (A.filter fun s =>
            s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U₀).card) +
        D₀.card ^ 2 * (D₁.card * ∑ d ∈ D₁, ((A.filter fun a => a + d ∈ A).filter
          fun a => a ∈ U₁).card + ∑ d ∈ D₁, ∑ e ∈ D₁, (A.filter fun s =>
            s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U₁).card) ≤
      6 * D₀.card ^ 2 * D₁.card ^ 2) :
    2 * Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  obtain ⟨M₀, hM₀, hM₀D, h₀⟩ := exists_touching_matching_of_average hU₀0 hU₀add hD₀U hD₀
  obtain ⟨M₁, hM₁, hM₁D, h₁⟩ := exists_touching_matching_of_average hU₁0 hU₁add hD₁U hD₁
  have hcm := card_add_card_le_cm_twoLayer_of_dual Q β hQ hB hM₀ hM₁
    fun e he f hf x hx x' hx' y hy y' hy' hxx hyy =>
      hdual _ (hM₀D e he x hx x' hx' hxx) _ (hM₁D f hf y hy y' hy' hyy)
  have hpos : 0 < D₀.card ^ 2 * D₁.card ^ 2 :=
    Nat.mul_pos (pow_pos (card_pos.2 hD₀) 2) (pow_pos (card_pos.2 hD₁) 2)
  have e₀ := Nat.mul_le_mul_left (D₁.card ^ 2) h₀
  have e₁ := Nat.mul_le_mul_left (D₀.card ^ 2) h₁
  have e₂ := Nat.mul_le_mul_left (Fintype.card W) h
  have key : D₀.card ^ 2 * D₁.card ^ 2 * (2 * Fintype.card W) ≤
      D₀.card ^ 2 * D₁.card ^ 2 * (8 * (M₀.card + M₁.card)) := by nlinarith
  have := Nat.le_of_mul_le_mul_left key hpos
  omega

end Average

section OvoidFourAverage

/-- The subgroup `{0, e₁ + e₂ + e₃, e₁ + e₄, e₂ + e₃ + e₄}` of `(ZMod 2)⁴`. -/
def ovoidFourSubgroup : Finset FourSpace :=
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)}

/-- The directions `e₁ + e₂ + e₃` and `e₁ + e₄`, outside `ovoidFour`. -/
def ovoidFourDirections : Finset FourSpace := {(1, 1, 1, 0), (1, 0, 0, 1)}

/-- The averaging condition on the fixed complete cap `ovoidFour`: `2 · 0 + 4 ≤ 2 · 2²`
(`decide` on the fixed sets `ovoidFour`, `ovoidFourSubgroup`, `ovoidFourDirections`). -/
theorem average_condition_ovoidFour :
    ovoidFourDirections.card * ∑ d ∈ ovoidFourDirections,
        ((ovoidFour.filter fun a => a + d ∈ ovoidFour).filter
          fun a => a ∈ ovoidFourSubgroup).card +
      ∑ d ∈ ovoidFourDirections, ∑ e ∈ ovoidFourDirections, (ovoidFour.filter fun s =>
        s + d ∈ ovoidFour ∧ s + e ∈ ovoidFour ∧ s + d + e ∈ ovoidFour ∧
          s ∉ ovoidFourSubgroup).card ≤ 2 * ovoidFourDirections.card ^ 2 := by
  decide

/-- The averaging law on `ovoidFour`: `|(ZMod 2)⁴| ≤ 4 cm (capGraph ovoidFour)` (`decide` on
the fixed sets `ovoidFour`, `ovoidFourSubgroup`, `ovoidFourDirections`). -/
theorem card_le_four_mul_cm_ovoidFour_of_average :
    Fintype.card FourSpace ≤ 4 * connectedMatchingNumber (capGraph ovoidFour) :=
  card_le_four_mul_cm_of_average (U := ovoidFourSubgroup) (D := ovoidFourDirections)
    (by decide) (by decide) (by decide) ⟨(1, 1, 1, 0), by decide⟩ average_condition_ovoidFour

end OvoidFourAverage

end HadwigerAndPlane
