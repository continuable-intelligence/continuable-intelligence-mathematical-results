import HadwigerAndPlane.CapCosetMass

set_option autoImplicit false

/-!
# Connected matchings from direction blocks on a chain of subgroups

For `S : Finset V` in a finite
ZMod 2-module `V`, `T_d = {s ∈ S | s + d ∈ S}`,
`P(d, f) = {w ∈ S | w + d ∈ S, w + f ∈ S, w + d + f ∈ S}`,
`D_K = {e ∉ K ∪ S | K ∩ T_e = ∅}`, and `X + K` is the pointwise sum.

* `sum_card_le_cm_of_mixed`: a subgroup `K a` for each direction `d a`, cosets `y a`, and for
  `a ≠ b` a set `L a b` closed under `+` containing `K a` and `K b` with
  `y a + y b ∉ L a b + {0, d a, d b, d a + d b}` and `(y a + y b + L a b) ∩ P(d a, d b) = ∅` give
  `∑ a, |K a| ≤ cm (capGraph S)`.
* `exists_coset_of_chain_count`, `sum_card_le_cm_of_chain_count`: on a chain `K a ⊆ K b` for
  `b ≤ a`, the count `∑_{b < a} (4 |K b| + |P(d a, d b) + K b|) < |V|` for every `a < r`
  gives `∑_{a < r} |K a| ≤ cm`; at a constant chain this is `mul_card_le_cm_of_coset_count`.
* `sum_card_plane_add_le_of_mass`, `exists_directions_of_chain_mass`,
  `sum_card_le_cm_of_chain_mass`: pools `D a ⊆ D_(K a)`, partial transversals of `V / K b` for
  `b < a`, with `|T_e + K a|² ≤ Q a |K a|` and
  `|D a| ∑_{b < a} 4 |K b| + ∑_{b < a} Q b < |D a| |V|` for every `a < r` give
  `∑_{a < r} |K a| ≤ cm`; at a constant chain this is `mul_card_le_cm_of_coset_mass`.
* `add_mul_card_le_cm_of_two_levels`, `two_levels_fail_of_index_sixteen`: two levels
  `K' ⊆ K`; with complete sections of index at most four a first level is possible only at index
  at least thirty-two.
* `exists_chain_mass_of_lt`, `capBound_of_chain_admission`: the necessary condition of a set
  with `8 cm < |V|`, and the bound for every cap from the bound on the members of the section
  class that fail the chain mass law on every chain as well.

No enumeration: a family indexed by a sigma type, one translate avoiding a union of cosets by a
count, and the choice of a minimiser.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Direction blocks with their own subgroups: `d a ∉ S ∪ K a`, `K a ∩ T_(d a) = ∅`, and for
`a ≠ b` a set `L a b ⊇ K a ∪ K b` closed under `+` with
`y a + y b ∉ L a b + {0, d a, d b, d a + d b}` and `(y a + y b + L a b) ∩ P(d a, d b) = ∅` give
`∑_{a ∈ I} |K a| ≤ cm (capGraph S)`: the pairs `{u + y a, u + y a + d a}` for `u ∈ K a`. -/
theorem sum_card_le_cm_of_mixed {ι : Type} [Finite V] {S : Finset V} {I : Finset ι}
    {K : ι → Finset V} {L : ι → ι → Finset V} {d y : ι → V}
    (hKadd : ∀ a ∈ I, ∀ x ∈ K a, ∀ z ∈ K a, x + z ∈ K a)
    (hdS : ∀ a ∈ I, d a ∉ S) (hdK : ∀ a ∈ I, d a ∉ K a)
    (hT : ∀ a ∈ I, ∀ u ∈ K a, ¬ (u ∈ S ∧ u + d a ∈ S))
    (hLadd : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ x ∈ L a b, ∀ z ∈ L a b, x + z ∈ L a b)
    (hKL : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → K a ⊆ L a b ∧ K b ⊆ L a b)
    (hY : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → y a + y b ∉ L a b ∧ y a + y b + d a ∉ L a b ∧
      y a + y b + d b ∉ L a b ∧ y a + y b + d a + d b ∉ L a b)
    (hP : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w ∈ L a b, ¬ (w + (y a + y b) ∈ S ∧
      w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
      w + (y a + y b) + d a + d b ∈ S)) :
    ∑ a ∈ I, (K a).card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  rw [← card_sigma]
  refine card_le_connectedMatchingNumber_of_family (I.sigma K)
    (fun p => ({p.2 + y p.1, p.2 + y p.1 + d p.1} : Finset V))
    (fun j hj => ?_) (fun j hj => ?_) (fun i hi j hj hij => ?_) (fun i hi j hj hij => ?_)
  · obtain ⟨ha, hu⟩ := mem_sigma.1 hj
    exact card_pair
      (ne_add_of_ne_zero (ne_zero_of_notMem_of_mem (hKadd _ ha) hu (hdK _ ha)) _)
  · obtain ⟨ha, -⟩ := mem_sigma.1 hj
    rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact hdS _ ha⟩
  · obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    obtain ⟨ha, hu⟩ := mem_sigma.1 hi
    obtain ⟨hb, hv⟩ := mem_sigma.1 hj
    dsimp only at ha hu hb hv ⊢
    by_cases hab : a = b
    · subst hab
      have huv : u ≠ v := fun h => hij (by rw [h])
      refine disjoint_pair_of_add_ne (fun h => huv (add_right_cancel h)) ?_
      rw [add_add_add_right_zmod_two]
      intro h
      exact hdK a ha (by rw [← h]; exact hKadd a ha u hu v hv)
    · obtain ⟨hKa, hKb⟩ := hKL a ha b hb hab
      obtain ⟨h1, h2, h3, h4⟩ :=
        pair_cross_ne (hLadd a ha b hb hab) (hKa hu) (hKb hv) (hY a ha b hb hab)
      exact disjoint_pair_cross h1 h2 h3 h4
  · obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    obtain ⟨ha, hu⟩ := mem_sigma.1 hi
    obtain ⟨hb, hv⟩ := mem_sigma.1 hj
    dsimp only at ha hu hb hv ⊢
    by_cases hab : a = b
    · subst hab
      have huv : u ≠ v := fun h => hij (by rw [h])
      refine exists_adj_pair_of_not_mem (fun h => huv (add_right_cancel h)) ?_ ?_
      · rw [add_add_add_right_zmod_two]
        intro h
        exact hdK a ha (by rw [← h]; exact hKadd a ha u hu v hv)
      · rw [add_add_add_right_zmod_two]
        exact hT a ha _ (hKadd a ha u hu v hv)
    · obtain ⟨hKa, hKb⟩ := hKL a ha b hb hab
      obtain ⟨h1, h2, h3, h4⟩ :=
        pair_cross_ne (hLadd a ha b hb hab) (hKa hu) (hKb hv) (hY a ha b hb hab)
      refine exists_adj_cross_of_not_mem h1 h2 h3 h4 ?_
      rw [add_add_add_comm u (y a) v (y b)]
      exact hP a ha b hb hab _ (hLadd a ha b hb hab u (hKa hu) v (hKb hv))

/-- One step of the coset choice on a chain: directions `d b` with cosets `y b` of `K b`
(`b ∈ B`), a new direction `e` and `∑_{b ∈ B} (4 |K b| + |P(e, d b) + K b|) < |V|` give `z`
with `z + y b ∉ K b + {0, e, d b, e + d b}` and `(z + y b + K b) ∩ P(e, d b) = ∅` for every
`b ∈ B`. -/
theorem exists_coset_of_chain_count [Fintype V] [DecidableEq V] {ι : Type} {S : Finset V}
    {B : Finset ι} {K : ι → Finset V} {d y : ι → V} {e : V}
    (h : ∑ b ∈ B, (4 * (K b).card +
      ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card) <
        Fintype.card V) :
    ∃ z : V, ∀ b ∈ B, (z + y b ∉ K b ∧ z + y b + e ∉ K b ∧ z + y b + d b ∉ K b ∧
      z + y b + e + d b ∉ K b) ∧ ∀ w ∈ K b, ¬ (w + (z + y b) ∈ S ∧ w + (z + y b) + e ∈ S ∧
        w + (z + y b) + d b ∈ S ∧ w + (z + y b) + e + d b ∈ S) := by
  set F := B.biUnion fun b => ((({0, e, d b, e + d b} : Finset V) ∪
    S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).image
      fun x => x + y b with hF
  have hQc : ∀ b, ((({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card ≤
      4 * (K b).card +
        ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card := by
    intro b
    rw [union_add]
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_add_le.trans (Nat.mul_le_mul_right _ card_le_four)
  have hFc : F.card ≤ ∑ b ∈ B, (4 * (K b).card +
      ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card) := by
    rw [hF]
    exact card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le.trans (hQc b))
  obtain ⟨z, -, hzF⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ]; exact hFc.trans_lt h : F.card < (univ : Finset V).card)
  have hin : ∀ b ∈ B, ∀ q ∈ (({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S), ∀ k ∈ K b,
        z + y b ≠ q + k := by
    intro b hb q hq k hk hzq
    refine hzF (mem_biUnion.2 ⟨b, hb, mem_image.2 ⟨q + k, add_mem_add hq hk, ?_⟩⟩)
    rw [← hzq, add_assoc, add_self_zmod_two, add_zero]
  have hmem : ∀ b, (0 : V) ∈ (({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) ∧
      e ∈ (({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) ∧
      d b ∈ (({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) ∧
      e + d b ∈ (({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) := fun b =>
    ⟨mem_union_left _ (by simp), mem_union_left _ (by simp), mem_union_left _ (by simp),
      mem_union_left _ (by simp)⟩
  refine ⟨z, fun b hb => ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩⟩
  · exact hin b hb 0 (hmem b).1 _ h (by rw [zero_add])
  · obtain ⟨k, hk, hzk⟩ := eq_add_of_add_mem h
    exact hin b hb e (hmem b).2.1 k hk hzk
  · obtain ⟨k, hk, hzk⟩ := eq_add_of_add_mem h
    exact hin b hb (d b) (hmem b).2.2.1 k hk hzk
  · rw [add_assoc (z + y b) e (d b)] at h
    obtain ⟨k, hk, hzk⟩ := eq_add_of_add_mem h
    exact hin b hb (e + d b) (hmem b).2.2.2 k hk hzk
  · intro w hw hP
    have hq : w + (z + y b) ∈ (({0, e, d b, e + d b} : Finset V) ∪
        S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) :=
      mem_union_right _ (mem_filter.2 ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩)
    exact hin b hb _ hq w hw (by rw [add_comm w, add_assoc, add_self_zmod_two, add_zero])

/-- The coset choice on a chain for a sequence of directions:
`∑_{b < a} (4 |K b| + |P(d a, d b) + K b|) < |V|` for every `a < r` gives cosets `y` with
the conditions of `sum_card_le_cm_of_mixed` at `L a b = K b` for every pair `b < a < r`. -/
theorem exists_cosets_of_chain_count [Fintype V] [DecidableEq V] {S : Finset V}
    {K : ℕ → Finset V} {d : ℕ → V} {r : ℕ}
    (hcount : ∀ a < r, ∑ b ∈ range a, (4 * (K b).card +
      ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S) + K b).card) <
        Fintype.card V) :
    ∃ y : ℕ → V, ∀ a < r, ∀ b < a, (y a + y b ∉ K b ∧ y a + y b + d a ∉ K b ∧
      y a + y b + d b ∉ K b ∧ y a + y b + d a + d b ∉ K b) ∧ ∀ w ∈ K b,
        ¬ (w + (y a + y b) ∈ S ∧ w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
          w + (y a + y b) + d a + d b ∈ S) := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ r ih =>
    obtain ⟨y, hy⟩ := ih fun a ha => hcount a (Nat.lt_succ_of_lt ha)
    obtain ⟨z, hz⟩ := exists_coset_of_chain_count (B := range r) (K := K) (d := d) (y := y)
      (e := d r) (hcount r (Nat.lt_succ_self r))
    refine ⟨fun i => if i = r then z else y i, fun a ha b hba => ?_⟩
    have hbr : b ≠ r := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with har | rfl
    · have har' : a ≠ r := by omega
      simp only [if_neg har', if_neg hbr]
      exact hy a har b hba
    · simp only [if_neg hbr]
      exact hz b (mem_range.2 hba)

/-- The chain count: subgroups `K a` with `K a ⊆ K b` for `b ≤ a < r`, directions
`d a ∉ S ∪ K a` with `K a ∩ T_(d a) = ∅` and `∑_{b < a} (4 |K b| + |P(d a, d b) + K b|) < |V|`
for every `a < r` give `∑_{a < r} |K a| ≤ cm (capGraph S)`. -/
theorem sum_card_le_cm_of_chain_count [Fintype V] [DecidableEq V] {S : Finset V}
    {K : ℕ → Finset V} {d : ℕ → V} {r : ℕ}
    (hKadd : ∀ a < r, ∀ x ∈ K a, ∀ z ∈ K a, x + z ∈ K a)
    (hchain : ∀ a < r, ∀ b ≤ a, K a ⊆ K b)
    (hdS : ∀ a < r, d a ∉ S) (hdK : ∀ a < r, d a ∉ K a)
    (hT : ∀ a < r, ∀ u ∈ K a, ¬ (u ∈ S ∧ u + d a ∈ S))
    (hcount : ∀ a < r, ∑ b ∈ range a, (4 * (K b).card +
      ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S) + K b).card) <
        Fintype.card V) :
    ∑ a ∈ range r, (K a).card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨y, hy⟩ := exists_cosets_of_chain_count hcount
  have hC : ∀ a ∈ range r, ∀ b ∈ range r, a ≠ b →
      (y a + y b ∉ K (min a b) ∧ y a + y b + d a ∉ K (min a b) ∧
        y a + y b + d b ∉ K (min a b) ∧ y a + y b + d a + d b ∉ K (min a b)) ∧
      ∀ w ∈ K (min a b), ¬ (w + (y a + y b) ∈ S ∧ w + (y a + y b) + d a ∈ S ∧
        w + (y a + y b) + d b ∈ S ∧ w + (y a + y b) + d a + d b ∈ S) := by
    intro a ha b hb hab
    rw [mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le]
      exact cosets_symm (hy b hb a h)
    · rw [min_eq_right h.le]
      exact hy a ha b h
  refine sum_card_le_cm_of_mixed (L := fun a b => K (min a b))
    (fun a ha => hKadd a (mem_range.1 ha)) (fun a ha => hdS a (mem_range.1 ha))
    (fun a ha => hdK a (mem_range.1 ha)) (fun a ha => hT a (mem_range.1 ha))
    (fun a ha b _ _ => hKadd _ (lt_of_le_of_lt (min_le_left a b) (mem_range.1 ha)))
    (fun a ha b hb _ => ⟨hchain a (mem_range.1 ha) _ (min_le_left a b),
      hchain b (mem_range.1 hb) _ (min_le_right a b)⟩)
    (fun a ha b hb hab => (hC a ha b hb hab).1) (fun a ha b hb hab => (hC a ha b hb hab).2)


/-- The plane mass through one direction on the cosets of `K`: for a partial transversal `D` of
`V / K` and `|T_f + K|² ≤ Q |K|`, `∑_{e ∈ D} |P(e, f) + K| ≤ Q`. -/
theorem sum_card_plane_add_le_of_mass [Finite V] [DecidableEq V] {S K D : Finset V} {Q : ℕ}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') {f : V}
    (hQ : ((S.filter fun s => s + f ∈ S) + K).card *
      ((S.filter fun s => s + f ∈ S) + K).card ≤ Q * K.card) :
    ∑ e ∈ D, ((S.filter fun w => w + e ∈ S ∧ w + f ∈ S ∧ w + e + f ∈ S) + K).card ≤ Q := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · subst hK
    simp
  · have h := (card_mul_sum_card_plane_add_le (S := S) hKadd htr f).trans hQ
    rw [mul_comm Q] at h
    exact Nat.le_of_mul_le_mul_left h (card_pos.2 hK)

/-- One step of the least mass on a chain: a nonempty pool `D`, partial transversal of
`V / K b` for every `b < a`, and `|T_(d b) + K b|² ≤ Q b |K b|` give `e ∈ D` with
`|D| ∑_{b < a} |P(e, d b) + K b| ≤ ∑_{b < a} Q b`. -/
theorem exists_direction_of_chain_mass [Finite V] [DecidableEq V] {S D : Finset V}
    {K : ℕ → Finset V} {d : ℕ → V} {Q : ℕ → ℕ} {a : ℕ}
    (hKadd : ∀ b < a, ∀ x ∈ K b, ∀ z ∈ K b, x + z ∈ K b)
    (htr : ∀ b < a, ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K b → e = e') (hDne : D.Nonempty)
    (hQ : ∀ b < a, ((S.filter fun s => s + d b ∈ S) + K b).card *
      ((S.filter fun s => s + d b ∈ S) + K b).card ≤ Q b * (K b).card) :
    ∃ e ∈ D, D.card * ∑ b ∈ range a,
      ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card ≤
        ∑ b ∈ range a, Q b := by
  obtain ⟨e, heD, hemin⟩ := exists_min_image D (fun e => ∑ b ∈ range a,
    ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card) hDne
  refine ⟨e, heD, ?_⟩
  calc D.card * ∑ b ∈ range a,
        ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card
      = ∑ _e' ∈ D, ∑ b ∈ range a,
          ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K b).card := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ e' ∈ D, ∑ b ∈ range a,
          ((S.filter fun w => w + e' ∈ S ∧ w + d b ∈ S ∧ w + e' + d b ∈ S) + K b).card :=
        sum_le_sum fun e' he' => hemin e' he'
    _ = ∑ b ∈ range a, ∑ e' ∈ D,
          ((S.filter fun w => w + e' ∈ S ∧ w + d b ∈ S ∧ w + e' + d b ∈ S) + K b).card :=
        sum_comm
    _ ≤ ∑ b ∈ range a, Q b := sum_le_sum fun b hb =>
        sum_card_plane_add_le_of_mass (hKadd b (mem_range.1 hb)) (htr b (mem_range.1 hb))
          (hQ b (mem_range.1 hb))

/-- The least-mass sequence on a chain: pools `D a`, partial transversals of `V / K b` for
`b < a`, with `|T_e + K a|² ≤ Q a |K a|` on `D a`, carry a sequence `d` with `d a ∈ D a` and
`|D a| ∑_{b < a} |P(d a, d b) + K b| ≤ ∑_{b < a} Q b` for every `a < r`. -/
theorem exists_directions_of_chain_mass [Finite V] [DecidableEq V] {S : Finset V}
    {K D : ℕ → Finset V} {Q : ℕ → ℕ} {r : ℕ}
    (hKadd : ∀ a < r, ∀ x ∈ K a, ∀ z ∈ K a, x + z ∈ K a)
    (htr : ∀ a < r, ∀ b < a, ∀ e ∈ D a, ∀ e' ∈ D a, e + e' ∈ K b → e = e')
    (hDne : ∀ a < r, (D a).Nonempty)
    (hQ : ∀ a < r, ∀ e ∈ D a, ((S.filter fun s => s + e ∈ S) + K a).card *
      ((S.filter fun s => s + e ∈ S) + K a).card ≤ Q a * (K a).card) :
    ∃ d : ℕ → V, ∀ a < r, d a ∈ D a ∧ (D a).card * ∑ b ∈ range a,
      ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S) + K b).card ≤
        ∑ b ∈ range a, Q b := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ r ih =>
    obtain ⟨d, hd⟩ := ih (fun a ha => hKadd a (Nat.lt_succ_of_lt ha))
      (fun a ha => htr a (Nat.lt_succ_of_lt ha)) (fun a ha => hDne a (Nat.lt_succ_of_lt ha))
      (fun a ha => hQ a (Nat.lt_succ_of_lt ha))
    obtain ⟨e, heD, he⟩ := exists_direction_of_chain_mass (S := S) (D := D r) (K := K)
      (d := d) (Q := Q) (a := r) (fun b hb => hKadd b (Nat.lt_succ_of_lt hb))
      (htr r (Nat.lt_succ_self r)) (hDne r (Nat.lt_succ_self r))
      (fun b hb => hQ b (Nat.lt_succ_of_lt hb) (d b) (hd b hb).1)
    obtain ⟨d', hagree, hr⟩ : ∃ d' : ℕ → V, (∀ i < r, d' i = d i) ∧ d' r = e :=
      ⟨fun i => if i = r then e else d i, fun i hi => if_neg (by omega), if_pos rfl⟩
    have hsum : ∀ a ≤ r, ∀ x : V, ∑ b ∈ range a,
        ((S.filter fun w => w + x ∈ S ∧ w + d' b ∈ S ∧ w + x + d' b ∈ S) + K b).card =
        ∑ b ∈ range a,
          ((S.filter fun w => w + x ∈ S ∧ w + d b ∈ S ∧ w + x + d b ∈ S) + K b).card := by
      intro a ha x
      refine sum_congr rfl fun b hb => ?_
      rw [hagree b (by rw [mem_range] at hb; omega)]
    refine ⟨d', fun a ha => ?_⟩
    by_cases har : a < r
    · rw [hagree a har, hsum a har.le (d a)]
      exact hd a har
    · have har' : a = r := by omega
      rw [har', hr, hsum r le_rfl e]
      exact ⟨heD, he⟩

/-- The chain mass law: subgroups `K a` with `K a ⊆ K b` for `b ≤ a < r`, nonempty pools
`D a ⊆ D_(K a)`, partial transversals of `V / K b` for `b < a`, masses
`|T_e + K a|² ≤ Q a |K a|` on `D a`, and `|D a| ∑_{b < a} 4 |K b| + ∑_{b < a} Q b < |D a| |V|`
for every `a < r` give `∑_{a < r} |K a| ≤ cm (capGraph S)`. -/
theorem sum_card_le_cm_of_chain_mass [Fintype V] [DecidableEq V] {S : Finset V}
    {K D : ℕ → Finset V} {Q : ℕ → ℕ} {r : ℕ}
    (hKadd : ∀ a < r, ∀ x ∈ K a, ∀ z ∈ K a, x + z ∈ K a)
    (hchain : ∀ a < r, ∀ b ≤ a, K a ⊆ K b) (hDne : ∀ a < r, (D a).Nonempty)
    (htr : ∀ a < r, ∀ b < a, ∀ e ∈ D a, ∀ e' ∈ D a, e + e' ∈ K b → e = e')
    (hD : ∀ a < r, ∀ e ∈ D a, e ∉ S ∧ e ∉ K a ∧ ∀ u ∈ K a, ¬ (u ∈ S ∧ u + e ∈ S))
    (hQ : ∀ a < r, ∀ e ∈ D a, ((S.filter fun s => s + e ∈ S) + K a).card *
      ((S.filter fun s => s + e ∈ S) + K a).card ≤ Q a * (K a).card)
    (hcount : ∀ a < r, (D a).card * ∑ b ∈ range a, 4 * (K b).card + ∑ b ∈ range a, Q b <
      (D a).card * Fintype.card V) :
    ∑ a ∈ range r, (K a).card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨d, hd⟩ := exists_directions_of_chain_mass hKadd htr hDne hQ
  refine sum_card_le_cm_of_chain_count hKadd hchain (fun a ha => (hD a ha _ (hd a ha).1).1)
    (fun a ha => (hD a ha _ (hd a ha).1).2.1) (fun a ha => (hD a ha _ (hd a ha).1).2.2)
    fun a ha => ?_
  have hg := (hd a ha).2
  have hc := hcount a ha
  rw [sum_add_distrib]
  generalize (∑ b ∈ range a, ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧
    w + d a + d b ∈ S) + K b).card) = Y at hg ⊢
  generalize (∑ b ∈ range a, 4 * (K b).card) = X at hc ⊢
  generalize (∑ b ∈ range a, Q b) = Z at hg hc
  have h1 : (D a).card * (X + Y) < (D a).card * Fintype.card V := by
    rw [mul_add]
    linarith
  exact Nat.lt_of_mul_lt_mul_left h1

/-- A sum over `range a` of a value that switches at `r₁`. -/
theorem sum_range_ite_lt (r₁ a p q : ℕ) :
    ∑ b ∈ range a, (if b < r₁ then p else q) = min a r₁ * p + (a - r₁) * q := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih]
    by_cases h : a < r₁
    · rw [if_pos h, min_eq_left h.le, min_eq_left (by omega : a + 1 ≤ r₁),
        Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (by omega : a + 1 ≤ r₁)]
      ring
    · rw [if_neg h, min_eq_right (not_lt.1 h), min_eq_right (by omega : r₁ ≤ a + 1),
        show a + 1 - r₁ = a - r₁ + 1 by omega]
      ring

/-- Two levels of the chain: `r₁` directions from a pool `D₁ ⊆ D_K` on `K`, then `r₂`
directions from a pool `D₂ ⊆ D_(K')` on `K' ⊆ K`, both pools partial transversals of `V / K`,
with `|T_e + K|² ≤ Q₁ |K|` on `D₁` and `|T_e + K'|² ≤ Q₂ |K'|` on `D₂`;
`(r₁ - 1)(4 |D₁| |K| + Q₁) < |D₁| |V|` and
`|D₂| (4 r₁ |K| + 4 (r₂ - 1) |K'|) + r₁ Q₁ + (r₂ - 1) Q₂ < |D₂| |V|` give
`r₁ |K| + r₂ |K'| ≤ cm (capGraph S)`. -/
theorem add_mul_card_le_cm_of_two_levels [Fintype V] [DecidableEq V]
    {S K K' D₁ D₂ : Finset V} {Q₁ Q₂ r₁ r₂ : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hK'add : ∀ x ∈ K', ∀ z ∈ K', x + z ∈ K') (hK'K : K' ⊆ K)
    (hD₁ne : D₁.Nonempty) (hD₂ne : D₂.Nonempty)
    (htr₁ : ∀ e ∈ D₁, ∀ e' ∈ D₁, e + e' ∈ K → e = e')
    (htr₂ : ∀ e ∈ D₂, ∀ e' ∈ D₂, e + e' ∈ K → e = e')
    (hD₁ : ∀ e ∈ D₁, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hD₂ : ∀ e ∈ D₂, e ∉ S ∧ e ∉ K' ∧ ∀ u ∈ K', ¬ (u ∈ S ∧ u + e ∈ S))
    (hQ₁ : ∀ e ∈ D₁, ((S.filter fun s => s + e ∈ S) + K).card *
      ((S.filter fun s => s + e ∈ S) + K).card ≤ Q₁ * K.card)
    (hQ₂ : ∀ e ∈ D₂, ((S.filter fun s => s + e ∈ S) + K').card *
      ((S.filter fun s => s + e ∈ S) + K').card ≤ Q₂ * K'.card)
    (h₁ : (r₁ - 1) * (4 * D₁.card * K.card + Q₁) < D₁.card * Fintype.card V)
    (h₂ : D₂.card * (4 * r₁ * K.card + 4 * (r₂ - 1) * K'.card) + r₁ * Q₁ + (r₂ - 1) * Q₂ <
      D₂.card * Fintype.card V) :
    r₁ * K.card + r₂ * K'.card ≤ connectedMatchingNumber (capGraph S) := by
  have hsum : ∑ a ∈ range (r₁ + r₂), (if a < r₁ then K else K').card =
      r₁ * K.card + r₂ * K'.card := by
    rw [sum_congr rfl fun b _ => apply_ite Finset.card (b < r₁) K K', sum_range_ite_lt,
      min_eq_right (Nat.le_add_right r₁ r₂), Nat.add_sub_cancel_left]
  rw [← hsum]
  refine sum_card_le_cm_of_chain_mass (S := S) (r := r₁ + r₂)
    (K := fun a => if a < r₁ then K else K') (D := fun a => if a < r₁ then D₁ else D₂)
    (Q := fun a => if a < r₁ then Q₁ else Q₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a _
    split_ifs
    exacts [hKadd, hK'add]
  · intro a _ b hba
    split_ifs <;> first | exact subset_rfl | exact hK'K | (exfalso; omega)
  · intro a _
    split_ifs
    exacts [hD₁ne, hD₂ne]
  · intro a _ b hba
    split_ifs <;> first | exact htr₁ | exact htr₂ |
      exact fun e he e' he' h => htr₂ e he e' he' (hK'K h) | (exfalso; omega)
  · intro a _
    split_ifs
    exacts [hD₁, hD₂]
  · intro a _
    split_ifs
    exacts [hQ₁, hQ₂]
  · intro a ha
    have e4 : ∑ b ∈ range a, 4 * (if b < r₁ then K else K').card =
        min a r₁ * (4 * K.card) + (a - r₁) * (4 * K'.card) := by
      rw [← sum_range_ite_lt]
      exact sum_congr rfl fun b _ => by split_ifs <;> rfl
    rw [e4, sum_range_ite_lt]
    by_cases h : a < r₁
    · rw [if_pos h, min_eq_left h.le, Nat.sub_eq_zero_of_le h.le]
      have ha1 : a ≤ r₁ - 1 := by omega
      have := Nat.mul_le_mul_right (4 * D₁.card * K.card + Q₁) ha1
      nlinarith
    · rw [if_neg h, min_eq_right (not_lt.1 h)]
      have ht : a - r₁ ≤ r₂ - 1 := by omega
      generalize a - r₁ = t at ht ⊢
      have m1 := Nat.mul_le_mul_left (D₂.card * 4 * K'.card) ht
      have m2 := Nat.mul_le_mul_right Q₂ ht
      nlinarith


/-- On the class at coarse index sixteen the second level is closed off: with complete sections of
index at most four, `|V| = 16 |K|` and `r₁ ≥ 1`, the second inequality of
`add_mul_card_le_cm_of_two_levels` fails for every pool `D₂`, partial transversal of `V / K`. -/
theorem two_levels_fail_of_index_sixteen [Fintype V] [DecidableEq V]
    {S K K' D₁ D₂ : Finset V} {Q₁ Q₂ r₁ r₂ : ℕ}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) →
      Fintype.card V ≤ 4 * H.card → ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hK16 : Fintype.card V = 16 * K.card) (hD₁ne : D₁.Nonempty)
    (htr₂ : ∀ e ∈ D₂, ∀ e' ∈ D₂, e + e' ∈ K → e = e')
    (hD₁ : ∀ e ∈ D₁, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hQ₁ : ∀ e ∈ D₁, ((S.filter fun s => s + e ∈ S) + K).card *
      ((S.filter fun s => s + e ∈ S) + K).card ≤ Q₁ * K.card) (hr₁ : 1 ≤ r₁) :
    D₂.card * Fintype.card V ≤
      D₂.card * (4 * r₁ * K.card + 4 * (r₂ - 1) * K'.card) + r₁ * Q₁ + (r₂ - 1) * Q₂ := by
  obtain ⟨e, he⟩ := hD₁ne
  obtain ⟨heS, heK, heT⟩ := hD₁ e he
  have h14 := card_le_two_mul_add_card_add_of_section hsec hK0 hKadd hK16.le heS heK heT
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have hA : 14 * K.card ≤ ((S.filter fun s => s + e ∈ S) + K).card := by omega
  have hQ196 : 196 * K.card ≤ Q₁ := by
    have h1 := Nat.mul_le_mul hA hA
    have h2 := hQ₁ e he
    have h3 : 196 * K.card * K.card ≤ Q₁ * K.card := by nlinarith
    exact Nat.le_of_mul_le_mul_right h3 hKpos
  have hDc := card_mul_card_le_of_transversal hKadd htr₂
  rw [hK16] at hDc
  rw [hK16]
  have key : D₂.card * (16 * K.card) ≤ D₂.card * (4 * r₁ * K.card) + r₁ * Q₁ := by
    nlinarith [Nat.mul_le_mul_left (4 * D₂.card * K.card) hr₁, Nat.mul_le_mul_left Q₁ hr₁]
  have h0 := Nat.zero_le (D₂.card * (4 * (r₂ - 1) * K'.card))
  have h0' := Nat.zero_le ((r₂ - 1) * Q₂)
  rw [mul_add]
  linarith

/-- A set with `8 cm < |V|` fails the chain mass law on every chain: for subgroups, pools and
masses as in `sum_card_le_cm_of_chain_mass` with `|V| ≤ 8 ∑_{a < r} |K a|`, some `a < r` has
`|D a| |V| ≤ |D a| ∑_{b < a} 4 |K b| + ∑_{b < a} Q b`. -/
theorem exists_chain_mass_of_lt [Fintype V] [DecidableEq V] {S : Finset V}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    {K D : ℕ → Finset V} {Q : ℕ → ℕ} {r : ℕ}
    (hKadd : ∀ a < r, ∀ x ∈ K a, ∀ z ∈ K a, x + z ∈ K a)
    (hchain : ∀ a < r, ∀ b ≤ a, K a ⊆ K b) (hDne : ∀ a < r, (D a).Nonempty)
    (htr : ∀ a < r, ∀ b < a, ∀ e ∈ D a, ∀ e' ∈ D a, e + e' ∈ K b → e = e')
    (hD : ∀ a < r, ∀ e ∈ D a, e ∉ S ∧ e ∉ K a ∧ ∀ u ∈ K a, ¬ (u ∈ S ∧ u + e ∈ S))
    (hQ : ∀ a < r, ∀ e ∈ D a, ((S.filter fun s => s + e ∈ S) + K a).card *
      ((S.filter fun s => s + e ∈ S) + K a).card ≤ Q a * (K a).card)
    (hr : Fintype.card V ≤ 8 * ∑ a ∈ range r, (K a).card) :
    ∃ a < r, (D a).card * Fintype.card V ≤
      (D a).card * ∑ b ∈ range a, 4 * (K b).card + ∑ b ∈ range a, Q b := by
  by_contra hcon
  have hc : ∀ a < r, (D a).card * ∑ b ∈ range a, 4 * (K b).card + ∑ b ∈ range a, Q b <
      (D a).card * Fintype.card V := fun a ha => not_le.1 fun h => hcon ⟨a, ha, h⟩
  have h := sum_card_le_cm_of_chain_mass hKadd hchain hDne htr hD hQ hc
  omega


/-- The bound for every cap and every `n ≥ 3` follows from the bound on the complete caps of the
section class in dimensions `n ≥ 18` that fail the plane-mass law and the coset-mass law on every
subgroup, the chain mass law on every chain of subgroups, and Markov's test on every
threshold. -/
theorem capBound_of_chain_admission
    (hsec : ∀ n, 18 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
      [DecidableEq W], Fintype.card W = 2 ^ n → ∀ S : Finset W,
      (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
      64 * S.card < 5 * 2 ^ n →
      (∀ H : Finset W, (0 : W) ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → 2 ^ n ≤ 4 * H.card →
        ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S) →
      (∀ (K D : Finset W) (r : ℕ), (∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) → D.Nonempty →
        (∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)) →
        2 ^ n ≤ 8 * (r * K.card) → ∃ e ∈ D, D.card * 2 ^ n ≤ (r - 1) * (4 * D.card +
          (S.filter fun s => s + e ∈ S).card * (S.filter fun s => s + e ∈ S).card) * K.card) →
      (∀ (K D : Finset W) (r : ℕ), (∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) →
        D.Nonempty → (∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') →
        (∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)) →
        2 ^ n ≤ 8 * (r * K.card) → ∃ e ∈ D, D.card * K.card * 2 ^ n ≤
          (r - 1) * (4 * D.card * K.card * K.card +
            ((S.filter fun s => s + e ∈ S) + K).card *
              ((S.filter fun s => s + e ∈ S) + K).card)) →
      (∀ (K D : ℕ → Finset W) (Q : ℕ → ℕ) (r : ℕ),
        (∀ a < r, ∀ x ∈ K a, ∀ z ∈ K a, x + z ∈ K a) → (∀ a < r, ∀ b ≤ a, K a ⊆ K b) →
        (∀ a < r, (D a).Nonempty) →
        (∀ a < r, ∀ b < a, ∀ e ∈ D a, ∀ e' ∈ D a, e + e' ∈ K b → e = e') →
        (∀ a < r, ∀ e ∈ D a, e ∉ S ∧ e ∉ K a ∧ ∀ u ∈ K a, ¬ (u ∈ S ∧ u + e ∈ S)) →
        (∀ a < r, ∀ e ∈ D a, ((S.filter fun s => s + e ∈ S) + K a).card *
          ((S.filter fun s => s + e ∈ S) + K a).card ≤ Q a * (K a).card) →
        2 ^ n ≤ 8 * ∑ a ∈ range r, (K a).card → ∃ a < r, (D a).card * 2 ^ n ≤
          (D a).card * ∑ b ∈ range a, 4 * (K b).card + ∑ b ∈ range a, Q b) →
      (∀ β, 1 ≤ β →
        4 * (β + 1) * 2 ^ n < (β + 1) * (β * β + 4 * S.card + 4) + 4 * (S.card * S.card)) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  refine capBound_of_coset_admission ?_
  intro n hn W _ _ _ _ hW S h1 h2 h3 h4 h5 h6 h7 h8
  by_contra hcon
  rw [not_le] at hcon
  have hb := hsec n hn W hW S h1 h2 h3 h4 h5 h6 h7
    (fun K D Q r hKadd hchain hDne htr hD hQ hr => by
      rw [← hW] at hr ⊢
      exact exists_chain_mass_of_lt (by rw [hW]; exact hcon) hKadd hchain hDne htr hD hQ hr) h8
  omega

end HadwigerAndPlane
