import HadwigerAndPlane.CapPlaneMass

set_option autoImplicit false

/-!
# The coset mass of a set of directions on one subgroup

For `S : Finset V` in a finite
ZMod 2-module `V` and a finset `K` closed under `+` with `0 ∈ K`,
`T_e = {s ∈ S | s + e ∈ S}`, `P(d, f) = {w ∈ S | w + d ∈ S, w + f ∈ S, w + d + f ∈ S}`,
`D_K = {e ∉ K ∪ S | K ∩ T_e = ∅}`; `X + K` is the union of the cosets of `K` meeting `X`, so
`|X + K| = |K| |π_K X|`. A set `D` is a partial transversal of `V / K` when `d + d' ∈ K` forces
`d = d'` on `D`.

* `exists_coset_of_coset_count`, `mul_card_le_cm_of_coset_count`: the count of
  `mul_card_le_cm_of_plane_count` read in `V / K`: directions `d 0, …, d (r - 1)` of `D_K` with
  `∑_{b < a} (4 |K| + |P(d a, d b) + K|) < |V|` give `r |K| ≤ cm`; the premise follows from the
  point count (`sum_coset_count_le`).
* `card_mul_sum_card_plane_add_le`: for a partial transversal `D`,
  `|K| ∑_{d ∈ D} |P(d, f) + K| ≤ |T_f + K|²`.
* `mul_card_le_cm_of_coset_mass`: a nonempty partial transversal `D ⊆ D_K` with
  `|T_e + K|² ≤ M` on `D` and `(r - 1)(4 |D| |K|² + M) < |D| |K| |V|` give `r |K| ≤ cm`; at
  `K = {0}` this is `mul_card_le_cm_of_plane_mass` (`add_singleton_zero_eq`).
* `card_le_eight_mul_cm_of_coset_mass_le_four`, `card_le_eight_mul_cm_of_aligned`: with
  `|V| = 8 r |K|`, the bound `|T_e + K|² ≤ 4 |D| |K|²`, in particular `T_e` inside `c` cosets of
  `K` with `c² ≤ 4 |D|`, gives `|V| ≤ 8 cm`; `add_subset_filter_add`: `T_e(S) + K ⊆ T_e(S + K)`.
* `card_le_two_mul_add_card_add_of_section`, `coset_mass_fails_of_index_sixteen`: with complete
  sections of index at most four, `|V| ≤ 2 |K| + |T_d + K|` at index sixteen, and there the
  coset-mass premise fails for every partial transversal.
* `exists_coset_mass_of_lt`, `capBound_of_coset_admission`: the necessary condition of a set with
  `8 cm < |V|`, and the bound for every cap from the bound on the complete caps of the section
  class that fail the coset-mass law on every subgroup as well.

No enumeration: one translate avoiding a union of cosets by a count, a double count of the
translates of one union of cosets, and the choice of a minimiser.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- A union of cosets is invariant: `x ∈ X + K` and `k ∈ K` give `x + k ∈ X + K`. -/
theorem add_mem_add_of_mem [DecidableEq V] {X K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) {x k : V} (hx : x ∈ X + K) (hk : k ∈ K) :
    x + k ∈ X + K := by
  obtain ⟨a, ha, u, hu, rfl⟩ := mem_add.1 hx
  rw [add_assoc]
  exact add_mem_add ha (hKadd u hu k hk)

/-- `x + k ∈ X + K ↔ x ∈ X + K` for `k ∈ K`. -/
theorem add_mem_add_iff [DecidableEq V] {X K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) {x k : V} (hk : k ∈ K) :
    x + k ∈ X + K ↔ x ∈ X + K := by
  refine ⟨fun h => ?_, fun h => add_mem_add_of_mem hKadd h hk⟩
  have h' := add_mem_add_of_mem hKadd h hk
  rwa [add_assoc, add_self_zmod_two, add_zero] at h'

omit [Module (ZMod 2) V] in
/-- At `K = {0}` the cosets are points: `X + {0} = X`. -/
theorem add_singleton_zero_eq [DecidableEq V] (X : Finset V) : X + ({0} : Finset V) = X := by
  ext x
  simp [mem_add]

omit [Module (ZMod 2) V] in
/-- The cosets of a plane: `P(d, f) + K ⊆ {a ∈ T_f + K | a + d ∈ T_f + K}`. -/
theorem plane_add_subset [DecidableEq V] {S K : Finset V} (d f : V) :
    (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S) + K ⊆
      ((S.filter fun s => s + f ∈ S) + K).filter
        fun a => a + d ∈ (S.filter fun s => s + f ∈ S) + K := by
  intro x hx
  obtain ⟨w, hw, u, hu, rfl⟩ := mem_add.1 hx
  obtain ⟨hwS, hwd, hwf, hwdf⟩ := mem_filter.1 hw
  refine mem_filter.2 ⟨add_mem_add (mem_filter.2 ⟨hwS, hwf⟩) hu, ?_⟩
  rw [add_right_comm]
  exact add_mem_add (mem_filter.2 ⟨hwd, hwdf⟩) hu

omit [Module (ZMod 2) V] in
/-- The cosets of `T_e` lie in `T_e` of the `K`-saturation: `T_e(S) + K ⊆ T_e(S + K)`. -/
theorem add_subset_filter_add [DecidableEq V] {S K : Finset V} (e : V) :
    (S.filter fun s => s + e ∈ S) + K ⊆ (S + K).filter fun s => s + e ∈ S + K := by
  intro x hx
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_add.1 hx
  obtain ⟨htS, hte⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨add_mem_add htS hu, ?_⟩
  rw [add_right_comm]
  exact add_mem_add hte hu

/-- A partial transversal of `V / K`: `(d, k) ↦ d + k` is injective on `D × K`. -/
theorem injOn_add_of_transversal {K D : Finset V} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') :
    Set.InjOn (fun p : V × V => p.1 + p.2) ↑(D ×ˢ K) := by
  rintro ⟨d, k⟩ hp ⟨d', k'⟩ hq h
  obtain ⟨hd, hk⟩ := mem_product.1 (mem_coe.1 hp)
  obtain ⟨hd', hk'⟩ := mem_product.1 (mem_coe.1 hq)
  dsimp only at h hd hk hd' hk'
  have h1 : d + d' = k + k' := add_eq_add_swap_zmod_two h
  obtain rfl : d = d' := htr d hd d' hd' (by rw [h1]; exact hKadd k hk k' hk')
  rw [add_left_cancel h]

/-- A partial transversal of `V / K` has `|D| |K| ≤ |V|`. -/
theorem card_mul_card_le_of_transversal [Fintype V] {K D : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') :
    D.card * K.card ≤ Fintype.card V := by
  classical
  calc D.card * K.card = ((D ×ˢ K).image fun p : V × V => p.1 + p.2).card := by
        rw [card_image_of_injOn (injOn_add_of_transversal hKadd htr), card_product]
    _ ≤ Fintype.card V := card_le_univ _

/-- The coset mass through one direction: for a partial transversal `D` of `V / K`,
`|K| ∑_{d ∈ D} |P(d, f) + K| ≤ |T_f + K|²`. -/
theorem card_mul_sum_card_plane_add_le [Finite V] [DecidableEq V] {S K D : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') (f : V) :
    K.card * ∑ d ∈ D, ((S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S) + K).card ≤
      ((S.filter fun s => s + f ∈ S) + K).card * ((S.filter fun s => s + f ∈ S) + K).card := by
  have := Fintype.ofFinite V
  set A := (S.filter fun s => s + f ∈ S) + K with hA
  have hinv : ∀ d k, k ∈ K →
      (A.filter fun a => a + (d + k) ∈ A).card = (A.filter fun a => a + d ∈ A).card := by
    intro d k hk
    refine congrArg card (filter_congr fun a _ => ?_)
    rw [← add_assoc]
    exact add_mem_add_iff hKadd hk
  calc K.card * ∑ d ∈ D, ((S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S) + K).card
      ≤ K.card * ∑ d ∈ D, (A.filter fun a => a + d ∈ A).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun d _ => card_le_card (plane_add_subset d f))
    _ = ∑ d ∈ D, ∑ k ∈ K, (A.filter fun a => a + (d + k) ∈ A).card := by
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_congr rfl fun k hk => hinv d k hk, sum_const, smul_eq_mul]
    _ = ∑ x ∈ (D ×ˢ K).image (fun p : V × V => p.1 + p.2),
          (A.filter fun a => a + x ∈ A).card := by
        rw [sum_image (injOn_add_of_transversal hKadd htr), sum_product]
    _ ≤ ∑ x : V, (A.filter fun a => a + x ∈ A).card := sum_le_sum_of_subset (subset_univ _)
    _ = A.card * A.card := sum_card_filter_add_mem A

omit [Module (ZMod 2) V] in
/-- The coset count is implied by the point count: `|P + K| ≤ |P| |K|`. -/
theorem sum_coset_count_le [DecidableEq V] {ι : Type} {K : Finset V} (B : Finset ι)
    (P : ι → Finset V) :
    ∑ b ∈ B, (4 * K.card + (P b + K).card) ≤ (∑ b ∈ B, (4 + (P b).card)) * K.card := by
  rw [sum_mul]
  exact sum_le_sum fun b _ => by rw [add_mul]; exact Nat.add_le_add le_rfl card_add_le

/-- One step of the coset choice read in `V / K`: directions `d b` with cosets `y b` (`b ∈ B`), a
new direction `e` and `∑_{b ∈ B} (4 |K| + |P(e, d b) + K|) < |V|` give `z` with
`z + y b ∉ K + {0, e, d b, e + d b}` and `(z + y b + K) ∩ P(e, d b) = ∅` for every `b ∈ B`. -/
theorem exists_coset_of_coset_count [Fintype V] [DecidableEq V] {ι : Type} {S K : Finset V}
    {B : Finset ι} {d y : ι → V} {e : V}
    (h : ∑ b ∈ B, (4 * K.card +
      ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card) <
        Fintype.card V) :
    ∃ z : V, ∀ b ∈ B, (z + y b ∉ K ∧ z + y b + e ∉ K ∧ z + y b + d b ∉ K ∧
      z + y b + e + d b ∉ K) ∧ ∀ w ∈ K, ¬ (w + (z + y b) ∈ S ∧ w + (z + y b) + e ∈ S ∧
        w + (z + y b) + d b ∈ S ∧ w + (z + y b) + e + d b ∈ S) := by
  set F := B.biUnion fun b => ((({0, e, d b, e + d b} : Finset V) ∪
    S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).image
      fun x => x + y b with hF
  have hQc : ∀ b, ((({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card ≤
      4 * K.card +
        ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card := by
    intro b
    rw [union_add]
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_add_le.trans (Nat.mul_le_mul_right _ card_le_four)
  have hFc : F.card ≤ ∑ b ∈ B, (4 * K.card +
      ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card) := by
    rw [hF]
    exact card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le.trans (hQc b))
  obtain ⟨z, -, hzF⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ]; exact hFc.trans_lt h : F.card < (univ : Finset V).card)
  have hin : ∀ b ∈ B, ∀ q ∈ (({0, e, d b, e + d b} : Finset V) ∪
      S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S), ∀ k ∈ K,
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

/-- The coset choice for a sequence of directions read in `V / K`:
`∑_{b < a} (4 |K| + |P(d a, d b) + K|) < |V|` for every `a < r` gives cosets `y` with the
conditions of `card_mul_card_le_cm_of_directions` for every pair `b < a < r`. -/
theorem exists_cosets_of_coset_count [Fintype V] [DecidableEq V] {S K : Finset V} {d : ℕ → V}
    {r : ℕ} (hcount : ∀ a < r, ∑ b ∈ range a, (4 * K.card +
      ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S) + K).card) <
        Fintype.card V) :
    ∃ y : ℕ → V, ∀ a < r, ∀ b < a, (y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K) ∧ ∀ w ∈ K, ¬ (w + (y a + y b) ∈ S ∧
        w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
        w + (y a + y b) + d a + d b ∈ S) := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ r ih =>
    obtain ⟨y, hy⟩ := ih fun a ha => hcount a (Nat.lt_succ_of_lt ha)
    obtain ⟨z, hz⟩ := exists_coset_of_coset_count (B := range r) (d := d) (y := y) (e := d r)
      (hcount r (Nat.lt_succ_self r))
    refine ⟨fun i => if i = r then z else y i, fun a ha b hba => ?_⟩
    have hbr : b ≠ r := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with har | rfl
    · have har' : a ≠ r := by omega
      simp only [if_neg har', if_neg hbr]
      exact hy a har b hba
    · simp only [if_neg hbr]
      exact hz b (mem_range.2 hba)

/-- Directions by a coset count: `K` closed under `+`, directions `d a ∉ S ∪ K` with
`K ∩ T_(d a) = ∅` for `a < r`, and `∑_{b < a} (4 |K| + |P(d a, d b) + K|) < |V|` for every
`a < r` give `r |K| ≤ cm (capGraph S)`. -/
theorem mul_card_le_cm_of_coset_count [Fintype V] [DecidableEq V] {S K : Finset V}
    {d : ℕ → V} {r : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : ∀ a < r, d a ∉ S)
    (hdK : ∀ a < r, d a ∉ K) (hT : ∀ a < r, ∀ u ∈ K, ¬ (u ∈ S ∧ u + d a ∈ S))
    (hcount : ∀ a < r, ∑ b ∈ range a, (4 * K.card +
      ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S) + K).card) <
        Fintype.card V) :
    r * K.card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨y, hy⟩ := exists_cosets_of_coset_count hcount
  have hC : ∀ a ∈ range r, ∀ b ∈ range r, a ≠ b → (y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K) ∧ ∀ w ∈ K, ¬ (w + (y a + y b) ∈ S ∧
        w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
        w + (y a + y b) + d a + d b ∈ S) := by
    intro a ha b hb hab
    rw [mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact cosets_symm (hy b hb a h)
    · exact hy a ha b h
  have h := card_mul_card_le_cm_of_directions (I := range r) (d := d) (y := y) hKadd
    (fun a ha => hdS a (mem_range.1 ha)) (fun a ha => hdK a (mem_range.1 ha))
    (fun a ha => hT a (mem_range.1 ha)) (fun a ha b hb hab => (hC a ha b hb hab).1)
    (fun a ha b hb hab => (hC a ha b hb hab).2)
  rwa [card_range] at h

/-- One step of the least coset mass: a nonempty partial transversal `D` and directions `d b`
(`b ∈ B`) with `|T_(d b) + K|² ≤ M` give `e ∈ D` with
`|D| |K| ∑_{b ∈ B} |P(e, d b) + K| ≤ |B| M`. -/
theorem exists_direction_of_coset_mass [Finite V] [DecidableEq V] {ι : Type}
    {S K D : Finset V} {B : Finset ι} {d : ι → V} {M : ℕ}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') (hDne : D.Nonempty)
    (hM : ∀ b ∈ B, ((S.filter fun s => s + d b ∈ S) + K).card *
      ((S.filter fun s => s + d b ∈ S) + K).card ≤ M) :
    ∃ e ∈ D, D.card * K.card * ∑ b ∈ B,
      ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card ≤
        B.card * M := by
  obtain ⟨e, heD, hemin⟩ := exists_min_image D (fun e => ∑ b ∈ B,
    ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card) hDne
  refine ⟨e, heD, ?_⟩
  calc D.card * K.card * ∑ b ∈ B,
        ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card
      = K.card * ∑ _e' ∈ D, ∑ b ∈ B,
          ((S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S) + K).card := by
        rw [sum_const, smul_eq_mul]
        ring
    _ ≤ K.card * ∑ e' ∈ D, ∑ b ∈ B,
          ((S.filter fun w => w + e' ∈ S ∧ w + d b ∈ S ∧ w + e' + d b ∈ S) + K).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun e' he' => hemin e' he')
    _ = ∑ b ∈ B, K.card * ∑ e' ∈ D,
          ((S.filter fun w => w + e' ∈ S ∧ w + d b ∈ S ∧ w + e' + d b ∈ S) + K).card := by
        rw [sum_comm, mul_sum]
    _ ≤ ∑ _b ∈ B, M := sum_le_sum fun b hb =>
        (card_mul_sum_card_plane_add_le hKadd htr (d b)).trans (hM b hb)
    _ = B.card * M := by rw [sum_const, smul_eq_mul]

/-- The least-coset-mass sequence: a nonempty partial transversal `D` with `|T_e + K|² ≤ M` on
`D` carries, for every `r`, a sequence `d` with `d a ∈ D` and
`|D| |K| ∑_{b < a} |P(d a, d b) + K| ≤ a M` for every `a < r`. -/
theorem exists_directions_of_coset_mass [Finite V] [DecidableEq V] {S K D : Finset V} {M : ℕ}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e') (hDne : D.Nonempty)
    (hM : ∀ e ∈ D, ((S.filter fun s => s + e ∈ S) + K).card *
      ((S.filter fun s => s + e ∈ S) + K).card ≤ M) (r : ℕ) :
    ∃ d : ℕ → V, ∀ a < r, d a ∈ D ∧ D.card * K.card * ∑ b ∈ range a,
      ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S) + K).card ≤ a * M := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ r ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, heD, he⟩ := exists_direction_of_coset_mass (B := range r) (d := d) (M := M)
      hKadd htr hDne (fun b hb => hM (d b) (hd b (mem_range.1 hb)).1)
    obtain ⟨d', hagree, hr⟩ : ∃ d' : ℕ → V, (∀ i < r, d' i = d i) ∧ d' r = e :=
      ⟨fun i => if i = r then e else d i, fun i hi => if_neg (by omega), if_pos rfl⟩
    have hsum : ∀ a ≤ r, ∀ x : V, ∑ b ∈ range a,
        ((S.filter fun w => w + x ∈ S ∧ w + d' b ∈ S ∧ w + x + d' b ∈ S) + K).card =
        ∑ b ∈ range a,
          ((S.filter fun w => w + x ∈ S ∧ w + d b ∈ S ∧ w + x + d b ∈ S) + K).card := by
      intro a ha x
      refine sum_congr rfl fun b hb => ?_
      rw [hagree b (by rw [mem_range] at hb; omega)]
    refine ⟨d', fun a ha => ?_⟩
    by_cases har : a < r
    · rw [hagree a har, hsum a har.le (d a)]
      exact hd a har
    · have har' : a = r := by omega
      rw [har', hr, hsum r le_rfl e]
      rw [card_range] at he
      exact ⟨heD, he⟩

/-- The coset-mass law on one subgroup: `K` closed under `+`, a nonempty partial
transversal `D ⊆ D_K` with `|T_e + K|² ≤ M` on `D`, and
`(r - 1)(4 |D| |K|² + M) < |D| |K| |V|` give `r |K| ≤ cm (capGraph S)`. -/
theorem mul_card_le_cm_of_coset_mass [Fintype V] [DecidableEq V] {S K D : Finset V} {M r : ℕ}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e')
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hM : ∀ e ∈ D, ((S.filter fun s => s + e ∈ S) + K).card *
      ((S.filter fun s => s + e ∈ S) + K).card ≤ M)
    (hcount : (r - 1) * (4 * D.card * K.card * K.card + M) <
      D.card * K.card * Fintype.card V) :
    r * K.card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨d, hd⟩ := exists_directions_of_coset_mass hKadd htr hDne hM r
  refine mul_card_le_cm_of_coset_count hKadd (fun a ha => (hD _ (hd a ha).1).1)
    (fun a ha => (hD _ (hd a ha).1).2.1) (fun a ha => (hD _ (hd a ha).1).2.2) fun a ha => ?_
  have hg := (hd a ha).2
  have har : a ≤ r - 1 := by omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  generalize (∑ b ∈ range a, ((S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧
    w + d a + d b ∈ S) + K).card) = Q at hg ⊢
  have h0 := Nat.mul_le_mul_right (4 * D.card * K.card * K.card + M) har
  have h1 : D.card * K.card * (a * (4 * K.card) + Q) ≤
      (r - 1) * (4 * D.card * K.card * K.card + M) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hcount)

/-- The coset-mass law at the scale of the bound with constant four: `|V| = 8 r |K|` and
`|T_e + K|² ≤ 4 |D| |K|²` on a nonempty partial transversal `D ⊆ D_K` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_coset_mass_le_four [Fintype V] [DecidableEq V]
    {S K D : Finset V} {r : ℕ} (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hDne : D.Nonempty) (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e')
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hmass : ∀ e ∈ D, ((S.filter fun s => s + e ∈ S) + K).card *
      ((S.filter fun s => s + e ∈ S) + K).card ≤ 4 * D.card * K.card * K.card)
    (hV : Fintype.card V = 8 * r * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have hDK : 0 < D.card * K.card * K.card :=
    Nat.mul_pos (Nat.mul_pos (card_pos.2 hDne) hKpos) hKpos
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hV
      omega
    · omega⟩
  have h := mul_card_le_cm_of_coset_mass (r := q + 1) hKadd hDne htr hD hmass (by
    rw [hV, Nat.add_sub_cancel]
    nlinarith)
  rw [hV]
  nlinarith

/-- The aligned form: `|V| = 8 r |K|` and every `T_e` (`e ∈ D`) inside `X_e + K` with
`|X_e|² ≤ 4 |D|` (`T_e` meets at most `2 √|D|` cosets of `K`) give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_aligned [Fintype V] [DecidableEq V]
    {S K D : Finset V} {r : ℕ} (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hDne : D.Nonempty) (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e')
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hal : ∀ e ∈ D, ∃ X : Finset V,
      (S.filter fun s => s + e ∈ S) ⊆ X + K ∧ X.card * X.card ≤ 4 * D.card)
    (hV : Fintype.card V = 8 * r * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  refine card_le_eight_mul_cm_of_coset_mass_le_four hK0 hKadd hDne htr hD (fun e he => ?_) hV
  obtain ⟨X, hX, hXc⟩ := hal e he
  have hsub : (S.filter fun s => s + e ∈ S) + K ⊆ X + K := by
    intro x hx
    obtain ⟨t, ht, u, hu, rfl⟩ := mem_add.1 hx
    exact add_mem_add_of_mem hKadd (hX ht) hu
  have hc : ((S.filter fun s => s + e ∈ S) + K).card ≤ X.card * K.card :=
    (card_le_card hsub).trans card_add_le
  calc ((S.filter fun s => s + e ∈ S) + K).card * ((S.filter fun s => s + e ∈ S) + K).card
      ≤ (X.card * K.card) * (X.card * K.card) := Nat.mul_le_mul hc hc
    _ = X.card * X.card * K.card * K.card := by ring
    _ ≤ 4 * D.card * K.card * K.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hXc)

/-- The cosets met by `T_d` on the class: with complete sections of index at most four,
`m ≤ 16 |K|`, `d ∉ S ∪ K` and `K ∩ T_d = ∅`, every coset of `K` off `K ∪ (K + d)` meets
`T_d`, so `|V| ≤ 2 |K| + |T_d + K|`. -/
theorem card_le_two_mul_add_card_add_of_section [Fintype V] [DecidableEq V] {S K : Finset V}
    {m : ℕ} {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hK : m ≤ 16 * K.card)
    (hdS : d ∉ S) (hdK : d ∉ K) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) :
    Fintype.card V ≤ 2 * K.card + ((S.filter fun s => s + d ∈ S) + K).card := by
  have hcov : (univ : Finset V) ⊆ (K ∪ K.image (fun u => u + d)) ∪
      ((S.filter fun s => s + d ∈ S) + K) := by
    intro y _
    by_contra hy
    rw [mem_union, not_or] at hy
    obtain ⟨hyW, hyA⟩ := hy
    have hyT : ∀ u ∈ K, u + y ∉ S.filter fun s => s + d ∈ S := by
      intro u hu h
      apply hyA
      have h' := add_mem_add h hu
      rwa [add_right_comm, add_self_zmod_two, zero_add] at h'
    have hyK : y ∉ K := fun h => hyW (mem_union_left _ h)
    have hdisj : Disjoint K (K.image fun u => u + y) := by
      refine disjoint_left.2 fun w hwK hwI => hyK ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hwI
      have h := hKadd u hu _ hwK
      rwa [← add_assoc, add_self_zmod_two, zero_add] at h
    have hcard : (K ∪ K.image fun u => u + y).card = 2 * K.card := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective y)]
      ring
    have hdU : d ∉ K ∪ K.image (fun u => u + y) := by
      rw [mem_union_image_add_iff]
      rintro (h | h)
      · exact hdK h
      · exact hyW (mem_union_right _ (mem_image.2 ⟨d + y, h, by
          rw [add_comm d y, add_assoc, add_self_zmod_two, add_zero]⟩))
    obtain ⟨a, ha, haU, had⟩ := exists_mem_inter_of_section hsec (mem_union_left _ hK0)
      (add_mem_union_image_add hKadd) (by rw [hcard]; omega) hdU hdS
    rcases mem_union_image_add_iff.1 haU with h | h
    · exact hT a h ⟨ha, had⟩
    · have e : a + y + y = a := by rw [add_assoc, add_self_zmod_two, add_zero]
      exact hyT (a + y) h (mem_filter.2 ⟨by rw [e]; exact ha, by rw [e]; exact had⟩)
  have h1 := card_le_card hcov
  rw [card_univ] at h1
  have h2 := card_union_le (K ∪ K.image fun u => u + d) ((S.filter fun s => s + d ∈ S) + K)
  have h3 := card_union_le K (K.image fun u => u + d)
  have h4 : (K.image fun u => u + d).card ≤ K.card := card_image_le
  omega

/-- On the class at index sixteen the coset-mass premise fails: with complete sections of index at
most four and `|V| = 16 |K|`, every nonempty partial transversal `D ⊆ D_K`, every `r` with
`|V| ≤ 8 r |K|` and every `M ≥ |T_e + K|²` on `D` have
`|D| |K| |V| ≤ (r - 1)(4 |D| |K|² + M)`. -/
theorem coset_mass_fails_of_index_sixteen [Fintype V] [DecidableEq V] {S K D : Finset V}
    {M r : ℕ}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) →
      Fintype.card V ≤ 4 * H.card → ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hK16 : Fintype.card V = 16 * K.card) (hDne : D.Nonempty)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e')
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hM : ∀ e ∈ D, ((S.filter fun s => s + e ∈ S) + K).card *
      ((S.filter fun s => s + e ∈ S) + K).card ≤ M)
    (hr : Fintype.card V ≤ 8 * (r * K.card)) :
    D.card * K.card * Fintype.card V ≤ (r - 1) * (4 * D.card * K.card * K.card + M) := by
  obtain ⟨e, he⟩ := hDne
  obtain ⟨heS, heK, heT⟩ := hD e he
  have h14 := card_le_two_mul_add_card_add_of_section hsec hK0 hKadd hK16.le heS heK heT
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have hA : 14 * K.card ≤ ((S.filter fun s => s + e ∈ S) + K).card := by omega
  have hM196 : 196 * (K.card * K.card) ≤ M := by
    have h1 := Nat.mul_le_mul hA hA
    have h2 := hM e he
    nlinarith
  have hDc := card_mul_card_le_of_transversal hKadd htr
  rw [hK16] at hDc
  have hD16 : D.card ≤ 16 := Nat.le_of_mul_le_mul_right hDc hKpos
  have hr2 : 2 ≤ r := by
    by_contra h
    have h' : r ≤ 1 := by omega
    have := Nat.mul_le_mul_right K.card h'
    omega
  have hr1 : 1 ≤ r - 1 := by omega
  have step1 : 4 * D.card * K.card * K.card + M ≤ (r - 1) * (4 * D.card * K.card * K.card + M) := by
    have := Nat.mul_le_mul_right (4 * D.card * K.card * K.card + M) hr1
    rwa [one_mul] at this
  have step2 : D.card * K.card * Fintype.card V ≤ 4 * D.card * K.card * K.card + M := by
    rw [hK16]
    nlinarith [Nat.mul_le_mul_right (K.card * K.card) hD16]
  exact step2.trans step1

/-- A set with `8 cm < |V|` fails the coset-mass law on every subgroup: for every `K` closed under
`+`, every nonempty partial transversal `D ⊆ D_K` and every `r` with
`|V| ≤ 8 r |K|`, some `e ∈ D` has `|D| |K| |V| ≤ (r - 1)(4 |D| |K|² + |T_e + K|²)`. -/
theorem exists_coset_mass_of_lt [Fintype V] [DecidableEq V] {S K D : Finset V} {r : ℕ}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hDne : D.Nonempty)
    (htr : ∀ e ∈ D, ∀ e' ∈ D, e + e' ∈ K → e = e')
    (hD : ∀ e ∈ D, e ∉ S ∧ e ∉ K ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S))
    (hr : Fintype.card V ≤ 8 * (r * K.card)) :
    ∃ e ∈ D, D.card * K.card * Fintype.card V ≤ (r - 1) * (4 * D.card * K.card * K.card +
      ((S.filter fun s => s + e ∈ S) + K).card * ((S.filter fun s => s + e ∈ S) + K).card) := by
  obtain ⟨e, heD, hemax⟩ := exists_max_image D (fun e =>
    ((S.filter fun s => s + e ∈ S) + K).card * ((S.filter fun s => s + e ∈ S) + K).card) hDne
  refine ⟨e, heD, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have h := mul_card_le_cm_of_coset_mass hKadd hDne htr hD hemax hcon
  omega

/-- The bound for every cap and every `n ≥ 3` follows from the bound on the complete caps of the
section class in dimensions `n ≥ 18` that fail the plane-mass law and the coset-mass law on every
subgroup and Markov's test on every threshold. -/
theorem capBound_of_coset_admission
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
      (∀ β, 1 ≤ β →
        4 * (β + 1) * 2 ^ n < (β + 1) * (β * β + 4 * S.card + 4) + 4 * (S.card * S.card)) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  refine capBound_of_admission ?_
  intro n hn W _ _ _ _ hW S h1 h2 h3 h4 h5 h6 h7
  by_contra hcon
  rw [not_le] at hcon
  have hb := hsec n hn W hW S h1 h2 h3 h4 h5 h6
    (fun K D r hKadd hDne htr hD hr => by
      rw [← hW] at hr ⊢
      exact exists_coset_mass_of_lt (by rw [hW]; exact hcon) hKadd hDne htr hD hr) h7
  omega

end HadwigerAndPlane
