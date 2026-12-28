import HadwigerAndPlane.CapCosetSumset

set_option autoImplicit false

/-!
# One subgroup of index 32: the avoided directions over all its cosets

For `S : Finset V` in a finite ZMod 2-module `V`, `T_e = {a ∈ S | a + e ∈ S}` and a subgroup `P`
(a finset with `0`, closed under `+`), write `g(P)` for the number of directions `e ∉ P` with
`e ∉ S` and no point of `T_e` in `P`, `A = P ∩ S` and `S' = S \ P`; `M` bounds `T_e + T_e` on outer
directions (`e ≠ 0`, `e ∉ S`).

* `card_le_eight_mul_cm_of_avoid_count`: at index `32`, `93 M < g(P)` gives `|V| ≤ 8 cm`.
* `card_compl_le_avoid_add_sumset`: the complement of `P` lies in `G ∪ S' ∪ (A + S')`.
* `card_avoid_add_card_add_eq`: on a cap, `g(P) + |S'| + |A + S'|` is the number of points off `P`.
* `card_le_eight_mul_cm_of_sumset_total`: `|S'| + |A + S'| + 93 M < 31 |P|` gives `|V| ≤ 8 cm`.
* `thirty_one_mul_card_le_add_card_add_of_cm_lt`: if `8 cm < |V|`, every subgroup of index `32`
  has `31 |P| ≤ |S'| + |A + S'| + 93 M`.

No enumeration: the double count `sum_card_filter_add_mem_of_notMem` over the shifts off `P`, the
greedy choice of `exists_four_plane_free` and one cover by three sets.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section CosetAvoidCount

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- At index `32`, with `M` bounding `T_e + T_e` on outer directions, more than `93 M` directions
`e ∉ P` with `e ∉ S` and no point of `T_e` in `P` give `|V| ≤ 8 cm (capGraph S)`: summed over the
`31 |P|` shifts `δ ∉ P`, some coset `δ + P` holds more than `3 M` of them. -/
theorem card_le_eight_mul_cm_of_avoid_count [Fintype V] [DecidableEq V] {S P : Finset V}
    {M : ℕ} (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hg : 93 * M < (univ.filter fun e : V =>
      e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)).card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  set F := univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S) with hFdef
  have hFm : ∀ e ∈ F, e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S) :=
    fun e he => (mem_filter.1 he).2
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  obtain ⟨δ, -, hG⟩ : ∃ δ ∈ univ.filter (fun δ : V => δ ∉ P),
      3 * M < (F.filter fun e => e + δ ∈ P).card := by
    by_contra hno
    push Not at hno
    have hsum := sum_le_sum hno
    rw [sum_card_filter_add_mem_of_notMem hPadd, sum_const, smul_eq_mul] at hsum
    have hFF : (F.filter fun e => e ∉ P) = F := filter_true_of_mem fun e he => (hFm e he).1
    have hD : (univ.filter fun δ : V => δ ∉ P).card = 31 * P.card := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun δ => δ ∈ P)
      have hP : (univ.filter fun δ : V => δ ∈ P) = P := by
        ext δ
        simp
      rw [hP, card_univ, hV] at h
      omega
    rw [hFF, hD] at hsum
    have hlt := Nat.mul_lt_mul_of_pos_left hg hPpos
    nlinarith [hsum, hlt]
  have hGm : ∀ e ∈ F.filter (fun e => e + δ ∈ P),
      e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S) :=
    fun e he => hFm e (mem_filter.1 he).1
  obtain ⟨d, hdG, hdpl⟩ := exists_four_plane_free (S := S)
    (G := F.filter fun e => e + δ ∈ P) (M := M)
    (fun e he => hM e (fun h0 => (hGm e he).1 (by rw [h0]; exact hP0)) (hGm e he).2.1) hG
  have hdd : ∀ i, d i + d 0 ∈ P := by
    intro i
    have h' := hPadd _ (mem_filter.1 (hdG i)).2 _ (mem_filter.1 (hdG 0)).2
    have e : d i + δ + (d 0 + δ) = d i + d 0 := by
      calc d i + δ + (d 0 + δ) = d i + d 0 + (δ + δ) := by abel
        _ = d i + d 0 := by rw [add_self_zmod_two, add_zero]
    rwa [e] at h'
  exact card_le_eight_mul_cm_of_one_coset d hP0 hPadd hV (hGm _ (hdG 0)).1 hdd
    (fun i => (hGm _ (hdG i)).2.1) (fun i => (hGm _ (hdG i)).2.2) hdpl

/-- The complement of `P` is covered by the directions `e ∉ S` with no point of `T_e` in `P`,
the points of `S \ P` and the sumset `(P ∩ S) + (S \ P)`. -/
theorem card_compl_le_avoid_add_sumset [Fintype V] [DecidableEq V] {S P : Finset V}
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) :
    Pᶜ.card ≤ (univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)).card +
      (S.filter fun s => s ∉ P).card +
        ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P).card := by
  have hsub : Pᶜ ⊆
      ((univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∪
        (S.filter fun s => s ∉ P)) ∪ ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P) := by
    intro e he
    rw [mem_compl] at he
    by_cases hS : e ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hS, he⟩))
    · by_cases hu : ∃ u ∈ P, u ∈ S ∧ u + e ∈ S
      · obtain ⟨u, huP, huS, hue⟩ := hu
        refine mem_union_right _ (Finset.mem_add.2 ⟨u, mem_filter.2 ⟨huP, huS⟩, u + e,
          mem_filter.2 ⟨hue, fun h => he ?_⟩, add_add_self_left u e⟩)
        have h' := hPadd _ huP _ h
        rwa [add_add_self_left] at h'
      · refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, he, hS, ?_⟩))
        rintro u huP ⟨huS, hue⟩
        exact hu ⟨u, huP, huS, hue⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le
    ((univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∪
      (S.filter fun s => s ∉ P))
    ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P)
  have h3 := card_union_le
    (univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
    (S.filter fun s => s ∉ P)
  omega

/-- On a cap the three sets of the cover are disjoint and lie off `P`: the directions avoided
by `P`, the points of `S \ P` and `(P ∩ S) + (S \ P)` count the complement of `P` exactly. -/
theorem card_avoid_add_card_add_eq [Fintype V] [DecidableEq V] {S P : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) :
    (univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)).card +
      (S.filter fun s => s ∉ P).card +
        ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P).card = Pᶜ.card := by
  refine le_antisymm ?_ (card_compl_le_avoid_add_sumset hPadd)
  have hd1 : Disjoint
      (univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
      (S.filter fun s => s ∉ P) :=
    disjoint_left.2 fun e heF heS => (mem_filter.1 heF).2.2.1 (mem_filter.1 heS).1
  have hd2 : Disjoint
      ((univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∪
        (S.filter fun s => s ∉ P))
      ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P) := by
    refine disjoint_left.2 fun e he hadd => ?_
    obtain ⟨u, hu, s, hs, rfl⟩ := Finset.mem_add.1 hadd
    have huS := (mem_filter.1 hu).2
    have hsS := (mem_filter.1 hs).1
    rcases mem_union.1 he with heF | heS
    · exact (mem_filter.1 heF).2.2.2 u (mem_filter.1 hu).1 ⟨huS, by rwa [add_add_self_left]⟩
    · exact hcap u huS s hsS (mem_filter.1 heS).1
  have hsub : ((univ.filter fun e : V => e ∉ P ∧ e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∪
        (S.filter fun s => s ∉ P)) ∪ ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P) ⊆
      Pᶜ := by
    intro e he
    rw [mem_compl]
    rcases mem_union.1 he with he1 | hadd
    · rcases mem_union.1 he1 with heF | heS
      · exact (mem_filter.1 heF).2.1
      · exact (mem_filter.1 heS).2
    · obtain ⟨u, hu, s, hs, rfl⟩ := Finset.mem_add.1 hadd
      intro h
      have h' := hPadd _ (mem_filter.1 hu).1 _ h
      rw [add_add_self_left] at h'
      exact (mem_filter.1 hs).2 h'
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h
  exact h

/-- The sumset form summed over the cosets: a subgroup `P` of index `32` with
`|S \ P| + |(P ∩ S) + (S \ P)| + 93 M < 31 |P|`, `M` bounding `T_e + T_e` on outer directions, gives
`|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_sumset_total [Fintype V] [DecidableEq V] {S P : Finset V}
    {M : ℕ} (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hdef : (S.filter fun s => s ∉ P).card +
      ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P).card + 93 * M < 31 * P.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hcov := card_compl_le_avoid_add_sumset (S := S) hPadd
  rw [card_compl, hV] at hcov
  exact card_le_eight_mul_cm_of_avoid_count hP0 hPadd hV hM (by omega)

/-- Class law in the summed sumset form: if `8 cm (capGraph S) < |V|`, every subgroup `P` of index
`32` has `31 |P| ≤ |S \ P| + |(P ∩ S) + (S \ P)| + 93 M`, `M` on outer directions. -/
theorem thirty_one_mul_card_le_add_card_add_of_cm_lt [Fintype V] [DecidableEq V]
    {S P : Finset V} {M : ℕ}
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    31 * P.card ≤ (S.filter fun s => s ∉ P).card +
      ((P.filter fun u => u ∈ S) + S.filter fun s => s ∉ P).card + 93 * M := by
  by_contra h
  have h8 := card_le_eight_mul_cm_of_sumset_total hP0 hPadd hV hM (not_le.1 h)
  omega

end CosetAvoidCount

end HadwigerAndPlane
