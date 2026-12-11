import PartitionPolytope.Extras
import PartitionPolytope.Sanity

/-!
# Further facts used in the note

Products of many `p`-cycles, many layers, the number of 2-cycles in a largest pairing of opposite
arcs, and arithmetic of the bounds.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

/-- `lem:words`, first sentence, for `l = [σ_t, …, σ_1]`. -/
theorem reach_list {α β : Type*} (p : α → β) : ∀ l : List (Perm α),
    (∀ σ ∈ l, (σ = 1 ∨ σ.IsCycle) ∧ Balanced p σ) → Reach p l.length l.prod
  | [], _ => Reach.one p 0
  | σ :: l, h => by
    rw [List.prod_cons, List.length_cons]
    exact (reach_list p l fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)).mul
      (h σ List.mem_cons_self).1 (h σ List.mem_cons_self).2

/-- `lem:merge` (a) with the fixed items. -/
theorem isCyclic_inv_mul {α : Type*} [Finite α] {π τ : Perm α} {X : Set α}
    (hX : IsTransversal π X) (hτ : τ.IsCycleOn X) (hfix : ∀ y ∉ X, τ y = y) :
    (τ⁻¹ * π).IsCycleOn {y | π y ≠ y} ∧ ∀ y, π y = y → (τ⁻¹ * π) y = y := by
  refine ⟨isCycleOn_inv_mul hX.1 hτ hfix hX.2.1 hX.2.2, fun y hy => ?_⟩
  rw [Perm.mul_apply, hy, inv_eq_iff_eq]
  exact (hfix y fun hc => hX.1 hc hy).symm

section Pairs

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- `h(v) ≤ d(v)`: the subtraction in `maxRest` is not truncated. -/
theorem twoCycles_le_outDegree [Fintype β] (p p' : α → β) (v : β) :
    twoCycles p p' v ≤ outDegree p p' v := by
  classical
  have h : outDegree p p' v = ∑ b ∈ univ.erase v, arcCount p p' v b := by
    unfold outDegree
    rw [Finset.card_eq_sum_card_fiberwise (f := p') (t := univ.erase v)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      unfold arcCount
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Finset.ne_of_mem_erase hb⟩, h.2⟩⟩
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hj.2.2, Finset.mem_univ _⟩)
  rw [h]
  exact Finset.sum_le_sum fun b _ => min_le_left _ _

/-- A pairing of opposite arcs: an involution of the items that exchanges an arc `a → b` with an
arc `b → a`, `a ≠ b`, or fixes the item. -/
def IsPairing (p p' : α → β) (σ : Perm α) : Prop :=
  (∀ j, σ (σ j) = j) ∧ ∀ j, σ j ≠ j → p j ≠ p' j ∧ p (σ j) = p' j ∧ p' (σ j) = p j

/-- The number of 2-cycles at `v` of a pairing. -/
def pairsAt [DecidableEq α] (p : α → β) (σ : Perm α) (v : β) : ℕ := #{j | σ j ≠ j ∧ p j = v}

theorem IsPairing.pairsAt_le [DecidableEq α] [Fintype β] {p p' : α → β} {σ : Perm α}
    (h : IsPairing p p' σ) (v : β) : pairsAt p σ v ≤ twoCycles p p' v := by
  classical
  unfold pairsAt twoCycles
  rw [Finset.card_eq_sum_card_fiberwise (f := p') (t := univ.erase v)]
  · refine Finset.sum_le_sum fun b _ => le_min ?_ ?_
    · refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1.2, hj.2⟩
    · refine Finset.card_le_card_of_injOn σ (fun j hj => ?_) σ.injective.injOn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_filter] at hj ⊢
      obtain ⟨-, h1, h2⟩ := h.2 j hj.1.1
      exact ⟨h1.trans hj.2, h2.trans hj.1.2⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun hc => (h.2 j hj.1).1 (hj.2.trans hc.symm), Finset.mem_univ _⟩

theorem exists_pairing [DecidableEq α] [Fintype β] (p p' : α → β) :
    ∃ σ : Perm α, IsPairing p p' σ ∧ ∀ v, pairsAt p σ v = twoCycles p p' v := by
  classical
  have hS : ∀ a b, ∃ S ⊆ ({j | p j = a ∧ p' j = b} : Finset α),
      #S = min (arcCount p p' a b) (arcCount p p' b a) := fun a b =>
    Finset.exists_subset_card_eq (min_le_left _ _)
  choose S hSsub hScard using hS
  have hmem : ∀ {a b j}, j ∈ S a b → p j = a ∧ p' j = b := fun hj =>
    (Finset.mem_filter.1 (hSsub _ _ hj)).2
  have hcard : ∀ a b, Fintype.card (S a b) = Fintype.card (S b a) := fun a b => by
    rw [Fintype.card_coe, Fintype.card_coe, hScard, hScard, min_comm]
  let φ : ∀ a b, S a b ≃ Fin (min (arcCount p p' a b) (arcCount p p' b a)) := fun a b =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
  let e : ∀ a b, S a b ≃ S b a := fun a b =>
    (φ a b).trans ((finCongr (min_comm _ _)).trans (φ b a).symm)
  have he : ∀ a b x, e b a (e a b x) = x := fun a b x => by simp [e]
  let f : α → α := fun j => if h : p j ≠ p' j ∧ j ∈ S (p j) (p' j) then
    (e (p j) (p' j) ⟨j, h.2⟩ : α) else j
  have hf : ∀ a b, a ≠ b → ∀ x : S a b, f x = e a b x := by
    rintro a b hab ⟨j, hj⟩
    obtain ⟨rfl, rfl⟩ := hmem hj
    exact dif_pos ⟨hab, hj⟩
  have hf' : ∀ j, ¬ (p j ≠ p' j ∧ j ∈ S (p j) (p' j)) → f j = j := fun j hj => dif_neg hj
  have hff : Function.Involutive f := by
    intro j
    by_cases h : p j ≠ p' j ∧ j ∈ S (p j) (p' j)
    · have h1 := hf _ _ h.1 ⟨j, h.2⟩
      have h2 := hf _ _ h.1.symm (e _ _ ⟨j, h.2⟩)
      rw [he] at h2
      rw [← h1] at h2
      exact h2
    · rw [hf' j h, hf' j h]
  have hmv : ∀ j, f j ≠ j ↔ p j ≠ p' j ∧ j ∈ S (p j) (p' j) := by
    intro j
    refine ⟨fun h => by by_contra hc; exact h (hf' j hc), fun h hc => ?_⟩
    have h1 := hf _ _ h.1 ⟨j, h.2⟩
    have h2 := (hmem (e _ _ ⟨j, h.2⟩).2).1
    rw [← h1] at h2
    exact h.1 ((congrArg p hc).symm.trans h2)
  refine ⟨hff.toPerm f, ⟨hff, fun j hj => ?_⟩, fun v => ?_⟩
  · have h := (hmv j).1 hj
    have h1 := hf _ _ h.1 ⟨j, h.2⟩
    have h2 := hmem (e _ _ ⟨j, h.2⟩).2
    rw [← h1] at h2
    exact ⟨h.1, h2.1, h2.2⟩
  · unfold pairsAt twoCycles
    rw [Finset.card_eq_sum_card_fiberwise (f := p') (t := univ.erase v)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [← hScard v b]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h, rfl⟩, rfl⟩
        exact ((hmv j).1 h).2
      · intro hj
        obtain ⟨rfl, rfl⟩ := hmem hj
        exact ⟨⟨(hmv j).2 ⟨(Finset.ne_of_mem_erase hb).symm, hj⟩, rfl⟩, rfl⟩
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun hc => ((hmv j).1 hj.1).1 (hj.2.trans hc.symm), Finset.mem_univ _⟩

/-- `h(v)` is the number of 2-cycles at `v` in every largest pairing of opposite arcs. -/
theorem pairsAt_eq_of_largest [DecidableEq α] [Fintype β] {p p' : α → β} {σ : Perm α}
    (h : IsPairing p p' σ) (hmax : ∀ τ, IsPairing p p' τ → #{j | τ j ≠ j} ≤ #{j | σ j ≠ j})
    (v : β) : pairsAt p σ v = twoCycles p p' v := by
  classical
  obtain ⟨τ, hτ, hτv⟩ := exists_pairing p p'
  have hsum : ∀ ρ : Perm α, #{j | ρ j ≠ j} = ∑ v, pairsAt p ρ v := fun ρ => by
    rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold pairsAt
    rw [Finset.filter_filter]
  have h1 := hmax τ hτ
  rw [hsum, hsum, Finset.sum_congr rfl fun v _ => hτv v] at h1
  have h2 := (Finset.sum_eq_sum_iff_of_le fun v _ => h.pairsAt_le v).1
    (le_antisymm (Finset.sum_le_sum fun v _ => h.pairsAt_le v) h1)
  exact h2 v (Finset.mem_univ v)

/-- The paragraph after `lem:peel`: `s` rounds give `s` layers for `p` with pairwise disjoint
supports, and the remaining out-degrees are at most `κ`. -/
theorem exists_layers [Fintype β] {κ : ℕ} {p' : α → β} : ∀ (s : ℕ) (p : α → β),
    shape p = shape p' → (∀ v, outDegree p p' v ≤ κ + s) →
    ∃ l : List (Perm α), l.length = s ∧ (∀ σ ∈ l, Balanced p σ ∧ ∀ j, σ j ≠ j → p j ≠ p' j) ∧
      l.Pairwise Perm.Disjoint ∧ shape (p ∘ l.prod) = shape p' ∧
      ∀ v, outDegree (p ∘ l.prod) p' v ≤ κ
  | 0, p, hs, h => ⟨[], rfl, by simp, List.Pairwise.nil, by simpa using hs, by simpa using h⟩
  | s + 1, p, hs, h => by
    obtain ⟨π, hb, h1, h2, h3⟩ := exists_layer (κ := κ + s) hs h
    obtain ⟨l, hl, hlb, hld, hls, hlk⟩ := exists_layers (κ := κ) s (p ∘ π)
      ((shape_comp_perm p π).trans hs) h3
    have hfix : ∀ σ ∈ l, ∀ j, σ j ≠ j → π j = j := fun σ hσ j hj => by
      by_contra hc
      exact (hlb σ hσ).2 j hj (h2 j hc)
    refine ⟨π :: l, by simp [hl], ?_, List.pairwise_cons.2 ⟨fun σ hσ j => ?_, hld⟩, ?_, ?_⟩
    · intro σ hσ
      rcases List.mem_cons.1 hσ with rfl | hσ
      · exact ⟨hb, h1⟩
      · refine ⟨fun j hj k hk hjk => (hlb σ hσ).1 hj hk ?_, fun j hj => ?_⟩
        · simpa [hfix σ hσ j hj, hfix σ hσ k hk] using hjk
        · simpa [hfix σ hσ j hj] using (hlb σ hσ).2 j hj
    · by_cases hj : σ j = j
      exacts [Or.inr hj, Or.inl (hfix σ hσ j hj)]
    · simpa [List.prod_cons, Function.comp_assoc] using hls
    · simpa [List.prod_cons, Function.comp_assoc] using hlk

end Pairs

/-- A 3-cycle and a disjoint 2-cycle: `κ₁ = R = h = 1`, so the bound of `thm:rest` is `4`, while
`κ₁ + ⌈κ₂/2⌉ = 2`. -/
theorem rest_weaker : maxSize (id : Fin 5 → Fin 5) = 1 ∧
    shape (id : Fin 5 → Fin 5) = shape ![1, 2, 0, 4, 3] ∧
    maxRest (id : Fin 5 → Fin 5) ![1, 2, 0, 4, 3] = 1 ∧
    maxTwoCycles (id : Fin 5 → Fin 5) ![1, 2, 0, 4, 3] = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Where `κ₁ + ⌈κ₂/2⌉ ≤ ⌈4κ₁/3⌉`. -/
theorem source_bound_iff (a b : ℕ) :
    a + (b + 1) / 2 ≤ (4 * a + 2) / 3 ↔ (b + 1) / 2 ≤ (a + 2) / 3 := by omega

theorem source_bound (a b : ℕ) (hb : b ≤ a) (ha : a = 1 ∨ a = 2 ∨ a = 4) :
    a + (b + 1) / 2 ≤ (4 * a + 2) / 3 := by omega

/-- The exact bound of the text on copies of one permutation against `⌈4d/3⌉`. -/
theorem copies_bound (d : ℕ) : 8 * (d / 6) + (3 * (d % 6) + 1) / 2 =
    (4 * d + 2) / 3 + if d % 6 = 3 ∨ d % 6 = 5 then 1 else 0 := by
  split_ifs <;> omega

/-- The second summand is `⌈3h/2⌉`. -/
theorem ceil_three_halves (h : ℕ) : ⌈(3 * h : ℚ) / 2⌉₊ = (3 * h + 1) / 2 := by
  refine le_antisymm (Nat.ceil_le.2 ?_) ?_
  · have h1 : 3 * h ≤ 2 * ((3 * h + 1) / 2) := by omega
    have h2 : (3 * h : ℚ) ≤ 2 * (((3 * h + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast h1
    linarith
  · by_contra hc
    have h1 := Nat.le_ceil ((3 * h : ℚ) / 2)
    have h3 : 2 * ⌈(3 * h : ℚ) / 2⌉₊ + 1 ≤ 3 * h := by omega
    have h4 : (2 * (⌈(3 * h : ℚ) / 2⌉₊ : ℚ) + 1) ≤ 3 * h := by exact_mod_cast h3
    linarith

end PartitionPolytope
