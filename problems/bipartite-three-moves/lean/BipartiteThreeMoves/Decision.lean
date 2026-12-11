import BipartiteThreeMoves.Main

/-! # Correctness and declared round count of the executable decision -/

set_option autoImplicit false

namespace BipartiteThreeMoves

open Finset
open scoped symmDiff

universe u

section Settle

variable {V : Type u} [DecidableEq V]

theorem settle_fst (f : Finset V → Finset V × ℕ) (k : ℕ) (X : Finset V) :
    (settle f k X).1 = (fun Y => (f Y).1)^[k] X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    simp only [settle]
    by_cases h : (f X).1 = X
    · rw [if_pos h]
      exact (Function.iterate_fixed (f := fun Y => (f Y).1) h (k + 1)).symm
    · rw [if_neg h, Function.iterate_succ_apply]
      exact ih _

theorem settle_snd (f : Finset V → Finset V × ℕ) {c : ℕ} (hc : ∀ Y, (f Y).2 ≤ c) (k : ℕ)
    (X : Finset V) : (settle f k X).2 ≤ k * c := by
  induction k generalizing X with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := hc X
    have h2 := ih (f X).1
    simp only [settle]
    rw [Nat.succ_mul]
    split_ifs
    · exact h1.trans (Nat.le_add_left _ _)
    · change (f X).2 + (settle f k (f X).1).2 ≤ k * c + c
      omega

end Settle

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R X P Q S : Finset V} {u w : V}

omit [DecidableEq V] in
/-- An increasing operator is stable after `|V|` rounds. -/
theorem grow_fixed {g : Finset V → Finset V} (h : ∀ S, S ⊆ g S) (S : Finset V) :
    g (g^[Fintype.card V] S) = g^[Fintype.card V] S := by
  classical
  have hs : Function.Semiconj (fun T : Finset V => Tᶜ) g (fun T => (g Tᶜ)ᶜ) := by
    intro T
    simp only [compl_compl]
  have hf := iterate_fixed (f := fun T => (g Tᶜ)ᶜ)
    (fun T => by
      have := compl_subset_compl.mpr (h Tᶜ)
      rwa [compl_compl] at this) Sᶜ (Fintype.card V) (card_le_univ _)
  rw [← hs.iterate_right (Fintype.card V) S] at hf
  simp only [compl_compl] at hf
  exact compl_injective hf

theorem reachRun_fst : (reachRun G X S).1 = reach G X S := by
  unfold reachRun
  rw [settle_fst]
  set g : Finset V → Finset V := fun Y => Y ∪ X.filter fun v => ∃ y ∈ Y, G.Adj y v with hg
  have hfix := grow_fixed (g := g) (fun _ => subset_union_left) (X ∩ S)
  set F := g^[Fintype.card V] (X ∩ S) with hF
  apply Subset.antisymm
  · have : ∀ k, g^[k] (X ∩ S) ⊆ reach G X S := by
      intro k
      induction k with
      | zero =>
        intro v hv
        obtain ⟨hX, hS⟩ := mem_inter.mp hv
        exact mem_reach.mpr ⟨v, hS, Within.refl hX⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine union_subset ih fun v hv => ?_
        obtain ⟨hvX, y, hy, he⟩ := mem_filter.mp hv
        exact closed_reach.2 y (ih hy) v hvX he
    exact this _
  · have hstart : X ∩ S ⊆ F := by
      have : ∀ k, X ∩ S ⊆ g^[k] (X ∩ S) := by
        intro k
        induction k with
        | zero => exact Subset.rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans subset_union_left
      exact this _
    intro v hv
    obtain ⟨s, hs, hw⟩ := mem_reach.mp hv
    refine hw.stays (p := fun v => v ∈ F) (hstart (mem_inter.mpr ⟨hw.1, hs⟩)) ?_
    intro a b _ hb he ha
    rw [← hfix]
    exact mem_union_right _ (mem_filter.mpr ⟨hb, a, ha, he⟩)

theorem reachRun_snd : (reachRun G X S).2 ≤ Fintype.card V := by
  have := settle_snd (V := V) (fun Y => (Y ∪ X.filter fun v => ∃ y ∈ Y, G.Adj y v, 1))
    (c := 1) (fun _ => le_rfl) (Fintype.card V) (X ∩ S)
  rw [mul_one] at this
  exact this

theorem linkedRun_fst : (linkedRun G X).1 = true ↔ Linked G X := by
  simp only [linkedRun, reachRun_fst, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, h⟩
    exact linked_of_hub hx fun y hy => mem_reach_singleton.mp (h hy)
  · intro h
    obtain ⟨x, hx⟩ := (linked_iff.mp h).1
    exact ⟨x, hx, fun y hy => mem_reach_singleton.mpr (h.within hx hy)⟩

omit [DecidableEq V] in
theorem sum_bound (s : Finset V) (f : V → ℕ) {c : ℕ} (h : ∀ x, f x ≤ c) :
    ∑ x ∈ s, f x ≤ Fintype.card V * c :=
  (sum_le_card_nsmul s f c fun x _ => h x).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right c (card_le_univ s))

theorem linkedRun_snd : (linkedRun G X).2 ≤ Fintype.card V * Fintype.card V :=
  sum_bound X _ fun _ => reachRun_snd

theorem intervalRun_fst : (intervalRun G P Q).1 = true ↔ IntervalTest G P Q := by
  simp only [intervalRun, reachRun_fst, decide_eq_true_eq, IntervalTest]
  exact Iff.rfl

theorem intervalRun_snd : (intervalRun G P Q).2 ≤ Fintype.card V * (Fintype.card V *
    (Fintype.card V + Fintype.card V * Fintype.card V)) :=
  sum_bound _ _ fun _ => sum_bound _ _ fun _ =>
    Nat.add_le_add reachRun_snd (sum_bound _ _ fun _ => reachRun_snd)

theorem roofRoundRun_fst : (roofRoundRun G R P Q u w X).1 = roofRound G R P Q u w X := by
  ext v
  rw [mem_roofRound]
  simp only [roofRoundRun, reachRun_fst, mem_filter]

theorem roofRoundRun_snd : (roofRoundRun G R P Q u w X).2 ≤ 1 + 2 * Fintype.card V := by
  have h1 := reachRun_snd (G := G) (X := (P \ Q) ∪ X) (S := base P Q u w)
  have h2 := reachRun_snd (G := G) (X := (Q \ P) ∪ X) (S := {u, w})
  simp only [roofRoundRun]
  omega

theorem roofRun_fst : (roofRun G R P Q u w).1 = true ↔
    Roof G R P Q u w (roofLargest G R P Q u w) := by
  have h : (settle (roofRoundRun G R P Q u w) (Fintype.card V) (P ∪ Q)ᶜ).1 =
      roofLargest G R P Q u w := by
    rw [settle_fst]
    simp only [roofRoundRun_fst]
    rfl
  simp only [roofRun, h, reachRun_fst, linkedRun_fst, decide_eq_true_eq, Roof]

theorem roofRun_snd : (roofRun G R P Q u w).2 ≤
    Fintype.card V * (1 + 2 * Fintype.card V) + 1 + Fintype.card V +
      Fintype.card V * Fintype.card V := by
  simp only [roofRun]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (settle_snd _ (fun _ => roofRoundRun_snd) _ _) 1) reachRun_snd) linkedRun_snd

theorem upRun_fst : (upRun G P Q u X).1 = upPart G P Q u X := reachRun_fst

theorem downRun_fst : (downRun G P Q w X).1 = downPart G P Q w X := reachRun_fst

theorem zigzagRoundRun_fst : (zigzagRoundRun G R P Q u w X).1 = zigzagRound G R P Q u w X := by
  ext v
  rw [mem_zigzagRound]
  simp only [zigzagRoundRun, upRun_fst, downRun_fst, reachRun_fst, mem_union, mem_filter,
    mem_inter, mem_sdiff, core]
  by_cases h : v ∈ P <;> simp [h] <;> tauto

theorem zigzagRoundRun_snd : (zigzagRoundRun G R P Q u w X).2 ≤ 1 + 3 * Fintype.card V := by
  have h1 : (upRun G P Q u X).2 ≤ Fintype.card V := reachRun_snd
  have h2 : (downRun G P Q w X).2 ≤ Fintype.card V := reachRun_snd
  have h3 := reachRun_snd (G := G) (X := (P \ Q) ∪ X ∪
    ((Q \ P) ∩ (upRun G P Q u X).1 ∩ (downRun G P Q w X).1)) (S := base P Q u w)
  simp only [zigzagRoundRun]
  omega

theorem zigzagRun_fst : (zigzagRun G R P Q u w).1 = true ↔
    Zigzag G R P Q u w (zigzagLargest G R P Q u w) := by
  have h : (settle (zigzagRoundRun G R P Q u w) (Fintype.card V) (P ∆ Q)ᶜ).1 =
      zigzagLargest G R P Q u w := by
    rw [settle_fst]
    simp only [zigzagRoundRun_fst]
    rfl
  simp only [zigzagRun, h, upRun_fst, downRun_fst, linkedRun_fst, decide_eq_true_eq, Zigzag, core]

theorem zigzagRun_snd : (zigzagRun G R P Q u w).2 ≤
    Fintype.card V * (1 + 3 * Fintype.card V) + 2 + Fintype.card V + Fintype.card V +
      Fintype.card V * Fintype.card V := by
  simp only [zigzagRun]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (settle_snd _ (fun _ => zigzagRoundRun_snd) _ _) 2) reachRun_snd) reachRun_snd) linkedRun_snd

omit [DecidableEq V] in
theorem overAnchors_snd {f : V → V → Bool × ℕ} {c : ℕ} (h : ∀ u w, (f u w).2 ≤ c) :
    (overAnchors f).2 ≤ Fintype.card V * (Fintype.card V * c) :=
  sum_bound _ _ fun _ => sum_bound _ _ fun _ => h _ _

theorem overRoof : (overAnchors (roofRun G R P Q)).1 = true ↔ RoofTest G R P Q := by
  simp only [overAnchors, decide_eq_true_eq, roofRun_fst, RoofTest]

theorem overZigzag : (overAnchors (zigzagRun G R P Q)).1 = true ↔ ZigzagTest G R P Q := by
  simp only [overAnchors, decide_eq_true_eq, zigzagRun_fst, ZigzagTest]

theorem decideThree_fst (I J : Finset V) :
    (decideThree G R I J).1 = true ↔ Criterion G R (I ∆ R) (J ∆ R) := by
  simp only [decideThree, Bool.or_eq_true, decide_eq_true_eq, intervalRun_fst, overRoof,
    overZigzag, Criterion, or_assoc]

theorem decideThree_snd (I J : Finset V) :
    (decideThree G R I J).2 ≤ 46 * Fintype.card V ^ 4 := by
  simp only [decideThree]
  have hi := fun P Q => intervalRun_snd (G := G) (P := P) (Q := Q)
  have hr := fun R P Q => overAnchors_snd fun u w =>
    roofRun_snd (G := G) (R := R) (P := P) (Q := Q) (u := u) (w := w)
  have hz := fun R P Q => overAnchors_snd fun u w =>
    zigzagRun_snd (G := G) (R := R) (P := P) (Q := Q) (u := u) (w := w)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (hi _ _) (hi _ _)) (hr _ _ _)) (hr _ _ _)) (hr _ _ _))
    (hr _ _ _)) (hz _ _ _)) (hz _ _ _)).trans ?_
  generalize Fintype.card V = n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
  calc _ = 22 * n ^ 4 + 16 * n ^ 3 + 8 * n ^ 2 := by ring
    _ ≤ 46 * n ^ 4 := by omega

/-- The executable decision is correct, with the bound on the declared number of rounds. -/
theorem decision : StatementDecision.{u} := by
  intro V _ _ G _ R hG I J
  exact ⟨(decideThree_fst I.1 J.1).trans (main V G R hG I J).symm, decideThree_snd I.1 J.1⟩

end BipartiteThreeMoves
