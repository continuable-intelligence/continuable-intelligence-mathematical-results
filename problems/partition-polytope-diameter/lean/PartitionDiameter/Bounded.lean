import PartitionDiameter.Group

/-!
# A bounded number of clusters

`⌈4κ/3⌉ + c(n)` exchanges for all pairs of partitions into `n` clusters.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

theorem Within.shape_eq {α β : Type*} [Fintype α] [DecidableEq β] {p q : α → β} {t : ℕ}
    (h : Within p q t) : shape q = shape p := by
  obtain ⟨w, -⟩ := h
  induction w with
  | nil => rfl
  | cons hadj w ih =>
    obtain ⟨τ, -, -, rfl⟩ := hadj
    exact ih.trans (shape_comp_perm _ τ)

section Model

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Perm V}

/-- A group of identical layers, indexed by any type of the right size. -/
theorem Frame.layers (D : Frame F) [Nonempty V] {Λ : Type*} [Fintype Λ]
    (hΛ : 2 * Fintype.card Λ = 3 * 2 ^ Fintype.card V) :
    Within (Prod.snd : Λ × V → V) (fun z => F z.2) (2 * 2 ^ Fintype.card V) := by
  classical
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  let X₀ := {y : V → Bool // y v₀ = true}
  let cmp : (V → Bool) → (V → Bool) := fun y v => !y v
  have cmp_cmp : ∀ y, cmp (cmp y) = y := fun y => by funext v; simp [cmp]
  have hX₀ : 2 * Fintype.card X₀ = 2 ^ Fintype.card V := by
    have h1 := Fintype.card_subtype_compl fun y : V → Bool => y v₀ = true
    have h2 : Fintype.card {y : V → Bool // ¬ y v₀ = true} = Fintype.card X₀ := by
      refine Fintype.card_congr ⟨fun y => ⟨cmp y.1, ?_⟩, fun y => ⟨cmp y.1, ?_⟩, fun y => ?_,
        fun y => ?_⟩
      · simpa [cmp] using y.2
      · simpa [cmp] using y.2
      · exact Subtype.ext (cmp_cmp _)
      · exact Subtype.ext (cmp_cmp _)
    have h3 : Fintype.card X₀ ≤ Fintype.card (V → Bool) := Fintype.card_subtype_le _
    have h4 : Fintype.card (V → Bool) = 2 ^ Fintype.card V := by simp
    change Fintype.card {y : V → Bool // ¬ y v₀ = true} = _ - Fintype.card X₀ at h1
    omega
  let e : (V → Bool) ⊕ X₀ ≃ Λ := Fintype.equivOfCardEq (by
    have h4 : Fintype.card (V → Bool) = 2 ^ Fintype.card V := by simp
    rw [Fintype.card_sum]
    omega)
  let N : (V → Bool) → X₀ := fun y => if h : y v₀ = true then ⟨y, h⟩ else ⟨cmp y, by
    simpa [cmp] using h⟩
  have hN1 : ∀ y : X₀, N y.1 = y := fun y => dif_pos y.2
  have hN2 : ∀ y : X₀, N (cmp y.1) = y := fun y => by
    have : ¬ cmp y.1 v₀ = true := by simp [cmp, y.2]
    refine (dif_neg this).trans (Subtype.ext (cmp_cmp _))
  have hN3 : ∀ y, y = (N y).1 ∨ y = cmp (N y).1 := fun y => by
    by_cases h : y v₀ = true
    · left; change y = (dite _ _ _ : X₀).1; rw [dif_pos h]
    · right; change y = cmp (dite _ _ _ : X₀).1; rw [dif_neg h]; exact (cmp_cmp y).symm
  have hor : ∀ y v, D.Orig y v ↔ ¬ D.Orig (cmp y) v := fun y v => by
    simp only [Frame.Orig, cmp]
    cases y (D.root v) <;> cases decide (D.root v = v) <;> simp
  let ψ : D.Item → Λ × V := Sum.elim (fun z => (e (Sum.inl z.1), z.2))
    fun z => (e (Sum.inr (N z.1.1)), z.1.2)
  have hψ : Function.Injective ψ := by
    rintro (⟨x, v⟩ | ⟨⟨y, v⟩, h⟩) (⟨x', v'⟩ | ⟨⟨y', v'⟩, h'⟩) heq
    · have h1 := e.injective (congrArg Prod.fst heq)
      have h2 : v = v' := congrArg Prod.snd heq
      have h3 : x = x' := Sum.inl.inj h1
      rw [h3, h2]
    · exact absurd (e.injective (congrArg Prod.fst heq)) (by simp)
    · exact absurd (e.injective (congrArg Prod.fst heq)) (by simp)
    · have h1 : N y = N y' := Sum.inr.inj (e.injective (congrArg Prod.fst heq))
      obtain rfl : v = v' := congrArg Prod.snd heq
      have h2 : y = y' := by
        have a1 := hN3 y
        have a2 := hN3 y'
        rw [← h1] at a2
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
        · rw [a1, a2]
        · exact absurd (a2 ▸ h') ((hor _ _).1 (a1 ▸ h))
        · exact absurd (a1 ▸ h) ((hor _ _).1 (a2 ▸ h'))
        · rw [a1, a2]
      subst h2
      rfl
  have hsurj : ∀ z : Λ × V, ∃ i, ψ i = z := by
    rintro ⟨l, v⟩
    obtain ⟨l, rfl⟩ := e.surjective l
    rcases l with x | y
    · exact ⟨Sum.inl (x, v), rfl⟩
    · by_cases h : D.Orig y.1 v
      · exact ⟨Sum.inr ⟨(y.1, v), h⟩, by simp [ψ, hN1]⟩
      · exact ⟨Sum.inr ⟨(cmp y.1, v), by by_contra hc; exact h ((hor _ _).2 hc)⟩, by
          simp [ψ, hN2]⟩
  have key := Within.extend (ι := ψ) hψ (Prod.snd : Λ × V → V)
    (f := Sum.elim (fun z => F z.2) (fun z => F z.1.2)) (t := 2 * 2 ^ Fintype.card V) (by
      have h : (Prod.snd : Λ × V → V) ∘ ψ =
          Sum.elim (fun z => z.2) (fun z => z.1.2) := by
        funext z; rcases z with z | z <;> rfl
      rw [h]
      exact D.group)
  convert key using 1
  funext z
  obtain ⟨i, rfl⟩ := hsurj z
  rw [upd_apply hψ]
  rcases i with i | i <;> rfl

/-- For every permutation without fixed points there is a size `s` such that `s` identical layers
take at most `4s/3` exchanges. -/
theorem exists_groupSize (hF : ∀ v, F v ≠ v) : ∃ s t : ℕ, 0 < s ∧ s ≤ 3 * 2 ^ Fintype.card V ∧
    3 * t ≤ 4 * s ∧ ∀ (Λ : Type) [Fintype Λ], Fintype.card Λ = s →
      Within (Prod.snd : Λ × V → V) (fun z => F z.2) t := by
  classical
  obtain ⟨A, hA⟩ := exists_isTransversal F
  by_cases hn : A.Nontrivial
  · obtain ⟨τ, hτ, hfix, -, -⟩ := hA.exists_cycle
    choose root hr1 hr2 using fun v => hA.2.1 v (hF v)
    let D : Frame F := ⟨A, root, τ, hF, hr1, hr2, hA.2.2, hτ, hfix, fun a ha => hτ.apply_ne hn ha⟩
    obtain ⟨a, -⟩ := hn.nonempty
    have hne : Nonempty V := ⟨a⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
    refine ⟨3 * 2 ^ m, 2 * 2 ^ Fintype.card V, by positivity, ?_, ?_, ?_⟩
    · rw [hm, pow_succ]; omega
    · rw [hm, pow_succ]; omega
    · intro Λ _ hΛ
      refine D.layers ?_
      rw [hΛ, hm, pow_succ]; ring
  · refine ⟨1, 1, one_pos, ?_, by norm_num, ?_⟩
    · have : 0 < 2 ^ Fintype.card V := by positivity
      omega
    · intro Λ _ hΛ
      obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.1 hΛ
      have hc := isCycleOn_inv_mul (τ := 1) hA.1
        (isCycleOn_one.2 (Set.not_nontrivial_iff.1 hn)) (fun _ _ => rfl) hA.2.1 hA.2.2
      rw [inv_one, one_mul] at hc
      refine Within.step hc (fun v => (l, v)) (fun _ _ => rfl) (fun _ _ => rfl) ?_
      rintro ⟨l', v⟩ h
      rw [hl l'] at h
      exact absurd rfl (h v (hF v))

end Model

variable {α β : Type*} [Fintype α] [DecidableEq β] [Fintype β]

/-- All pairs of partitions into a bounded number of clusters. -/
theorem exists_within_bounded : ∀ (κ : ℕ) (p p' : α → β), shape p = shape p' →
    (∀ v, outDegree p p' v ≤ κ) → ∃ t, Within p p' t ∧
      3 * t ≤ 4 * κ + (Fintype.card β).factorial * (3 * 2 ^ Fintype.card β) + 2 := by
  classical
  intro κ
  induction κ using Nat.strong_induction_on with
  | _ κ ih =>
  intro p p' hs hκ
  by_cases hsmall : κ ≤ (Fintype.card β).factorial * (3 * 2 ^ Fintype.card β)
  · obtain ⟨w, hw⟩ := exists_walk_threeHalves κ p p' hs hκ
    exact ⟨w.length, ⟨w, le_rfl⟩, by omega⟩
  by_cases hα : Nonempty α
  swap
  · obtain rfl : p = p' := funext fun j => absurd ⟨j⟩ hα
    exact ⟨0, Within.refl _ _, by omega⟩
  obtain ⟨F, it, q, h1, h2, h3, h4, -, h6⟩ := exists_layerPerms κ 0 p p' hs (by simpa using hκ)
  rw [eq_of_outDegree_le_zero h6] at h4
  obtain ⟨F₀, hF₀⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := 3 * 2 ^ Fintype.card β) F
    (by rw [Fintype.card_perm, Fintype.card_fin]; omega)
  let V := {v // F₀ v ≠ v}
  have hmv : ∀ v, F₀ (F₀ v) ≠ F₀ v ↔ F₀ v ≠ v := fun v =>
    not_congr ⟨fun h => F₀.injective h, fun h => congrArg F₀ h⟩
  let F' : Perm V := F₀.subtypePerm hmv
  obtain ⟨s, t, hs0, hs1, hst, hgroup⟩ := exists_groupSize (F := F') fun v h =>
    v.2 (congrArg Subtype.val h)
  have hcard : Fintype.card V ≤ Fintype.card β := Fintype.card_subtype_le _
  have hs2 : s ≤ #{l | F l = F₀} := by
    refine le_trans (hs1.trans (Nat.mul_le_mul_left 3 ?_)) hF₀
    exact Nat.pow_le_pow_right (by norm_num) hcard
  obtain ⟨S, hS, hSs⟩ := Finset.exists_subset_card_eq hs2
  have hSF : ∀ l ∈ S, F l = F₀ := fun l hl => (Finset.mem_filter.1 (hS hl)).2
  have hsκ : s ≤ κ := by
    rw [← hSs]
    exact (Finset.card_le_univ S).trans (Fintype.card_fin κ).le
  let ι : S × V → α := fun z => it z.1 z.2
  have hmoved : ∀ z : S × V, F z.1 z.2 ≠ z.2 := fun z => by
    rw [hSF _ z.1.2]; exact z.2.2
  have hι1 : ∀ z, p (ι z) = z.2 := fun z => (h1 _ _ (hmoved z)).1
  have hι2 : ∀ z, p' (ι z) = F₀ z.2 := fun z =>
    (h1 _ _ (hmoved z)).2.trans (by rw [hSF _ z.1.2])
  have hι : Function.Injective ι := by
    intro z z' h
    have e1 : z.2 = z'.2 := Subtype.ext (by rw [← hι1, ← hι1, h])
    have e2 := h2 _ _ _ _ (hmoved z) (hmoved z') h
    exact Prod.ext (Subtype.ext e2) e1
  have hw := Within.extend hι p (f := fun z => F₀ z.2) (t := t) (by
    have h := Within.comp_injective (c := (Subtype.val : V → β)) Subtype.val_injective
      (hgroup S (by rw [Fintype.card_coe, hSs]))
    have e1 : (Subtype.val : V → β) ∘ (Prod.snd : S × V → V) = p ∘ ι :=
      funext fun z => (hι1 z).symm
    rw [e1] at h
    exact h)
  obtain ⟨t', hw', ht'⟩ := ih (κ - s) (by omega) (upd p ι fun z => F₀ z.2) p'
    (hw.shape_eq.trans hs) (fun v => by
      have hsub : ({j | upd p ι (fun z => F₀ z.2) j = v ∧ p' j ≠ v} : Finset α) ⊆
          (univ \ S).image fun l => it l v := by
        intro j hj
        obtain ⟨-, j1, j2⟩ := Finset.mem_filter.1 hj
        have hjι : ¬ ∃ z, ι z = j := by
          rintro ⟨z, rfl⟩
          rw [upd_apply hι] at j1
          exact j2 ((hι2 z).trans j1)
        rw [upd_of_not _ hjι] at j1
        have : ∃ l w, F l w ≠ w ∧ it l w = j := by
          by_contra hc
          push Not at hc
          exact j2 ((h4 j hc).trans j1)
        obtain ⟨l, w, hlw, rfl⟩ := this
        have hwv : w = v := (h1 l w hlw).1.symm.trans j1
        subst hwv
        refine Finset.mem_image.2 ⟨l, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hl => ?_⟩, rfl⟩
        exact hjι ⟨(⟨l, hl⟩, ⟨w, by rw [← hSF l hl]; exact hlw⟩), rfl⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hSs, Finset.card_univ,
        Fintype.card_fin])
  exact ⟨t + t', hw.trans hw', by omega⟩

end PartitionPolytope
