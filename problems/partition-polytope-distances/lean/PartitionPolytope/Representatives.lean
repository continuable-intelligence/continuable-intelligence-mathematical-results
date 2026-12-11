import PartitionPolytope.Reach

/-!
# Distinct representatives of the cycles of few layers

The layers are balanced permutations `π i` with disjoint supports. Every nontrivial cycle of every
layer gets a representative item, with pairwise distinct clusters. A link from a cycle `B` to a
cycle `F` is a representative of `B` in the cluster that precedes, on `F`, the representative
of `F`. The main result: either some system of representatives has two links joining three layers,
or only three cycles, one per layer, meet cycles of other layers.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

variable {α β ι : Type*} [Fintype α] [DecidableEq α]

/-- The nontrivial cycles of the layers. -/
abbrev Cyc (π : ι → Perm α) : Type _ := Σ i, {c : Perm α // c ∈ (π i).cycleFactorsFinset}

variable {p : α → β} {π : ι → Perm α}

namespace Cyc

theorem isCycle (C : Cyc π) : C.2.1.IsCycle := (mem_cycleFactorsFinset_iff.1 C.2.2).1

theorem apply_eq (C : Cyc π) {y : α} (hy : y ∈ C.2.1.support) : C.2.1 y = π C.1 y :=
  (mem_cycleFactorsFinset_iff.1 C.2.2).2 y hy

theorem moved (C : Cyc π) {y : α} (hy : y ∈ C.2.1.support) : π C.1 y ≠ y := by
  rw [← C.apply_eq hy]
  exact Perm.mem_support.1 hy

theorem apply_mem (C : Cyc π) {y : α} (hy : y ∈ C.2.1.support) : C.2.1 y ∈ C.2.1.support :=
  Perm.apply_mem_support.2 hy

theorem exists_mem {i : ι} {y : α} (hy : π i y ≠ y) :
    ∃ C : Cyc π, C.1 = i ∧ y ∈ C.2.1.support := by
  refine ⟨⟨i, (π i).cycleOf y, cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hy)⟩,
    rfl, ?_⟩
  rw [Perm.mem_support, cycleOf_apply_self]
  exact hy

theorem eq_of_mem {C D : Cyc π} (h : C.1 = D.1) {y : α} (hC : y ∈ C.2.1.support)
    (hD : y ∈ D.2.1.support) : C = D := by
  obtain ⟨i, c, hc⟩ := C
  obtain ⟨j, d, hd⟩ := D
  obtain rfl : i = j := h
  have h1 : c = (π i).cycleOf y := cycle_is_cycleOf hC hc
  have h2 : d = (π i).cycleOf y := cycle_is_cycleOf hD hd
  obtain rfl : c = d := h1.trans h2.symm
  rfl

theorem eq_of_meet (hb : ∀ i, Balanced p (π i)) {C D : Cyc π} (h : C.1 = D.1) {y z : α}
    (hC : y ∈ C.2.1.support) (hD : z ∈ D.2.1.support) (hyz : p y = p z) : C = D ∧ y = z := by
  have hyz' : y = z := hb C.1 (C.moved hC) (by rw [h]; exact D.moved hD) hyz
  subst hyz'
  exact ⟨eq_of_mem h hC hD, rfl⟩

end Cyc

/-- A system of representatives in distinct clusters. -/
def IsSDR (p : α → β) (π : ι → Perm α) (r : Cyc π → α) : Prop :=
  (∀ C, r C ∈ C.2.1.support) ∧ Function.Injective fun C => p (r C)

/-- Two cycles share a cluster. -/
def Meets (p : α → β) (C D : Cyc π) : Prop :=
  ∃ a ∈ C.2.1.support, ∃ b ∈ D.2.1.support, p a = p b

theorem Meets.symm {C D : Cyc π} (h : Meets p C D) : Meets p D C := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, hab.symm⟩

/-- A link from `B` to `F`. -/
def Link (p : α → β) (r : Cyc π → α) (B F : Cyc π) : Prop :=
  ∃ y ∈ F.2.1.support, p (r B) = p y ∧ F.2.1 y = r F

theorem Link.layer_ne (hb : ∀ i, Balanced p (π i)) {r : Cyc π → α} (hr : IsSDR p π r)
    {B F : Cyc π} (h : Link p r B F) : B.1 ≠ F.1 := by
  intro hBF
  obtain ⟨y, hy, hp, hF⟩ := h
  obtain ⟨rfl, hry⟩ := Cyc.eq_of_meet hb hBF (hr.1 B) hy hp
  rw [hry] at hF
  exact Perm.mem_support.1 hy hF

theorem Link.congr {r r' : Cyc π → α} {B F : Cyc π} (h : Link p r B F) (hB : r' B = r B)
    (hF : r' F = r F) : Link p r' B F := by
  obtain ⟨y, hy, hp, hy'⟩ := h
  exact ⟨y, hy, by rw [hB, hp], by rw [hF, hy']⟩

theorem three_le_card (hlen : ∀ i y, π i y ≠ y → π i (π i y) ≠ y) (C : Cyc π) :
    3 ≤ #C.2.1.support := by
  obtain ⟨y, hy, -⟩ := C.isCycle
  have h0 : y ∈ C.2.1.support := Perm.mem_support.2 hy
  have h1 := C.apply_mem h0
  have h2 := C.apply_mem h1
  have h3 : C.2.1 (C.2.1 y) ≠ y := by
    rw [C.apply_eq h1, C.apply_eq h0]
    exact hlen _ _ (C.moved h0)
  have h4 : C.2.1 (C.2.1 y) ≠ C.2.1 y := fun h => hy (C.2.1.injective h)
  have hcard : #({y, C.2.1 y, C.2.1 (C.2.1 y)} : Finset α) = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hy.symm, h3.symm, h4.symm, rfl⟩
  rw [← hcard]
  refine Finset.card_le_card fun z hz => ?_
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [h0, h1, h2]

/-- Hall's theorem: at most `k` layers with cycles of length at least `k`. -/
theorem exists_isSDR [Fintype ι] {k : ℕ} (hk : 0 < k) (hι : Fintype.card ι ≤ k)
    (hb : ∀ i, Balanced p (π i)) (hlen : ∀ C : Cyc π, k ≤ #C.2.1.support) :
    ∃ r, IsSDR p π r := by
  classical
  have hinj : ∀ C : Cyc π, Set.InjOn p (C.2.1.support : Set α) := fun C y hy z hz h =>
    hb C.1 (C.moved hy) (C.moved hz) h
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun C : Cyc π => C.2.1.support.image p).1 (by
      intro S
      have key := Finset.card_mul_le_card_mul (s := S)
        (t := S.biUnion fun C : Cyc π => C.2.1.support.image p) (m := k) (n := k)
        (fun C v => v ∈ C.2.1.support.image p) (by
          intro C hC
          have hsub : C.2.1.support.image p ⊆ Finset.bipartiteAbove
              (fun (C : Cyc π) v => v ∈ C.2.1.support.image p)
              (S.biUnion fun C : Cyc π => C.2.1.support.image p) C := by
            intro v hv
            rw [Finset.mem_bipartiteAbove]
            exact ⟨Finset.mem_biUnion.2 ⟨C, hC, hv⟩, hv⟩
          refine le_trans ?_ (Finset.card_le_card hsub)
          rw [Finset.card_image_of_injOn (hinj C)]
          exact hlen C) (by
          intro v _
          refine le_trans ?_ hι
          rw [← Finset.card_univ]
          refine Finset.card_le_card_of_injOn (fun C => C.1) (fun _ _ => Finset.mem_univ _) ?_
          intro C hC D hD hCD
          rw [Finset.mem_coe, Finset.mem_bipartiteBelow] at hC hD
          obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 hC.2
          obtain ⟨b, hb', hbv⟩ := Finset.mem_image.1 hD.2
          exact (Cyc.eq_of_meet hb hCD ha hb' (hav.trans hbv.symm)).1)
      exact Nat.le_of_mul_le_mul_right key hk)
  choose r hr hrp using fun C => Finset.mem_image.1 (hft C)
  refine ⟨r, hr, fun C D h => hf ?_⟩
  rw [← hrp C, ← hrp D]
  exact h

/-- A representative may be moved to any cluster that carries no other representative. -/
theorem IsSDR.update [DecidableEq (Cyc π)] {r : Cyc π → α} (hr : IsSDR p π r) {F : Cyc π} {x : α}
    (hx : x ∈ F.2.1.support) (hfree : ∀ B, B ≠ F → p (r B) ≠ p x) :
    IsSDR p π (Function.update r F x) := by
  refine ⟨fun C => ?_, fun C D h => ?_⟩
  · rcases eq_or_ne C F with rfl | hC
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hC]
      exact hr.1 C
  · by_contra hne
    dsimp only at h
    rcases eq_or_ne C F with rfl | hC
    · rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at h
      exact hfree D (Ne.symm hne) h.symm
    · rcases eq_or_ne D F with rfl | hD
      · rw [Function.update_self, Function.update_of_ne hC] at h
        exact hfree C hC h
      · rw [Function.update_of_ne hC, Function.update_of_ne hD] at h
        exact hne (hr.2 h)

/-- If `F` passes through the cluster of a representative of another cycle, then `F` gets a link
by moving its own representative only. -/
theorem IsSDR.exists_link_of_occupied {r : Cyc π → α} (hr : IsSDR p π r) {F B : Cyc π}
    (hBF : B ≠ F) {y : α} (hy : y ∈ F.2.1.support) (hp : p (r B) = p y) :
    ∃ r', IsSDR p π r' ∧ (∀ C, C ≠ F → r' C = r C) ∧ ∃ B, B ≠ F ∧ Link p r' B F := by
  classical
  let Occ : α → Prop := fun z => ∃ B, B ≠ F ∧ p (r B) = p z
  obtain ⟨z, hz, hzO, hzF⟩ : ∃ z ∈ F.2.1.support, Occ z ∧ ¬ Occ (F.2.1 z) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ i : ℕ, (F.2.1 ^ i) y ∈ F.2.1.support ∧ Occ ((F.2.1 ^ i) y) := by
      intro i
      induction i with
      | zero => exact ⟨by simpa using hy, B, hBF, by simpa using hp⟩
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ⟨F.apply_mem ih.1, hcon _ ih.1 ih.2⟩
    obtain ⟨i, hi⟩ := F.isCycle.exists_pow_eq (Perm.mem_support.1 hy)
      (Perm.mem_support.1 (hr.1 F))
    obtain ⟨B', hB', hpB'⟩ := (hall i).2
    rw [hi] at hpB'
    exact hB' (hr.2 hpB')
  obtain ⟨B', hB', hpB'⟩ := hzO
  refine ⟨Function.update r F (F.2.1 z), hr.update (F.apply_mem hz) fun B'' h'' hp'' =>
    hzF ⟨B'', h'', hp''⟩, fun C hC => Function.update_of_ne hC _ _, B', hB', z, hz, ?_, ?_⟩
  · rw [Function.update_of_ne hB', hpB']
  · rw [Function.update_self]

/-- If `F` carries no representative of another cycle, then any cycle meeting `F` can be linked
to it. -/
theorem IsSDR.exists_link_of_free {r : Cyc π → α} (hr : IsSDR p π r) {F G : Cyc π} (hGF : G ≠ F)
    (hfree : ∀ B, B ≠ F → ∀ y ∈ F.2.1.support, p (r B) ≠ p y) (hm : Meets p G F)
    (hb : ∀ i, Balanced p (π i)) :
    ∃ r', IsSDR p π r' ∧ (∀ C, C ≠ F → C ≠ G → r' C = r C) ∧ Link p r' G F := by
  classical
  obtain ⟨a, ha, b, hbF, hab⟩ := hm
  have hFb := F.apply_mem hbF
  have hr1 : IsSDR p π (Function.update r F (F.2.1 b)) :=
    hr.update hFb fun B hB => hfree B hB _ hFb
  refine ⟨Function.update (Function.update r F (F.2.1 b)) G a, hr1.update ha ?_, ?_, b, hbF, ?_, ?_⟩
  · intro B hB hp
    rcases eq_or_ne B F with rfl | hBF
    · rw [Function.update_self, hab] at hp
      exact Perm.mem_support.1 hbF (hb B.1 (B.moved hFb) (B.moved hbF) hp)
    · rw [Function.update_of_ne hBF, hab] at hp
      exact hfree B hBF b hbF hp
  · intro C hCF hCG
    rw [Function.update_of_ne hCG, Function.update_of_ne hCF]
  · rw [Function.update_self, hab]
  · rw [Function.update_of_ne hGF.symm, Function.update_self]

/-- Some link into `F` exists as soon as `F` meets another cycle `G`; only the representatives of
`F` and `G` change. -/
theorem IsSDR.exists_link {r : Cyc π → α} (hr : IsSDR p π r) {F G : Cyc π} (hGF : G ≠ F)
    (hm : Meets p G F) (hb : ∀ i, Balanced p (π i)) :
    ∃ r', IsSDR p π r' ∧ (∀ C, C ≠ F → C ≠ G → r' C = r C) ∧ ∃ B, B ≠ F ∧ Link p r' B F := by
  by_cases h : ∃ B, B ≠ F ∧ ∃ y ∈ F.2.1.support, p (r B) = p y
  · obtain ⟨B, hB, y, hy, hp⟩ := h
    obtain ⟨r', h1, h2, h3⟩ := hr.exists_link_of_occupied hB hy hp
    exact ⟨r', h1, fun C hC _ => h2 C hC, h3⟩
  · push Not at h
    obtain ⟨r', h1, h2, h3⟩ := hr.exists_link_of_free hGF h hm hb
    exact ⟨r', h1, h2, G, hGF, h3⟩

/-- Two links that join three layers. -/
def Tree (p : α → β) (π : ι → Perm α) : Prop :=
  ∃ r, IsSDR p π r ∧ ∃ C D B F, Link p r C D ∧ Link p r B F ∧ F.1 ≠ C.1 ∧ F.1 ≠ D.1

theorem free_of_not_tree (ht : ¬ Tree p π) {r : Cyc π → α}
    (hr : IsSDR p π r) {C D F : Cyc π} (hCD : Link p r C D) (hFC : F.1 ≠ C.1) (hFD : F.1 ≠ D.1) :
    ∀ B, B ≠ F → ∀ y ∈ F.2.1.support, p (r B) ≠ p y := by
  intro B hB y hy hp
  obtain ⟨r', h1, h2, B', -, h3⟩ := hr.exists_link_of_occupied hB hy hp
  refine ht ⟨r', h1, C, D, B', F, hCD.congr (h2 C ?_) (h2 D ?_), h3, hFC, hFD⟩
  · rintro rfl
    exact hFC rfl
  · rintro rfl
    exact hFD rfl

theorem meets_of_not_tree (ht : ¬ Tree p π) (hb : ∀ i, Balanced p (π i)) {r : Cyc π → α}
    (hr : IsSDR p π r) {C D F G : Cyc π} (hCD : Link p r C D) (hFC : F.1 ≠ C.1) (hFD : F.1 ≠ D.1)
    (hGF : G ≠ F) (hm : Meets p G F) : G = C ∨ G = D := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨r', h1, h2, B', -, h3⟩ := hr.exists_link hGF hm hb
  refine ht ⟨r', h1, C, D, B', F, hCD.congr (h2 C ?_ (Ne.symm hcon.1))
    (h2 D ?_ (Ne.symm hcon.2)), h3, hFC, hFD⟩
  · rintro rfl
    exact hFC rfl
  · rintro rfl
    exact hFD rfl

/-- If no system of representatives joins the three layers, then at most three cycles, one per
layer, meet cycles of other layers. -/
theorem exists_triple {π : Fin 3 → Perm α} (hb : ∀ i, Balanced p (π i))
    {r₀ : Cyc π → α} (hr₀ : IsSDR p π r₀) (ht : ¬ Tree p π)
    (hmeet : ∀ i j, i ≠ j → ∃ C D : Cyc π, C.1 = i ∧ D.1 = j ∧ Meets p C D) :
    ∃ C D F : Cyc π, C.1 ≠ D.1 ∧ F.1 ≠ C.1 ∧ F.1 ≠ D.1 ∧
      ∀ G H : Cyc π, G.1 ≠ H.1 → Meets p G H → G = C ∨ G = D ∨ G = F := by
  obtain ⟨C₀, D, hC₀, hD, hCD₀⟩ := hmeet 0 1 (by decide)
  obtain ⟨r, hr, -, C, -, hCD⟩ := hr₀.exists_link (F := D) (G := C₀)
    (by rintro rfl; rw [hC₀] at hD; exact absurd hD (by decide)) hCD₀ hb
  have hne : C.1 ≠ D.1 := hCD.layer_ne hb hr
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ k, k ≠ a ∧ k ≠ b := by decide
  obtain ⟨k, hkC, hkD⟩ := hthird _ _ hne
  have hcover : ∀ i, i = C.1 ∨ i = D.1 ∨ i = k := by
    have : ∀ a b k : Fin 3, a ≠ b → k ≠ a → k ≠ b → ∀ i, i = a ∨ i = b ∨ i = k := by decide
    exact this _ _ _ hne hkC hkD
  have hE1 : ∀ F G : Cyc π, F.1 = k → G ≠ F → Meets p G F → G = C ∨ G = D := fun F G hF hGF hm =>
    meets_of_not_tree ht hb hr hCD (hF ▸ hkC) (hF ▸ hkD) hGF hm
  obtain ⟨F, G, hF, hG, hFG⟩ := hmeet k C.1 hkC
  have hGF : G ≠ F := by
    rintro rfl
    exact hkC (hF.symm.trans hG)
  obtain rfl : G = C := (hE1 F G hF hGF hFG.symm).resolve_right
    fun h => hne (hG.symm.trans (h ▸ rfl))
  obtain ⟨F', G', hF', hG', hFG'⟩ := hmeet k D.1 hkD
  have hGF' : G' ≠ F' := by
    rintro rfl
    exact hkD (hF'.symm.trans hG')
  obtain rfl : G' = D := (hE1 F' G' hF' hGF' hFG'.symm).resolve_left
    fun h => hne ((h ▸ rfl : G.1 = G'.1).trans hG')
  obtain ⟨r₁, hr₁, -, hl₁⟩ := hr.exists_link_of_free hGF
    (free_of_not_tree ht hr hCD (hF ▸ hkC) (hF ▸ hkD)) hFG.symm hb
  obtain ⟨r₂, hr₂, -, hl₂⟩ := hr.exists_link_of_free hGF'
    (free_of_not_tree ht hr hCD (hF' ▸ hkC) (hF' ▸ hkD)) hFG'.symm hb
  have hE2 : ∀ H L : Cyc π, H.1 = G'.1 → L ≠ H → Meets p L H → L = G ∨ L = F :=
    fun H L hH hL hm => meets_of_not_tree ht hb hr₁ hl₁ (hH ▸ hne.symm)
      (by rw [hH, hF]; exact hkD.symm) hL hm
  have hE3 : ∀ H L : Cyc π, H.1 = G.1 → L ≠ H → Meets p L H → L = G' ∨ L = F' :=
    fun H L hH hL hm => meets_of_not_tree ht hb hr₂ hl₂ (hH ▸ hne)
      (by rw [hH, hF']; exact hkC.symm) hL hm
  obtain rfl : F' = F := (hE2 G' F' rfl hGF'.symm hFG').resolve_left fun h =>
    hkC (hF'.symm.trans (h ▸ rfl))
  refine ⟨G, G', F', hne, hF ▸ hkC, hF ▸ hkD, fun L H hLH hm => ?_⟩
  have hL : L ≠ H := by
    rintro rfl
    exact hLH rfl
  rcases hcover H.1 with h | h | h
  · rcases hE3 H L h hL hm with h' | h'
    exacts [Or.inr (Or.inl h'), Or.inr (Or.inr h')]
  · rcases hE2 H L h hL hm with h' | h'
    exacts [Or.inl h', Or.inr (Or.inr h')]
  · rcases hE1 H L h hL hm with h' | h'
    exacts [Or.inl h', Or.inr (Or.inl h')]

end PartitionPolytope
