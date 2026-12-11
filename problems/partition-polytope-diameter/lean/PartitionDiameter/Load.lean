import PartitionDiameter.Extras

/-!
# The load lemma

Layers are resolved one by one, and the corrections of all layers are left to the end. If every
cluster carries at most `L` representatives of the cycles of the layers, `κ` layers take
`κ + ⌈3L/2⌉` exchanges. If the clustering difference graph has no directed cycle shorter than `g`,
then `L = ⌈κ/g⌉` is possible.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

variable {α β : Type*}

/-- An arc of the clustering difference graph, loops suppressed. -/
def Arc (p p' : α → β) (u v : β) : Prop := u ≠ v ∧ ∃ j, p j = u ∧ p' j = v

/-- Walks of length `m`. -/
def Wk (R : β → β → Prop) : ℕ → β → β → Prop
  | 0, u, v => u = v
  | m + 1, u, v => ∃ w, R u w ∧ Wk R m w v

/-- No closed walk shorter than `g`. -/
def NoShort (R : β → β → Prop) (g : ℕ) : Prop := ∀ m, 0 < m → m < g → ∀ v, ¬ Wk R m v v

theorem Wk.trans {R : β → β → Prop} : ∀ {m k : ℕ} {u v w : β}, Wk R m u v → Wk R k v w →
    Wk R (m + k) u w
  | 0, k, u, v, w, h, h' => by
    obtain rfl : u = v := h
    rwa [Nat.zero_add]
  | m + 1, k, u, v, w, ⟨x, hx, h⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨x, hx, h.trans h'⟩

theorem Wk.mono {R R' : β → β → Prop} (hR : ∀ u v, R u v → R' u v) : ∀ {m : ℕ} {u v : β},
    Wk R m u v → Wk R' m u v
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨x, hx, h⟩ => ⟨x, hR _ _ hx, h.mono hR⟩

theorem NoShort.mono {R R' : β → β → Prop} {g : ℕ} (h : NoShort R' g)
    (hR : ∀ u v, R u v → R' u v) : NoShort R g := fun m h0 hm v hv => h m h0 hm v (hv.mono hR)

section Load

variable {p : α → β}

/-- The layers are resolved one by one; the corrections move only representatives. -/
theorem reach_load [Finite α] : ∀ l : List (Perm α × Set α),
    (∀ e ∈ l, Balanced p e.1 ∧ IsTransversal e.1 e.2) →
    l.Pairwise (fun e f => e.1.Disjoint f.1) →
    ∃ T S : Perm α, (l.map Prod.fst).prod = T * S ∧ Reach p l.length S ∧
      ∀ y, T y ≠ y → ∃ e ∈ l, y ∈ e.2
  | [], _, _ => ⟨1, 1, by simp, Reach.one p _, fun y hy => absurd rfl hy⟩
  | e :: l, h, hd => by
    rw [List.pairwise_cons] at hd
    obtain ⟨T, S, h1, h2, h3⟩ := reach_load l (fun f hf => h f (List.mem_cons_of_mem _ hf)) hd.2
    obtain ⟨hb, hX⟩ := h e List.mem_cons_self
    obtain ⟨τ, hτ, hτX, hσ, hσX⟩ := hX.exists_cycle
    have hdis : (τ⁻¹ * e.1).Disjoint T := fun y => by
      by_cases hy : e.1 y = y
      · exact Or.inl (hσX y hy)
      · right
        by_contra hc
        obtain ⟨f, hf, hyf⟩ := h3 y hc
        exact (h f (List.mem_cons_of_mem _ hf)).2.1 hyf ((hd.1 f hf y).resolve_left hy)
    refine ⟨τ * T, τ⁻¹ * e.1 * S, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, h1]
      have hc := hdis.commute.eq
      calc e.1 * (T * S) = τ * ((τ⁻¹ * e.1) * T) * S := by group
        _ = τ * T * (τ⁻¹ * e.1 * S) := by rw [hc]; group
    · exact h2.mul (eq_one_or_isCycle hσ fun y hy => hσX y (not_not.1 hy))
        (Balanced.of_injOn (fun y hy => hσX y (not_not.1 hy)) hb)
    · intro y hy
      by_cases hT : T y = y
      · refine ⟨e, List.mem_cons_self, ?_⟩
        by_contra hc
        exact hy (by rw [Perm.mul_apply, hT, hτX y hc])
      · obtain ⟨f, hf, hyf⟩ := h3 y hT
        exact ⟨f, List.mem_cons_of_mem _ hf, hyf⟩

end Load

variable [Fintype α] [DecidableEq β] [Fintype β]

/-- The load lemma. -/
theorem exists_walk_load {p : α → β} (l : List (Perm α × Set α))
    (h : ∀ e ∈ l, Balanced p e.1 ∧ IsTransversal e.1 e.2)
    (hd : l.Pairwise fun e f => e.1.Disjoint f.1) {L : ℕ}
    (hL : ∀ (v : β) (s : Finset α), (∀ x ∈ s, p x = v ∧ ∃ e ∈ l, x ∈ e.2) → #s ≤ L) :
    ∃ w : (exchangeGraph α β).Walk p (p ∘ ((l.map Prod.fst).prod : Perm α)),
      2 * w.length ≤ 2 * l.length + 3 * L + 1 := by
  classical
  obtain ⟨T, S, h1, ⟨w, hw⟩, h3⟩ := reach_load l h hd
  have he : p ∘ ((l.map Prod.fst).prod : Perm α) = (p ∘ T) ∘ S := by rw [h1]; rfl
  obtain ⟨w', hw'⟩ := exists_walk_threeHalves L (p ∘ S) ((p ∘ T) ∘ S)
    (by rw [shape_comp_perm, shape_comp_perm, shape_comp_perm]) fun v => by
      have hc : outDegree (p ∘ S) ((p ∘ T) ∘ S) v = #{x | p x = v ∧ p (T x) ≠ v} :=
        Finset.card_equiv S fun j => by simp
      rw [hc]
      refine hL v _ fun x hx => ?_
      obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact ⟨hx1, h3 x fun hT => hx2 (by rw [hT, hx1])⟩
  rw [he]
  refine ⟨w.append w', ?_⟩
  rw [SimpleGraph.Walk.length_append]
  omega

/-- All layers of a pair of partitions. -/
theorem exists_layers : ∀ (κ : ℕ) (p p' : α → β), shape p = shape p' →
    (∀ v, outDegree p p' v ≤ κ) →
    ∃ l : List (Perm α), l.length = κ ∧ l.Pairwise Perm.Disjoint ∧
      (∀ π ∈ l, Balanced p π ∧ ∀ j, π j ≠ j → p j ≠ p' j ∧ p (π j) = p' j) ∧
      p ∘ (l.prod : Perm α) = p'
  | 0, p, p', _, hκ => ⟨[], rfl, List.Pairwise.nil, by simp, by
      rw [← eq_of_outDegree_le_zero hκ]; rfl⟩
  | κ + 1, p, p', hs, hκ => by
    obtain ⟨π, hb, hm, hp, hκ'⟩ := exists_layer hs hκ
    obtain ⟨l, h1, h2, h3, h4⟩ := exists_layers κ (p ∘ π) p' ((shape_comp_perm p π).trans hs) hκ'
    have hfix : ∀ π' ∈ l, ∀ j, π' j ≠ j → π j = j := fun π' hπ' j hj => by
      by_contra hc
      exact ((h3 π' hπ').2 j hj).1 (hp j hc)
    refine ⟨π :: l, by simp [h1], List.pairwise_cons.2 ⟨fun π' hπ' j => ?_, h2⟩, ?_, ?_⟩
    · by_cases hj : π' j = j
      exacts [Or.inr hj, Or.inl (hfix π' hπ' j hj)]
    · intro π' hπ'
      rcases List.mem_cons.1 hπ' with rfl | hπ'
      · exact ⟨hb, fun j hj => ⟨hm j hj, hp j hj⟩⟩
      · have hf := hfix π' hπ'
        refine ⟨fun j hj k hk h => (h3 π' hπ').1 hj hk
          (by simpa [hf j hj, hf k hk] using h), fun j hj => ?_⟩
        have h5 := (h3 π' hπ').2 j hj
        have h6 : π' (π' j) ≠ π' j := fun h => hj (π'.injective h)
        simpa [hf j hj, hf _ h6] using h5
    · rw [List.prod_cons, ← h4]
      rfl

omit [Fintype α] [DecidableEq β] [Fintype β] in
theorem wk_pow {p p' : α → β} {π : Perm α}
    (hπ : ∀ j, π j ≠ j → p j ≠ p' j ∧ p (π j) = p' j) :
    ∀ (m : ℕ) (y : α), π y ≠ y → Wk (Arc p p') m (p y) (p ((π ^ m) y))
  | 0, _, _ => rfl
  | m + 1, y, hy => by
    refine ⟨p (π y), ⟨?_, y, rfl, ((hπ y hy).2).symm⟩, ?_⟩
    · rw [(hπ y hy).2]
      exact (hπ y hy).1
    · rw [pow_succ, Perm.mul_apply]
      exact wk_pow hπ m (π y) fun h => hy (π.injective h)

omit [Fintype β] in
/-- Hall's theorem with capacities: `κ` layers with cycles of length at least `g` have
representatives with load at most `L`, if `κ ≤ g * L`. -/
theorem exists_representatives [DecidableEq α] {p : α → β} {κ g L : ℕ} (hg : 0 < g)
    (hκ : κ ≤ g * L)
    {π : Fin κ → Perm α} (hb : ∀ i, Balanced p (π i)) (hlen : ∀ C : Cyc π, g ≤ #C.2.1.support) :
    ∃ (r : Cyc π → α), (∀ C, r C ∈ C.2.1.support) ∧
      ∀ (v : β) (s : Finset (Cyc π)), (∀ C ∈ s, p (r C) = v) → #s ≤ L := by
  classical
  have hinj : ∀ C : Cyc π, Set.InjOn p (C.2.1.support : Set α) := fun C y hy z hz h =>
    hb C.1 (C.moved hy) (C.moved hz) h
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun C : Cyc π => C.2.1.support.image p ×ˢ (univ : Finset (Fin L))).1 (by
      intro S
      set N := S.biUnion fun C : Cyc π => C.2.1.support.image p with hN
      have key := Finset.card_mul_le_card_mul (s := S) (t := N) (m := g) (n := κ)
        (fun C v => v ∈ C.2.1.support.image p) (by
          intro C hC
          have hsub : C.2.1.support.image p ⊆ Finset.bipartiteAbove
              (fun (C : Cyc π) v => v ∈ C.2.1.support.image p) N C := by
            intro v hv
            rw [Finset.mem_bipartiteAbove]
            exact ⟨Finset.mem_biUnion.2 ⟨C, hC, hv⟩, hv⟩
          refine le_trans ?_ (Finset.card_le_card hsub)
          rw [Finset.card_image_of_injOn (hinj C)]
          exact hlen C) (by
          intro v _
          refine le_trans ?_ (Finset.card_fin κ).le
          refine Finset.card_le_card_of_injOn (fun C => C.1) (fun _ _ => Finset.mem_univ _) ?_
          intro C hC D hD hCD
          simp only [Finset.coe_bipartiteBelow, Set.mem_ofPred_eq, Finset.mem_image] at hC hD
          obtain ⟨-, y, hy, hyv⟩ := hC
          obtain ⟨-, z, hz, hzv⟩ := hD
          exact (Cyc.eq_of_meet hb hCD hy hz (hyv.trans hzv.symm)).1)
      have hprod : (S.biUnion fun C : Cyc π => C.2.1.support.image p ×ˢ (univ : Finset (Fin L))) =
          N ×ˢ univ := by
        ext ⟨v, i⟩
        simp [hN]
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      refine Nat.le_of_mul_le_mul_right ?_ hg
      calc #S * g ≤ #N * κ := key
        _ ≤ #N * (g * L) := Nat.mul_le_mul_left _ hκ
        _ = #N * L * g := by ring)
  have hr : ∀ C, ∃ y ∈ C.2.1.support, p y = (f C).1 := fun C =>
    Finset.mem_image.1 (Finset.mem_product.1 (hft C)).1
  choose r hr1 hr2 using hr
  refine ⟨r, hr1, fun v s hs => ?_⟩
  rw [← Finset.card_fin L]
  refine Finset.card_le_card_of_injOn (fun C => (f C).2) (fun _ _ => Finset.mem_univ _) ?_
  intro C hC D hD h
  refine hf (Prod.ext ?_ h)
  rw [← hr2, ← hr2, hs C hC, hs D hD]

/-- The bound `κ + ⌈3L/2⌉`, `L = ⌈κ/g⌉`, when the clustering difference graph has no directed
cycle shorter than `g` and out-degrees at most `κ`. -/
theorem exists_walk_girth {p p' : α → β} {κ g L : ℕ} (hs : shape p = shape p')
    (hκ : ∀ v, outDegree p p' v ≤ κ) (hg : 0 < g) (hL : κ ≤ g * L)
    (hno : NoShort (Arc p p') g) :
    ∃ w : (exchangeGraph α β).Walk p p', 2 * w.length ≤ 2 * κ + 3 * L + 1 := by
  classical
  obtain ⟨l, rfl, h2, h3, h4⟩ := exists_layers κ p p' hs hκ
  let π : Fin l.length → Perm α := l.get
  have hπ : ∀ i, π i ∈ l := fun i => l.get_mem i
  obtain ⟨r, hr1, hr2⟩ := exists_representatives hg hL (π := π) (fun i => (h3 _ (hπ i)).1) (by
    intro C
    by_contra hc
    obtain ⟨y, hy, -⟩ := C.isCycle
    have hy0 : y ∈ C.2.1.support := Perm.mem_support.2 hy
    refine hno #C.2.1.support ?_ (by omega) (p y) ?_
    · exact Finset.card_pos.2 ⟨y, hy0⟩
    · have hw := wk_pow (h3 _ (hπ C.1)).2 #C.2.1.support y (C.moved hy0)
      have e : ((l.get C.1) ^ #C.2.1.support) y = y := by
        have e1 : ∀ m : ℕ, ((π C.1) ^ m) y = (C.2.1 ^ m) y ∧ (C.2.1 ^ m) y ∈ C.2.1.support := by
          intro m
          induction m with
          | zero => exact ⟨rfl, hy0⟩
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply, ih.1, pow_succ', Perm.mul_apply, ← C.apply_eq ih.2]
            exact ⟨rfl, C.apply_mem ih.2⟩
        change ((π C.1) ^ #C.2.1.support) y = y
        rw [(e1 _).1, ← C.isCycle.orderOf, pow_orderOf_eq_one]
        rfl
      rw [e] at hw
      exact hw)
  let X : Fin l.length → Set α := fun i => {x | ∃ C : Cyc π, C.1 = i ∧ r C = x}
  have hX : ∀ i, IsTransversal (π i) (X i) := by
    intro i
    refine ⟨?_, fun y hy => ?_, ?_⟩
    · rintro x ⟨C, rfl, rfl⟩
      exact C.moved (hr1 C)
    · obtain ⟨C, rfl, hC⟩ := Cyc.exists_mem (π := π) hy
      refine ⟨r C, ⟨C, rfl, rfl⟩, ?_⟩
      have h1 : C.2.1 = (π C.1).cycleOf y := cycle_is_cycleOf hC C.2.2
      have h5 := hr1 C
      rw [h1] at h5
      exact (mem_support_cycleOf_iff.1 h5).1.symm
    · rintro x ⟨C, hCi, rfl⟩ x' ⟨D, hDi, rfl⟩ h
      have hD : D = C := by
        refine Cyc.eq_of_mem (hDi.trans hCi.symm) (hr1 D) ?_
        have h1 : C.2.1 = (π C.1).cycleOf (r C) := cycle_is_cycleOf (hr1 C) C.2.2
        rw [h1, mem_support_cycleOf_iff]
        rw [hCi]
        exact ⟨h, Perm.mem_support.2 (hCi ▸ C.moved (hr1 C))⟩
      rw [hD]
  let L' : List (Perm α × Set α) := List.ofFn fun i => (π i, X i)
  have hmap : L'.map Prod.fst = l := by
    simp only [L', List.map_ofFn]
    exact List.ofFn_get l
  obtain ⟨w, hw⟩ := exists_walk_load (p := p) L' (by
      intro e he
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he
      exact ⟨(h3 _ (hπ i)).1, hX i⟩) (by
      have h2' : (L'.map Prod.fst).Pairwise Perm.Disjoint := by rw [hmap]; exact h2
      exact List.pairwise_map.1 h2') (L := L) (by
      intro v s hs
      have hex : ∀ x ∈ s, ∃ C : Cyc π, r C = x := by
        intro x hx
        obtain ⟨-, e, he, hxe⟩ := hs x hx
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he
        obtain ⟨C, -, hC⟩ := hxe
        exact ⟨C, hC⟩
      have hsub : s ⊆ (univ.filter fun C : Cyc π => p (r C) = v).image r := by
        intro x hx
        obtain ⟨C, rfl⟩ := hex x hx
        exact Finset.mem_image_of_mem r (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hs _ hx).1⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        (hr2 v _ fun C hC => (Finset.mem_filter.1 hC).2)))
  have hlen : L'.length = l.length := by simp [L']
  have he : p ∘ ((L'.map Prod.fst).prod : Perm α) = p' := by rw [hmap, h4]
  rw [hlen] at hw
  rw [← he]
  exact ⟨w, hw⟩

end PartitionPolytope
