import PartitionDiameter.Load

/-!
# Hosts without short cycles

Tokens are sent to hosts of the same type. Each token gives an arc from its tail to the cluster of
its host and an arc from this cluster to its head, in two of four graphs given by the type.
If every type is plentiful, the hosts can be chosen so that the four graphs have no short cycles.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

variable {β : Type*}

theorem Wk.flip {R : β → β → Prop} : ∀ {m : ℕ} {u v : β}, Wk R m u v →
    Wk (fun a b => R b a) m v u
  | 0, _, _, h => Eq.symm h
  | _ + 1, u, _, ⟨_, hx, h⟩ => Wk.trans (k := 1) h.flip ⟨u, hx, rfl⟩

/-- A walk after the insertion of one arc. -/
theorem Wk.insert {R R' : β → β → Prop} {a c : β}
    (hR : ∀ u v, R' u v → R u v ∨ (u = a ∧ v = c)) : ∀ {m : ℕ} {x y : β}, Wk R' m x y →
    Wk R m x y ∨ ∃ k k', k + 1 + k' ≤ m ∧ Wk R k x a ∧ Wk R k' c y
  | 0, _, _, h => Or.inl h
  | m + 1, x, y, ⟨w, hw, h⟩ => by
    rcases hR _ _ hw with hw | ⟨rfl, rfl⟩
    · rcases Wk.insert hR h with h | ⟨k, k', hk, h1, h2⟩
      · exact Or.inl ⟨w, hw, h⟩
      · exact Or.inr ⟨k + 1, k', by omega, ⟨w, hw, h1⟩, h2⟩
    · rcases Wk.insert hR h with h | ⟨k, k', hk, h1, h2⟩
      · exact Or.inr ⟨0, m, by omega, rfl, h⟩
      · exact Or.inr ⟨0, k', by omega, rfl, h2⟩

theorem NoShort.insert {R R' : β → β → Prop} {g : ℕ} {a c : β} (hno : NoShort R g)
    (hR : ∀ u v, R' u v → R u v ∨ (u = a ∧ v = c)) (hfar : ∀ m, m + 1 < g → ¬ Wk R m c a) :
    NoShort R' g := by
  intro m h0 hm v hv
  rcases hv.insert hR with h | ⟨k, k', hk, h1, h2⟩
  · exact hno m h0 hm v h
  · exact hfar (k' + k) (by omega) (Wk.trans h2 h1)

/-- The exchange of two hosts creates no short cycles. -/
theorem NoShort.exchange {R R' : β → β → Prop} {g : ℕ} {a₁ c₁ a₂ c₂ : β} (hno : NoShort R g)
    (hR : ∀ u v, R' u v → R u v ∨ (u = a₁ ∧ v = c₁) ∨
      (u = a₂ ∧ v = c₂ ∧ (R a₂ c₁ ∨ R a₁ c₂)))
    (h₁ : ∀ m, m + 1 < g → ¬ Wk R m c₁ a₁) (h₂ : ∀ m, m + 1 < g → ¬ Wk R m c₂ a₂) :
    NoShort R' g := by
  let R₁ : β → β → Prop := fun u v => R u v ∨ (u = a₁ ∧ v = c₁)
  have hno₁ : NoShort R₁ g := hno.insert (fun _ _ h => h) h₁
  by_cases hc : R a₂ c₁ ∨ R a₁ c₂
  · refine hno₁.insert (a := a₂) (c := c₂) ?_ ?_
    · intro u v h
      rcases hR u v h with h | h | ⟨h, h', -⟩
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr ⟨h, h'⟩]
    · intro m hm h
      rcases h.insert (fun _ _ h => h) with h | ⟨k, k', hk, h3, h4⟩
      · exact h₂ m hm h
      · rcases hc with hc | hc
        · exact hno (k' + 1) (by omega) (by omega) c₁ (Wk.trans (k := 1) h4 ⟨c₁, hc, rfl⟩)
        · exact hno (k + 1) (by omega) (by omega) c₂ (Wk.trans (k := 1) h3 ⟨c₂, hc, rfl⟩)
  · refine hno₁.mono fun u v h => ?_
    rcases hR u v h with h | h | ⟨-, -, h⟩
    exacts [Or.inl h, Or.inr h, absurd h hc]

/-- Out-degrees at most `D`. -/
def Deg (R : β → β → Prop) (D : ℕ) : Prop := ∀ u, ∃ s : Finset β, #s ≤ D ∧ ∀ v, R u v → v ∈ s

theorem Deg.ball [DecidableEq β] {R : β → β → Prop} {D : ℕ} (h : Deg R D) : ∀ (m : ℕ) (u : β),
    ∃ s : Finset β, #s ≤ (D + 1) ^ m ∧ ∀ k ≤ m, ∀ v, Wk R k u v → v ∈ s
  | 0, u => ⟨{u}, by simp, fun k hk v hv => by
      obtain rfl : k = 0 := by omega
      obtain rfl : u = v := hv
      simp⟩
  | m + 1, u => by
    obtain ⟨s, hs, hs'⟩ := h u
    choose f hf hf' using Deg.ball h m
    refine ⟨{u} ∪ s.biUnion f, ?_, ?_⟩
    · have h1 : #(s.biUnion f) ≤ D * (D + 1) ^ m :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun v _ => hf v).trans
          (Nat.mul_le_mul_right _ hs))
      have h2 := Finset.card_union_le {u} (s.biUnion f)
      have h3 : 1 ≤ (D + 1) ^ m := Nat.one_le_pow _ _ (Nat.succ_pos D)
      rw [Finset.card_singleton] at h2
      calc #({u} ∪ s.biUnion f) ≤ 1 + D * (D + 1) ^ m := by omega
        _ ≤ (D + 1) ^ m + D * (D + 1) ^ m := by omega
        _ = (D + 1) ^ (m + 1) := by ring
    · intro k hk v hv
      cases k with
      | zero =>
        obtain rfl : u = v := hv
        simp
      | succ k =>
        obtain ⟨x, hx, hv⟩ := hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨x, hs' x hx, hf' x k (by omega) v hv⟩)

section Hosts

variable {T H : Type*}

/-- The graphs of the first moves: direct arcs and the arcs from the tails to the hosts of the
active tokens. -/
def FirstArc (D₁ : Bool → β → β → Prop) (ty : T → Bool × Bool) (tl : T → β) (cl : H → β)
    (φ : T → H) (P : Set T) (i : Bool) (u v : β) : Prop :=
  D₁ i u v ∨ ∃ e ∈ P, (ty e).1 = i ∧ tl e = u ∧ cl (φ e) = v

/-- The graphs of the second moves. -/
def SecondArc (D₂ : Bool → β → β → Prop) (ty : T → Bool × Bool) (hd : T → β) (cl : H → β)
    (φ : T → H) (P : Set T) (i : Bool) (u v : β) : Prop :=
  D₂ i u v ∨ ∃ e ∈ P, (ty e).2 = i ∧ cl (φ e) = u ∧ hd e = v

private theorem deg_arcs [DecidableEq β] {X : Type*} [Fintype X] {R : β → β → Prop} {D B : ℕ}
    (hD : Deg R D) (f k : X → β) (hf : ∀ (u : β) (s : Finset X), (∀ x ∈ s, f x = u) → #s ≤ B)
    (Q : X → Prop) : Deg (fun u v => R u v ∨ ∃ x, Q x ∧ f x = u ∧ k x = v) (D + B) := by
  intro u
  obtain ⟨s, hs, hs'⟩ := hD u
  refine ⟨s ∪ (univ.filter fun x => f x = u).image k, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans ?_))
    exact hf u _ fun x hx => (Finset.mem_filter.1 hx).2
  · rintro v (h | ⟨x, -, h1, h2⟩)
    · exact Finset.mem_union_left _ (hs' v h)
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩)

/-- The choice of the hosts. -/
theorem exists_hosts [Fintype T] [Fintype H] [DecidableEq T] [DecidableEq H] [DecidableEq β]
    {D₁ D₂ : Bool → β → β → Prop}
    {tyT : T → Bool × Bool} {tyH : H → Bool × Bool} {tl hd : T → β} {cl : H → β} {g D B : ℕ}
    (hno₁ : ∀ i, NoShort (D₁ i) g) (hno₂ : ∀ i, NoShort (D₂ i) g)
    (hd₁ : ∀ i, Deg (D₁ i) D) (hd₁' : ∀ i, Deg (fun u v => D₁ i v u) D)
    (hd₂ : ∀ i, Deg (D₂ i) D) (hd₂' : ∀ i, Deg (fun u v => D₂ i v u) D)
    (htl : ∀ (u : β) (s : Finset T), (∀ x ∈ s, tl x = u) → #s ≤ B)
    (hhd : ∀ (u : β) (s : Finset T), (∀ x ∈ s, hd x = u) → #s ≤ B)
    (hcl : ∀ (u : β) (s : Finset H), (∀ x ∈ s, cl x = u) → #s ≤ B)
    (hcard : ∀ c, #{e | tyT e = c} = #{h | tyH h = c})
    (hN : ∀ c, 4 * (B * (D + B + 1) ^ g) < #{e | tyT e = c}) :
    ∃ φ : T ≃ H, (∀ e, tyH (φ e) = tyT e) ∧
      (∀ i, NoShort (FirstArc D₁ tyT tl cl φ Set.univ i) g) ∧
      ∀ i, NoShort (SecondArc D₂ tyT hd cl φ Set.univ i) g := by
  have key : ∀ P : Finset T, ∃ φ : T ≃ H, (∀ e, tyH (φ e) = tyT e) ∧
      (∀ i, NoShort (FirstArc D₁ tyT tl cl φ (P : Set T) i) g) ∧
      ∀ i, NoShort (SecondArc D₂ tyT hd cl φ (P : Set T) i) g := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      have he : ∀ c, Nonempty ({e // tyT e = c} ≃ {h // tyH h = c}) := fun c => by
        rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
        exact hcard c
      let ψ : ∀ c, {e // tyT e = c} ≃ {h // tyH h = c} := fun c => (he c).some
      let φ : T ≃ H := (Equiv.sigmaFiberEquiv tyT).symm.trans
        ((Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv tyH))
      refine ⟨φ, fun e => (ψ (tyT e) ⟨e, rfl⟩).2, fun i => (hno₁ i).mono ?_,
        fun i => (hno₂ i).mono ?_⟩
      · rintro u v (h | ⟨e, he, -⟩)
        · exact h
        · exact absurd he (by simp)
      · rintro u v (h | ⟨e, he, -⟩)
        · exact h
        · exact absurd he (by simp)
    | insert e P _ ih =>
      obtain ⟨φ, hφ, h1, h2⟩ := ih
      set c := tyT e with hc
      set R₁ := FirstArc D₁ tyT tl cl φ (P : Set T) c.1 with hR₁
      set R₂ := SecondArc D₂ tyT hd cl φ (P : Set T) c.2 with hR₂
      have hclφ : ∀ (u : β) (s : Finset T), (∀ x ∈ s, cl (φ x) = u) → #s ≤ B := by
        intro u s hs
        rw [← Finset.card_map φ.toEmbedding]
        refine hcl u _ fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact hs y hy
      have deg₁ : Deg R₁ (D + B) := by
        intro u
        obtain ⟨s, hs, hs'⟩ := deg_arcs (hd₁ c.1) tl (fun x => cl (φ x)) htl
          (fun x => x ∈ (P : Set T) ∧ (tyT x).1 = c.1) u
        refine ⟨s, hs, fun v hv => hs' v ?_⟩
        rcases hv with h | ⟨x, hx, h3, h4, h5⟩
        exacts [Or.inl h, Or.inr ⟨x, ⟨hx, h3⟩, h4, h5⟩]
      have deg₁' : Deg (fun u v => R₁ v u) (D + B) := by
        intro u
        obtain ⟨s, hs, hs'⟩ := deg_arcs (hd₁' c.1) (fun x => cl (φ x)) tl hclφ
          (fun x => x ∈ (P : Set T) ∧ (tyT x).1 = c.1) u
        refine ⟨s, hs, fun v hv => hs' v ?_⟩
        rcases hv with h | ⟨x, hx, h3, h4, h5⟩
        exacts [Or.inl h, Or.inr ⟨x, ⟨hx, h3⟩, h5, h4⟩]
      have deg₂ : Deg R₂ (D + B) := by
        intro u
        obtain ⟨s, hs, hs'⟩ := deg_arcs (hd₂ c.2) (fun x => cl (φ x)) hd hclφ
          (fun x => x ∈ (P : Set T) ∧ (tyT x).2 = c.2) u
        refine ⟨s, hs, fun v hv => hs' v ?_⟩
        rcases hv with h | ⟨x, hx, h3, h4, h5⟩
        exacts [Or.inl h, Or.inr ⟨x, ⟨hx, h3⟩, h4, h5⟩]
      have deg₂' : Deg (fun u v => R₂ v u) (D + B) := by
        intro u
        obtain ⟨s, hs, hs'⟩ := deg_arcs (hd₂' c.2) hd (fun x => cl (φ x)) hhd
          (fun x => x ∈ (P : Set T) ∧ (tyT x).2 = c.2) u
        refine ⟨s, hs, fun v hv => hs' v ?_⟩
        rcases hv with h | ⟨x, hx, h3, h4, h5⟩
        exacts [Or.inl h, Or.inr ⟨x, ⟨hx, h3⟩, h5, h4⟩]
      obtain ⟨b1, hb1, hb1'⟩ := deg₁'.ball g (tl e)
      obtain ⟨b2, hb2, hb2'⟩ := deg₁.ball g (cl (φ e))
      obtain ⟨b3, hb3, hb3'⟩ := deg₂.ball g (hd e)
      obtain ⟨b4, hb4, hb4'⟩ := deg₂'.ball g (cl (φ e))
      have cnt : ∀ (f : T → β), (∀ (u : β) (s : Finset T), (∀ x ∈ s, f x = u) → #s ≤ B) →
          ∀ b : Finset β, #b ≤ (D + B + 1) ^ g →
            #(univ.filter fun x => f x ∈ b) ≤ B * (D + B + 1) ^ g := by
        intro f hf b hb
        have h3 : #(univ.filter fun x => f x ∈ b) ≤ B * #b :=
          Finset.card_le_mul_card_image_of_maps_to (f := f)
            (fun x hx => (Finset.mem_filter.1 hx).2) B fun u _ =>
              hf u _ fun x hx => (Finset.mem_filter.1 hx).2
        exact h3.trans (Nat.mul_le_mul_left _ hb)
      obtain ⟨f, hf⟩ : ∃ f, f ∈ ({x | tyT x = c} : Finset T) \
          ((univ.filter fun x => cl (φ x) ∈ b1) ∪ (univ.filter fun x => tl x ∈ b2) ∪
          (univ.filter fun x => cl (φ x) ∈ b3) ∪ (univ.filter fun x => hd x ∈ b4)) := by
        by_contra hcon
        push Not at hcon
        have h0 : ({x | tyT x = c} : Finset T) ⊆ _ :=
          Finset.sdiff_eq_empty_iff_subset.1 (Finset.eq_empty_of_forall_notMem hcon)
        have h3 := Finset.card_le_card h0
        have c1 := cnt _ hclφ b1 hb1
        have c2 := cnt _ htl b2 hb2
        have c3 := cnt _ hclφ b3 hb3
        have c4 := cnt _ hhd b4 hb4
        have u1 := Finset.card_union_le ((univ.filter fun x => cl (φ x) ∈ b1) ∪
          (univ.filter fun x => tl x ∈ b2) ∪ (univ.filter fun x => cl (φ x) ∈ b3))
          (univ.filter fun x => hd x ∈ b4)
        have u2 := Finset.card_union_le ((univ.filter fun x => cl (φ x) ∈ b1) ∪
          (univ.filter fun x => tl x ∈ b2)) (univ.filter fun x => cl (φ x) ∈ b3)
        have u3 := Finset.card_union_le (univ.filter fun x => cl (φ x) ∈ b1)
          (univ.filter fun x => tl x ∈ b2)
        have := hN c
        omega
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hf
      obtain ⟨hfc, ⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩ := hf
      have hsw : ∀ x, x ≠ e → x ≠ f → Equiv.swap e f x = x := fun x h3 h4 =>
        Equiv.swap_apply_of_ne_of_ne h3 h4
      have hty : ∀ x, tyT (Equiv.swap e f x) = tyT x := by
        intro x
        rcases eq_or_ne x e with rfl | hxe
        · rw [Equiv.swap_apply_left, hfc]
        · rcases eq_or_ne x f with rfl | hxf
          · rw [Equiv.swap_apply_right, hfc]
          · rw [hsw x hxe hxf]
      refine ⟨(Equiv.swap e f).trans φ, fun x => ?_, fun i => ?_, fun i => ?_⟩
      · rw [Equiv.trans_apply, hφ, hty]
      · by_cases hi : i = c.1
        · subst hi
          refine (h1 c.1).exchange (a₁ := tl e) (c₁ := cl (φ f)) (a₂ := tl f) (c₂ := cl (φ e))
            ?_ ?_ ?_
          · rintro u v (h | ⟨x, hx, hx1, hx2, hx3⟩)
            · exact Or.inl (Or.inl h)
            · rw [Equiv.trans_apply] at hx3
              rcases eq_or_ne x e with rfl | hxe
              · rw [Equiv.swap_apply_left] at hx3
                exact Or.inr (Or.inl ⟨hx2.symm, hx3.symm⟩)
              · have hxP : x ∈ (P : Set T) := by
                  rcases Finset.mem_insert.1 hx with h | h
                  exacts [absurd h hxe, h]
                rcases eq_or_ne x f with rfl | hxf
                · rw [Equiv.swap_apply_right] at hx3
                  exact Or.inr (Or.inr ⟨hx2.symm, hx3.symm, Or.inl
                    (Or.inr ⟨x, hxP, hx1, rfl, rfl⟩)⟩)
                · rw [hsw x hxe hxf] at hx3
                  exact Or.inl (Or.inr ⟨x, hxP, hx1, hx2, hx3⟩)
          · intro m hm h
            exact hf1 (hb1' m (by omega) _ h.flip)
          · intro m hm h
            exact hf2 (hb2' m (by omega) _ h)
        · refine (h1 i).mono ?_
          rintro u v (h | ⟨x, hx, hx1, hx2, hx3⟩)
          · exact Or.inl h
          · have hxe : x ≠ e := by rintro rfl; exact hi hx1.symm
            have hxf : x ≠ f := by rintro rfl; exact hi (by rw [← hx1, hfc])
            rw [Equiv.trans_apply, hsw x hxe hxf] at hx3
            refine Or.inr ⟨x, ?_, hx1, hx2, hx3⟩
            rcases Finset.mem_insert.1 hx with h | h
            exacts [absurd h hxe, h]
      · by_cases hi : i = c.2
        · subst hi
          refine (h2 c.2).exchange (a₁ := cl (φ f)) (c₁ := hd e) (a₂ := cl (φ e)) (c₂ := hd f)
            ?_ ?_ ?_
          · rintro u v (h | ⟨x, hx, hx1, hx2, hx3⟩)
            · exact Or.inl (Or.inl h)
            · rw [Equiv.trans_apply] at hx2
              rcases eq_or_ne x e with rfl | hxe
              · rw [Equiv.swap_apply_left] at hx2
                exact Or.inr (Or.inl ⟨hx2.symm, hx3.symm⟩)
              · have hxP : x ∈ (P : Set T) := by
                  rcases Finset.mem_insert.1 hx with h | h
                  exacts [absurd h hxe, h]
                rcases eq_or_ne x f with rfl | hxf
                · rw [Equiv.swap_apply_right] at hx2
                  exact Or.inr (Or.inr ⟨hx2.symm, hx3.symm, Or.inr
                    (Or.inr ⟨x, hxP, hx1, rfl, rfl⟩)⟩)
                · rw [hsw x hxe hxf] at hx2
                  exact Or.inl (Or.inr ⟨x, hxP, hx1, hx2, hx3⟩)
          · intro m hm h
            exact hf3 (hb3' m (by omega) _ h)
          · intro m hm h
            exact hf4 (hb4' m (by omega) _ h.flip)
        · refine (h2 i).mono ?_
          rintro u v (h | ⟨x, hx, hx1, hx2, hx3⟩)
          · exact Or.inl h
          · have hxe : x ≠ e := by rintro rfl; exact hi hx1.symm
            have hxf : x ≠ f := by rintro rfl; exact hi (by rw [← hx1, hfc])
            rw [Equiv.trans_apply, hsw x hxe hxf] at hx2
            refine Or.inr ⟨x, ?_, hx1, hx2, hx3⟩
            rcases Finset.mem_insert.1 hx with h | h
            exacts [absurd h hxe, h]
  simpa using key univ

end Hosts

end PartitionPolytope
