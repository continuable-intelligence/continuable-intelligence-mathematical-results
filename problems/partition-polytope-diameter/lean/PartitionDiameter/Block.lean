import PartitionDiameter.Labels

/-!
# One block of layers

`3b` layers are resolved in four phases with out-degrees at most `b + 2` and without short cycles.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset Equiv

section Count

variable {A B Λ β : Type*} [Fintype A] [Fintype B] [Fintype Λ] [Fintype β] [DecidableEq β]

omit [DecidableEq β] [Fintype Λ] [Fintype β] in
theorem card_sum_filter (P : A ⊕ B → Prop) [DecidablePred P] :
    #{e | P e} = #{a | P (Sum.inl a)} + #{a | P (Sum.inr a)} := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

omit [Fintype B] [Fintype Λ] [Fintype β] [DecidableEq β] in
theorem card_sub (P Q : A → Prop) [DecidablePred P] [DecidablePred Q] :
    #{a : {a // P a} | Q a} = #{a | P a ∧ Q a} := by
  rw [← Finset.card_map (Function.Embedding.subtype P)]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

omit [Fintype β] in
theorem card_movers (P : A → Prop) [DecidablePred P] (f₁ : A → Bool) (f₂ : B → Bool) (g₁ : A → β)
    (g₂ : B → β) (i : Bool) (v : β) :
    #{e : {a // P a} ⊕ B | Sum.elim (fun a => f₁ a.1) f₂ e = i ∧
      Sum.elim (fun a => g₁ a.1) g₂ e = v} =
      #{a | (P a ∧ f₁ a = i) ∧ g₁ a = v} + #{t | f₂ t = i ∧ g₂ t = v} := by
  rw [card_sum_filter]
  congr 1
  refine (card_sub P fun a => f₁ a = i ∧ g₁ a = v).trans ?_
  simp only [and_assoc]

theorem card_slots (Q : Λ → β → Prop) [∀ l, DecidablePred (Q l)] (σ : Λ → Perm β) (v : β) :
    #{a : Λ × β | Q a.1 a.2 ∧ σ a.1 a.2 = v} = #{l | Q l ((σ l)⁻¹ v)} := by
  classical
  have hinj : Function.Injective fun l : Λ => (l, (σ l)⁻¹ v) := fun l l' h => congrArg Prod.fst h
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext ⟨l, w⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨l, by simpa using h1, rfl, by simp⟩
  · rintro ⟨l', h1, rfl, rfl⟩
    exact ⟨h1, by simp⟩

omit [Fintype β] in
theorem slots_balance (Φ : Λ → Perm β) (Z : Λ → β → Bool) (i : Bool) (v : β) :
    #{l | Φ l v ≠ v ∧ Z l v = i} + #{l | (!Z l v) = i} =
      #{l | Φ l ((Φ l)⁻¹ v) ≠ (Φ l)⁻¹ v ∧ Z l ((Φ l)⁻¹ v) = i} +
        #{l | (!Z l ((Φ l)⁻¹ v)) = i} := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : Φ l v = v
  · have h' : (Φ l)⁻¹ v = v := by rw [Perm.inv_eq_iff_eq]; exact h.symm
    rw [h']
  · have h' : Φ l ((Φ l)⁻¹ v) ≠ (Φ l)⁻¹ v := by
      rw [show Φ l ((Φ l)⁻¹ v) = v from (Φ l).apply_symm_apply v]
      intro hc
      exact h (Perm.inv_eq_iff_eq.1 hc.symm).symm
    generalize (Φ l)⁻¹ v = w at h'
    cases i <;> cases Z l v <;> cases Z l w <;> simp [h, h']

omit [Fintype β] in
theorem slots_le {b : ℕ} (F : Fin b → Perm β) (Z : Fin b ⊕ (Bool × Bool) → β → Bool) (i : Bool)
    (v : β) (hZ : #{c | (!Z (Sum.inr c) v) = i} = 2) :
    #{l | hat F l v ≠ v ∧ Z l v = i} + #{l | (!Z l v) = i} ≤ b + 2 := by
  simp only [Finset.card_filter] at hZ ⊢
  rw [← Finset.sum_add_distrib, Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
    cases i <;> cases Z (Sum.inl l) v <;> simp <;> split_ifs <;> simp
  · rw [← hZ]
    refine Finset.sum_le_sum fun c _ => ?_
    simp [hat]

end Count

theorem deg_perms {Λ β : Type*} [Fintype Λ] [DecidableEq β] (Φ : Λ → Perm β)
    (Q : Λ → β → Prop) : Deg (fun u v => ∃ l, Q l u ∧ Φ l u = v) (Fintype.card Λ) ∧
      Deg (fun u v => ∃ l, Q l v ∧ Φ l v = u) (Fintype.card Λ) := by
  refine ⟨fun u => ⟨univ.image fun l => Φ l u, Finset.card_image_le, ?_⟩,
    fun u => ⟨univ.image fun l => (Φ l)⁻¹ u, Finset.card_image_le, ?_⟩⟩
  · rintro v ⟨l, -, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
  · rintro v ⟨l, -, rfl⟩
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, by simp⟩

/-- The slots at one cluster. -/
abbrev Slot (b : ℕ) : Type := Fin b ⊕ (Bool × Bool)

/-- One block. -/
theorem exists_block {α : Type*} [Fintype α] {n : ℕ} {p p' : α → Fin n} {K b g L : ℕ}
    (hg : 0 < g) (hL : b + 2 ≤ g * L) (hs : shape p = shape p')
    (hK : ∀ v, outDegree p p' v ≤ K + 3 * b) (hsize : ∀ v, 4 * b + 4 ≤ shape p v)
    (hn : 4 * ((b + 4) * (2 * b + 9) ^ g) < n) :
    ∃ q : α → Fin n, shape q = shape p ∧ (∀ v, outDegree q p' v ≤ K) ∧
      ∃ w : (exchangeGraph α (Fin n)).Walk p q,
        2 * w.length ≤ 4 * (2 * (b + 2) + 3 * L + 1) := by
  classical
  have hn0 : b + 4 ≤ (b + 4) * (2 * b + 9) ^ g :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hne : Nonempty α := by
    have h := hsize ⟨0, by omega⟩
    obtain ⟨j, -⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) h)
    exact ⟨j⟩
  obtain ⟨F₀, it₀, q, h1, h2, h3, h4, h5, h6⟩ := exists_layerPerms (3 * b) K p p' hs hK
  let FF : Fin 3 → Fin b → Perm (Fin n) := fun k l => F₀ (finProdFinEquiv (k, l))
  let itt : Fin 3 → Fin b → Fin n → α := fun k l => it₀ (finProdFinEquiv (k, l))
  have hp : ∀ k l v, FF k l v ≠ v → p (itt k l v) = v := fun k l v h => (h1 _ v h).1
  have hq : ∀ k l v, FF k l v ≠ v → q (itt k l v) = FF k l v := fun k l v h => by
    rw [h3 _ v h, (h1 _ v h).2]
  have hinj : ∀ k l v k' l' v', FF k l v ≠ v → FF k' l' v' ≠ v' → itt k l v = itt k' l' v' →
      k = k' ∧ l = l' ∧ v = v' := by
    intro k l v k' l' v' h h' he
    have e1 := finProdFinEquiv.injective (h2 _ v _ v' h h' he)
    rw [Prod.mk.injEq] at e1
    refine ⟨e1.1, e1.2, ?_⟩
    rw [← hp k l v h, ← hp k' l' v' h', he]
  have hrest : ∀ j, (∀ k l v, FF k l v ≠ v → itt k l v ≠ j) → q j = p j := by
    intro j hj
    refine h4 j fun l v hl => ?_
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective l
    exact hj k l v hl
  -- idle items
  have hidle : ∀ v, Nonempty ((Slot b) ↪
      {j // p j = v ∧ ∀ k l w, FF k l w ≠ w → itt k l w ≠ j}) := by
    intro v
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype]
    have e1 : ({j | p j = v} : Finset α) ⊆
        ({j | p j = v ∧ ∀ k l w, FF k l w ≠ w → itt k l w ≠ j} : Finset α) ∪
          univ.image fun a : Fin 3 × Fin b => itt a.1 a.2 v := by
      intro j hj
      have hj := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_union, Finset.mem_filter]
      by_cases hc : ∀ k l w, FF k l w ≠ w → itt k l w ≠ j
      · exact Or.inl ⟨Finset.mem_univ _, hj, hc⟩
      · right
        push Not at hc
        obtain ⟨k, l, w, hw, rfl⟩ := hc
        rw [hp k l w hw] at hj
        subst hj
        exact Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩
    have e2 := (Finset.card_le_card e1).trans (Finset.card_union_le _ _)
    have e3 : #(univ.image fun a : Fin 3 × Fin b => itt a.1 a.2 v) ≤ 3 * b :=
      Finset.card_image_le.trans (by simp)
    have e4 := hsize v
    unfold shape at e4
    have e5 : Fintype.card (Slot b) = b + 4 := by simp
    omega
  let idl : ∀ v, (Slot b) ↪
      {j // p j = v ∧ ∀ k l w, FF k l w ≠ w → itt k l w ≠ j} := fun v => (hidle v).some
  let id' : Slot b → Fin n → α := fun l v => idl v l
  have hidp : ∀ l v, p (id' l v) = v := fun l v => (idl v l).2.1
  have hidn : ∀ l v k l' w, FF k l' w ≠ w → itt k l' w ≠ id' l v := fun l v => (idl v l).2.2
  have hidq : ∀ l v, q (id' l v) = v := fun l v => by rw [hrest _ (hidn l v), hidp]
  have hidinj : ∀ l v l' v', id' l v = id' l' v' → l = l' ∧ v = v' := by
    intro l v l' v' h
    have e : v = v' := by rw [← hidp l v, h, hidp]
    subst e
    exact ⟨(idl v).injective (Subtype.ext h), rfl⟩
  -- tokens and direct items
  let tk : (Slot b) × Fin n → α := fun e =>
    Sum.elim (fun l => if FF 2 l e.2 ≠ e.2 then itt 2 l e.2 else id' (Sum.inl l) e.2)
      (fun c => id' (Sum.inr c) e.2) e.1
  let itD : ∀ k : Fin 3, {a : (Slot b) × Fin n // hat (FF k) a.1 a.2 ≠ a.2} → α :=
    fun k a => Sum.elim (fun l => itt k l a.1.2) (fun c => id' (Sum.inr c) a.1.2) a.1.1
  have hD : ∀ k a, ∃ l, a.1.1 = Sum.inl l ∧ FF k l a.1.2 ≠ a.1.2 ∧ itD k a = itt k l a.1.2 := by
    rintro k ⟨⟨l, v⟩, ha⟩
    cases l with
    | inl l => exact ⟨l, rfl, ha, rfl⟩
    | inr c => exact absurd rfl ha
  have htk : ∀ e, (∃ l, e.1 = Sum.inl l ∧ FF 2 l e.2 ≠ e.2 ∧ tk e = itt 2 l e.2) ∨
      (hat (FF 2) e.1 e.2 = e.2 ∧ tk e = id' e.1 e.2) := by
    rintro ⟨l, v⟩
    cases l with
    | inl l =>
      by_cases h : FF 2 l v = v
      · exact Or.inr ⟨h, if_neg (not_not.2 h)⟩
      · exact Or.inl ⟨l, rfl, h, if_pos h⟩
    | inr c => exact Or.inr ⟨rfl, rfl⟩
  have hDp : ∀ k a, p (itD k a) = a.1.2 := by
    intro k a
    obtain ⟨l, -, ha, e⟩ := hD k a
    rw [e, hp k l _ ha]
  have hDq : ∀ k a, q (itD k a) = hat (FF k) a.1.1 a.1.2 := by
    intro k a
    obtain ⟨l, hl, ha, e⟩ := hD k a
    rw [e, hq k l _ ha, hl]
    rfl
  have htp : ∀ e, p (tk e) = e.2 := by
    intro e
    rcases htk e with ⟨l, -, he, h⟩ | ⟨-, h⟩
    · rw [h, hp 2 l _ he]
    · rw [h, hidp]
  have htq : ∀ e, q (tk e) = hat (FF 2) e.1 e.2 := by
    intro e
    rcases htk e with ⟨l, hl, he, h⟩ | ⟨h', h⟩
    · rw [h, hq 2 l _ he, hl]
      rfl
    · rw [h, hidq, h']
  have hDinj : ∀ k a k' a', itD k a = itD k' a' → k = k' ∧ a.1 = a'.1 := by
    intro k a k' a' h
    obtain ⟨l, hl, ha, e⟩ := hD k a
    obtain ⟨l', hl', ha', e'⟩ := hD k' a'
    rw [e, e'] at h
    obtain ⟨e1, e2, e3⟩ := hinj _ _ _ _ _ _ ha ha' h
    exact ⟨e1, Prod.ext (by rw [hl, hl', e2]) e3⟩
  have hDtk : ∀ k a e, k ≠ 2 → itD k a ≠ tk e := by
    intro k a e hk h
    obtain ⟨l, hl, ha, e1⟩ := hD k a
    rw [e1] at h
    rcases htk e with ⟨l', -, he, h'⟩ | ⟨-, h'⟩
    · rw [h'] at h
      exact hk (hinj _ _ _ _ _ _ ha he h).1
    · rw [h'] at h
      exact hidn _ _ _ _ _ ha h
  have htkinj : Function.Injective tk := by
    intro e e' h
    rcases htk e with ⟨l, hl, he, h'⟩ | ⟨h0, h'⟩ <;>
      rcases htk e' with ⟨l', hl', he', h''⟩ | ⟨h0', h''⟩ <;> rw [h', h''] at h
    · obtain ⟨-, e2, e3⟩ := hinj _ _ _ _ _ _ he he' h
      exact Prod.ext (by rw [hl, hl', e2]) e3
    · exact absurd h (hidn _ _ _ _ _ he)
    · exact absurd h.symm (hidn _ _ _ _ _ he')
    · exact Prod.ext (hidinj _ _ _ _ h).1 (hidinj _ _ _ _ h).2
  have hcover : ∀ j, (∀ a, itD 0 a ≠ j) → (∀ a, itD 1 a ≠ j) → (∀ e, tk e ≠ j) → q j = p j := by
    intro j j0 j1 j2
    refine hrest j fun k l v hv => ?_
    fin_cases k
    · exact j0 ⟨(Sum.inl l, v), hv⟩
    · exact j1 ⟨(Sum.inl l, v), hv⟩
    · have : tk (Sum.inl l, v) = itt 2 l v := if_pos hv
      exact fun h => j2 (Sum.inl l, v) (this.trans h)
  clear_value tk itD
  -- labels and hosts
  obtain ⟨X, Y, m, m1, m2, m3, hX, hY, kX, kY⟩ := exists_labels (by omega) (FF 0) (FF 1) (FF 2)
  have hcS : Fintype.card (Slot b) = b + 4 := by simp
  let H := Σ v : Fin n, Σ c : Bool × Bool, Fin (m v c)
  let cl : H → Fin n := fun h => h.1
  let tyH : H → Bool × Bool := fun h => h.2.1
  let tyT : Slot b × Fin n → Bool × Bool := fun e =>
    (!X e.1 e.2, !Y e.1 ((hat (FF 1) e.1)⁻¹ (hat (FF 2) e.1 e.2)))
  have hHc : ∀ (P : Fin n → Bool × Bool → Prop) [∀ v, DecidablePred (P v)],
      #{h : H | P h.1 h.2.1} = ∑ v, ∑ c, if P v c then m v c else 0 := by
    intro P _
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have hH1 : ∀ v i, #{h : H | (tyH h).1 = i ∧ cl h = v} =
      #{l | (!X l ((hat (FF 0) l)⁻¹ v)) = i} := by
    intro v i
    rw [← m2, hHc (fun u c => c.1 = i ∧ u = v), Finset.sum_eq_single v]
    · cases i <;> simp [Fintype.sum_prod_type]
    · intro u _ hu
      simp [hu]
    · simp
  have hH2 : ∀ v i, #{h : H | (tyH h).2 = i ∧ cl h = v} = #{l | (!Y l v) = i} := by
    intro v i
    rw [← m3, hHc (fun u c => c.2 = i ∧ u = v), Finset.sum_eq_single v]
    · cases i <;> simp [Fintype.sum_prod_type]
    · intro u _ hu
      simp [hu]
    · simp
  have hHcl : ∀ (u : Fin n) (s : Finset H), (∀ x ∈ s, cl x = u) → #s ≤ b + 4 := by
    intro u s hsu
    have e1 : s ⊆ ({h : H | (tyH h).2 = true ∧ cl h = u} : Finset H) ∪
        ({h : H | (tyH h).2 = false ∧ cl h = u} : Finset H) := by
      intro x hx
      have := hsu x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      cases h : (tyH x).2
      · exact Or.inr ⟨Finset.mem_univ _, rfl, this⟩
      · exact Or.inl ⟨Finset.mem_univ _, rfl, this⟩
    refine ((Finset.card_le_card e1).trans (Finset.card_union_le _ _)).trans ?_
    rw [hH2, hH2, ← hcS, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := (univ : Finset (Slot b)))
        (fun l => (!Y l u) = true)]
    simp
  have hperm : ∀ (Φ : Slot b → Perm (Fin n)) (u : Fin n) (s : Finset (Slot b × Fin n)),
      (∀ x ∈ s, Φ x.1 x.2 = u) → #s ≤ b + 4 := by
    intro Φ u s hsu
    rw [← hcS, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    refine Prod.ext hxy ((Φ x.1).injective ?_)
    rw [hsu x hx]
    change x.1 = y.1 at hxy
    rw [hxy, hsu y hy]
  obtain ⟨φ, hφ, no1, no2⟩ := exists_hosts (T := Slot b × Fin n) (H := H)
    (D₁ := fun i u v => ∃ l, (hat (FF 0) l u ≠ u ∧ X l u = i) ∧ hat (FF 0) l u = v)
    (D₂ := fun i u v => ∃ l, (hat (FF 1) l u ≠ u ∧ Y l u = i) ∧ hat (FF 1) l u = v)
    (tyT := tyT) (tyH := tyH) (tl := fun e => e.2) (hd := fun e => hat (FF 2) e.1 e.2) (cl := cl)
    (g := g) (D := b + 4) (B := b + 4)
    (by
      intro i
      obtain ⟨k, hk⟩ := kX i
      refine noShort_of_key k ?_ g
      rintro u v ⟨l, ⟨e1, e2⟩, rfl⟩
      exact hk l u e1 e2)
    (by
      intro i
      obtain ⟨k, hk⟩ := kY i
      refine noShort_of_key k ?_ g
      rintro u v ⟨l, ⟨e1, e2⟩, rfl⟩
      exact hk l u e1 e2)
    (fun i => hcS ▸ (deg_perms _ _).1) (fun i => hcS ▸ (deg_perms _ _).2)
    (fun i => hcS ▸ (deg_perms _ _).1) (fun i => hcS ▸ (deg_perms _ _).2)
    (hperm fun _ => 1) (hperm _) hHcl
    (by
      intro c
      rw [show #{e | tyT e = c} = ∑ v, m v c from m1 c, hHc (fun _ c' => c' = c)]
      simp)
    (by
      intro c
      have e1 : n ≤ #{e | tyT e = c} := by
        refine le_trans (by simp) (Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n)))
          (fun v => (Sum.inr c, v)) ?_ ?_)
        · intro v _
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (!X (Sum.inr c) v, !Y (Sum.inr c) _) = c
          rw [hX, hY]
          simp
        · intro v _ w _ h
          exact congrArg Prod.snd h
      have e2 : b + 4 + (b + 4) + 1 = 2 * b + 9 := by ring
      rw [e2]
      omega)
  -- the first stage
  have hcφ : ∀ (P : H → Prop) [DecidablePred P], #{e | P (φ e)} = #{h | P h} := by
    intro P _
    rw [← Finset.card_map φ.toEmbedding]
    congr 1
    ext h
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he
    · intro he
      exact ⟨φ.symm h, by simpa using he, by simp⟩
  let E₁ := {a : Slot b × Fin n // hat (FF 0) a.1 a.2 ≠ a.2} ⊕ (Slot b × Fin n)
  let it₁ : E₁ → α := Sum.elim (itD 0) tk
  let hd₁ : E₁ → Fin n := Sum.elim (fun a => hat (FF 0) a.1.1 a.1.2) (fun e => cl (φ e))
  have inj₁ : Function.Injective it₁ := by
    rintro (a | e) (a' | e') h
    · exact congrArg Sum.inl (Subtype.ext (hDinj 0 a 0 a' h).2)
    · exact absurd h (hDtk 0 a e' (by decide))
    · exact absurd h.symm (hDtk 0 a' e (by decide))
    · exact congrArg Sum.inr (htkinj h)
  have tail₁ : ∀ i v, #{e : E₁ | Sum.elim (fun a => X a.1.1 a.1.2) (fun e => (tyT e).1) e = i ∧
      Sum.elim (fun a => a.1.2) (fun e => e.2) e = v} =
      #{l | hat (FF 0) l v ≠ v ∧ X l v = i} + #{l | (!X l v) = i} := by
    intro i v
    refine (card_movers (fun a : Slot b × Fin n => hat (FF 0) a.1 a.2 ≠ a.2)
      (fun a => X a.1 a.2) (fun e => (tyT e).1) (fun a => a.2) (fun e => e.2) i v).trans ?_
    refine congrArg₂ (· + ·)
      (card_slots (fun l u => hat (FF 0) l u ≠ u ∧ X l u = i) (fun _ => 1) v) ?_
    exact card_slots (fun l u => (!X l u) = i) (fun _ => 1) v
  obtain ⟨s1, w1, hw1⟩ := exists_walk_stage (r := p) inj₁
    (tl := Sum.elim (fun a => a.1.2) (fun e => e.2)) (hd := hd₁)
    (by
      rintro (a | e)
      exacts [hDp 0 a, htp e])
    (Sum.elim (fun a => X a.1.1 a.1.2) (fun e => (tyT e).1)) (Δ := b + 2) (g := g) (L := L) hg hL
    (by
      intro i v
      rw [tail₁, slots_balance]
      refine Eq.trans ?_ (card_movers (fun a : Slot b × Fin n => hat (FF 0) a.1 a.2 ≠ a.2)
        (fun a => X a.1 a.2) (fun e => (tyT e).1) (fun a => hat (FF 0) a.1 a.2)
        (fun e => cl (φ e)) i v).symm
      refine congrArg₂ (· + ·)
        (card_slots (fun l u => hat (FF 0) l u ≠ u ∧ X l u = i) (hat (FF 0)) v).symm ?_
      rw [← hH1, ← hcφ (fun h => (tyH h).1 = i ∧ cl h = v)]
      simp only [hφ])
    (by
      intro i v
      rw [tail₁]
      refine slots_le _ _ _ _ ?_
      simp only [hX, Bool.not_not]
      cases i <;> decide)
    (by
      intro i
      refine (no1 i).mono ?_
      rintro u v ⟨-, (a | e), e1, e2, e3⟩
      · refine Or.inl ⟨a.1.1, ⟨?_, ?_⟩, ?_⟩
        · rw [← e2]
          exact a.2
        · rw [← e2]
          exact e1
        · rw [← e2]
          exact e3
      · exact Or.inr ⟨e, Set.mem_univ _, e1, e2, e3⟩)
  -- the second stage
  let E₂ := {a : Slot b × Fin n // hat (FF 1) a.1 a.2 ≠ a.2} ⊕ (Slot b × Fin n)
  let it₂ : E₂ → α := Sum.elim (itD 1) tk
  let hd₂ : E₂ → Fin n := Sum.elim (fun a => hat (FF 1) a.1.1 a.1.2)
    (fun e => hat (FF 2) e.1 e.2)
  have inj₂ : Function.Injective it₂ := by
    rintro (a | e) (a' | e') h
    · exact congrArg Sum.inl (Subtype.ext (hDinj 1 a 1 a' h).2)
    · exact absurd h (hDtk 1 a e' (by decide))
    · exact absurd h.symm (hDtk 1 a' e (by decide))
    · exact congrArg Sum.inr (htkinj h)
  have tail₂ : ∀ i v, #{e : E₂ | Sum.elim (fun a => Y a.1.1 a.1.2) (fun e => (tyT e).2) e = i ∧
      Sum.elim (fun a => a.1.2) (fun e => cl (φ e)) e = v} =
      #{l | hat (FF 1) l v ≠ v ∧ Y l v = i} + #{l | (!Y l v) = i} := by
    intro i v
    refine (card_movers (fun a : Slot b × Fin n => hat (FF 1) a.1 a.2 ≠ a.2)
      (fun a => Y a.1 a.2) (fun e => (tyT e).2) (fun a => a.2) (fun e => cl (φ e)) i v).trans ?_
    refine congrArg₂ (· + ·)
      (card_slots (fun l u => hat (FF 1) l u ≠ u ∧ Y l u = i) (fun _ => 1) v) ?_
    rw [← hH2, ← hcφ (fun h => (tyH h).2 = i ∧ cl h = v)]
    simp only [hφ]
  obtain ⟨s2, w2, hw2⟩ := exists_walk_stage (r := upd p it₁ hd₁) inj₂
    (tl := Sum.elim (fun a => a.1.2) (fun e => cl (φ e))) (hd := hd₂)
    (by
      rintro (a | e)
      · rw [upd_of_not]
        · exact hDp 1 a
        · rintro ⟨(a' | e), h⟩
          · exact absurd (hDinj 0 a' 1 a h).1 (by decide)
          · exact hDtk 1 a e (by decide) h.symm
      · exact upd_apply inj₁ hd₁ (Sum.inr e))
    (Sum.elim (fun a => Y a.1.1 a.1.2) (fun e => (tyT e).2)) (Δ := b + 2) (g := g) (L := L) hg hL
    (by
      intro i v
      rw [tail₂, slots_balance]
      refine Eq.trans ?_ (card_movers (fun a : Slot b × Fin n => hat (FF 1) a.1 a.2 ≠ a.2)
        (fun a => Y a.1 a.2) (fun e => (tyT e).2) (fun a => hat (FF 1) a.1 a.2)
        (fun e => hat (FF 2) e.1 e.2) i v).symm
      refine congrArg₂ (· + ·)
        (card_slots (fun l u => hat (FF 1) l u ≠ u ∧ Y l u = i) (hat (FF 1)) v).symm ?_
      refine Eq.trans ?_ (card_slots (fun l u => (!Y l ((hat (FF 1) l)⁻¹ (hat (FF 2) l u))) = i)
        (hat (FF 2)) v).symm
      simp)
    (by
      intro i v
      rw [tail₂]
      refine slots_le _ _ _ _ ?_
      simp only [hY, Bool.not_not]
      cases i <;> decide)
    (by
      intro i
      refine (no2 i).mono ?_
      rintro u v ⟨-, (a | e), e1, e2, e3⟩
      · refine Or.inl ⟨a.1.1, ⟨?_, ?_⟩, ?_⟩
        · rw [← e2]
          exact a.2
        · rw [← e2]
          exact e1
        · rw [← e2]
          exact e3
      · exact Or.inr ⟨e, Set.mem_univ _, e1, e2, e3⟩)
  have hfin : upd (upd p it₁ hd₁) it₂ hd₂ = q := by
    funext j
    by_cases hj2 : ∃ e, it₂ e = j
    · obtain ⟨e, rfl⟩ := hj2
      rw [upd_apply inj₂]
      rcases e with a | e
      exacts [(hDq 1 a).symm, (htq e).symm]
    · rw [upd_of_not _ hj2]
      by_cases hj1 : ∃ e, it₁ e = j
      · obtain ⟨e, rfl⟩ := hj1
        rw [upd_apply inj₁]
        rcases e with a | e
        · exact (hDq 0 a).symm
        · exact absurd ⟨Sum.inr e, rfl⟩ hj2
      · rw [upd_of_not _ hj1]
        exact (hcover j (fun a h => hj1 ⟨Sum.inl a, h⟩) (fun a h => hj2 ⟨Sum.inl a, h⟩)
          (fun e h => hj2 ⟨Sum.inr e, h⟩)).symm
  refine ⟨_, s2.trans s1, ?_, w1.append w2, ?_⟩
  · rw [hfin]
    exact h6
  · rw [SimpleGraph.Walk.length_append]
    omega

end PartitionPolytope
