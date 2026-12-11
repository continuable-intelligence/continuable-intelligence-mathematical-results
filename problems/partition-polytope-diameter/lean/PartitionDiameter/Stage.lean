import PartitionDiameter.Girth

/-!
# Stages, layers of clusters, labels
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

variable {α β E : Type*}

open Classical in
/-- The items `it e` are sent to the clusters `hd e`. -/
noncomputable def upd (r : α → β) (it : E → α) (hd : E → β) (j : α) : β :=
  if h : ∃ e, it e = j then hd h.choose else r j

theorem upd_apply {r : α → β} {it : E → α} (hit : Function.Injective it) (hd : E → β) (e : E) :
    upd r it hd (it e) = hd e := by
  have h : ∃ e', it e' = it e := ⟨e, rfl⟩
  rw [upd, dif_pos h, hit h.choose_spec]

theorem upd_of_not {r : α → β} {it : E → α} (hd : E → β) {j : α} (h : ¬ ∃ e, it e = j) :
    upd r it hd j = r j := dif_neg h

theorem arc_upd {r : α → β} {it : E → α} (hit : Function.Injective it) {tl hd : E → β}
    (htl : ∀ e, r (it e) = tl e) {u v : β} (h : Arc r (upd r it hd) u v) :
    u ≠ v ∧ ∃ e, tl e = u ∧ hd e = v := by
  obtain ⟨huv, j, h1, h2⟩ := h
  refine ⟨huv, ?_⟩
  by_cases hj : ∃ e, it e = j
  · obtain ⟨e, rfl⟩ := hj
    exact ⟨e, (htl e).symm.trans h1, by rwa [upd_apply hit] at h2⟩
  · rw [upd_of_not hd hj] at h2
    exact absurd (h1.symm.trans h2) huv

section Fin

variable [Fintype α] [DecidableEq β] [Fintype E]

theorem shape_upd {r : α → β} {it : E → α} (hit : Function.Injective it) {tl hd : E → β}
    (htl : ∀ e, r (it e) = tl e) (hc : ∀ v, #{e | tl e = v} = #{e | hd e = v}) :
    shape (upd r it hd) = shape r := by
  classical
  funext v
  have key : ∀ (r' : α → β) (f : E → β), (∀ e, r' (it e) = f e) → (∀ j, (¬ ∃ e, it e = j) →
      r' j = r j) → shape r' v = #{e | f e = v} + #{j | (¬ ∃ e, it e = j) ∧ r j = v} := by
    intro r' f h1 h2
    have h3 : #{e | f e = v} = #{j | (∃ e, it e = j) ∧ r' j = v} := by
      rw [← Finset.card_image_of_injective _ hit]
      congr 1
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨⟨e, rfl⟩, (h1 e).trans he⟩
      · rintro ⟨⟨e, rfl⟩, he⟩
        exact ⟨e, (h1 e).symm.trans he, rfl⟩
    have h4 : #{j | (¬ ∃ e, it e = j) ∧ r j = v} = #{j | (¬ ∃ e, it e = j) ∧ r' j = v} := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hj => by rw [h2 j hj]
    rw [h3, h4, shape, ← Finset.card_filter_add_card_filter_not (s := ({j | r' j = v} : Finset α))
      (fun j => ∃ e, it e = j), Finset.filter_filter, Finset.filter_filter]
    simp only [and_comm]
  rw [key _ hd (fun e => upd_apply hit hd e) (fun j hj => upd_of_not hd hj),
    key r tl htl (fun _ _ => rfl), hc]

theorem outDegree_upd {r : α → β} {it : E → α} {tl hd : E → β}
    (htl : ∀ e, r (it e) = tl e) (v : β) :
    outDegree r (upd r it hd) v ≤ #{e | tl e = v} := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := it))
  intro j hj
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
  by_cases hj : ∃ e, it e = j
  · obtain ⟨e, rfl⟩ := hj
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (htl e).symm.trans h1⟩)
  · rw [upd_of_not hd hj] at h2
    exact absurd h1 h2

/-- Two phases. -/
theorem exists_walk_stage [Fintype β] {r : α → β} {it : E → α} (hit : Function.Injective it)
    {tl hd : E → β} (htl : ∀ e, r (it e) = tl e) (lab : E → Bool) {Δ g L : ℕ} (hg : 0 < g)
    (hL : Δ ≤ g * L)
    (hc : ∀ i v, #{e | lab e = i ∧ tl e = v} = #{e | lab e = i ∧ hd e = v})
    (hΔ : ∀ i v, #{e | lab e = i ∧ tl e = v} ≤ Δ)
    (hno : ∀ i, NoShort (fun u v => u ≠ v ∧ ∃ e, lab e = i ∧ tl e = u ∧ hd e = v) g) :
    shape (upd r it hd) = shape r ∧ ∃ w : (exchangeGraph α β).Walk r (upd r it hd),
      2 * w.length ≤ 2 * (2 * Δ + 3 * L + 1) := by
  classical
  have cnt : ∀ (i : Bool) (f : E → β) (v : β),
      #{e : {e // lab e = i} | f e = v} = #{e | lab e = i ∧ f e = v} := by
    intro i f v
    rw [← Finset.card_map (Function.Embedding.subtype fun e => lab e = i)]
    congr 1
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  have phase : ∀ (i : Bool) (r' : α → β), (∀ e, lab e = i → r' (it e) = tl e) →
      shape (upd r' (fun e : {e // lab e = i} => it e) (fun e => hd e)) = shape r' ∧
      ∃ w : (exchangeGraph α β).Walk r'
        (upd r' (fun e : {e // lab e = i} => it e) (fun e => hd e)),
        2 * w.length ≤ 2 * Δ + 3 * L + 1 := by
    intro i r' hr'
    have hit' : Function.Injective fun e : {e // lab e = i} => it e :=
      hit.comp Subtype.val_injective
    have htl' : ∀ e : {e // lab e = i}, r' (it e) = tl e := fun e => hr' e e.2
    have hs : shape (upd r' (fun e : {e // lab e = i} => it e) (fun e => hd e)) = shape r' :=
      shape_upd hit' htl' fun v => by rw [cnt i tl v, cnt i hd v, hc]
    refine ⟨hs, exists_walk_girth hs.symm (fun v => ?_) hg hL ((hno i).mono ?_)⟩
    · exact (outDegree_upd htl' v).trans (by rw [cnt i tl v]; exact hΔ i v)
    · intro u v h
      obtain ⟨huv, e, h1, h2⟩ := arc_upd hit' htl' h
      exact ⟨huv, e, e.2, h1, h2⟩
  obtain ⟨s1, w1, hw1⟩ := phase true r fun e _ => htl e
  have hmid : ∀ e, lab e = false →
      upd r (fun e : {e // lab e = true} => it e) (fun e => hd e) (it e) = tl e := by
    intro e he
    rw [upd_of_not, htl]
    rintro ⟨e', he'⟩
    have := hit he'
    rw [← this, e'.2] at he
    exact absurd he (by decide)
  have h2 := phase false _ hmid
  have heq : upd (upd r (fun e : {e // lab e = true} => it e) (fun e => hd e))
      (fun e : {e // lab e = false} => it e) (fun e => hd e) = upd r it hd := by
    funext j
    by_cases hj : ∃ e, it e = j
    · obtain ⟨e, rfl⟩ := hj
      rw [upd_apply hit]
      cases he : lab e with
      | false =>
        exact upd_apply (it := fun e : {e // lab e = false} => it e)
          (hit.comp Subtype.val_injective) (fun e => hd e) ⟨e, he⟩
      | true =>
        rw [upd_of_not]
        · exact upd_apply (it := fun e : {e // lab e = true} => it e)
            (hit.comp Subtype.val_injective) (fun e => hd e) ⟨e, he⟩
        · rintro ⟨e', he'⟩
          have := hit he'
          rw [← this, e'.2] at he
          exact absurd he (by decide)
    · rw [upd_of_not hd hj, upd_of_not, upd_of_not]
      · rintro ⟨e, he⟩
        exact hj ⟨e, he⟩
      · rintro ⟨e, he⟩
        exact hj ⟨e, he⟩
  rw [heq] at h2
  obtain ⟨s2, w2, hw2⟩ := h2
  refine ⟨s2.trans s1, w1.append w2, ?_⟩
  rw [SimpleGraph.Walk.length_append]
  omega

end Fin

/-- Layers as permutations of the clusters. -/
theorem exists_layerPerms [Fintype α] [DecidableEq β] [Fintype β] [Nonempty α] :
    ∀ (s K : ℕ) (p p' : α → β), shape p = shape p' → (∀ v, outDegree p p' v ≤ K + s) →
    ∃ (F : Fin s → Equiv.Perm β) (it : Fin s → β → α) (q : α → β),
      (∀ l v, F l v ≠ v → p (it l v) = v ∧ p' (it l v) = F l v) ∧
      (∀ l v l' v', F l v ≠ v → F l' v' ≠ v' → it l v = it l' v' → l = l') ∧
      (∀ l v, F l v ≠ v → q (it l v) = p' (it l v)) ∧
      (∀ j, (∀ l v, F l v ≠ v → it l v ≠ j) → q j = p j) ∧
      shape q = shape p' ∧ ∀ v, outDegree q p' v ≤ K
  | 0, K, p, p', hs, hK => ⟨Fin.elim0, Fin.elim0, p, fun l => l.elim0, fun l => l.elim0,
      fun l => l.elim0, fun _ _ => rfl, hs, hK⟩
  | s + 1, K, p, p', hs, hK => by
    classical
    obtain ⟨π, hb, hm, hp, hκ⟩ := exists_layer (κ := K + s) hs (fun v => hK v)
    obtain ⟨F, it, q, h1, h2, h3, h4, h5, h6⟩ := exists_layerPerms s K (p ∘ π) p'
      ((shape_comp_perm p π).trans hs) hκ
    let f : β → β := fun v => if h : ∃ j, π j ≠ j ∧ p j = v then p (π h.choose) else v
    have hf : ∀ j, π j ≠ j → f (p j) = p (π j) := by
      intro j hj
      have h : ∃ j', π j' ≠ j' ∧ p j' = p j := ⟨j, hj, rfl⟩
      change (if h : ∃ j', π j' ≠ j' ∧ p j' = p j then p (π h.choose) else p j) = _
      rw [dif_pos h, hb h.choose_spec.1 hj h.choose_spec.2]
    have hf' : ∀ v, (¬ ∃ j, π j ≠ j ∧ p j = v) → f v = v := fun v hv => dif_neg hv
    have hmv : ∀ j, π j ≠ j → π (π j) ≠ π j := fun j hj h => hj (π.injective h)
    have hinj : Function.Injective f := by
      intro v w hvw
      by_cases hv : ∃ j, π j ≠ j ∧ p j = v
      · obtain ⟨j, hj, rfl⟩ := hv
        by_cases hw : ∃ j, π j ≠ j ∧ p j = w
        · obtain ⟨k, hk, rfl⟩ := hw
          rw [hf j hj, hf k hk] at hvw
          rw [π.injective (hb (hmv j hj) (hmv k hk) hvw)]
        · rw [hf j hj, hf' w hw] at hvw
          exact absurd ⟨π j, hmv j hj, hvw⟩ hw
      · by_cases hw : ∃ j, π j ≠ j ∧ p j = w
        · obtain ⟨k, hk, rfl⟩ := hw
          rw [hf k hk, hf' v hv] at hvw
          exact absurd ⟨π k, hmv k hk, hvw.symm⟩ hv
        · rwa [hf' v hv, hf' w hw] at hvw
    let F₀ : Equiv.Perm β := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    have hF₀ : ∀ v, F₀ v = f v := fun _ => rfl
    let it₀ : β → α := fun v => if h : ∃ j, π j ≠ j ∧ p j = v then h.choose
      else Classical.arbitrary α
    have hit₀ : ∀ v, F₀ v ≠ v → π (it₀ v) ≠ it₀ v ∧ p (it₀ v) = v := by
      intro v hv
      have h : ∃ j, π j ≠ j ∧ p j = v := by
        by_contra hc
        exact hv (hf' v hc)
      have e : it₀ v = h.choose := dif_pos h
      rw [e]
      exact h.choose_spec
    have hit₀' : ∀ j, π j ≠ j → it₀ (p j) = j ∧ F₀ (p j) ≠ p j := by
      intro j hj
      have h : ∃ j', π j' ≠ j' ∧ p j' = p j := ⟨j, hj, rfl⟩
      have e : it₀ (p j) = h.choose := dif_pos h
      refine ⟨by rw [e]; exact hb h.choose_spec.1 hj h.choose_spec.2, ?_⟩
      rw [hF₀, hf j hj, hp j hj]
      exact (hm j hj).symm
    have hfix : ∀ l v, F l v ≠ v → π (it l v) = it l v := by
      intro l v hv
      by_contra hc
      obtain ⟨e1, e2⟩ := h1 l v hv
      have := hp _ hc
      rw [Function.comp_apply] at e1
      exact hv (by rw [← e2, ← this, e1])
    have h1' : ∀ l v, F l v ≠ v → p (it l v) = v ∧ p' (it l v) = F l v := by
      intro l v hv
      obtain ⟨e1, e2⟩ := h1 l v hv
      rw [Function.comp_apply, hfix l v hv] at e1
      exact ⟨e1, e2⟩
    refine ⟨Fin.cons F₀ F, Fin.cons it₀ it, q, ?_, ?_, ?_, ?_, h5, h6⟩
    · intro l v
      cases l using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        intro hv
        obtain ⟨e1, e2⟩ := hit₀ v hv
        refine ⟨e2, ?_⟩
        rw [← hp _ e1, ← hf _ e1, e2, hF₀]
      | succ l =>
        simp only [Fin.cons_succ]
        exact h1' l v
    · intro l v l' v'
      cases l using Fin.cases with
      | zero =>
        cases l' using Fin.cases with
        | zero => exact fun _ _ _ => rfl
        | succ l' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          intro hv hv' h
          exact absurd (h ▸ hfix l' v' hv') (hit₀ v hv).1
      | succ l =>
        cases l' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          intro hv hv' h
          exact absurd (h ▸ hfix l v hv) (hit₀ v' hv').1
        | succ l' =>
          simp only [Fin.cons_succ]
          intro hv hv' h
          rw [h2 l v l' v' hv hv' h]
    · intro l v
      cases l using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        intro hv
        obtain ⟨e1, e2⟩ := hit₀ v hv
        rw [h4, Function.comp_apply, hp _ e1]
        intro l w hw h
        exact e1 (h ▸ hfix l w hw)
      | succ l =>
        simp only [Fin.cons_succ]
        exact h3 l v
    · intro j hj
      have hj0 : π j = j := by
        by_contra hc
        obtain ⟨e1, e2⟩ := hit₀' j hc
        exact hj 0 (p j) (by simpa using e2) (by simpa using e1)
      rw [h4 j fun l v hv => by simpa using hj l.succ v (by simpa using hv),
        Function.comp_apply, hj0]

/-- A discrete intermediate value. -/
theorem exists_small (f : ℕ → ℤ) (n : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hstep : ∀ t < n, |f (t + 1) - f t| ≤ B) (hend : f n = -f 0) : ∃ t, |f t| ≤ B := by
  have key : ∀ f : ℕ → ℤ, (∀ t < n, |f (t + 1) - f t| ≤ B) → f n = -f 0 → 0 ≤ f 0 →
      ∃ t, |f t| ≤ B := by
    intro f hstep hend h0
    by_contra hcon
    push Not at hcon
    have hall : ∀ t ≤ n, 0 < f t := by
      intro t
      induction t with
      | zero =>
        intro _
        have := hcon 0
        rcases eq_or_lt_of_le h0 with h | h
        · rw [← h, abs_zero] at this
          omega
        · exact h
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hstep t (by omega)
        have h3 := hcon t
        rw [abs_of_pos h1] at h3
        rw [abs_le] at h2
        omega
    have := hall n le_rfl
    omega
  rcases le_total 0 (f 0) with h | h
  · exact key f hstep hend h
  · obtain ⟨t, ht⟩ := key (fun t => -f t) (fun t ht => by
      rw [neg_sub_neg, abs_sub_comm]; exact hstep t ht) (by simp [hend]) (by omega)
    exact ⟨t, by rwa [abs_neg] at ht⟩

theorem noShort_of_key {R : β → β → Prop} (k : β → ℤ) (h : ∀ u v, R u v → k u < k v) (g : ℕ) :
    NoShort R g := by
  have key : ∀ (m : ℕ) (u v : β), Wk R (m + 1) u v → k u < k v := by
    intro m
    induction m with
    | zero =>
      rintro u v ⟨w, hw, rfl⟩
      exact h _ _ hw
    | succ m ih =>
      rintro u v ⟨w, hw, hw'⟩
      exact (h _ _ hw).trans (ih _ _ hw')
  intro m h0 _ v hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h0
  exact lt_irrefl _ (key m v v hv)

end PartitionPolytope
