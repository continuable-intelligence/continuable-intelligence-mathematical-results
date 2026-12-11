import PartitionDiameter.Stage

/-!
# Distances: single steps, subsets of items, relabelled and merged clusters
-/

set_option autoImplicit false

namespace PartitionPolytope

open Equiv Equiv.Perm

/-- `q` is at distance at most `t` from `p`. -/
def Within {α β : Type*} (p q : α → β) (t : ℕ) : Prop :=
  ∃ w : (exchangeGraph α β).Walk p q, w.length ≤ t

variable {α β γ E : Type*}

theorem Within.refl (p : α → β) (t : ℕ) : Within p p t := ⟨SimpleGraph.Walk.nil, by simp⟩

theorem Within.mono {p q : α → β} {t t' : ℕ} (h : Within p q t) (ht : t ≤ t') : Within p q t' := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans ht⟩

theorem Within.trans {p q r : α → β} {t t' : ℕ} (h : Within p q t) (h' : Within q r t') :
    Within p r (t + t') := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem Within.of_perm {p : α → β} {τ : Perm α} (h : τ = 1 ∨ τ.IsCycle) (hb : Balanced p τ) :
    Within p (p ∘ τ) 1 := by
  rcases h with rfl | h
  · exact Within.refl _ _
  · have hadj : (exchangeGraph α β).Adj p (p ∘ τ) := ⟨τ, h, hb, rfl⟩
    exact ⟨hadj.toWalk, by simp⟩

/-- A walk is transported by a map of partitions that respects exchanges. -/
theorem Within.map {α' β' : Type*} (f : (α → β) → (α' → β'))
    (hf : ∀ p q, Move p q → Move (f p) (f q)) {p q : α → β} {t : ℕ}
    (h : Within p q t) : Within (f p) (f q) t := by
  obtain ⟨w, hw⟩ := h
  have : ∃ w' : (exchangeGraph α' β').Walk (f p) (f q), w'.length = w.length :=
    ⟨w.map ⟨f, fun {a b} h => hf a b h⟩, SimpleGraph.Walk.length_map _ _⟩
  obtain ⟨w', hw'⟩ := this
  exact ⟨w', hw'.trans_le hw⟩

/-- Injective relabelling of the clusters. -/
theorem Within.comp_injective {c : β → γ} (hc : Function.Injective c) {p q : α → β} {t : ℕ}
    (h : Within p q t) : Within (c ∘ p) (c ∘ q) t :=
  Within.map (fun p => c ∘ p) (by
    rintro p _ ⟨τ, h1, h2, rfl⟩
    exact ⟨τ, h1, fun j hj k hk h => h2 hj hk (hc h), rfl⟩) h

/-- Merging clusters: a walk of the merged partitions lifts. -/
theorem Within.lift {c : β → γ} {p : α → β} {q : α → γ} {t : ℕ} (h : Within (c ∘ p) q t) :
    ∃ p' : α → β, c ∘ p' = q ∧ (∃ τ : Perm α, p' = p ∘ τ) ∧ Within p p' t := by
  obtain ⟨w, hw⟩ := h
  have key : ∀ (a b : α → γ) (w : (exchangeGraph α γ).Walk a b) (p : α → β), c ∘ p = a →
      ∃ p' : α → β, c ∘ p' = b ∧ (∃ τ : Perm α, p' = p ∘ τ) ∧ Within p p' w.length := by
    intro a b w
    induction w with
    | nil => exact fun p hp => ⟨p, hp, ⟨1, rfl⟩, Within.refl _ _⟩
    | cons hadj w ih =>
      rintro p rfl
      obtain ⟨τ, h1, h2, rfl⟩ := hadj
      obtain ⟨p', e1, ⟨τ', rfl⟩, e3⟩ := ih (p ∘ τ) rfl
      refine ⟨_, e1, ⟨τ * τ', rfl⟩, ?_⟩
      have h3 : Within p (p ∘ τ) 1 := Within.of_perm (Or.inr h1) fun j hj k hk h =>
        h2 hj hk (congrArg c h)
      exact (h3.trans e3).mono (Nat.add_comm _ _).le
  obtain ⟨p', e1, e2, e3⟩ := key _ _ w p rfl
  exact ⟨p', e1, e2, e3.mono hw⟩

/-- A walk of a subset of the items. -/
theorem Within.extend {ι : E → α} (hι : Function.Injective ι) (r : α → β) {f : E → β} {t : ℕ}
    (h : Within (r ∘ ι) f t) : Within r (upd r ι f) t := by
  classical
  have h0 : upd r ι (r ∘ ι) = r := by
    funext j
    by_cases hj : ∃ e, ι e = j
    · obtain ⟨e, rfl⟩ := hj
      exact upd_apply hι _ e
    · exact upd_of_not _ hj
  have := Within.map (upd r ι) (by
    rintro p _ ⟨τ, h1, h2, rfl⟩
    let e : E ≃ {j // ∃ e, ι e = j} := Equiv.ofInjective ι hι
    have he : ∀ x, ((e x : {j // ∃ e, ι e = j}) : α) = ι x := fun _ => rfl
    have happ : ∀ x, τ.extendDomain e (ι x) = ι (τ x) := fun x => by
      rw [← he, extendDomain_apply_image, he]
    have hnot : ∀ j, (¬ ∃ x, ι x = j) → τ.extendDomain e j = j := fun j hj =>
      extendDomain_apply_not_subtype τ e hj
    refine ⟨τ.extendDomain e, h1.extendDomain e, ?_, ?_⟩
    · have hm : ∀ j, τ.extendDomain e j ≠ j → ∃ x, ι x = j ∧ τ x ≠ x := by
        intro j hj
        by_cases hx : ∃ x, ι x = j
        · obtain ⟨x, rfl⟩ := hx
          exact ⟨x, rfl, fun h => hj (by rw [happ, h])⟩
        · exact absurd (hnot j hx) hj
      intro j hj k hk h
      obtain ⟨x, rfl, hx⟩ := hm j hj
      obtain ⟨y, rfl, hy⟩ := hm k hk
      rw [upd_apply hι, upd_apply hι] at h
      rw [h2 hx hy h]
    · funext j
      by_cases hx : ∃ x, ι x = j
      · obtain ⟨x, rfl⟩ := hx
        rw [Function.comp_apply, happ, upd_apply hι, upd_apply hι, Function.comp_apply]
      · rw [Function.comp_apply, hnot j hx, upd_of_not _ hx, upd_of_not _ hx]) h
  rwa [h0] at this

/-- One exchange, described on the clusters: the item `it v` of a moved cluster `v` is sent to
`σ v`. -/
theorem Within.step {q q' : α → β} {σ : Perm β} (hσ : σ.IsCycleOn {v | σ v ≠ v}) (it : β → α)
    (h1 : ∀ v, σ v ≠ v → q (it v) = v) (h2 : ∀ v, σ v ≠ v → q' (it v) = σ v)
    (h3 : ∀ j, (∀ v, σ v ≠ v → it v ≠ j) → q' j = q j) : Within q q' 1 := by
  classical
  let ι : {v // σ v ≠ v} → α := fun v => it v
  have hι : Function.Injective ι := fun v w h => Subtype.ext (by
    rw [← h1 v v.2, ← h1 w w.2]
    exact congrArg q h)
  have hmv : ∀ v, σ v ≠ v ↔ σ (σ v) ≠ σ v := fun v =>
    not_congr ⟨fun h => congrArg σ h, fun h => σ.injective h⟩
  let s : Perm {v // σ v ≠ v} := σ.subtypePerm fun v => (hmv v).symm
  have hs : ∀ v, ((s v : {v // σ v ≠ v}) : β) = σ v := fun _ => rfl
  have hq : upd q ι (fun v => σ v) = q' := by
    funext j
    by_cases hj : ∃ v, ι v = j
    · obtain ⟨v, rfl⟩ := hj
      rw [upd_apply hι]
      exact (h2 v v.2).symm
    · rw [upd_of_not _ hj, h3 j fun v hv h => hj ⟨⟨v, hv⟩, h⟩]
  rw [← hq]
  refine Within.extend hι q ?_
  have he : (fun v : {v // σ v ≠ v} => σ v) = (q ∘ ι) ∘ s := by
    funext v
    exact ((h1 _ (s v).2).trans (hs v)).symm
  rw [he]
  refine Within.of_perm ?_ fun v _ w _ h => Subtype.ext ?_
  · by_cases hn : Nonempty {v // σ v ≠ v}
    · obtain ⟨v₀⟩ := hn
      right
      refine ⟨v₀, fun h => v₀.2 (congrArg Subtype.val h), fun v _ => ?_⟩
      obtain ⟨k, hk⟩ := hσ.2 v₀.2 v.2
      refine ⟨k, Subtype.ext ?_⟩
      rw [subtypePerm_zpow, subtypePerm_apply]
      exact hk
    · left
      ext v
      exact absurd ⟨v⟩ hn
  · have h' : q (it v) = q (it w) := h
    rwa [h1 v v.2, h1 w w.2] at h'

/-- Steps indexed by a finite type. -/
theorem Within.steps {X : Type*} [Fintype X] [DecidableEq X] (pos : Finset X → α → β)
    (h : ∀ P x, x ∉ P → Within (pos P) (pos (insert x P)) 1) :
    Within (pos ∅) (pos Finset.univ) (Fintype.card X) := by
  have key : ∀ P : Finset X, Within (pos ∅) (pos P) P.card := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact Within.refl _ _
    | insert x P hx ih =>
      rw [Finset.card_insert_of_notMem hx]
      exact ih.trans (h P x hx)
  exact key _

end PartitionPolytope
