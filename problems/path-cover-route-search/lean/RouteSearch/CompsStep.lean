import RouteSearch.Comps

/-!
# Covers and slides on the components
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} {B : ℕ}

theorem plug_of_mem {D : RT V} {r : V} (hr : r ∈ D.verts) :
    ∃ X M, D = plug X (node r M) := by
  obtain ⟨X, d, h1, h2⟩ := exists_ctx (x := r) D [] hr
  obtain ⟨v, M⟩ := d
  rw [root_node] at h1
  subst h1
  exact ⟨X, M, h2.symm⟩

theorem ups_same {X : Ctx V} {r : V} {M : List (RT V)} (hg : Good (plug X (node r M))) :
    List.Forall₂ (Same B) (ups X ++ M) (upl X ++ M) := by
  have hM : List.Forall₂ (Same B) M M := List.forall₂_same.2 fun c _ => Same.refl c
  cases X with
  | nil => exact hM
  | cons e X =>
    obtain ⟨w, R₁, R₂⟩ := e
    exact List.Forall₂.cons (same_foc X _ (good_remove hg)) hM

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons h1 _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, h1⟩
    · obtain ⟨b, hb, hR⟩ := ih ha
      exact ⟨b, by simp [hb], hR⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h1⟩
    · obtain ⟨a, ha, hR⟩ := ih hb
      exact ⟨a, by simp [ha], hR⟩

/-- removing one vertex of a tree -/
theorem cutv {D : RT V} (hg : Good D) {r : V} (hr : r ∈ D.verts) :
    ∃ L, Same B D (node r L) ∧ List.Forall₂ (Same B) (comps {r} D) L := by
  obtain ⟨X, M, rfl⟩ := plug_of_mem hr
  refine ⟨upl X ++ M, same_foc X (node r M) hg, ?_⟩
  rw [comps_one X hg]
  exact ups_same hg

theorem comps_of_notMem {D : RT V} {r : V} (hr : r ∉ D.verts) : comps {r} D = [D] :=
  comps_disjoint fun _ hx hxr => hr (Finset.mem_singleton.1 hxr ▸ hx)

theorem ok_one {D : RT V} (hg : Good D) {r : V} {S : Finset V} (hS : r ∈ S) :
    ok B S D ↔ ∀ d ∈ comps {r} D, ok B S d := by
  by_cases hr : r ∈ D.verts
  · obtain ⟨L, h1, h2⟩ := cutv (B := B) hg hr
    rw [h1.ok S, ok_node]
    constructor
    · intro h d hd
      obtain ⟨c, hc, hs⟩ := forall₂_left h2 hd
      exact (hs.ok S).2 (h.1 c hc)
    · intro h
      refine ⟨fun c hc => ?_, Or.inl hS⟩
      obtain ⟨d, hd, hs⟩ := forall₂_right h2 hc
      exact (hs.ok S).1 (h d hd)
  · rw [comps_of_notMem hr]; simp

theorem adj_one {D : RT V} (hg : Good D) {r : V} {d : RT V} (hd : d ∈ comps {r} D) {a b : V}
    (h : Adj d a b) : Adj D a b := by
  by_cases hr : r ∈ D.verts
  · obtain ⟨L, h1, h2⟩ := cutv (B := 0) hg hr
    obtain ⟨c, hc, hs⟩ := forall₂_left h2 hd
    exact (h1.adj a b).2 (Adj.sub hc ((hs.adj a b).1 h))
  · rw [comps_of_notMem hr, List.mem_singleton] at hd
    exact hd ▸ h

theorem step_one {D : RT V} (hg : Good D) {r : V} {S S' : Finset V} (hS : r ∈ S) (hS' : r ∈ S')
    (h : Step B D S S') : ∃ d ∈ comps {r} D, Step B d S S' := by
  by_cases hr : r ∈ D.verts
  · obtain ⟨L, h1, h2⟩ := cutv (B := B) hg hr
    rcases step_cases (h1.good hg) (h1.step h) with ⟨c, hc, hs, _⟩ | ⟨_, _, _, _, hn, _⟩ |
      ⟨_, _, _, _, hn, _⟩
    · obtain ⟨d, hd, hsm⟩ := forall₂_right h2 hc
      exact ⟨d, hd, hsm.symm.step hs⟩
    · exact absurd hS' hn
    · exact absurd hS hn
  · rw [comps_of_notMem hr]
    exact ⟨D, by simp, h⟩

theorem mem_comps_insert [DecidableEq V] {F : Finset V} {r : V} {t d : RT V} :
    d ∈ comps (insert r F) t ↔ ∃ D ∈ comps F t, d ∈ comps {r} D := by
  rw [(comps_insert F r t).mem_iff, List.mem_flatMap]

theorem ok_comps {t : RT V} (hg : Good t) {S : Finset V} (F : Finset V) : F ⊆ S →
    (ok B S t ↔ ∀ D ∈ comps F t, ok B S D) := by
  induction F using Finset.induction_on with
  | empty => intro _; rw [comps_empty]; simp
  | insert r F _ ih =>
    intro h
    rw [ih fun x hx => h (Finset.mem_insert_of_mem hx)]
    have hr : r ∈ S := h (Finset.mem_insert_self _ _)
    constructor
    · intro h1 d hd
      obtain ⟨D, hD, hd⟩ := mem_comps_insert.1 hd
      exact (ok_one (good_comps hg hD) hr).1 (h1 D hD) d hd
    · intro h1 D hD
      exact (ok_one (good_comps hg hD) hr).2 fun d hd => h1 d (mem_comps_insert.2 ⟨D, hD, hd⟩)

theorem adj_comps {t : RT V} (hg : Good t) (F : Finset V) : ∀ D ∈ comps F t, ∀ a b, Adj D a b →
    Adj t a b := by
  induction F using Finset.induction_on with
  | empty => rw [comps_empty]; simp
  | insert r F _ ih =>
    intro d hd a b h
    obtain ⟨D, hD, hd⟩ := mem_comps_insert.1 hd
    exact ih D hD a b (adj_one (good_comps hg hD) hd h)

theorem step_comps {t : RT V} (hg : Good t) {S S' : Finset V} (h : Step B t S S') (F : Finset V) :
    F ⊆ S → F ⊆ S' → ∃ D ∈ comps F t, Step B D S S' := by
  induction F using Finset.induction_on with
  | empty => rw [comps_empty]; exact fun _ _ => ⟨t, by simp, h⟩
  | insert r F _ ih =>
    intro h1 h2
    obtain ⟨D, hD, hs⟩ := ih (fun x hx => h1 (Finset.mem_insert_of_mem hx))
      (fun x hx => h2 (Finset.mem_insert_of_mem hx))
    obtain ⟨d, hd, hs'⟩ := step_one (good_comps hg hD) (h1 (Finset.mem_insert_self _ _))
      (h2 (Finset.mem_insert_self _ _)) hs
    exact ⟨d, mem_comps_insert.2 ⟨D, hD, hd⟩, hs'⟩

/-- a slide inside one component changes nothing elsewhere -/
theorem Step.off {t : RT V} {S S' : Finset V} (h : Step B t S S') {D : RT V} (hD : Step B D S S')
    (hs : ∀ x ∈ D.verts, x ∈ t.verts) {x : V} (hx : x ∈ t.verts) (hxD : x ∉ D.verts) :
    x ∈ S ↔ x ∈ S' := by
  obtain ⟨_, _, a, b, hab, ha, hb, ha', hb', hxx⟩ := h
  obtain ⟨_, _, a', b', hab', ha1, hb1, ha1', hb1', _⟩ := hD
  have e1 : a' = a := by
    by_contra hne
    have : a' ≠ b := fun e => hb (e ▸ ha1)
    exact ha1' ((hxx a' (hs _ hab'.mem.1) hne this).1 ha1)
  have e2 : b' = b := by
    by_contra hne
    have : b' ≠ a := fun e => hb1 (e ▸ ha)
    exact hb1 ((hxx b' (hs _ hab'.mem.2) this hne).2 hb1')
  subst e1; subst e2
  exact hxx x hx (fun e => hxD (e ▸ hab'.mem.1)) (fun e => hxD (e ▸ hab'.mem.2))

theorem step_comps_W {t : RT V} (hg : Good t) {S S' : Finset V} (h : Step B t S S') {F : Finset V}
    (h1 : F ⊆ S) (h2 : F ⊆ S') {D : RT V} (hD : D ∈ comps F t) : W B D 1 S S' := by
  obtain ⟨D', hD', hs⟩ := step_comps hg h F h1 h2
  by_cases e : D = D'
  · subst e; exact W.one hs
  · refine W.nil ((ok_comps hg F h1).1 h.1 D hD) fun x hx => ?_
    refine h.off hs (fun y hy => (mem_comps_verts hD' hy).1) (mem_comps_verts hD hx).1 fun hx' => ?_
    exact e (comps_eq hg hD hD' hx hx')

/-- a slide inside a component is a slide of the tree -/
theorem lift_comps {t : RT V} (hg : Good t) {F S S' : Finset V} (hF : F ⊆ S) (hok : ok B S t)
    {D : RT V} (hD : D ∈ comps F t) (h : Step B D S S') (ho : ∀ x, x ∉ D.verts → (x ∈ S ↔ x ∈ S')) :
    Step B t S S' ∧ F ⊆ S' := by
  have hF' : F ⊆ S' := fun x hx => (ho x fun hxD => (mem_comps_verts hD hxD).2 hx).1 (hF hx)
  refine ⟨⟨hok, (ok_comps hg F hF').2 fun D' hD' => ?_, ?_⟩, hF'⟩
  · by_cases e : D' = D
    · subst e; exact h.2.1
    · have he : Eqv D' S S' := fun x hx => ho x fun hx' => e (comps_eq hg hD' hD hx hx')
      exact he.ok_iff.1 ((ok_comps hg F hF).1 hok D' hD')
  · obtain ⟨_, _, a, b, hab, ha, hb, ha', hb', hxx⟩ := h
    refine ⟨a, b, adj_comps hg F D hD a b hab, ha, hb, ha', hb', fun x _ hxa hxb => ?_⟩
    by_cases hx : x ∈ D.verts
    · exact hxx x hx hxa hxb
    · exact ho x hx

theorem W_comps {t : RT V} (hg : Good t) {F : Finset V} {D : RT V} (hD : D ∈ comps F t) {m : ℕ}
    {S S' : Finset V} (h : W B D m S S') : ∀ R : Finset V, Eqv D R S → F ⊆ R → ok B R t →
    ∃ R', W B t m R R' ∧ F ⊆ R' ∧ Eqv D R' S' ∧ ∀ x, x ∉ D.verts → (x ∈ R ↔ x ∈ R') := by
  induction h with
  | nil h1 h2 =>
    intro R e hF hok
    exact ⟨R, W.nil hok (Eqv.refl _ _), hF, e.trans h2, fun _ _ => Iff.rfl⟩
  | @step m S₁ S₂ S₃ h1 _ ih =>
    intro R e hF hok
    have e2 : Eqv D (patch D R S₂) S₂ := fun x hx => mem_patch_of_mem hx
    have ho : ∀ x, x ∉ D.verts → (x ∈ R ↔ x ∈ patch D R S₂) := fun x hx =>
      (mem_patch_of_notMem hx).symm
    have hs : Step B D R (patch D R S₂) := by
      have := (h1.congr_left e.symm)
      exact (this.symm.congr_left e2.symm).symm
    obtain ⟨h3, h4⟩ := lift_comps hg hF hok hD hs ho
    obtain ⟨R', a1, a2, a3, a4⟩ := ih _ e2 h4 h3.2.1
    exact ⟨R', W.step h3 a1, a2, a3, fun x hx => (ho x hx).trans (a4 x hx)⟩

theorem dec_cut [LinearOrder V] (F : Finset V) (t : RT V) : Dec t → Dec (cut F t) ∧
    ∀ D ∈ low F t, Dec D := by
  induction t using ind with
  | h v L ih =>
    intro h
    rw [dec_node] at h
    have hmem : ∀ c ∈ L, ∀ D ∈ top F c, D = cut F c := fun c _ D hD => by
      unfold top at hD; split at hD <;> simp_all
    constructor
    · rw [cut_node, dec_node]
      constructor <;> intro D hD <;> obtain ⟨c, hc, hD⟩ := List.mem_flatMap.1 hD <;>
        rw [hmem c hc D hD]
      · exact (ih c hc (h.1 c hc)).1
      · rw [root_cut]; exact h.2 c hc
    · intro D hD
      rw [low_node, List.mem_flatMap] at hD
      obtain ⟨c, hc, hD⟩ := hD
      rcases List.mem_append.1 hD with hD | hD
      · split at hD
        · rw [hmem c hc D hD]; exact (ih c hc (h.1 c hc)).1
        · simp at hD
      · exact (ih c hc (h.1 c hc)).2 D hD

theorem dec_comps [LinearOrder V] {F : Finset V} {t : RT V} (h : Dec t) {D : RT V}
    (hD : D ∈ comps F t) : Dec D := by
  rcases List.mem_append.1 hD with hD | hD
  · unfold top at hD
    split at hD
    · simp at hD
    · rw [List.mem_singleton.1 hD]; exact (dec_cut F t h).1
  · exact (dec_cut F t h).2 D hD

end RT

end RouteSearch
