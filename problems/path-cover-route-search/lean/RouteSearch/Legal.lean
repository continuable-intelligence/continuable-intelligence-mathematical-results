import RouteSearch.Closure

/-!
# Lists of slides

`Q B t l m S S'`: the list `l` of at most `m` slides is legal in `t` from `S` and ends in `S'`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type} {B : ℕ}

/-- the slide from `a` to `b` -/
def StepAt (B : ℕ) (t : RT V) (a b : V) (S S' : Finset V) : Prop :=
  ok B S t ∧ ok B S' t ∧ Adj t a b ∧ a ∈ S ∧ b ∉ S ∧ a ∉ S' ∧ b ∈ S' ∧
    ∀ x ∈ t.verts, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ S')

theorem StepAt.step {t : RT V} {a b : V} {S S' : Finset V} (h : StepAt B t a b S S') :
    Step B t S S' := ⟨h.1, h.2.1, a, b, h.2.2⟩

theorem StepAt.symm {t : RT V} {a b : V} {S S' : Finset V} (h : StepAt B t a b S S') :
    StepAt B t b a S' S := by
  obtain ⟨h1, h2, hab, ha, hb, ha', hb', hx⟩ := h
  exact ⟨h2, h1, hab.symm, hb', ha', hb, ha, fun x hxt h1 h2 => (hx x hxt h2 h1).symm⟩

inductive Leg (B : ℕ) (t : RT V) : List (V × V) → Finset V → Finset V → Prop
  | nil {S S' : Finset V} : ok B S t → Eqv t S S' → Leg B t [] S S'
  | cons {a b : V} {l : List (V × V)} {S S' S'' : Finset V} : StepAt B t a b S S' →
      Leg B t l S' S'' → Leg B t ((a, b) :: l) S S''

theorem StepAt.congr_left {t : RT V} {a b : V} {S S' S₁ : Finset V} (h : StepAt B t a b S S')
    (e : Eqv t S S₁) : StepAt B t a b S₁ S' := by
  obtain ⟨h1, h2, hab, ha, hb, ha', hb', hx⟩ := h
  exact ⟨e.ok_iff.1 h1, h2, hab, (e a hab.mem.1).1 ha, fun h => hb ((e b hab.mem.2).2 h), ha',
    hb', fun x hxt h1 h2 => (e x hxt).symm.trans (hx x hxt h1 h2)⟩

theorem StepAt.congr_right {t : RT V} {a b : V} {S S' S₁ : Finset V} (h : StepAt B t a b S S')
    (e : Eqv t S' S₁) : StepAt B t a b S S₁ := (h.symm.congr_left e).symm

theorem Leg.congr_left {t : RT V} {l : List (V × V)} {S S' S₁ : Finset V} (h : Leg B t l S S')
    (e : Eqv t S S₁) : Leg B t l S₁ S' := by
  cases h with
  | nil h1 h2 => exact Leg.nil (e.ok_iff.1 h1) (e.symm.trans h2)
  | cons h1 h2 => exact Leg.cons (h1.congr_left e) h2

theorem Leg.congr_right {t : RT V} {l : List (V × V)} {S S' S₁ : Finset V} (h : Leg B t l S S')
    (e : Eqv t S' S₁) : Leg B t l S S₁ := by
  induction h with
  | nil h1 h2 => exact Leg.nil h1 (h2.trans e)
  | cons h1 _ ih => exact Leg.cons h1 (ih e)

theorem Leg.W {t : RT V} {l : List (V × V)} {S S' : Finset V} (h : Leg B t l S S') :
    W B t l.length S S' := by
  induction h with
  | nil h1 h2 => exact RT.W.nil h1 h2
  | cons h1 _ ih => exact RT.W.step h1.step ih

theorem Leg.trans {t : RT V} {l l' : List (V × V)} {S S' S'' : Finset V} (h : Leg B t l S S')
    (h' : Leg B t l' S' S'') : Leg B t (l ++ l') S S'' := by
  induction h with
  | nil h1 h2 => exact h'.congr_left h2.symm
  | cons h1 _ ih => exact Leg.cons h1 (ih h')

/-- the list backwards -/
def rev (l : List (V × V)) : List (V × V) := (l.map fun p => (p.2, p.1)).reverse

theorem Leg.symm {t : RT V} {l : List (V × V)} {S S' : Finset V} (h : Leg B t l S S') :
    Leg B t (rev l) S' S := by
  induction h with
  | nil h1 h2 => exact Leg.nil (h2.ok_iff.1 h1) h2.symm
  | @cons a b l S S₁ S₂ h1 h2 ih =>
    have : rev ((a, b) :: l) = rev l ++ [(b, a)] := by simp [rev]
    rw [this]
    exact ih.trans (Leg.cons h1.symm (Leg.nil h1.1 (Eqv.refl _ _)))

theorem length_rev (l : List (V × V)) : (rev l).length = l.length := by simp [rev]

theorem Same.stepAt {t t' : RT V} (h : Same B t t') {a b : V}
    {S S' : Finset V} (hs : StepAt B t a b S S') : StepAt B t' a b S S' := by
  obtain ⟨h1, h2, hab, ha, hb, ha', hb', hx⟩ := hs
  exact ⟨(h.ok S).1 h1, (h.ok S').1 h2, (h.adj a b).1 hab, ha, hb, ha', hb',
    fun x hxt => hx x (h.perm.mem_iff.2 hxt)⟩

theorem Same.leg {t t' : RT V} (h : Same B t t') {l : List (V × V)} {S S' : Finset V}
    (hs : Leg B t l S S') : Leg B t' l S S' := by
  induction hs with
  | nil h1 h2 => exact Leg.nil ((h.ok _).1 h1) (h.eqv h2)
  | cons h1 _ ih => exact Leg.cons (h.stepAt h1) ih

/-- a step of a list inside a component -/
theorem lift_at {t : RT V} (hg : Good t) {F S S' : Finset V} (hF : F ⊆ S) (hok : ok B S t)
    {D : RT V} (hD : D ∈ comps F t) {a b : V} (h : StepAt B D a b S S')
    (ho : ∀ x, x ∉ D.verts → (x ∈ S ↔ x ∈ S')) : StepAt B t a b S S' ∧ F ⊆ S' := by
  obtain ⟨⟨h1, h2, _⟩, h3⟩ := lift_comps hg hF hok hD h.step ho
  obtain ⟨_, _, hab, ha, hb, ha', hb', hxx⟩ := h
  refine ⟨⟨h1, h2, adj_comps hg F D hD a b hab, ha, hb, ha', hb', fun x _ hxa hxb => ?_⟩, h3⟩
  by_cases hx : x ∈ D.verts
  · exact hxx x hx hxa hxb
  · exact ho x hx

theorem Leg.inComp {t : RT V} (hg : Good t) {F : Finset V} {D : RT V} (hD : D ∈ comps F t)
    {l : List (V × V)} {S S' : Finset V} (h : Leg B D l S S') : ∀ R : Finset V, Eqv D R S → F ⊆ R →
    ok B R t → ∃ R', Leg B t l R R' ∧ F ⊆ R' ∧ Eqv D R' S' ∧
      ∀ x, x ∉ D.verts → (x ∈ R ↔ x ∈ R') := by
  induction h with
  | nil h1 h2 =>
    intro R e hF hok
    exact ⟨R, Leg.nil hok (Eqv.refl _ _), hF, e.trans h2, fun _ _ => Iff.rfl⟩
  | @cons a b l S₁ S₂ S₃ h1 _ ih =>
    intro R e hF hok
    have e2 : Eqv D (patch D R S₂) S₂ := fun x hx => mem_patch_of_mem hx
    have ho : ∀ x, x ∉ D.verts → (x ∈ R ↔ x ∈ patch D R S₂) := fun x hx =>
      (mem_patch_of_notMem hx).symm
    have hs : StepAt B D a b R (patch D R S₂) := (h1.congr_left e.symm).congr_right e2.symm
    obtain ⟨h3, h4⟩ := lift_at hg hF hok hD hs ho
    obtain ⟨R', a1, a2, a3, a4⟩ := ih _ e2 h4 h3.2.1
    exact ⟨R', Leg.cons h3 a1, a2, a3, fun x hx => (ho x hx).trans (a4 x hx)⟩

theorem Leg.lift [DecidableEq V] {v : V} {L : List (RT V)} (hg : Good (node v L)) {c : RT V}
    (hc : c ∈ L) {l : List (V × V)} {S S' : Finset V} (h : Leg B c l S S') (R : Finset V)
    (hR : Eqv c R S) (hv : v ∈ R) (hok : ∀ c' ∈ L, ok B R c') :
    Leg B (node v L) l R (patch c R S') := by
  have hcm : c ∈ comps {v} (node v L) := by
    have := comps_one [] (r := v) (M := L) hg
    change comps {v} (node v L) = L at this
    rw [this]; exact hc
  obtain ⟨R', h1, _, h3, h4⟩ := h.inComp hg hcm R hR (by simpa using hv)
    (ok_node.2 ⟨hok, Or.inl hv⟩)
  refine h1.congr_right fun x _ => ?_
  by_cases hx : x ∈ c.verts
  · rw [mem_patch_of_mem hx]; exact h3 x hx
  · rw [mem_patch_of_notMem hx]; exact (h4 x hx).symm

/-- a legal list of at most `m` slides -/
def Q (B : ℕ) (t : RT V) (l : List (V × V)) (m : ℕ) (S S' : Finset V) : Prop :=
  Leg B t l S S' ∧ l.length ≤ m

theorem Q.W {t : RT V} {l : List (V × V)} {m : ℕ} {S S' : Finset V} (h : Q B t l m S S') :
    W B t m S S' := h.1.W.mono h.2

theorem Q.nil {t : RT V} {m : ℕ} {S S' : Finset V} (h : ok B S t) (e : Eqv t S S') :
    Q B t [] m S S' := ⟨Leg.nil h e, Nat.zero_le _⟩

theorem Q.mono {t : RT V} {l : List (V × V)} {m n : ℕ} {S S' : Finset V} (h : Q B t l m S S')
    (hmn : m ≤ n) : Q B t l n S S' := ⟨h.1, h.2.trans hmn⟩

theorem Q.trans {t : RT V} {l l' : List (V × V)} {m n : ℕ} {S S' S'' : Finset V}
    (h : Q B t l m S S') (h' : Q B t l' n S' S'') : Q B t (l ++ l') (m + n) S S'' :=
  ⟨h.1.trans h'.1, by rw [List.length_append]; exact Nat.add_le_add h.2 h'.2⟩

theorem Q.one {t : RT V} {a b : V} {S S' : Finset V} (h : StepAt B t a b S S') :
    Q B t [(a, b)] 1 S S' := ⟨Leg.cons h (Leg.nil h.2.1 (Eqv.refl _ _)), le_rfl⟩

theorem Q.symm {t : RT V} {l : List (V × V)} {m : ℕ} {S S' : Finset V} (h : Q B t l m S S') :
    Q B t (rev l) m S' S := ⟨h.1.symm, by rw [length_rev]; exact h.2⟩

theorem Q.congr_left {t : RT V} {l : List (V × V)} {m : ℕ} {S S' S₁ : Finset V}
    (h : Q B t l m S S') (e : Eqv t S S₁) : Q B t l m S₁ S' := ⟨h.1.congr_left e, h.2⟩

theorem Q.congr_right {t : RT V} {l : List (V × V)} {m : ℕ} {S S' S₁ : Finset V}
    (h : Q B t l m S S') (e : Eqv t S' S₁) : Q B t l m S S₁ := ⟨h.1.congr_right e, h.2⟩

theorem Q.ok_left {t : RT V} {l : List (V × V)} {m : ℕ} {S S' : Finset V} (h : Q B t l m S S') :
    ok B S t := h.W.ok_left

theorem Q.ok_right {t : RT V} {l : List (V × V)} {m : ℕ} {S S' : Finset V} (h : Q B t l m S S') :
    ok B S' t := h.W.ok_right

theorem Q.cnt_eq {t : RT V} (hg : Good t) {l : List (V × V)} {m : ℕ} {S S' : Finset V}
    (h : Q B t l m S S') : cnt S t = cnt S' t := h.W.cnt_eq hg

theorem Q.lift [DecidableEq V] {v : V} {L : List (RT V)} (hg : Good (node v L)) {c : RT V}
    (hc : c ∈ L) {l : List (V × V)} {m : ℕ} {S S' : Finset V} (h : Q B c l m S S') (R : Finset V)
    (hR : Eqv c R S) (hv : v ∈ R) (hok : ∀ c' ∈ L, ok B R c') :
    Q B (node v L) l m R (patch c R S') := ⟨h.1.lift hg hc R hR hv hok, h.2⟩

theorem Same.Q {t t' : RT V} (h : Same B t t') {l : List (V × V)} {m : ℕ} {S S' : Finset V}
    (hs : Q B t l m S S') : Q B t' l m S S' := ⟨h.leg hs.1, hs.2⟩

end RT

end RouteSearch
