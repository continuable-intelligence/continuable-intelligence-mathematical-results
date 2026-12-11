import RouteSearch.Find

/-!
# The search for a route in a tree as a graph
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

/-- The list of slides is a route from `S` to `T`. -/
def RouteList {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    List (V × V) → Finset V → Finset V → Prop
  | [], S, T => IsPVC G k S ∧ S = T
  | (a, b) :: l, S, T => IsPVC G k S ∧ G.Adj a b ∧ a ∈ S ∧ b ∉ S ∧
      RouteList G k l (insert b (S.erase a)) T

theorem RouteList.pvc {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {l : List (V × V)}
    {S T : Finset V} (h : RouteList G k l S T) : IsPVC G k S := by
  cases l with
  | nil => exact h.1
  | cons p l => obtain ⟨a, b⟩ := p; exact h.1

theorem RouteList.route {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} :
    ∀ {l : List (V × V)} {S T : Finset V}, RouteList G k l S T → Route G k l.length S T := by
  intro l
  induction l with
  | nil => intro S T h; obtain ⟨h1, rfl⟩ := h; exact Route.nil h1
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    intro S T h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact Route.cons ⟨h1, h5.pvc, a, b, h2, h3, h4, rfl⟩ (ih h5)

/-- The rooted tree presents the graph; labels decrease downwards. -/
structure Presents {V : Type} [LinearOrder V] (t : RT V) (G : SimpleGraph V) : Prop where
  good : RT.Good t
  dec : RT.Dec t
  all : ∀ x, x ∈ t.verts
  adj : ∀ a b, RT.Adj t a b ↔ G.Adj a b

namespace RT

variable {V : Type} [LinearOrder V] {B : ℕ}

theorem presents_ok [Finite V] {t : RT V} {G : SimpleGraph V} (h : Presents t G) (S : Finset V) :
    IsPVC G (B + 2) S ↔ ok B S t :=
  ⟨fun hS => ok_of_pvc hS h.good fun a b hab => (h.adj a b).1 hab,
    fun hS => pvc_of_ok h.good h.all (fun a b hab => (h.adj a b).2 hab) hS⟩

theorem presents_reach [Finite V] {t : RT V} {G : SimpleGraph V} (h : Presents t G)
    {X Y : Finset V} (hR : Reachable G (B + 2) X Y) : ∃ m, W B t m X Y := by
  obtain ⟨m, hm⟩ := hR
  refine ⟨m, ?_⟩
  induction hm with
  | nil h1 => exact W.nil ((presents_ok h _).1 h1) (Eqv.refl _ _)
  | cons h1 _ ih =>
    refine W.step ?_ ih
    obtain ⟨a1, a2, u, v, huv, hu, hv, rfl⟩ := h1
    refine ⟨(presents_ok h _).1 a1, (presents_ok h _).1 a2, u, v, (h.adj u v).2 huv, hu, hv, ?_,
      by simp, ?_⟩
    · simp [huv.ne]
    · intro x _ hxu hxv; simp [hxu, hxv]

theorem presents_list [Finite V] {t : RT V} {G : SimpleGraph V} (h : Presents t G)
    {l : List (V × V)} {X Y : Finset V} (hl : Leg B t l X Y) : RouteList G (B + 2) l X Y := by
  induction hl with
  | nil h1 h2 => exact ⟨(presents_ok h _).2 h1, Finset.ext fun x => h2 x (h.all x)⟩
  | @cons a b l S S₁ S₂ h1 _ ih =>
    obtain ⟨a1, _, hab, ha, hb, ha', hb', hx⟩ := h1
    refine ⟨(presents_ok h _).2 a1, (h.adj a b).1 hab, ha, hb, ?_⟩
    have e : insert b (S.erase a) = S₁ := by
      ext x
      rw [Finset.mem_insert, Finset.mem_erase]
      by_cases hxb : x = b
      · simp [hxb, hb']
      · by_cases hxa : x = a
        · simp [hxa, ha', ((h.adj a b).1 hab).ne]
        · simp [hxb, hxa, hx x (h.all x) hxa hxb]
    rw [e]
    exact ih

end RT

open RT

/-- Every finite tree has a presentation. -/
theorem exists_presents {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ (_ : LinearOrder V) (t : RT V), Presents t G ∧ size t = Fintype.card V := by
  obtain ⟨t, hg, hs, hall, hA⟩ := exists_rt hG
  obtain ⟨i, hd⟩ := exists_order hg
  exact ⟨i, t, ⟨hg, hd, hall, hA⟩, hs⟩

/-- The search answers exactly on the reachable pairs, and its answer is a route of at most
`18 * n ^ 3` slides. -/
theorem find_correct {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {t : RT V}
    (h : Presents t G) (B : ℕ) (X Y : Finset V) :
    ((findS B t X Y).isSome ↔ Reachable G (B + 2) X Y) ∧
    ∀ l, findS B t X Y = some l → RouteList G (B + 2) l X Y ∧ l.length ≤ 18 * Fintype.card V ^ 3 := by
  have hsz : size t = Fintype.card V := by
    unfold size
    rw [← List.toFinset_card_of_nodup h.good, ← Finset.card_univ]
    congr 1
    ext x
    simp [h.all x]
  have h2 : ∀ l, findS B t X Y = some l →
      RouteList G (B + 2) l X Y ∧ l.length ≤ 18 * Fintype.card V ^ 3 := by
    intro l hl
    have hQ := findS_spec h.good h.dec hl
    exact ⟨presents_list h hQ.1, hsz ▸ hQ.2⟩
  refine ⟨⟨fun hs => ?_, fun hR => (findS_isSome h.good h.dec X Y).2 (presents_reach h hR)⟩, h2⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨_, (h2 l hl).1.route⟩

/-- The rigid tokens are computed by the thawing loop. -/
theorem rigid_correct {V : Type} [Finite V] [LinearOrder V] {G : SimpleGraph V} {t : RT V}
    (h : Presents t G) (B : ℕ) {X : Finset V} (hX : IsPVC G (B + 2) X) (x : V) :
    x ∈ (run B t X).1 ↔ ∀ Y, Reachable G (B + 2) X Y → x ∈ Y := by
  have hok := (presents_ok h X).1 hX
  obtain ⟨h1, h2, _⟩ := run_spec h.good h.dec hok
  rw [← List.mem_toFinset, thaw_rigid h.good h.dec hok h1 h2 (h.all x)]
  constructor
  · intro hr Y hY
    obtain ⟨m, hm⟩ := presents_reach h hY
    exact hr m Y hm
  · intro hr m S' hW
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
      ((findS_isSome h.good h.dec X S').2 ⟨m, hW⟩)
    exact hr S' ⟨_, (presents_list h (findS_spec h.good h.dec hl).1).route⟩

end RouteSearch
