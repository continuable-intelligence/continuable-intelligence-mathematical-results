import RouteSearch.CompsStep

/-!
# The path from a vertex to the root, as a function
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace RouteSearch

open Classical

namespace RT

variable {V : Type}

/-- every way to take one element out of the list, with the elements before it and after it -/
def splits {α : Type} : List α → List α → List (List α × α × List α)
  | _, [] => []
  | p, c :: l => (p, c, l) :: splits (p ++ [c]) l

theorem mem_splits {α : Type} : ∀ (l p : List α) {R₁ R₂ : List α} {c : α},
    (R₁, c, R₂) ∈ splits p l → p ++ l = R₁ ++ c :: R₂ := by
  intro l
  induction l with
  | nil => intro p R₁ R₂ c h; simp [splits] at h
  | cons a l ih =>
    intro p R₁ R₂ c h
    rw [splits, List.mem_cons] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · rw [← ih _ h]; simp

theorem splits_mem {α : Type} : ∀ (l p : List α) {c : α}, c ∈ l →
    ∃ R₁ R₂, (R₁, c, R₂) ∈ splits p l := by
  intro l
  induction l with
  | nil => intro p c h; simp at h
  | cons a l ih =>
    intro p c h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨p, l, by rw [splits]; simp⟩
    · obtain ⟨R₁, R₂, hm⟩ := ih (p ++ [a]) h
      exact ⟨R₁, R₂, by rw [splits]; simp [hm]⟩

/-- the part above `r` and the children of `r` -/
def locate (r : V) : ℕ → RT V → Ctx V → Option (Ctx V × List (RT V))
  | 0, _, _ => none
  | k + 1, node v L, X =>
    if v = r then some (X, L)
    else (splits [] L).findSome? fun p => locate r k p.2.1 ((v, p.1, p.2.2) :: X)

theorem locate_plug {r : V} : ∀ (k : ℕ) (c : RT V) (X Y : Ctx V) (M : List (RT V)),
    locate r k c X = some (Y, M) → plug Y (node r M) = plug X c := by
  intro k
  induction k with
  | zero => intro c X Y M h; simp [locate] at h
  | succ k ih =>
    rintro ⟨v, L⟩ X Y M h
    rw [locate] at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hv]
    · obtain ⟨⟨R₁, c, R₂⟩, hm, h⟩ := List.exists_of_findSome?_eq_some h
      rw [ih _ _ _ _ h]
      have := mem_splits L [] hm
      rw [List.nil_append] at this
      rw [this]; rfl

theorem locate_isSome {r : V} : ∀ (k : ℕ) (c : RT V) (X : Ctx V), size c ≤ k → r ∈ c.verts →
    (locate r k c X).isSome := by
  intro k
  induction k with
  | zero => intro c X h; have := size_pos c; omega
  | succ k ih =>
    rintro ⟨v, L⟩ X hk hr
    rw [locate]
    split
    · rfl
    · rename_i hv
      rcases mem_verts_node.1 hr with h | ⟨c, hc, hrc⟩
      · exact absurd h.symm hv
      · obtain ⟨R₁, R₂, hm⟩ := splits_mem L [] hc
        rw [List.findSome?_isSome_iff]
        have := size_lt_of_mem (v := v) hc
        exact ⟨_, hm, ih c _ (by omega) hrc⟩

/-- the vertex `r` of `D` with the part above it and its children -/
def loc (r : V) (D : RT V) : Option (Ctx V × List (RT V)) := locate r (size D) D []

theorem loc_plug {r : V} {D : RT V} {X : Ctx V} {M : List (RT V)} (h : loc r D = some (X, M)) :
    D = plug X (node r M) := (locate_plug _ _ _ _ _ h).symm

theorem exists_loc {r : V} {D : RT V} (hr : r ∈ D.verts) : ∃ X M, loc r D = some (X, M) := by
  obtain ⟨⟨X, M⟩, h⟩ := Option.isSome_iff_exists.1 (locate_isSome (size D) D [] le_rfl hr)
  exact ⟨X, M, h⟩

end RT

end RouteSearch
