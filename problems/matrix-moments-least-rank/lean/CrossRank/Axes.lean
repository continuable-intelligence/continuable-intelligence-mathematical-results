import CrossRank.Hamburger

/-! # The two axes and the rest -/

set_option autoImplicit false

namespace CrossRank

open Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The span of the columns of one axis. -/
def axis {q k : ℕ} (X : Fin k → Fin q → E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun s : Fin k × Fin q => X s.1 s.2)

theorem mem_axis {q k : ℕ} (X : Fin k → Fin q → E) (i : Fin k) (p : Fin q) : X i p ∈ axis X :=
  Submodule.subset_span ⟨(i, p), rfl⟩

theorem axis_orthogonal {q k : ℕ} {X Z : Fin k → Fin q → E}
    (h : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0) {x z : E} (hx : x ∈ axis X) (hz : z ∈ axis Z) :
    inner ℂ x z = 0 := by
  have h1 : axis X ⟂ axis Z := by
    unfold axis
    rw [Submodule.isOrtho_span]
    rintro _ ⟨⟨i, p⟩, rfl⟩ _ ⟨⟨j, r⟩, rfl⟩
    exact h i p j r
  exact Submodule.isOrtho_iff_inner_eq.1 h1 x hx z hz

variable [FiniteDimensional ℂ E]

/-- The component of the columns of `1` along an axis. -/
noncomputable def along {q k : ℕ} (c : Fin q → E) (X : Fin k → Fin q → E) (p : Fin q) : E :=
  (axis X).starProjection (c p)

/-- The component orthogonal to both axes. -/
noncomputable def rest {q k : ℕ} (c : Fin q → E) (X Z : Fin k → Fin q → E) (p : Fin q) : E :=
  c p - along c X p - along c Z p

theorem along_mem {q k : ℕ} (c : Fin q → E) (X : Fin k → Fin q → E) (p : Fin q) :
    along c X p ∈ axis X := Submodule.starProjection_apply_mem _ _

theorem inner_along {q k : ℕ} (c : Fin q → E) (X : Fin k → Fin q → E) (p : Fin q) {x : E}
    (hx : x ∈ axis X) : inner ℂ x (c p - along c X p) = 0 :=
  (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal (c p)) x hx

theorem inner_rest {q k : ℕ} (c : Fin q → E) {X Z : Fin k → Fin q → E}
    (h : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0) (p : Fin q) {x : E} (hx : x ∈ axis X) :
    inner ℂ x (rest c X Z p) = 0 := by
  rw [rest, inner_sub_right, inner_along c X p hx, axis_orthogonal h hx (along_mem c Z p), sub_zero]

end CrossRank
