import BipartiteThreeMoves.Routes
import BipartiteThreeMoves.Greatest

/-! # The criterion for three moves -/

set_option autoImplicit false

namespace BipartiteThreeMoves

open Finset
open scoped symmDiff

universe u

variable {V : Type u} {G : SimpleGraph V} {R P Q Y Z : Finset V} [DecidableEq V] [Fintype V]

theorem roofTest_iff (hP : IsUp G R P) (hQ : IsUp G R Q) :
    RoofTest G R P Q ↔ ∃ u w X, Roof G R P Q u w X :=
  ⟨fun ⟨u, w, h⟩ => ⟨u, w, _, h⟩, fun ⟨u, w, _, h⟩ => ⟨u, w, h.largest hP hQ⟩⟩

theorem zigzagTest_iff (hP : IsUp G R P) (hQ : IsUp G R Q) :
    ZigzagTest G R P Q ↔ ∃ u w X, Zigzag G R P Q u w X :=
  ⟨fun ⟨u, w, h⟩ => ⟨u, w, _, h⟩, fun ⟨u, w, _, h⟩ => ⟨u, w, h.largest hP hQ⟩⟩

theorem Three.of_compl (h : Three G Rᶜ Pᶜ Qᶜ) : Three G R P Q := by
  obtain ⟨Y, Z, hY, hZ, h1, h2, h3⟩ := h
  refine ⟨Yᶜ, Zᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← isUp_compl, compl_compl]
  · rwa [← isUp_compl, compl_compl]
  · rw [← up_compl (P := P) (Q := Yᶜ), ← up_compl (P := Yᶜ) (Q := P), compl_compl]
    exact h1.symm
  · rw [up_compl, up_compl]
    exact h2.symm
  · rw [← up_compl (P := Zᶜ) (Q := Q), ← up_compl (P := Q) (Q := Zᶜ), compl_compl]
    exact h3.symm

theorem intervalTest_compl : IntervalTest G Qᶜ Pᶜ ↔ IntervalTest G P Q := by
  unfold IntervalTest
  rw [compl_subset_compl, show Pᶜ \ Qᶜ = Q \ P from compl_sdiff_compl ..]

/-- Two lazy steps up and one down, in terms of the tests. -/
theorem criterion_of_roof (hP : IsUp G R P) (hQ : IsUp G R Q) (hZ : IsUp G R Z)
    (h₁ : Up G P Y) (h₂ : Up G Y Z) (h₃ : Up G Q Z) :
    P = Q ∨ IntervalTest G P Q ∨ IntervalTest G Q P ∨ RoofTest G R P Q := by
  rw [roofTest_iff hP hQ]
  exact roof_of_up hZ h₁ h₂ h₃

theorem criterion_of_floor (hP : IsUp G R P) (hQ : IsUp G R Q) (hZ : IsUp G R Z)
    (h₁ : Up G Y P) (h₂ : Up G Z Y) (h₃ : Up G Z Q) :
    P = Q ∨ IntervalTest G P Q ∨ IntervalTest G Q P ∨ RoofTest G Rᶜ Pᶜ Qᶜ := by
  rcases criterion_of_roof (isUp_compl.mpr hP) (isUp_compl.mpr hQ) (isUp_compl.mpr hZ)
    (up_compl.mpr h₁) (up_compl.mpr h₂) (up_compl.mpr h₃) with h | h | h | h
  · exact Or.inl (compl_injective h)
  · exact Or.inr (Or.inr (Or.inl (intervalTest_compl.mp h)))
  · exact Or.inr (Or.inl (intervalTest_compl.mp h))
  · exact Or.inr (Or.inr (Or.inr h))

omit [Fintype V] in
theorem up_refl : Up G P P := ⟨Subset.rfl, by simp [Pre]⟩

theorem criterion_of_zigzag (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R)) (hP : IsUp G R P)
    (hQ : IsUp G R Q) (hY : IsUp G R Y) (hZ : IsUp G R Z)
    (h₁ : Up G P Y) (h₂ : Up G Z Y) (h₃ : Up G Z Q) :
    P = Q ∨ IntervalTest G P Q ∨ IntervalTest G Q P ∨ RoofTest G R P Q ∨
      RoofTest G Rᶜ Pᶜ Qᶜ ∨ ZigzagTest G R P Q := by
  have eq_of : ∀ {S T : Finset V}, S ⊆ T → ¬(T \ S).Nonempty → S = T := fun hS hn =>
    Subset.antisymm hS (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn))
  by_cases n₁ : (Y \ P).Nonempty
  swap
  · obtain rfl := eq_of h₁.1 n₁
    rcases criterion_of_floor hP hQ hZ h₂ up_refl h₃ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  by_cases n₂ : (Y \ Z).Nonempty
  swap
  · obtain rfl := eq_of h₂.1 n₂
    rcases interval_of_up h₁ h₃ up_refl with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases n₃ : (Q \ Z).Nonempty
  swap
  · obtain rfl := eq_of h₃.1 n₃
    rcases criterion_of_roof hP hQ hY h₁ up_refl h₂ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rw [roofTest_iff hP hQ, zigzagTest_iff hP hQ]
  rcases zigzag_of_up hG hP hQ hY hZ h₁ h₂ h₃ n₁ n₂ n₃ with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem three_iff (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R)) (hP : IsUp G R P)
    (hQ : IsUp G R Q) : Three G R P Q ↔ Criterion G R P Q := by
  constructor
  · rintro ⟨Y, Z, hY, hZ, h1, h2, h3⟩
    have c0 : P = Q → Criterion G R P Q := Or.inl
    have c0' : Q = P → Criterion G R P Q := fun h => Or.inl h.symm
    have c1 : IntervalTest G P Q → Criterion G R P Q := fun h => Or.inr (Or.inl h)
    have c2 : IntervalTest G Q P → Criterion G R P Q := fun h => Or.inr (Or.inr (Or.inl h))
    have c3 : RoofTest G R P Q → Criterion G R P Q := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inl h)))
    have c4 : RoofTest G R Q P → Criterion G R P Q := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have c5 : RoofTest G Rᶜ Pᶜ Qᶜ → Criterion G R P Q := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have c6 : RoofTest G Rᶜ Qᶜ Pᶜ → Criterion G R P Q := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have c7 : ZigzagTest G R P Q → Criterion G R P Q := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have c8 : ZigzagTest G R Q P → Criterion G R P Q := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact (interval_of_up h1 h2 h3).elim c0 c1
    · exact (criterion_of_roof hP hQ hZ h1 h2 h3).elim c0 (Or.rec c1 (Or.rec c2 c3))
    · exact (criterion_of_zigzag hG hP hQ hY hZ h1 h2 h3).elim c0
        (Or.rec c1 (Or.rec c2 (Or.rec c3 (Or.rec c5 c7))))
    · exact (criterion_of_roof hQ hP hY h3 h2 h1).elim c0' (Or.rec c2 (Or.rec c1 c4))
    · exact (criterion_of_floor hQ hP hY h3 h2 h1).elim c0' (Or.rec c2 (Or.rec c1 c6))
    · exact (criterion_of_zigzag hG hQ hP hZ hY h3 h2 h1).elim c0'
        (Or.rec c2 (Or.rec c1 (Or.rec c4 (Or.rec c6 c8))))
    · exact (criterion_of_floor hP hQ hZ h1 h2 h3).elim c0 (Or.rec c1 (Or.rec c2 c5))
    · exact (interval_of_up h3 h2 h1).elim c0' c2
  · have hP' := isUp_compl.mpr hP
    have hQ' := isUp_compl.mpr hQ
    rintro (rfl | h | h | ⟨u, w, h⟩ | ⟨u, w, h⟩ | ⟨u, w, h⟩ | ⟨u, w, h⟩ | ⟨u, w, h⟩ | ⟨u, w, h⟩)
    · exact ⟨P, P, hP, hP, Or.inl up_refl, Or.inl up_refl, Or.inl up_refl⟩
    · exact three_of_interval hP hQ h
    · exact (three_of_interval hQ hP h).symm
    · exact three_of_roof hP h
    · exact (three_of_roof hQ h).symm
    · exact (three_of_roof hP' h).of_compl
    · exact (three_of_roof hQ' h).of_compl.symm
    · exact three_of_zigzag hP hQ h
    · exact (three_of_zigzag hQ hP h).symm

/-- The criterion for distance at most three. -/
theorem main : Statement.{u} := by
  intro V _ _ G R hG I J
  have hG' : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R) := bip_of (by simpa using hG)
  rw [route_iff hG', three_iff hG' ((flip_isUp hG').mpr I.2) ((flip_isUp hG').mpr J.2)]

end BipartiteThreeMoves
