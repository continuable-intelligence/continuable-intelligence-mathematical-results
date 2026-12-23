import Mathlib
import RotaBinary.RadoThree

/-!
# Column reduction to Rado's condition at rank three

An X-column of the light stratum at `N = 5` holds a fixed
entry `h` of one row and one entry of each of three other rows; it is independent iff the images
of the three other entries in the quotient by the line of `h` are independent. With Rado's theorem
for three sets (`rado_three_rank`, `rado_three_rank_of`, RadoThree.lean) this gives the column
form of Rado's condition at rank three: three candidate sets complete `h` to an independent column
iff their images in `V ⧸ K ∙ h` satisfy Rado's rank condition.

* **`linearIndependent_cons_iff_mkQ`**: `LinearIndependent K (Fin.cons h y) ↔ h ≠ 0 ∧
  LinearIndependent K (mkQ (K ∙ h) ∘ y)`, any field, any module, any length.
* **`columnRado`**: for `h ≠ 0` and three sets `Y₀, Y₁, Y₂`, an independent column
  `![h, a, b, c]` with `a ∈ Y₀`, `b ∈ Y₁`, `c ∈ Y₂` exists iff the seven rank conditions of Rado's
  condition at rank three hold for the images `mkQ '' Y_j`.

Field-uniform linear algebra: a tool of the X-step, it does not tell `𝔽₂` from `𝔽₄`.

## decide sites

None. `fin_cases` only on an index `i : Fin 3` of a fixed three-term family.
-/

set_option autoImplicit false

namespace RotaBinary

open Module Set

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A column `Fin.cons h y` is independent iff `h ≠ 0` and the images of `y` modulo the line of
`h` are independent. -/
theorem linearIndependent_cons_iff_mkQ {m : ℕ} (h : V) (y : Fin m → V) :
    LinearIndependent K (Fin.cons h y : Fin (m + 1) → V) ↔
      h ≠ 0 ∧ LinearIndependent K (fun i => (K ∙ h).mkQ (y i)) := by
  constructor
  · intro hli
    refine ⟨by simpa using hli.ne_zero 0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hq : (K ∙ h).mkQ (∑ i, g i • y i) = 0 := by
      rw [map_sum]
      simpa using hg
    have hmem : ∑ i, g i • y i ∈ K ∙ h := (Submodule.Quotient.mk_eq_zero _).mp hq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hz := Fintype.linearIndependent_iff.mp hli (Fin.cons (-c) g) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hc, neg_smul, neg_add_cancel])
    intro i
    simpa using hz i.succ
  · rintro ⟨hh, hq⟩
    rw [linearIndependent_finCons]
    refine ⟨LinearIndependent.of_comp (K ∙ h).mkQ hq, fun hmem => hh ?_⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    have hq0 : ∑ i, g i • (K ∙ h).mkQ (y i) = 0 := by
      have h0 : (K ∙ h).mkQ h = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self h)
      have h1 : (K ∙ h).mkQ (∑ i, g i • y i) = 0 := by
        rw [hg]
        exact h0
      rw [map_sum] at h1
      simpa using h1
    have hg0 := Fintype.linearIndependent_iff.mp hq g hq0
    rw [← hg]
    simp [hg0]

/-- **Column form of Rado's condition at rank three.** For `h ≠ 0`, three candidate sets complete
`h` to an independent column iff their images modulo the line of `h` satisfy Rado's rank
condition. -/
theorem columnRado [FiniteDimensional K V] {h : V} (hh : h ≠ 0) (Y₀ Y₁ Y₂ : Set V) :
    (∃ a ∈ Y₀, ∃ b ∈ Y₁, ∃ c ∈ Y₂, LinearIndependent K ![h, a, b, c]) ↔
      (1 ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' Y₀)) ∧
        1 ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' Y₁)) ∧
        1 ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' Y₂)) ∧
        2 ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' Y₀ ∪ (K ∙ h).mkQ '' Y₁)) ∧
        2 ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' Y₀ ∪ (K ∙ h).mkQ '' Y₂)) ∧
        2 ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' Y₁ ∪ (K ∙ h).mkQ '' Y₂)) ∧
        3 ≤ finrank K (Submodule.span K
          ((K ∙ h).mkQ '' Y₀ ∪ (K ∙ h).mkQ '' Y₁ ∪ (K ∙ h).mkQ '' Y₂))) := by
  have key : ∀ a b c : V, LinearIndependent K ![h, a, b, c] ↔
      LinearIndependent K ![(K ∙ h).mkQ a, (K ∙ h).mkQ b, (K ∙ h).mkQ c] := by
    intro a b c
    have hfun : (fun i => (K ∙ h).mkQ (![a, b, c] i)) =
        ![(K ∙ h).mkQ a, (K ∙ h).mkQ b, (K ∙ h).mkQ c] := by
      funext i
      fin_cases i <;> rfl
    rw [show (![h, a, b, c] : Fin 4 → V) = Fin.cons h ![a, b, c] from rfl,
      linearIndependent_cons_iff_mkQ, hfun]
    exact ⟨fun hc => hc.2, fun hc => ⟨hh, hc⟩⟩
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hli⟩
    exact rado_three_rank_of (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
      (mem_image_of_mem _ hc) ((key a b c).mp hli)
  · rintro ⟨h0, h1, h2, h01, h02, h12, h012⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hli⟩ :=
      rado_three_rank h0 h1 h2 h01 h02 h12 h012
    exact ⟨a, ha, b, hb, c, hc, (key a b c).mpr hli⟩

end RotaBinary
