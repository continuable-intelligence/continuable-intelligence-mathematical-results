import BCMPK6.Cases

/-!
# The main theorem (Theorem 6 and Lemma 14 of the note)

* Lemma 14 (`boolFsigma_W3'`): `W3' σ` is decided by the membership pattern of `x` in the
  `2 |Q| + 2` Fσ sets `Wσ`, `FinNodes witSet` and, for each state `q`, `FinNodes (decrSet σ q)` and
  `FinNodes (incrSet σ q)`; `InfNodes N` is the complement of `FinNodes N`. The sets are indexed by
  `Option (Option (Q ⊕ Q))`, a type with `2 |Q| + 2` elements.
* Theorem 6 (`main`): Lemmas 15 and 16 give `W3' σ ⊆ W3`; Lemma 14 gives the count.
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP

/-- A set decided by the membership pattern in a finite family of Fσ sets is a Boolean
combination of as many Fσ sets as the family has members. -/
theorem boolFsigma_of_fintype {D ι : Type} [Fintype ι] (F : ι → Set (Branch D))
    (hF : ∀ i, IsFsigma (F i)) (P : Set ι → Prop) (X : Set (Branch D))
    (hX : ∀ x, x ∈ X ↔ P {i | x ∈ F i}) : BoolFsigma (Fintype.card ι) X := by
  let e := Fintype.equivFin ι
  refine ⟨fun j => F (e.symm j), fun j => hF _, {T | P (e ⁻¹' T)}, ?_⟩
  ext x
  have h : e ⁻¹' {j | x ∈ F (e.symm j)} = {i | x ∈ F i} := by
    ext i
    simp
  change x ∈ X ↔ P (e ⁻¹' {j | x ∈ F (e.symm j)})
  rw [h, hX]

/-- The `2 |Q| + 2` sets of the count: `Wσ`, `FinNodes witSet`, and `FinNodes (decrSet σ q)`,
`FinNodes (incrSet σ q)` for each state `q`. -/
def towerSets {D Q : Type} {A : Arena D Q (Fin 3)} (σ : Strategy A .eve) :
    Option (Option (Q ⊕ Q)) → Set (Branch D)
  | none => Wsigma σ
  | some none => FinNodes (witSet σ)
  | some (some (Sum.inl q)) => FinNodes (decrSet σ q)
  | some (some (Sum.inr q)) => FinNodes (incrSet σ q)

/-- **Lemma 14.** `W3' σ` is a Boolean combination of `2 |Q| + 2` Fσ sets. -/
theorem boolFsigma_W3' {D Q : Type} [Finite D] [Fintype Q] {A : Arena D Q (Fin 3)}
    (σ : Strategy A .eve) : BoolFsigma (2 * Fintype.card Q + 2) (W3' σ) := by
  have hcard : Fintype.card (Option (Option (Q ⊕ Q))) = 2 * Fintype.card Q + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]
    omega
  rw [← hcard]
  refine boolFsigma_of_fintype (towerSets σ) (fun i => ?_)
    (fun T => none ∈ T ∧ (some none ∉ T ∨
      ∃ q, some (some (Sum.inl q)) ∈ T ∧ some (some (Sum.inr q)) ∉ T)) _ (fun x => ?_)
  · rcases i with _ | _ | q | q
    · exact isFsigma_of_isClosed (wsigma_isClosed σ)
    · exact finNodes_isFsigma _
    · exact finNodes_isFsigma _
    · exact finNodes_isFsigma _
  · simp only [W3', Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
      towerSets]
    exact Iff.rfl

/-- **Theorem 6.** -/
theorem main : Statement := by
  intro D Q _ _ G _ _ σ hσ
  refine ⟨fun x hx => ?_, boolFsigma_W3' σ⟩
  obtain ⟨hxw, hx | hx⟩ := hx
  · exact witness_mem_W2 G σ hσ x hxw hx
  · obtain ⟨q, hdq, hiq⟩ := Set.mem_iUnion.1 hx
    exact tower_mem_W2 G σ hσ x hxw q hdq hiq

end BCMPK6
