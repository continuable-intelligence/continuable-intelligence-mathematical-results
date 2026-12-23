import RotaBinary.FlatChoice
import RotaBinary.OffPlane

/-!
# The occupation law of a frame: shared plane, mixed plane, or sparse edges

A *frame* is three bases `A 0, A 1, A 2` of `𝔽₂⁴`. An *edge* of row `i` is the plane
`span (A i k, A i l)` (`k ≠ l`); a vector of another row lying on it is a *foreign occupant*.

* `tp_shared` (**Lemma TP**): a vector `p` common to the three rows forces a shared plane (two
  vectors of one row on an edge of another). Proof: the nine vectors `x` of the rows other than
  `p`, with their translates `x + p`, are eighteen labelled vectors of the fourteen-element set
  `𝔽₂⁴ \ {0, p}` (the projection from `p` onto `PG(2, 2)`, seven points, nine vertices); a
  coincidence inside one row contradicts independence, a coincidence across rows `i ≠ j` puts
  `p` and a second vector of row `j` on the edge `span (p, x)` of row `i`.
* `r2'_three_of_triple`: the conclusion of `R2' 3` at every frame with a vector common to the
  three rows (through `r2'_three_of_plane_rows`).
* `occupation_law`: every frame has a shared plane (`SharedPlane`), or a mixed plane
  (`MixedPlane`: an edge holding one vector of each other row, the two not the same endpoint), or
  sparse edges (`EdgeSparse`, every edge holds at most one labelled foreign vector). A
  definitional
  case split, with Lemma TP for the case of a common endpoint.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Two vectors of one row on an edge of another row. -/
def SharedPlane (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ α β : Equiv.Perm (Fin 4),
    A j (β 0) ∈ Submodule.span (ZMod 2) {A i (α 0), A i (α 1)} ∧
      A j (β 1) ∈ Submodule.span (ZMod 2) {A i (α 0), A i (α 1)}

/-- An edge of row `i` holding a vector of each of the two other rows, the two vectors not one
and the same endpoint of the edge. -/
def MixedPlane (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) : Prop :=
  ∃ i : Fin 3, ∃ k l : Fin 4, k ≠ l ∧ ∃ j j' : Fin 3, ∃ m m' : Fin 4, j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧
    A j m ∈ Submodule.span (ZMod 2) {A i k, A i l} ∧
      A j' m' ∈ Submodule.span (ZMod 2) {A i k, A i l} ∧
        ¬ (A j m = A j' m' ∧ (A j m = A i k ∨ A j m = A i l))

/-- A permutation of `Fin 3` sending `0, 1` to two given distinct indices. -/
theorem exists_perm3_zero_one (k l : Fin 3) (hkl : k ≠ l) :
    ∃ τ : Equiv.Perm (Fin 3), τ 0 = k ∧ τ 1 = l := by
  set σ := Equiv.swap (0 : Fin 3) k with hσ
  have hσk : σ k = 0 := by simp [hσ]
  have hl : σ l ≠ 0 := by
    intro h0
    exact hkl (σ.injective (by rw [h0, hσk]))
  refine ⟨σ * Equiv.swap 1 (σ l), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm hl)]
    simp [hσ]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ, Equiv.swap_apply_self]

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The fourteen vectors of `𝔽₂⁴` other than `0` and `p`. -/
theorem card_erase_zero_p (p : Fin 4 → ZMod 2) (hp : p ≠ 0) :
    ((univ.erase (0 : Fin 4 → ZMod 2)).erase p).card = 14 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨hp, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ]
  simp

/-- **Lemma TP.** A vector common to the three rows forces a shared plane. -/
theorem tp_shared (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (p : Fin 4 → ZMod 2) (k : Fin 3 → Fin 4)
    (hk : ∀ i, A i (k i) = p) : SharedPlane A := by
  have hp : p ≠ 0 := by
    rw [← hk 0]
    exact (hA 0).ne_zero _
  set x : Fin 3 → Fin 3 → Fin 4 → ZMod 2 := fun i j => A i ((k i).succAbove j) with hx
  have hxp : ∀ i j, x i j ≠ p := by
    intro i j h
    rw [← hk i] at h
    exact Fin.succAbove_ne (k i) j ((hA i).injective h)
  have hx0 : ∀ i j, x i j ≠ 0 := fun i j => (hA i).ne_zero _
  set g : Fin 3 × Fin 3 × ZMod 2 → Fin 4 → ZMod 2 := fun q => x q.1 q.2.1 + q.2.2 • p with hg
  have hmaps : ∀ q ∈ (univ : Finset (Fin 3 × Fin 3 × ZMod 2)),
      g q ∈ (univ.erase (0 : Fin 4 → ZMod 2)).erase p := by
    rintro ⟨i, j, t⟩ -
    simp only [hg, mem_erase, mem_univ, and_true]
    rcases zmod_two_cases t with rfl | rfl
    · rw [zero_smul, add_zero]
      exact ⟨hxp i j, hx0 i j⟩
    · rw [one_smul]
      refine ⟨fun h => hx0 i j ?_, fun h => hxp i j ?_⟩
      · have h2 : x i j + p - p = p - p := by rw [h]
        simpa using h2
      · have h2 : x i j + p + p = 0 + p := by rw [h]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h2
        exact h2
  have hcard : ((univ.erase (0 : Fin 4 → ZMod 2)).erase p).card <
      (univ : Finset (Fin 3 × Fin 3 × ZMod 2)).card := by
    rw [card_erase_zero_p p hp, card_univ]
    simp
  obtain ⟨⟨i, j, t⟩, -, ⟨i', j', t'⟩, -, hne, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [hg] at heq
  have hy : x i' j' = x i j + (t + t') • p := by
    rw [add_smul, ← add_assoc, heq, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul,
      add_zero]
  by_cases hii : i = i'
  · subst hii
    by_cases hjj : j = j'
    · subst hjj
      have htt : t ≠ t' := fun h => hne (by rw [h])
      have hts : t • p = t' • p := add_left_cancel heq
      rcases zmod_two_cases t with rfl | rfl <;> rcases zmod_two_cases t' with rfl | rfl
      · exact absurd rfl htt
      · exact absurd (by simpa using hts.symm) hp
      · exact absurd (by simpa using hts) hp
      · exact absurd rfl htt
    · exfalso
      have hne' : (k i).succAbove j' ≠ (k i).succAbove j :=
        fun h => hjj (Fin.succAbove_right_injective h).symm
      have hmem : x i j' ∈ Submodule.span (ZMod 2)
          (A i '' {(k i).succAbove j, k i}) := by
        rw [hy, Set.image_pair, hk i]
        exact Submodule.mem_span_pair.2 ⟨1, t + t', by simp [hx]⟩
      refine (hA i).notMem_span_image ?_ hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne', Fin.succAbove_ne (k i) j'⟩
  · obtain ⟨α, hα0, hα1⟩ := exists_perm_zero_one (k i) ((k i).succAbove j)
      (Fin.succAbove_ne (k i) j).symm
    obtain ⟨β, hβ0, hβ1⟩ := exists_perm_zero_one (k i') ((k i').succAbove j')
      (Fin.succAbove_ne (k i') j').symm
    refine ⟨i, i', hii, α, β, ?_, ?_⟩
    · rw [hβ0, hα0, hα1, hk i', hk i]
      exact Submodule.subset_span (by simp)
    · rw [hβ1, hα0, hα1, hk i]
      change x i' j' ∈ _
      rw [hy]
      exact Submodule.mem_span_pair.2 ⟨t + t', 1, by simp [hx, add_comm]⟩

/-- The conclusion of `R2' 3` on the shared-plane stratum, for the predicate `SharedPlane`. -/
theorem r2'_three_of_sharedPlane (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (h : SharedPlane A) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨i, j, hij, α, β, h0, h1⟩ := h
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm3_zero_one i j hij
  refine r2'_three_of_plane_rows A hA π α β ?_ ?_
  · rw [hπ0, hπ1]
    exact h0
  · rw [hπ0, hπ1]
    exact h1

/-- **`R2' 3` at a triple point.** A frame with a vector common to the three rows has a placement
with independent column normals. -/
theorem r2'_three_of_triple (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (p : Fin 4 → ZMod 2) (k : Fin 3 → Fin 4)
    (hk : ∀ i, A i (k i) = p) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  r2'_three_of_sharedPlane A hA (tp_shared A hA p k hk)

/-- Three pairwise distinct indices of `Fin 3` exhaust it. -/
theorem fin3_eq_of_ne (i j j' r : Fin 3) (hji : j ≠ i) (hj'i : j' ≠ i) (hjj' : j ≠ j')
    (hri : r ≠ i) (hrj : r ≠ j) : r = j' := by
  rw [Ne, Fin.ext_iff] at hji hj'i hjj' hri hrj
  ext
  have := r.isLt
  have := i.isLt
  have := j.isLt
  have := j'.isLt
  omega

/-- **The occupation law.** Every frame has a shared plane, a mixed plane, or sparse edges. -/
theorem occupation_law (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) :
    SharedPlane A ∨ MixedPlane A ∨ EdgeSparse A := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hS, hM, hE⟩ := hc
  apply hE
  intro i k l hkl j m j' m' hji hj'i hjm ⟨h1, h2⟩
  by_cases hjj : j = j'
  · subst hjj
    have hmm : m ≠ m' := hjm.resolve_left (not_not.2 rfl)
    obtain ⟨α, hα0, hα1⟩ := exists_perm_zero_one k l hkl
    obtain ⟨β, hβ0, hβ1⟩ := exists_perm_zero_one m m' hmm
    exact hS ⟨i, j, hji.symm, α, β, by rw [hβ0, hα0, hα1]; exact h1,
      by rw [hβ1, hα0, hα1]; exact h2⟩
  · by_cases hdeg : A j m = A j' m' ∧ (A j m = A i k ∨ A j m = A i l)
    · obtain ⟨he, hend⟩ := hdeg
      apply hS
      have key : ∀ q : Fin 4, A j m = A i q →
          SharedPlane A := by
        intro q hq
        refine tp_shared A hA (A j m) (fun r => if r = i then q else if r = j then m else m') ?_
        intro r
        by_cases hri : r = i
        · subst hri
          simp [hq]
        · by_cases hrj : r = j
          · subst hrj
            simp [hri]
          · have hr := fin3_eq_of_ne i j j' r hji hj'i hjj hri hrj
            subst hr
            simp [hri, hrj, he]
      rcases hend with h | h
      · exact key k h
      · exact key l h
    · exact hM ⟨i, k, l, hkl, j, j', m, m', hji, hj'i, hjj, h1, h2, hdeg⟩

end RotaBinary
