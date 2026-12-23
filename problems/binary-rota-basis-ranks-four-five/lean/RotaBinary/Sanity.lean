import RotaBinary.Statement
import RotaBinary.Bridge
import RotaBinary.VectorMatroid

/-!
# Sanity: models of the hypotheses, degenerate objects, a grid that fails

* `lhs_witness` (also the witness of `Statement`): the hypotheses of `Statement` hold together at a
  fixed instance of rank `2` with two disjoint bases and parallel elements: the vector matroid of
  the labelling `(i, k) ↦ e_k` of `Fin 2 × Fin 2`, rows `B i = {(i, 0), (i, 1)}`.
* `rhs_witness`: the hypotheses of `VectorStatement` hold at the standard basis of `𝔽₂²`, twice.
* `bridge_telescope`: `BridgeStatement` is an equivalence of two closed statements.
* `two_grid` and `two_identity_not_grid`: at that instance the conclusion is attained, and it is
  not automatic: the arrangement with column `j` equal to `{(0, j), (1, j)}` has a column made of
  two parallel elements.
* `grid_rank_zero`, `grid_rank_one`: the degenerate ranks `0` and `1` hold for every matroid.
* `isBinary_loopyOn`: a matroid all of whose elements are loops is binary (zero labels).

Every instance is one fixed object; no statement here is evidence for `Statement`.
-/

set_option autoImplicit false

namespace RotaBinary

open Set Submodule

/-- Labels of the fixed instance: `(i, k) ↦ e_k` in `Fin 2 → ZMod 2`; `(0, k)` and `(1, k)` are
parallel. -/
noncomputable def twoLabel (p : Fin 2 × Fin 2) : Fin 2 → ZMod 2 :=
  Pi.single p.2 1

/-- The vector matroid of `twoLabel`. -/
noncomputable def twoM : Matroid (Fin 2 × Fin 2) :=
  vecMatroid twoLabel

/-- The two rows `B i = {(i, 0), (i, 1)}`. -/
def twoRows (i : Fin 2) : Set (Fin 2 × Fin 2) :=
  range (Prod.mk i)

theorem twoLabel_comp_mk (i : Fin 2) :
    twoLabel ∘ Prod.mk i = ⇑(Pi.basisFun (ZMod 2) (Fin 2)) := by
  funext k
  simp [twoLabel]

theorem twoRows_isBase (i : Fin 2) : twoM.IsBase (twoRows i) := by
  refine isBase_range_of_linearIndependent twoLabel ?_
  rw [twoLabel_comp_mk]
  exact (Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent

theorem twoM_eRank : twoM.eRank = (2 : ℕ) := by
  refine eRank_vecMatroid twoLabel (f := Prod.mk 0) ?_
  rw [twoLabel_comp_mk]
  exact (Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent

theorem twoRows_disjoint : Pairwise (fun i j => Disjoint (twoRows i) (twoRows j)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨k, rfl⟩ ⟨k', h⟩
  exact hij (congrArg Prod.fst h).symm

/-- Model of the hypotheses of `Statement` (universe `0`), also the left side of the bridge. -/
theorem lhs_witness :
    ∃ (α : Type) (M : Matroid α) (_ : IsBinary M) (n : ℕ) (_ : M.eRank = n)
      (B : Fin n → Set α) (_ : ∀ i, M.IsBase (B i))
      (_ : Pairwise (fun i j => Disjoint (B i) (B j))), True :=
  ⟨Fin 2 × Fin 2, twoM, isBinary_vecMatroid twoLabel, 2, twoM_eRank, twoRows, twoRows_isBase,
    twoRows_disjoint, trivial⟩

/-- Model of the hypotheses of `VectorStatement`: the standard basis of `𝔽₂²` in both rows. -/
theorem rhs_witness :
    ∃ (n : ℕ) (B : Fin n → Fin n → Fin n → ZMod 2)
      (_ : ∀ i, LinearIndependent (ZMod 2) (B i)), True :=
  ⟨2, fun _ => ⇑(Pi.basisFun (ZMod 2) (Fin 2)),
    fun _ => (Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent, trivial⟩

/-- `BridgeStatement` is an equivalence of two closed statements; the telescope of its binders is
empty. -/
theorem bridge_telescope : True :=
  trivial

/-- The conclusion is attained at the fixed instance: `g i j = (i, j + i)`. -/
theorem two_grid : IsRotaGrid twoM twoRows fun i j => (i, j + i) := by
  refine ⟨fun i => ⟨fun j _ => ⟨j + i, rfl⟩, fun a _ b _ h => ?_, ?_⟩, fun j => ?_⟩
  · simpa using h
  · rintro _ ⟨k, rfl⟩
    exact ⟨k - i, mem_univ _, by simp⟩
  · refine isBase_range_of_linearIndependent twoLabel ?_
    have : (twoLabel ∘ fun i => (i, j + i)) =
        ⇑(Pi.basisFun (ZMod 2) (Fin 2)) ∘ fun i => j + i := by
      funext i
      simp [twoLabel]
    rw [this]
    exact (Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent.comp _ (add_right_injective j)

/-- The conclusion is not automatic: in the arrangement `g i j = (i, j)` column `0` consists of the
parallel elements `(0, 0)` and `(1, 0)`, which is not a basis. -/
theorem two_identity_not_grid : ¬ IsRotaGrid twoM twoRows fun i j => (i, j) := by
  rintro ⟨-, h⟩
  have hind := (h 0).indep
  rw [twoM, vecMatroid_indep_iff] at hind
  have h0 : ((0 : Fin 2), (0 : Fin 2)) ∈ range fun i : Fin 2 => (i, (0 : Fin 2)) := ⟨0, rfl⟩
  have h1 : ((1 : Fin 2), (0 : Fin 2)) ∈ range fun i : Fin 2 => (i, (0 : Fin 2)) := ⟨1, rfl⟩
  have := hind.injOn h0 h1 (by simp [twoLabel])
  simp at this

/-- Rank `0`: the empty grid. -/
theorem grid_rank_zero {α : Type*} (M : Matroid α) (B : Fin 0 → Set α) :
    ∃ g : Fin 0 → Fin 0 → α, IsRotaGrid M B g :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩

/-- Rank `1`: a basis of a rank-one matroid is one element, the one-by-one grid. -/
theorem grid_rank_one {α : Type*} (M : Matroid α) (hr : M.eRank = (1 : ℕ))
    (B : Fin 1 → Set α) (hB : ∀ i, M.IsBase (B i)) : ∃ g : Fin 1 → Fin 1 → α, IsRotaGrid M B g := by
  have hc : (B 0).encard = 1 := by rw [(hB 0).encard_eq_eRank, hr]; rfl
  obtain ⟨x, hx⟩ := Set.encard_eq_one.1 hc
  have hB0 : ∀ i, B i = {x} := fun i => by rw [Subsingleton.elim i 0, hx]
  refine ⟨fun _ _ => x, fun i => ?_, fun j => ?_⟩
  · rw [hB0 i]
    exact ⟨fun _ _ => rfl, fun a _ b _ _ => Subsingleton.elim a b,
      fun y hy => ⟨0, mem_univ _, (mem_singleton_iff.1 hy).symm⟩⟩
  · have : (range fun _ : Fin 1 => x) = {x} := range_const
    rw [this, ← hB0 0]
    exact hB 0

/-- Loops are allowed: the matroid on `E` all of whose elements are loops is binary, with the zero
labelling into `Fin 0 → ZMod 2`. -/
theorem isBinary_loopyOn {α : Type*} (E : Set α) : IsBinary (Matroid.loopyOn E) := by
  refine ⟨0, 0, fun I => ?_⟩
  rw [Matroid.loopyOn_indep_iff, Matroid.loopyOn_ground]
  constructor
  · rintro rfl
    exact ⟨empty_subset _, linearIndepOn_empty _ _⟩
  · rintro ⟨-, hI⟩
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    exact hI.ne_zero hx rfl

end RotaBinary
