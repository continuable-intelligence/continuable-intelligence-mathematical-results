import RotaBinary.CycleFrameRado
import RotaBinary.TransvectedPivot

/-!
# On the cycle frame RF the pivot row must be chosen

* `card_le_card_zeros_of_placement` (**multiplicity law**, any field, any sizes, any coordinate map
  `f`): in a placement with zeros on the diagonal under `f` and independent columns, a vector held
  by every row of a set `S` has at least `#S` zero coordinates under `f`.
* `transvectCoord_twoZeroVec_eq_zero`: under the transvected pivot `transvectCoord a b` the edge
  `{a, o}` with `b ∉ {a, o}` keeps the single zero `o`.
* `cycleFrame_no_pivot_placement_of_card`, `cycleFrame_no_transvect_placement`: on `RF` the pivot of
  row `0` (the identity) and its twenty transvections all fail, by the multiplicity law at
  `u = w(0,1)` (rows `1`, `2`, `3`) and at a cycle edge (rows `1`, `2`).
* `cycleCoordMat`: the coordinate map of row `1`,
  `(cycleCoordMat *ᵥ y) r = y r + y (r + 1) + y (r + 3)`;
  `colMat_cycleFrame_one_inv : (colMat (cycleFrame 1))⁻¹ = cycleCoordMat`.
* **`cycleFrame_pivot_choice`**: the pivot of row `0` and all its transvections fail, the pivot of
  row `1` has a placement with zeros on the diagonal and independent columns, and `RF` has
  independent column normals.

## decide sites

Closed facts on `Fin 5` arithmetic (`a ≠ a + 1`, `a ≠ a + 4`, `a + 1 ≠ a + 4`,
`a + 4 + 1 = a`); on the one fixed frame `cycleFrame` with the one fixed placement
`cycleFrame_place`: its inverse tables, the coordinates of row `1` under `cycleCoordMat`, the
`4 × 5` zero coordinates, and the coefficient form of the independence of its five columns.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Multiplicity law.** -/
theorem card_le_card_zeros_of_placement {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}
    (A : Fin m → Fin n → Fin n → K)
    (f : (Fin n → K) → Fin n → K) (σ : Fin m → Equiv.Perm (Fin n))
    (hz : ∀ i c, f (A i (σ i c)) c = 0)
    (hli : ∀ c, LinearIndependent K fun i => A i (σ i c))
    (y : Fin n → K) (S : Finset (Fin m)) (hS : ∀ i ∈ S, ∃ k, A i k = y) :
    S.card ≤ (Finset.univ.filter fun c => f y c = 0).card := by
  classical
  rcases S.eq_empty_or_nonempty with hE | ⟨i0, hi0⟩
  · simp [hE]
  obtain ⟨k0, -⟩ := hS i0 hi0
  have : Nonempty (Fin n) := ⟨k0⟩
  choose! k hk using hS
  refine Finset.card_le_card_of_injOn (fun i => (σ i).symm (k i)) ?_ ?_
  · intro i hi
    have h := hz i ((σ i).symm (k i))
    rw [Equiv.apply_symm_apply, hk i hi] at h
    simpa using h
  · intro i hi i' hi' h
    by_contra hne
    have h1 : A i (σ i ((σ i).symm (k i))) = A i' (σ i' ((σ i).symm (k i))) := by
      have h' : (σ i).symm (k i) = (σ i').symm (k i') := h
      rw [Equiv.apply_symm_apply, hk i hi, h', Equiv.apply_symm_apply, hk i' hi']
    exact hne ((hli _).injective h1)

/-- **A transvected edge.** Under `transvectCoord a b` the edge `{a, o}`, `b ∉ {a, o}`, keeps the
single zero `o`. -/
theorem transvectCoord_twoZeroVec_eq_zero {a b o t : Fin 5} (hba : b ≠ a) (hbo : b ≠ o)
    (h : transvectCoord a b (twoZeroVec a o) t = 0) : t = o := by
  by_cases hta : t = a
  · subst hta
    exfalso
    have h1 : twoZeroVec t o t = 0 := twoZeroVec_left t o
    have h2 : twoZeroVec t o b = 1 := twoZeroVec_of_ne hba hbo
    rw [transvectCoord, Pi.add_apply, Pi.single_eq_same, h1, h2, zero_add] at h
    exact one_ne_zero h
  · rw [transvectCoord, Pi.add_apply, Pi.single_eq_of_ne hta, add_zero] at h
    rcases twoZeroVec_eq_zero_iff.1 h with h1 | h1
    · exact absurd h1 hta
    · exact h1

theorem fin_five_ne_add_one : ∀ a : Fin 5, a ≠ a + 1 := by decide

theorem fin_five_ne_add_four : ∀ a : Fin 5, a ≠ a + 4 := by decide

theorem fin_five_add_one_ne_add_four : ∀ a : Fin 5, a + 1 ≠ a + 4 := by decide

theorem fin_five_add_four_add_one : ∀ a : Fin 5, a + 4 + 1 = a := by decide

/-- Row `1` of `RF` is the 5-cycle. -/
theorem cycleFrame_one (k : Fin 5) : cycleFrame 1 k = twoZeroVec k (k + 1) := by
  simp [cycleFrame]

theorem cycleFrame_three_zero : cycleFrame 3 0 = twoZeroVec 0 1 := by
  simp [cycleFrame, cycleFrameEdgeFst, cycleFrameEdgeSnd]

/-- **Every transvection of the pivot of row `0` fails on `RF`.** -/
theorem cycleFrame_no_transvect_placement (a b : Fin 5) (hab : a ≠ b) :
    ¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, transvectCoord a b (cycleFrame i (σ i c)) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c) := by
  rintro ⟨σ, hz, hli⟩
  obtain ⟨k, o, hk, hbo⟩ : ∃ k o, cycleFrame 1 k = twoZeroVec a o ∧ b ≠ o := by
    by_cases hb : b = a + 1
    · refine ⟨a + 4, a + 4, ?_, ?_⟩
      · rw [cycleFrame_one, fin_five_add_four_add_one, twoZeroVec_comm]
      · rw [hb]
        exact fin_five_add_one_ne_add_four a
    · exact ⟨a, a + 1, cycleFrame_one a, hb⟩
  have hS : ∀ i ∈ ({1, 2} : Finset (Fin 4)), ∃ k', cycleFrame i k' = twoZeroVec a o := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨k, hk⟩
    · exact ⟨k, by rw [cycleFrame_two_eq_one, hk]⟩
  have h1 := card_le_card_zeros_of_placement cycleFrame (transvectCoord a b) σ hz hli _ _ hS
  have h2 : (Finset.univ.filter fun c => transvectCoord a b (twoZeroVec a o) c = 0).card ≤ 1 := by
    refine (Finset.card_le_card (t := {o}) ?_).trans (by simp)
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simpa using transvectCoord_twoZeroVec_eq_zero (Ne.symm hab) hbo ht
  have h3 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- **The pivot of row `0` fails on `RF` by the multiplicity law at `u = w(0,1)`.** -/
theorem cycleFrame_no_pivot_placement_of_card :
    ¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, cycleFrame i (σ i c) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c) := by
  rintro ⟨σ, hz, hli⟩
  have hS : ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)), ∃ k, cycleFrame i k = twoZeroVec 0 1 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨0, cycleFrame_one 0⟩
    · exact ⟨0, by rw [cycleFrame_two_eq_one, cycleFrame_one]; rfl⟩
    · exact ⟨0, cycleFrame_three_zero⟩
  have h1 := card_le_card_zeros_of_placement cycleFrame (fun x => x) σ hz hli _ _ hS
  have h2 : (Finset.univ.filter fun c => twoZeroVec 0 1 c = 0).card ≤ 2 := by
    refine (Finset.card_le_card (t := {0, 1}) ?_).trans (Finset.card_le_two)
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases twoZeroVec_eq_zero_iff.1 ht with h | h <;> simp [h]
  have h3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  omega

/-- The coordinate map of row `1` of `RF` (the inverse of the circulant of the 5-cycle). -/
def cycleCoordMat : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun r m => if m = r ∨ m = r + 1 ∨ m = r + 3 then 1 else 0

theorem cycleCoordMat_mulVec (y : Fin 5 → ZMod 2) (r : Fin 5) :
    (cycleCoordMat *ᵥ y) r = y r + y (r + 1) + y (r + 3) := by
  fin_cases r <;> simp [cycleCoordMat, mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- Coordinates of row `1` (decide site). -/
theorem cycleFrame_one_coord_tab : ∀ k r : Fin 5,
    cycleFrame 1 k r + cycleFrame 1 k (r + 1) + cycleFrame 1 k (r + 3) =
      if r = k then 1 else 0 := by
  decide

theorem cycleCoordMat_mulVec_one (k : Fin 5) : cycleCoordMat *ᵥ cycleFrame 1 k = Pi.single k 1 := by
  funext r
  rw [cycleCoordMat_mulVec, cycleFrame_one_coord_tab, Pi.single_apply]

/-- **The coordinate map of row `1`.** -/
theorem colMat_cycleFrame_one_inv : (colMat (cycleFrame 1))⁻¹ = cycleCoordMat := by
  refine Matrix.inv_eq_left_inv ?_
  ext r k
  have h : (cycleCoordMat * colMat (cycleFrame 1)) *ᵥ Pi.single k 1 = Pi.single k 1 := by
    rw [← mulVec_mulVec, colMat_mulVec_single, cycleCoordMat_mulVec_one]
  have h2 : (cycleCoordMat * colMat (cycleFrame 1)) r k =
      (Pi.single k (1 : ZMod 2) : Fin 5 → ZMod 2) r := by
    have h3 := congrFun h r
    rw [mulVec_single_one] at h3
    exact h3
  rw [h2, Matrix.one_apply, Pi.single_apply]

/-- The placement at the pivot of row `1` (slot of row `i` in column `c`). -/
def cycleFrame_place : Fin 4 → Fin 5 → Fin 5 :=
  ![![4, 0, 1, 2, 3], ![3, 0, 1, 4, 2], ![4, 3, 0, 2, 1], ![3, 1, 4, 2, 0]]

def cycleFrame_placeInv : Fin 4 → Fin 5 → Fin 5 :=
  ![![1, 2, 3, 4, 0], ![1, 2, 4, 0, 3], ![2, 4, 3, 1, 0], ![4, 1, 3, 0, 2]]

theorem cycleFrame_placeInv_place :
    ∀ (i : Fin 4) (x : Fin 5), cycleFrame_placeInv i (cycleFrame_place i x) = x := by
  decide

theorem cycleFrame_place_placeInv :
    ∀ (i : Fin 4) (x : Fin 5), cycleFrame_place i (cycleFrame_placeInv i x) = x := by
  decide

def cycleFrame_placePerm (i : Fin 4) : Equiv.Perm (Fin 5) where
  toFun := cycleFrame_place i
  invFun := cycleFrame_placeInv i
  left_inv := cycleFrame_placeInv_place i
  right_inv := cycleFrame_place_placeInv i

/-- Zeros on the diagonal under `cycleCoordMat` (decide site). -/
theorem cycleFrame_place_zero : ∀ (i : Fin 4) (c : Fin 5),
    cycleFrame i (cycleFrame_place i c) c + cycleFrame i (cycleFrame_place i c) (c + 1) +
      cycleFrame i (cycleFrame_place i c) (c + 3) = 0 := by
  decide

/-- The independence of column `c` in coefficient form (decide site). -/
theorem cycleFrame_place_coef : ∀ (c : Fin 5) (a0 a1 a2 a3 : ZMod 2),
    (∀ m : Fin 5, a0 * cycleFrame 0 (cycleFrame_place 0 c) m +
      a1 * cycleFrame 1 (cycleFrame_place 1 c) m +
      a2 * cycleFrame 2 (cycleFrame_place 2 c) m + a3 * cycleFrame 3 (cycleFrame_place 3 c) m = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  decide

theorem cycleFrame_place_indep (c : Fin 5) :
    LinearIndependent (ZMod 2) fun i => cycleFrame i (cycleFrame_placePerm i c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hm : ∀ m : Fin 5, g 0 * cycleFrame 0 (cycleFrame_place 0 c) m +
      g 1 * cycleFrame 1 (cycleFrame_place 1 c) m + g 2 * cycleFrame 2 (cycleFrame_place 2 c) m +
      g 3 * cycleFrame 3 (cycleFrame_place 3 c) m = 0 := by
    intro m
    have h := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Pi.zero_apply] at h
    exact h
  obtain ⟨h0, h1, h2, h3⟩ := cycleFrame_place_coef c (g 0) (g 1) (g 2) (g 3) hm
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **The pivot row of the cycle frame.** On `RF` the pivot of row `0` (the identity, row `0`
being the standard basis) and its twenty transvections fail; the pivot `(colMat (cycleFrame 1))⁻¹`
of row `1` has a placement with zeros on the diagonal and independent columns; `RF` has
independent column normals. -/
theorem cycleFrame_pivot_choice :
    (¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, cycleFrame i (σ i c) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c)) ∧
    (∀ a b : Fin 5, a ≠ b → ¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5),
        (∀ i c, transvectCoord a b (cycleFrame i (σ i c)) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c)) ∧
    ((colMat (cycleFrame 1))⁻¹.det ≠ 0 ∧ ∃ σ : Fin 4 → Equiv.Perm (Fin 5),
        (∀ i c, ((colMat (cycleFrame 1))⁻¹ *ᵥ cycleFrame i (σ i c)) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c)) ∧
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal cycleFrame σ) := by
  have hdet := (colMat_inv_coord (cycleFrame 1) (cycleFrame_rows_indep 1)).1
  have hz :
      ∀ i c, ((colMat (cycleFrame 1))⁻¹ *ᵥ cycleFrame i (cycleFrame_placePerm i c)) c = 0 := by
    intro i c
    rw [colMat_cycleFrame_one_inv, cycleCoordMat_mulVec]
    exact cycleFrame_place_zero i c
  refine ⟨cycleFrame_no_pivot_placement_of_card, cycleFrame_no_transvect_placement,
    ⟨hdet, cycleFrame_placePerm, hz, cycleFrame_place_indep⟩, cycleFrame_placePerm, ?_⟩
  rw [linearIndependent_columnNormal_iff_coord]
  exact ⟨cycleFrame_place_indep, _, hdet, hz⟩

end RotaBinary
