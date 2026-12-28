import RotaBinary.ChainRowRenumbering

/-!
# The chain with two coordinate rows as a double-zero graph

Let rows `0, 1` of a frame of five bases of `𝔽₂⁶` be the coordinate basis, row `2` a basis
`U`, row `3` a basis `V` and row `4` any basis `B` (`twoWindowFrame U V B`). For a matrix
`Φ` and a family `W` of vectors, the **double-zero graph** joins the vector `t` to the window
`c` when `Φ *ᵥ W t` vanishes on the rows `c` and `c + 1` (`doubleZero`). A chain at row `4`
is exactly an invertible `Φ` with a 2-factor of the double-zero graph of the coordinate vectors,
written as two perfect matchings `a, b` with `a c ≠ b c`, perfect matchings `p, q` of the
double-zero graphs of `U` and `V`, and four independent vectors `e (a c), e (b c), U (p c),
V (q c)` in every column `c` (`TwoWindow`, `codimTwoChain_twoWindowFrame_iff`). The same holds
for every frame whose rows other than one are, after one change of coordinates, orders and a
renumbering of the rows, two copies of one basis and two further bases
(`codimTwoChain_iff_twoWindow`).

On the class `U = J - I` (the complement basis) with `V = u` a basis that is neither the
coordinate basis nor the complement basis as a set, the frame lies in the remainder of `R2' 5`
exactly when the basis `B` of row `4` is not the coordinate basis as a set
(`remainderSix_twoWindowFrame_iff`); the frame `(e, e, J - I, T, T)`, with `T` the coordinate
basis with `e_0` replaced by `e_0 + e_1`, is a member (`remainderSix_twoWindowFrame_transvection`).

## decide sites

`exists_distinct_pair_outside` (the seven ordered pairs of rows meet every set of three rows of
five), `complementBasis_zero_not_single`, `transvectionRow_zero_not_single` and
`transvectionRow_zero_not_complement` (one fixed vector against the fixed bases).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Rows `0, 1` the coordinate basis, row `2` the basis `U`, row `3` the basis `V`, row `4`
the basis `B`. -/
def twoWindowFrame (U V B : Fin 6 → Fin 6 → ZMod 2) (i : Fin 5) : Fin 6 → Fin 6 → ZMod 2 :=
  if (i : ℕ) < 2 then fun t => Pi.single t 1
  else if (i : ℕ) = 2 then U else if (i : ℕ) = 3 then V else B

theorem twoWindowFrame_zero (U V B : Fin 6 → Fin 6 → ZMod 2) :
    twoWindowFrame U V B 0 = fun t => Pi.single t 1 := by
  simp [twoWindowFrame]

theorem twoWindowFrame_one (U V B : Fin 6 → Fin 6 → ZMod 2) :
    twoWindowFrame U V B 1 = fun t => Pi.single t 1 := by
  simp [twoWindowFrame]

theorem twoWindowFrame_two (U V B : Fin 6 → Fin 6 → ZMod 2) : twoWindowFrame U V B 2 = U := by
  simp [twoWindowFrame]

theorem twoWindowFrame_three (U V B : Fin 6 → Fin 6 → ZMod 2) : twoWindowFrame U V B 3 = V := by
  simp [twoWindowFrame]

theorem twoWindowFrame_four (U V B : Fin 6 → Fin 6 → ZMod 2) : twoWindowFrame U V B 4 = B := by
  simp [twoWindowFrame]

theorem twoWindowFrame_of_ne (U V B B' : Fin 6 → Fin 6 → ZMod 2) {i : Fin 5} (hi : i ≠ 4) :
    twoWindowFrame U V B i = twoWindowFrame U V B' i := by
  have h4 : (i : ℕ) < 4 := by
    have hlt := i.isLt
    have hne : (i : ℕ) ≠ 4 := fun h => hi (Fin.ext h)
    omega
  unfold twoWindowFrame
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rfl
  · omega

/-- The **double-zero graph** of `Φ` on the family `W`: the vector `t` is joined to the window
`c` when `Φ *ᵥ W t` vanishes on the rows `c` and `c + 1`. -/
def doubleZero (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (W : Fin 6 → Fin 6 → ZMod 2) (t c : Fin 6) :
    Prop :=
  (Φ *ᵥ W t) c = 0 ∧ (Φ *ᵥ W t) (c + 1) = 0

/-- On the coordinate vectors the double-zero graph reads the zeros of the columns of `Φ`. -/
theorem doubleZero_single_iff (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (t c : Fin 6) :
    doubleZero Φ (fun t => Pi.single t 1) t c ↔ Φ c t = 0 ∧ Φ (c + 1) t = 0 := by
  simp [doubleZero, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Two perfect matchings that differ at every window meet every vector in two windows. -/
theorem symm_ne_of_forall_ne (a b : Equiv.Perm (Fin 6)) (h : ∀ c, a c ≠ b c) (t : Fin 6) :
    a.symm t ≠ b.symm t := by
  intro e
  apply h (a.symm t)
  rw [Equiv.apply_symm_apply, e, Equiv.apply_symm_apply]

/-- **The chain with two coordinate rows in graph form**: an invertible `Φ`, a 2-factor `a, b` of
the double-zero graph of the coordinate vectors, perfect matchings `p, q` of the double-zero
graphs of `U` and `V`, and four independent vectors in every column. -/
def TwoWindow (U V : Fin 6 → Fin 6 → ZMod 2) : Prop :=
  ∃ (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (a b p q : Equiv.Perm (Fin 6)), Φ.det ≠ 0 ∧
    (∀ c, a c ≠ b c) ∧
    (∀ c, doubleZero Φ (fun t => Pi.single t 1) (a c) c ∧
      doubleZero Φ (fun t => Pi.single t 1) (b c) c) ∧
    (∀ c, doubleZero Φ U (p c) c) ∧ (∀ c, doubleZero Φ V (q c) c) ∧
    ∀ c, LinearIndependent (ZMod 2)
      ![(Pi.single (a c) 1 : Fin 6 → ZMod 2), Pi.single (b c) 1, U (p c), V (q c)]

/-- The companions of column `c` at row `4`, numbered by `Fin 4`. -/
theorem twoWindowFrame_column (U V B : Fin 6 → Fin 6 → ZMod 2) (σ : Fin 5 → Equiv.Perm (Fin 6))
    (c : Fin 6) :
    (fun i : {i : Fin 5 // i ≠ 4} => twoWindowFrame U V B i.1 (σ i.1 c)) ∘
        finSuccAboveEquiv (4 : Fin 5) =
      ![(Pi.single (σ 0 c) 1 : Fin 6 → ZMod 2), Pi.single (σ 1 c) 1, U (σ 2 c), V (σ 3 c)] := by
  funext j
  fin_cases j <;> rfl

/-- **Window form is the chain**: the frame with two coordinate rows has a chain at row `4` iff
`TwoWindow U V`, whatever basis row `4` is. -/
theorem codimTwoChain_twoWindowFrame_iff (U V B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame U V B) 4 ↔ TwoWindow U V := by
  constructor
  · rintro ⟨Φ, σ0, hΦ, hker, hind⟩
    have hli : ∀ c, LinearIndependent (ZMod 2)
        ![(Pi.single (σ0 0 c) 1 : Fin 6 → ZMod 2), Pi.single (σ0 1 c) 1, U (σ0 2 c),
          V (σ0 3 c)] := by
      intro c
      rw [← twoWindowFrame_column U V B σ0 c]
      exact (linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))).2 (hind c)
    refine ⟨Φ, σ0 0, σ0 1, σ0 2, σ0 3, hΦ, fun c hc => ?_, fun c => ⟨?_, ?_⟩, fun c => ?_,
      fun c => ?_, hli⟩
    · have h01 : (0 : Fin 4) = 1 := (hli c).injective (by simp [hc])
      exact absurd h01 (by decide)
    · have h := hker c 0 (by decide)
      rw [twoWindowFrame_zero] at h
      exact h
    · have h := hker c 1 (by decide)
      rw [twoWindowFrame_one] at h
      exact h
    · have h := hker c 2 (by decide)
      rw [twoWindowFrame_two] at h
      exact h
    · have h := hker c 3 (by decide)
      rw [twoWindowFrame_three] at h
      exact h
  · rintro ⟨Φ, a, b, p, q, hΦ, -, hab, hp, hq, hli⟩
    refine ⟨Φ, ![a, b, p, q, 1], hΦ, fun c i hi => ?_, fun c => ?_⟩
    · fin_cases i
      · exact (hab c).1
      · exact (hab c).2
      · exact hp c
      · exact hq c
      · exact absurd rfl hi
    · rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5)),
        twoWindowFrame_column U V B ![a, b, p, q, 1] c]
      exact hli c

/-- A change of coordinates keeps and reflects a chain. -/
theorem codimTwoChain_mulVec_iff {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (i0 : Fin n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hP : P.det ≠ 0) :
    CodimTwoChain (fun i k => P *ᵥ A i k) i0 ↔ CodimTwoChain A i0 := by
  refine ⟨codimTwoChain_of_mulVec A i0 P hP, fun h => ?_⟩
  have hU : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  refine codimTwoChain_of_mulVec (fun i k => P *ᵥ A i k) i0 P⁻¹
    (Matrix.isUnit_nonsing_inv_det P hU).ne_zero ?_
  have e : (fun i k => P⁻¹ *ᵥ (fun i k => P *ᵥ A i k) i k) = A := by
    funext i k
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hU, Matrix.one_mulVec]
  rw [e]
  exact h

/-- Orders inside the rows keep and reflect a chain. -/
theorem codimTwoChain_reindex_iff {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (i0 : Fin n) (π : Fin n → Equiv.Perm (Fin (n + 1))) :
    CodimTwoChain (fun i k => A i (π i k)) i0 ↔ CodimTwoChain A i0 := by
  refine ⟨codimTwoChain_of_reindex A i0 π, fun h => ?_⟩
  refine codimTwoChain_of_reindex (fun i k => A i (π i k)) i0 (fun i => (π i).symm) ?_
  simpa only [Equiv.apply_symm_apply] using h

/-- A renumbering of the rows keeps and reflects a chain. -/
theorem codimTwoChain_perm_rows_iff {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (τ : Equiv.Perm (Fin n)) (i0 : Fin n) :
    CodimTwoChain (fun i => A (τ i)) i0 ↔ CodimTwoChain A (τ i0) := by
  refine ⟨codimTwoChain_of_perm_rows A τ i0, fun h => ?_⟩
  have h1 : CodimTwoChain (fun i => (fun i => A (τ i)) (τ.symm i)) (τ i0) := by
    simpa only [Equiv.apply_symm_apply] using h
  have h2 := codimTwoChain_of_perm_rows (fun i => A (τ i)) τ.symm (τ i0) h1
  rwa [Equiv.symm_apply_apply] at h2

/-- **Window form for every frame of the shape `(b, b, u, v)`**: if after one change of coordinates
`P`, orders `π` and a renumbering `τ` of the rows the rows other than `τ 4` are the coordinate
basis twice, `U` and `V`, then the frame has a chain at row `τ 4` iff `TwoWindow U V`. -/
theorem codimTwoChain_iff_twoWindow (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (τ : Equiv.Perm (Fin 5))
    (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0) (π : Fin 5 → Equiv.Perm (Fin 6))
    (U V : Fin 6 → Fin 6 → ZMod 2)
    (h : ∀ i, i ≠ 4 → ∀ k, P *ᵥ A (τ i) (π i k) = twoWindowFrame U V 0 i k) :
    CodimTwoChain A (τ 4) ↔ TwoWindow U V := by
  have e : (fun i k => P *ᵥ A (τ i) (π i k)) =
      twoWindowFrame U V (fun k => P *ᵥ A (τ 4) (π 4 k)) := by
    funext i k
    by_cases hi : i = 4
    · subst hi
      rw [twoWindowFrame_four]
    · rw [twoWindowFrame_of_ne U V _ 0 hi, ← h i hi k]
  calc CodimTwoChain A (τ 4) ↔ CodimTwoChain (fun i => A (τ i)) 4 :=
        (codimTwoChain_perm_rows_iff A τ 4).symm
    _ ↔ CodimTwoChain (fun i k => P *ᵥ A (τ i) k) 4 :=
        (codimTwoChain_mulVec_iff (fun i => A (τ i)) 4 P hP).symm
    _ ↔ CodimTwoChain (fun i k => P *ᵥ A (τ i) (π i k)) 4 :=
        (codimTwoChain_reindex_iff (fun i k => P *ᵥ A (τ i) k) 4 π).symm
    _ ↔ TwoWindow U V := by
        rw [e]
        exact codimTwoChain_twoWindowFrame_iff U V _

/-- The vector `J + e_0` of the complement basis is no coordinate vector (decide site). -/
theorem complementBasis_zero_not_single :
    ∀ k' : Fin 6, complementBasis (0 : Fin 6) ≠ Pi.single k' 1 := by
  decide

/-- The vector `e_0 + e_1` of the transvection row is no coordinate vector (decide site). -/
theorem transvectionRow_zero_not_single : ∀ k' : Fin 6, transvectionRow 0 ≠ Pi.single k' 1 := by
  decide

/-- The vector `e_0 + e_1` of the transvection row is no vector of the complement basis (decide
site). -/
theorem transvectionRow_zero_not_complement :
    ∀ k' : Fin 6, transvectionRow 0 ≠ complementBasis k' := by
  decide

/-- The seven ordered pairs `(2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1), (3, 2)` meet every set
of three rows of five: outside any two rows lies one of them (decide site). -/
theorem exists_distinct_pair_outside : ∀ x y : Fin 5, ∃ j1 j2 : Fin 5,
    x ≠ j1 ∧ y ≠ j1 ∧ x ≠ j2 ∧ y ≠ j2 ∧
      ((j1 = 2 ∨ j1 = 3 ∨ j1 = 4) ∧ (j2 = 0 ∨ j2 = 1) ∨ j1 = 3 ∧ j2 = 2) := by
  decide

/-- **The class `(e, e, J - I, u)` lies in the remainder**: for bases `u` and `B`, with `u` holding
a vector outside the coordinate basis and one outside the complement basis and `B` a vector outside
the coordinate basis, the frame `(e, e, J - I, u, B)` lies in the remainder of `R2' 5`
. -/
theorem remainderSix_twoWindowFrame (u B : Fin 6 → Fin 6 → ZMod 2)
    (hu : LinearIndependent (ZMod 2) u) (hB : LinearIndependent (ZMod 2) B)
    (hue : ∃ k, ∀ k', u k ≠ Pi.single k' 1) (huc : ∃ k, ∀ k', u k ≠ complementBasis k')
    (hBe : ∃ k, ∀ k', B k ≠ Pi.single k' 1) :
    RemainderSix (twoWindowFrame complementBasis u B) := by
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 0 2
      (twoWindowFrame_zero _ _ _) (twoWindowFrame_two _ _ _) P hP π,
    fun e P hP π => not_graded_of_complementPair _ 0 2 (twoWindowFrame_zero _ _ _)
      (twoWindowFrame_two _ _ _) e P hP π, fun e b π h => ?_⟩
  · unfold twoWindowFrame
    split_ifs
    · exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact hu
    · exact hB
  · obtain ⟨j1, j2, h1a, h1b, h2a, h2b, hj⟩ := exists_distinct_pair_outside (e 0) (e 1)
    have hd : ∃ k, ∀ k', twoWindowFrame complementBasis u B j1 k ≠
        twoWindowFrame complementBasis u B j2 k' := by
      rcases hj with ⟨h1 | h1 | h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2
      · rw [twoWindowFrame_two, twoWindowFrame_zero]
        exact ⟨0, complementBasis_zero_not_single⟩
      · rw [twoWindowFrame_two, twoWindowFrame_one]
        exact ⟨0, complementBasis_zero_not_single⟩
      · rw [twoWindowFrame_three, twoWindowFrame_zero]
        exact hue
      · rw [twoWindowFrame_three, twoWindowFrame_one]
        exact hue
      · rw [twoWindowFrame_four, twoWindowFrame_zero]
        exact hBe
      · rw [twoWindowFrame_four, twoWindowFrame_one]
        exact hBe
      · rw [twoWindowFrame_three, twoWindowFrame_two]
        exact huc
    exact false_of_rows_eq_of_ne_range _ hd b π (h j1 (Fin.forall_fin_two.2 ⟨h1a, h1b⟩))
      (h j2 (Fin.forall_fin_two.2 ⟨h2a, h2b⟩))

/-- If row `4` is the coordinate basis after an order, rows `0, 1, 4` are one basis and the frame
leaves the remainder. -/
theorem not_remainderSix_twoWindowFrame_of_single (U V B : Fin 6 → Fin 6 → ZMod 2)
    (π0 : Equiv.Perm (Fin 6)) (hB : ∀ t, B (π0 t) = Pi.single t 1) :
    ¬ RemainderSix (twoWindowFrame U V B) := by
  rintro ⟨-, -, -, h4⟩
  refine h4 ![2, 3] (fun t => Pi.single t 1) (fun i => if i = 4 then π0 else 1)
    fun i hi t => ?_
  fin_cases i
  · simp [twoWindowFrame]
  · simp [twoWindowFrame]
  · exact absurd rfl (hi 0)
  · exact absurd rfl (hi 1)
  · simp [twoWindowFrame, hB]

/-- **Exact form of the class `(e, e, J - I, u)` in the remainder**: for bases `u`, `B` with `u`
neither the coordinate basis nor the complement basis as a set, the frame `(e, e, J - I, u, B)`
lies in the remainder iff `B` is not the coordinate basis as a set. -/
theorem remainderSix_twoWindowFrame_iff (u B : Fin 6 → Fin 6 → ZMod 2)
    (hu : LinearIndependent (ZMod 2) u) (hB : LinearIndependent (ZMod 2) B)
    (hue : ∃ k, ∀ k', u k ≠ Pi.single k' 1) (huc : ∃ k, ∀ k', u k ≠ complementBasis k') :
    RemainderSix (twoWindowFrame complementBasis u B) ↔ ∃ k, ∀ k', B k ≠ Pi.single k' 1 := by
  refine ⟨fun hR => ?_, remainderSix_twoWindowFrame u B hu hB hue huc⟩
  by_contra hno
  have hall : ∀ k, ∃ k', B k = Pi.single k' 1 := fun k => by
    by_contra hk
    exact hno ⟨k, fun k' hk' => hk ⟨k', hk'⟩⟩
  choose f hf using hall
  have hinj : Function.Injective f := fun k k' e => hB.injective (by rw [hf k, hf k', e])
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 hinj
  refine not_remainderSix_twoWindowFrame_of_single _ u B (Equiv.ofBijective f hbij).symm
    (fun t => ?_) hR
  rw [hf, Equiv.ofBijective_apply_symm_apply f hbij]

/-- **The class is not empty**: the frame `(e, e, J - I, T, T)` with `T` the transvection row lies
in the remainder of `R2' 5`. -/
theorem remainderSix_twoWindowFrame_transvection :
    RemainderSix (twoWindowFrame complementBasis transvectionRow transvectionRow) := by
  have hT : LinearIndependent (ZMod 2) transvectionRow := by
    have h := transvectionFrame_indep 4
    rwa [doubleComplementFrame_four] at h
  exact remainderSix_twoWindowFrame _ _ hT hT ⟨0, transvectionRow_zero_not_single⟩
    ⟨0, transvectionRow_zero_not_complement⟩ ⟨0, transvectionRow_zero_not_single⟩

end RotaBinary
