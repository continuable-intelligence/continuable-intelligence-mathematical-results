import RotaBinary.ColumnExchange

/-!
# Every frame with one exchanged vector beside the alphabet is placed

**The class.** For labels `b : Fin 3 → Option (Fin 6)`, coordinates `t, k` and a vector `v`, the
frame `onesExchangeFrame b t k v` is `(J - I, B_(b 0), B_(b 1), B_(b 2), uJ_t[k → v])`, where
`uJ_t[k → v]` (`onesExchangeRow`) is the row `uJ_t` with its vector `e_k` replaced by `v`. As a set
it equals `uJ_k[t → v]` (`onesExchangeRow_swap`).

**Transport law.** A permutation `π` of the coordinates carries the frame `(b, t, k, v ∘ π)` to the
frame `(Option.map π ∘ b, π t, π k, v)` (`relabelRow_onesExchangeRow`), and placements move along
(`exists_columnNormal_onesExchangeFrame_map`); a renumbering of the rows keeps placements
(`exists_columnNormal_onesExchangeFrame_of_rows`); the exchange `t ↔ k` keeps placements
(`exists_columnNormal_onesExchangeFrame_comm`).

**Dichotomy law.** Over `𝔽₂`, `v_t ≠ v_k` gives `v_q = v_t` or `v_q = v_k` for each coordinate `q`.
A column of a forest placement whose normal is `e_t + e_q`, holding `e_k` of the row `uJ_t` and with
row of the left inverse `e_t + e_k` (or `e_q + e_k`), accepts every `v` with `v_t = v_q ≠ v_k`; in
the other case the row `uJ_k[t → v]` is used with the column of `e_t` and the normal `e_k + e_q`.
The coordinate `q` is chosen by the position of `t`, `k` against the labels; each of the eight
resulting configurations is carried by the transport law to one fixed column of one of the four
placed parents `(J - I, e, uJ_0, uJ_1, uJ_2)`, `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)`,
`(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`, `(J - I, uJ_0, uJ_0, e, uJ_1)` and placed by the exchange of one
vector inside that column.

**Result** (`exists_columnNormal_onesExchangeFrame`): for injective labels `b` and every `v` with
`v_t ≠ v_k` the frame is placed; no condition on the weight of `v` is needed.

## decide sites

`zmodTwo_eq_or_eq` and `zmodTwo_add_eq_one` (the field `𝔽₂`); `fin_three_cases` and the inequalities
of fixed indices of `Fin 3`; the injectivity of fixed coordinate tuples; the eight fixed rows of the
four fixed left inverses (`*_row`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The row `uJ_t` with the vector at the place `k` replaced by `v`. -/
def onesExchangeRow (t k : Fin 6) (v : Fin 6 → ZMod 2) : Fin 6 → Fin 6 → ZMod 2 :=
  Function.update (allOnesRowAt t) k v

/-- The frame `(J - I, B_(b 0), B_(b 1), B_(b 2), uJ_t[k → v])`. -/
def onesExchangeFrame (b : Fin 3 → Option (Fin 6)) (t k : Fin 6) (v : Fin 6 → ZMod 2) :
    Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, alphabetBasis (b 0), alphabetBasis (b 1), alphabetBasis (b 2),
    onesExchangeRow t k v]

/-- The member of the class with a vector of weight three placed in `ColumnExchange`. -/
theorem thirdTypeFrame_eq_onesExchangeFrame :
    thirdTypeFrame = onesExchangeFrame ![none, some 0, some 1] 2 0 thirdTypeVector := by
  funext i
  fin_cases i <;> rfl

/-- The field `𝔽₂` has two values (decide site). -/
theorem zmodTwo_eq_or_eq : ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b := by
  decide

/-- Two different values of `𝔽₂` add up to `1` (decide site). -/
theorem zmodTwo_add_eq_one : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by
  decide

/-- The three indices of `Fin 3` (decide site). -/
theorem fin_three_cases : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by
  decide

theorem vecFive_injective {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : Function.Injective ![a, b, c, d, e] := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;>
    simp_all [hab.symm, hac.symm, had.symm, hae.symm, hbc.symm, hbd.symm, hbe.symm, hcd.symm,
      hce.symm, hde.symm]

/-- The edge vector of `{a, b}` reads `v_a + v_b`. -/
theorem sum_edgeVec_some_mul (a b : Fin 6) (v : Fin 6 → ZMod 2) :
    ∑ x, edgeVec (some a) (some b) x * v x = v a + v b := by
  simp only [edgeVec, Option.some.injEq, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A row `e_a + e_b` of a matrix reads `v_a + v_b`. -/
theorem mulVec_apply_of_row_eq_single_add {m : ℕ} (M : Matrix (Fin m) (Fin 6) (ZMod 2))
    (j : Fin m) (a b : Fin 6)
    (hM : ∀ x, M j x = (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single b (1 : ZMod 2) : Fin 6 → ZMod 2) x)
    (v : Fin 6 → ZMod 2) : (M *ᵥ v) j = v a + v b := by
  simp only [Matrix.mulVec, dotProduct, hM, add_mul, Finset.sum_add_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The exchanged row moves with the coordinates.** -/
theorem relabelRow_onesExchangeRow (π : Equiv.Perm (Fin 6)) (t k : Fin 6) (v : Fin 6 → ZMod 2) :
    relabelRow π (onesExchangeRow t k v) = onesExchangeRow (π t) (π k) fun x => v (π.symm x) := by
  funext k' j
  simp only [relabelRow, onesExchangeRow]
  by_cases hk : k' = π k
  · subst hk
    simp only [Equiv.symm_apply_apply, Function.update_self]
  · have hk' : π.symm k' ≠ k := fun e => hk (by rw [← e, Equiv.apply_symm_apply])
    rw [Function.update_of_ne hk', Function.update_of_ne hk]
    have h := allOnesRowAt_relabel π t (π.symm k') j
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- **The two readings of the exchanged row**: `uJ_t[k → v]` is `uJ_k[t → v]` with the places `t`
and `k` exchanged. -/
theorem onesExchangeRow_swap (t k : Fin 6) (v : Fin 6 → ZMod 2) (k' : Fin 6) :
    onesExchangeRow t k v (Equiv.swap t k k') = onesExchangeRow k t v k' := by
  simp only [onesExchangeRow]
  by_cases h1 : k' = t
  · subst h1
    rw [Equiv.swap_apply_left, Function.update_self, Function.update_self]
  · by_cases h2 : k' = k
    · subst h2
      rw [Equiv.swap_apply_right, Function.update_of_ne (Ne.symm h1), Function.update_of_ne h1,
        allOnesRowAt_self, allOnesRowAt_self]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h1,
        allOnesRowAt_of_ne h1, allOnesRowAt_of_ne h2]

/-- **Placements move along the coordinates.** -/
theorem exists_columnNormal_onesExchangeFrame_map (b : Fin 3 → Option (Fin 6)) (t k : Fin 6)
    (π : Equiv.Perm (Fin 6)) (v : Fin 6 → ZMod 2)
    (h : ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b t k fun x => v (π x)) σ)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (onesExchangeFrame (fun m => (b m).map π) (π t) (π k) v) σ) := by
  have hv : (fun x => (fun x => v (π x)) (π.symm x)) = v :=
    funext fun x => by simp only [Equiv.apply_symm_apply]
  have hrows : ∀ i, onesExchangeFrame (fun m => (b m).map π) (π t) (π k) v i =
      relabelRow π (onesExchangeFrame b t k (fun x => v (π x)) i) := by
    intro i
    fin_cases i
    · exact (relabelRow_complementBasis π).symm
    · exact (relabelRow_alphabetBasis π (b 0)).symm
    · exact (relabelRow_alphabetBasis π (b 1)).symm
    · exact (relabelRow_alphabetBasis π (b 2)).symm
    · change onesExchangeRow (π t) (π k) v = relabelRow π (onesExchangeRow t k fun x => v (π x))
      rw [relabelRow_onesExchangeRow, hv]
  refine exists_columnNormal_of_relabel _ _ π (fun _ => π) (fun i k' j => ?_) h
  rw [hrows i]
  simp only [relabelRow, Equiv.symm_apply_apply]

/-- **Placements do not depend on the order of the rows.** -/
theorem exists_columnNormal_onesExchangeFrame_of_rows (b b' : Fin 3 → Option (Fin 6))
    (t k : Fin 6) (v : Fin 6 → ZMod 2) (τ : Equiv.Perm (Fin 5))
    (hτ : ∀ i, onesExchangeFrame b t k v (τ i) = onesExchangeFrame b' t k v i)
    (h : ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b' t k v) σ)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b t k v) σ) := by
  refine exists_columnNormal_of_perm_rows _ τ ?_
  rw [show (fun i => onesExchangeFrame b t k v (τ i)) = onesExchangeFrame b' t k v from funext hτ]
  exact h

/-- **The exchange `t ↔ k` keeps placements.** -/
theorem exists_columnNormal_onesExchangeFrame_comm (b : Fin 3 → Option (Fin 6)) (t k : Fin 6)
    (v : Fin 6 → ZMod 2)
    (h : ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b k t v) σ)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b t k v) σ) := by
  refine exists_columnNormal_of_relabel _ _ 1
    (Function.update (fun _ => 1) 4 (Equiv.swap t k)) (fun i k' j => ?_) h
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change onesExchangeRow t k v (Equiv.swap t k k') j = onesExchangeRow k t v k' j
    rw [onesExchangeRow_swap]


/-- The frame `onesExchangeFrame b t k v` has a placement with linearly independent column
normals. -/
def OnesExchangePlaced (b : Fin 3 → Option (Fin 6)) (t k : Fin 6) (v : Fin 6 → ZMod 2) : Prop :=
  ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
    LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b t k v) σ)

/-- Row `2` of the left inverse of column `0` is `e_0 + e_3` (decide site). -/
theorem complementUnitLeftInverse_zero_row : ∀ x, complementUnitLeftInverse 0 2 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `0` of `(J - I, e, uJ_0, uJ_1, uJ_2)`, row `uJ_0`, edge `{0, 1}`.** -/
theorem onesExchangeFrame_placed_complementUnit_zero (v : Fin 6 → ZMod 2) (h1 : v 0 = v 1)
    (h2 : v 1 ≠ v 3) : OnesExchangePlaced ![none, some 1, some 2] 0 3 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (2 : Fin 5) 3 * Equiv.swap 2 4) ?_
  have e : (fun i => onesExchangeFrame ![none, some 1, some 2] 0 3 v
      ((Equiv.swap (2 : Fin 5) 3 * Equiv.swap 2 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update complementUnitFrame 2 (Function.update (complementUnitFrame 2)
        (complementUnitPlacement 2 0) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨complementUnitPlacement, complementUnitFrame_exchange_placed 2 0 v ?_ ?_⟩
  · rw [show complementUnitParent 0 = some 1 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 2 0 3 complementUnitLeftInverse_zero_row v]
    exact zmodTwo_add_eq_one _ _ (by rw [h1]; exact h2)

/-- Row `4` of the left inverse of column `5` is `e_0 + e_2` (decide site). -/
theorem complementUnitLeftInverse_five_row : ∀ x, complementUnitLeftInverse 5 4 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `5` of `(J - I, e, uJ_0, uJ_1, uJ_2)`, row `uJ_2`, edge `{5, 2}`.** -/
theorem onesExchangeFrame_placed_complementUnit_five (v : Fin 6 → ZMod 2) (h1 : v 2 = v 5)
    (h2 : v 5 ≠ v 0) : OnesExchangePlaced ![none, some 0, some 1] 2 0 v := by
  unfold OnesExchangePlaced
  have e : onesExchangeFrame ![none, some 0, some 1] 2 0 v =
      Function.update complementUnitFrame 4 (Function.update (complementUnitFrame 4)
        (complementUnitPlacement 4 5) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨complementUnitPlacement, complementUnitFrame_exchange_placed 4 5 v ?_ ?_⟩
  · rw [show complementUnitParent 5 = some 2 from rfl, sum_edgeVec_some_mul, ← h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 4 0 2 complementUnitLeftInverse_five_row v]
    exact zmodTwo_add_eq_one _ _ (by rw [h1]; exact fun e => h2 e.symm)

/-- Row `2` of the left inverse of column `1` is `e_0 + e_5` (decide site). -/
theorem allOnesQuadLeftInverse_one_row : ∀ x, allOnesQuadLeftInverse 1 2 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 5 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `1` of `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)`, row `uJ_1`, edge `{1, 0}`.** -/
theorem onesExchangeFrame_placed_allOnesQuad_one (v : Fin 6 → ZMod 2) (h1 : v 1 = v 0)
    (h2 : v 0 ≠ v 5) : OnesExchangePlaced ![some 0, some 2, some 3] 1 5 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (2 : Fin 5) 3 * Equiv.swap 2 4) ?_
  have e : (fun i => onesExchangeFrame ![some 0, some 2, some 3] 1 5 v
      ((Equiv.swap (2 : Fin 5) 3 * Equiv.swap 2 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update allOnesQuadFrame 2 (Function.update (allOnesQuadFrame 2)
        (allOnesQuadPlacement 2 1) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨allOnesQuadPlacement, allOnesQuadFrame_exchange_placed 2 1 v ?_ ?_⟩
  · rw [show allOnesQuadParent 1 = some 0 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 2 0 5 allOnesQuadLeftInverse_one_row v]
    exact zmodTwo_add_eq_one _ _ h2

/-- Row `4` of the left inverse of column `3` is `e_0 + e_2` (decide site). -/
theorem allOnesQuadLeftInverse_three_row : ∀ x, allOnesQuadLeftInverse 3 4 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `3` of `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)`, row `uJ_3`, edge `{3, 2}`.** -/
theorem onesExchangeFrame_placed_allOnesQuad_three (v : Fin 6 → ZMod 2) (h1 : v 3 = v 2)
    (h2 : v 2 ≠ v 0) : OnesExchangePlaced ![some 0, some 2, some 1] 3 0 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (2 : Fin 5) 3) ?_
  have e : (fun i => onesExchangeFrame ![some 0, some 2, some 1] 3 0 v
      ((Equiv.swap (2 : Fin 5) 3) i)) =
      Function.update allOnesQuadFrame 4 (Function.update (allOnesQuadFrame 4)
        (allOnesQuadPlacement 4 3) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨allOnesQuadPlacement, allOnesQuadFrame_exchange_placed 4 3 v ?_ ?_⟩
  · rw [show allOnesQuadParent 3 = some 2 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 4 0 2 allOnesQuadLeftInverse_three_row v]
    exact zmodTwo_add_eq_one _ _ (fun e => h2 e.symm)

/-- Row `1` of the left inverse of column `2` is `e_0 + e_3` (decide site). -/
theorem doubleOnesLeftInverse_two_row : ∀ x, doubleOnesLeftInverse 2 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `2` of `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`, first row `uJ_0`, edge `{2, 0}`.** -/
theorem onesExchangeFrame_placed_doubleOnes_two (v : Fin 6 → ZMod 2) (h1 : v 0 = v 2)
    (h2 : v 2 ≠ v 3) : OnesExchangePlaced ![some 0, some 2, some 1] 0 3 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 1 4) ?_
  have e : (fun i => onesExchangeFrame ![some 0, some 2, some 1] 0 3 v
      ((Equiv.swap (1 : Fin 5) 2 * Equiv.swap 1 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update doubleOnesFrame 1 (Function.update (doubleOnesFrame 1)
        (doubleOnesPlacement 1 2) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨doubleOnesPlacement, doubleOnesFrame_exchange_placed 1 2 v ?_ ?_⟩
  · rw [show spiderParent 2 = some 0 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 1 0 3 doubleOnesLeftInverse_two_row v]
    exact zmodTwo_add_eq_one _ _ (by rw [h1]; exact h2)

/-- Row `1` of the left inverse of column `0` is `e_0 + e_1` (decide site). -/
theorem doubleOnesLeftInverse_zero_row : ∀ x, doubleOnesLeftInverse 0 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `0` of `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`, first row `uJ_0`, edge `{0, 3}`.** -/
theorem onesExchangeFrame_placed_doubleOnes_zero (v : Fin 6 → ZMod 2) (h1 : v 0 = v 3)
    (h2 : v 3 ≠ v 1) : OnesExchangePlaced ![some 0, some 1, some 2] 0 1 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _
    (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 1 3 * Equiv.swap 1 4) ?_
  have e : (fun i => onesExchangeFrame ![some 0, some 1, some 2] 0 1 v
      ((Equiv.swap (1 : Fin 5) 2 * Equiv.swap 1 3 * Equiv.swap 1 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update doubleOnesFrame 1 (Function.update (doubleOnesFrame 1)
        (doubleOnesPlacement 1 0) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨doubleOnesPlacement, doubleOnesFrame_exchange_placed 1 0 v ?_ ?_⟩
  · rw [show spiderParent 0 = some 3 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 1 0 1 doubleOnesLeftInverse_zero_row v]
    exact zmodTwo_add_eq_one _ _ (by rw [h1]; exact h2)

/-- Row `1` of the left inverse of column `0` is `e_0 + e_3` (decide site). -/
theorem doubleOnesUnitLeftInverse_zero_row : ∀ x, doubleOnesUnitLeftInverse 0 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `0` of `(J - I, uJ_0, uJ_0, e, uJ_1)`, first row `uJ_0`, edge `{0, 2}`.** -/
theorem onesExchangeFrame_placed_doubleOnesUnit_zero (v : Fin 6 → ZMod 2) (h1 : v 0 = v 2)
    (h2 : v 2 ≠ v 3) : OnesExchangePlaced ![none, some 0, some 1] 0 3 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 1 4) ?_
  have e : (fun i => onesExchangeFrame ![none, some 0, some 1] 0 3 v
      ((Equiv.swap (1 : Fin 5) 3 * Equiv.swap 1 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update doubleOnesUnitFrame 1 (Function.update (doubleOnesUnitFrame 1)
        (doubleOnesUnitPlacement 1 0) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨doubleOnesUnitPlacement, doubleOnesUnitFrame_exchange_placed 1 0 v ?_ ?_⟩
  · rw [show doubleStarParent 0 = some 2 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 1 0 3 doubleOnesUnitLeftInverse_zero_row v]
    exact zmodTwo_add_eq_one _ _ (by rw [h1]; exact h2)

/-- Row `1` of the left inverse of column `3` is `e_0 + e_1` (decide site). -/
theorem doubleOnesUnitLeftInverse_three_row : ∀ x, doubleOnesUnitLeftInverse 3 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Column `3` of `(J - I, uJ_0, uJ_0, e, uJ_1)`, first row `uJ_0`, edge `{3, 0}`.** -/
theorem onesExchangeFrame_placed_doubleOnesUnit_three (v : Fin 6 → ZMod 2) (h1 : v 0 = v 3)
    (h2 : v 3 ≠ v 1) : OnesExchangePlaced ![none, some 0, some 1] 0 1 v := by
  unfold OnesExchangePlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 1 4) ?_
  have e : (fun i => onesExchangeFrame ![none, some 0, some 1] 0 1 v
      ((Equiv.swap (1 : Fin 5) 3 * Equiv.swap 1 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update doubleOnesUnitFrame 1 (Function.update (doubleOnesUnitFrame 1)
        (doubleOnesUnitPlacement 1 3) v) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨doubleOnesUnitPlacement, doubleOnesUnitFrame_exchange_placed 1 3 v ?_ ?_⟩
  · rw [show doubleStarParent 3 = some 0 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_apply_of_row_eq_single_add _ 1 0 1 doubleOnesUnitLeftInverse_three_row v]
    exact zmodTwo_add_eq_one _ _ (by rw [h1]; exact h2)

/-- **Labels `(none, x, y)`, `t` and `k` off the labels, `v_t = v_x`.** -/
theorem onesExchangePlaced_unit_free_free
    (x y t k : Fin 6) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hkx : k ≠ x) (hky : k ≠ y) (htk : t ≠ k) (v : Fin 6 → ZMod 2)
    (h1 : v t = v x) (h2 : v x ≠ v k) :
    OnesExchangePlaced ![none, some x, some y] t k v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 3, 1, 2] : Fin 4 → Fin 6) ![t, k, x, y] (by decide)
    (vecFour_injective htk htx hty hkx hky hxy)
  have p0 : π 0 = t := hπ 0
  have p3 : π 3 = k := hπ 1
  have p1 : π 1 = x := hπ 2
  have p2 : π 2 = y := hπ 3
  have h := exists_columnNormal_onesExchangeFrame_map ![none, some 1, some 2] 0 3 π v
    (onesExchangeFrame_placed_complementUnit_zero _ (by simp only [p0, p1, h1])
      (by simp only [p1, p3]; exact h2))
  have hb : (fun m => ((![none, some 1, some 2] : Fin 3 → Option (Fin 6)) m).map π) =
      ![none, some x, some y] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p1, p2]
  rw [hb, p0, p3] at h
  exact h

/-- **Labels `(none, x, y)`, `t` off the labels, `k = x`, `v_t = v_q` for `q` off `{t, x, y}`.** -/
theorem onesExchangePlaced_unit_free_label
    (x y t q : Fin 6) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hqt : q ≠ t) (hqx : q ≠ x) (hqy : q ≠ y) (v : Fin 6 → ZMod 2)
    (h1 : v t = v q) (h2 : v q ≠ v x) :
    OnesExchangePlaced ![none, some x, some y] t x v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![2, 0, 5, 1] : Fin 4 → Fin 6) ![t, x, q, y] (by decide)
    (vecFour_injective htx (Ne.symm hqt) hty (Ne.symm hqx) hxy hqy)
  have p2 : π 2 = t := hπ 0
  have p0 : π 0 = x := hπ 1
  have p5 : π 5 = q := hπ 2
  have p1 : π 1 = y := hπ 3
  have h := exists_columnNormal_onesExchangeFrame_map ![none, some 0, some 1] 2 0 π v
    (onesExchangeFrame_placed_complementUnit_five _ (by simp only [p2, p5, h1])
      (by simp only [p5, p0]; exact h2))
  have hb : (fun m => ((![none, some 0, some 1] : Fin 3 → Option (Fin 6)) m).map π) =
      ![none, some x, some y] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p1]
  rw [hb, p2, p0] at h
  exact h

/-- **Labels `(none, x, y)`, `t = x`, `k` off the labels, `v_x = v_q` for `q` off `{k, x, y}`.** -/
theorem onesExchangePlaced_unit_label_free
    (x y k q : Fin 6) (hxy : x ≠ y) (hkx : k ≠ x) (hky : k ≠ y)
    (hqk : q ≠ k) (hqx : q ≠ x) (hqy : q ≠ y) (v : Fin 6 → ZMod 2)
    (h1 : v x = v q) (h2 : v q ≠ v k) :
    OnesExchangePlaced ![none, some x, some y] x k v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 3, 2, 1] : Fin 4 → Fin 6) ![x, k, q, y] (by decide)
    (vecFour_injective (Ne.symm hkx) (Ne.symm hqx) hxy (Ne.symm hqk) hky hqy)
  have p0 : π 0 = x := hπ 0
  have p3 : π 3 = k := hπ 1
  have p2 : π 2 = q := hπ 2
  have p1 : π 1 = y := hπ 3
  have h := exists_columnNormal_onesExchangeFrame_map ![none, some 0, some 1] 0 3 π v
    (onesExchangeFrame_placed_doubleOnesUnit_zero _ (by simp only [p0, p2, h1])
      (by simp only [p2, p3]; exact h2))
  have hb : (fun m => ((![none, some 0, some 1] : Fin 3 → Option (Fin 6)) m).map π) =
      ![none, some x, some y] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p1]
  rw [hb, p0, p3] at h
  exact h

/-- **Labels `(none, x, y)`, `t = x`, `k = y`, `v_x = v_q` for `q` off `{x, y}`.** -/
theorem onesExchangePlaced_unit_label_label
    (x y q : Fin 6) (hxy : x ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) (v : Fin 6 → ZMod 2)
    (h1 : v x = v q) (h2 : v q ≠ v y) :
    OnesExchangePlaced ![none, some x, some y] x y v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 3] : Fin 3 → Fin 6) ![x, y, q] (by decide)
    (vecThree_injective hxy (Ne.symm hqx) (Ne.symm hqy))
  have p0 : π 0 = x := hπ 0
  have p1 : π 1 = y := hπ 1
  have p3 : π 3 = q := hπ 2
  have h := exists_columnNormal_onesExchangeFrame_map ![none, some 0, some 1] 0 1 π v
    (onesExchangeFrame_placed_doubleOnesUnit_three _ (by simp only [p0, p3, h1])
      (by simp only [p3, p1]; exact h2))
  have hb : (fun m => ((![none, some 0, some 1] : Fin 3 → Option (Fin 6)) m).map π) =
      ![none, some x, some y] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p1]
  rw [hb, p0, p1] at h
  exact h

/-- **Labels `(x, y, z)`, `t` and `k` off the labels, `v_t = v_x`.** -/
theorem onesExchangePlaced_ones_free_free
    (x y z t k : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) (hkx : k ≠ x) (hky : k ≠ y) (hkz : k ≠ z)
    (htk : t ≠ k) (v : Fin 6 → ZMod 2)
    (h1 : v t = v x) (h2 : v x ≠ v k) :
    OnesExchangePlaced ![some x, some y, some z] t k v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 5, 0, 2, 3] : Fin 5 → Fin 6) ![t, k, x, y, z] (by decide)
    (vecFive_injective htk htx hty htz hkx hky hkz hxy hxz hyz)
  have p1 : π 1 = t := hπ 0
  have p5 : π 5 = k := hπ 1
  have p0 : π 0 = x := hπ 2
  have p2 : π 2 = y := hπ 3
  have p3 : π 3 = z := hπ 4
  have h := exists_columnNormal_onesExchangeFrame_map ![some 0, some 2, some 3] 1 5 π v
    (onesExchangeFrame_placed_allOnesQuad_one _ (by simp only [p1, p0, h1])
      (by simp only [p0, p5]; exact h2))
  have hb : (fun m => ((![some 0, some 2, some 3] : Fin 3 → Option (Fin 6)) m).map π) =
      ![some x, some y, some z] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p2, p3]
  rw [hb, p1, p5] at h
  exact h

/-- **Labels `(x, y, z)`, `t` off the labels, `k = x`, `v_t = v_y`.** -/
theorem onesExchangePlaced_ones_free_label
    (x y z t : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) (v : Fin 6 → ZMod 2)
    (h1 : v t = v y) (h2 : v y ≠ v x) :
    OnesExchangePlaced ![some x, some y, some z] t x v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![3, 0, 2, 1] : Fin 4 → Fin 6) ![t, x, y, z] (by decide)
    (vecFour_injective htx hty htz hxy hxz hyz)
  have p3 : π 3 = t := hπ 0
  have p0 : π 0 = x := hπ 1
  have p2 : π 2 = y := hπ 2
  have p1 : π 1 = z := hπ 3
  have h := exists_columnNormal_onesExchangeFrame_map ![some 0, some 2, some 1] 3 0 π v
    (onesExchangeFrame_placed_allOnesQuad_three _ (by simp only [p3, p2, h1])
      (by simp only [p2, p0]; exact h2))
  have hb : (fun m => ((![some 0, some 2, some 1] : Fin 3 → Option (Fin 6)) m).map π) =
      ![some x, some y, some z] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p2, p1]
  rw [hb, p3, p0] at h
  exact h

/-- **Labels `(x, y, z)`, `t = x`, `k` off the labels, `v_x = v_y`.** -/
theorem onesExchangePlaced_ones_label_free
    (x y z k : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hkx : k ≠ x) (hky : k ≠ y) (hkz : k ≠ z) (v : Fin 6 → ZMod 2)
    (h1 : v x = v y) (h2 : v y ≠ v k) :
    OnesExchangePlaced ![some x, some y, some z] x k v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 3, 2, 1] : Fin 4 → Fin 6) ![x, k, y, z] (by decide)
    (vecFour_injective (Ne.symm hkx) hxy hxz hky hkz hyz)
  have p0 : π 0 = x := hπ 0
  have p3 : π 3 = k := hπ 1
  have p2 : π 2 = y := hπ 2
  have p1 : π 1 = z := hπ 3
  have h := exists_columnNormal_onesExchangeFrame_map ![some 0, some 2, some 1] 0 3 π v
    (onesExchangeFrame_placed_doubleOnes_two _ (by simp only [p0, p2, h1])
      (by simp only [p2, p3]; exact h2))
  have hb : (fun m => ((![some 0, some 2, some 1] : Fin 3 → Option (Fin 6)) m).map π) =
      ![some x, some y, some z] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p2, p1]
  rw [hb, p0, p3] at h
  exact h

/-- **Labels `(x, y, z)`, `t = x`, `k = y`, `v_x = v_q` for `q` off the labels.** -/
theorem onesExchangePlaced_ones_label_label
    (x y z q : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) (v : Fin 6 → ZMod 2)
    (h1 : v x = v q) (h2 : v q ≠ v y) :
    OnesExchangePlaced ![some x, some y, some z] x y v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 3, 2] : Fin 4 → Fin 6) ![x, y, q, z] (by decide)
    (vecFour_injective hxy (Ne.symm hqx) hxz (Ne.symm hqy) hyz hqz)
  have p0 : π 0 = x := hπ 0
  have p1 : π 1 = y := hπ 1
  have p3 : π 3 = q := hπ 2
  have p2 : π 2 = z := hπ 3
  have h := exists_columnNormal_onesExchangeFrame_map ![some 0, some 1, some 2] 0 1 π v
    (onesExchangeFrame_placed_doubleOnes_zero _ (by simp only [p0, p3, h1])
      (by simp only [p3, p1]; exact h2))
  have hb : (fun m => ((![some 0, some 1, some 2] : Fin 3 → Option (Fin 6)) m).map π) =
      ![some x, some y, some z] := by
    funext m
    rcases fin_three_cases m with rfl | rfl | rfl <;> simp [p0, p1, p2]
  rw [hb, p0, p1] at h
  exact h

/-- **One label is the exchanged coordinate** (labels `(none, x, y)`, `k = x`): the dichotomy at a
coordinate `q` off `{t, x, y}`. -/
theorem onesExchangePlaced_unit_label (x y t : Fin 6) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (v : Fin 6 → ZMod 2) (hv : v t ≠ v x) : OnesExchangePlaced ![none, some x, some y] t x v := by
  obtain ⟨q, hqt, hqx, hqy⟩ := exists_ne_ne_ne t x y
  rcases zmodTwo_eq_or_eq (v t) (v x) (v q) hv with h | h
  · exact onesExchangePlaced_unit_free_label x y t q hxy htx hty hqt hqx hqy v h.symm
      (by rw [h]; exact hv)
  · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
      (onesExchangePlaced_unit_label_free x y t q hxy htx hty hqt hqx hqy v h.symm
        (by rw [h]; exact fun e => hv e.symm))

/-- **Both exchanged coordinates are labels** (labels `(none, x, y)`, `t = x`, `k = y`). -/
theorem onesExchangePlaced_unit_two (x y : Fin 6) (hxy : x ≠ y) (v : Fin 6 → ZMod 2)
    (hv : v x ≠ v y) : OnesExchangePlaced ![none, some x, some y] x y v := by
  obtain ⟨q, hqx, hqy⟩ := exists_ne_ne x y
  rcases zmodTwo_eq_or_eq (v x) (v y) (v q) hv with h | h
  · exact onesExchangePlaced_unit_label_label x y q hxy hqx hqy v h.symm (by rw [h]; exact hv)
  · refine exists_columnNormal_onesExchangeFrame_comm _ _ _ _ ?_
    refine exists_columnNormal_onesExchangeFrame_of_rows _ ![none, some y, some x] _ _ _
      (Equiv.swap 2 3) (fun i => by fin_cases i <;> rfl) ?_
    exact onesExchangePlaced_unit_label_label y x q hxy.symm hqy hqx v h.symm
      (by rw [h]; exact fun e => hv e.symm)

/-- **Labels `(none, x, y)`**: every frame with `v_t ≠ v_k` is placed. -/
theorem onesExchangePlaced_unit (x y : Fin 6) (hxy : x ≠ y) (t k : Fin 6) (v : Fin 6 → ZMod 2)
    (hv : v t ≠ v k) : OnesExchangePlaced ![none, some x, some y] t k v := by
  have htk : t ≠ k := fun e => hv (by rw [e])
  have hswap : ∀ t' k' : Fin 6, OnesExchangePlaced ![none, some y, some x] t' k' v →
      OnesExchangePlaced ![none, some x, some y] t' k' v := fun t' k' h =>
    exists_columnNormal_onesExchangeFrame_of_rows _ _ _ _ _ (Equiv.swap 2 3)
      (fun i => by fin_cases i <;> rfl) h
  by_cases htx : t = x
  · rw [htx] at hv ⊢
    by_cases hky : k = y
    · rw [hky] at hv ⊢
      exact onesExchangePlaced_unit_two x y hxy v hv
    · have hkx : k ≠ x := fun e => htk (htx.trans e.symm)
      exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
        (onesExchangePlaced_unit_label x y k hxy hkx hky v fun e => hv e.symm)
  · by_cases hty : t = y
    · rw [hty] at hv ⊢
      by_cases hkx : k = x
      · rw [hkx] at hv ⊢
        exact hswap y x (onesExchangePlaced_unit_two y x hxy.symm v hv)
      · have hky : k ≠ y := fun e => htk (hty.trans e.symm)
        exact hswap y k (exists_columnNormal_onesExchangeFrame_comm _ _ _ _
          (onesExchangePlaced_unit_label y x k hxy.symm hky hkx v fun e => hv e.symm))
    · by_cases hkx : k = x
      · rw [hkx] at hv ⊢
        exact onesExchangePlaced_unit_label x y t hxy htx hty v hv
      · by_cases hky : k = y
        · rw [hky] at hv ⊢
          exact hswap t y (onesExchangePlaced_unit_label y x t hxy.symm hty htx v hv)
        · rcases zmodTwo_eq_or_eq (v t) (v k) (v x) hv with h | h
          · exact onesExchangePlaced_unit_free_free x y t k hxy htx hty hkx hky htk v h.symm
              (by rw [h]; exact hv)
          · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
              (onesExchangePlaced_unit_free_free x y k t hxy hkx hky htx hty (Ne.symm htk) v
                h.symm (by rw [h]; exact fun e => hv e.symm))

/-- Labels `(y, x, z)` and `(x, y, z)` give the same frame up to the order of the rows. -/
theorem onesExchangePlaced_ones_swap_zero_one (x y z t k : Fin 6) (v : Fin 6 → ZMod 2)
    (h : OnesExchangePlaced ![some y, some x, some z] t k v) :
    OnesExchangePlaced ![some x, some y, some z] t k v :=
  exists_columnNormal_onesExchangeFrame_of_rows _ _ _ _ _ (Equiv.swap 1 2)
    (fun i => by fin_cases i <;> rfl) h

/-- Labels `(z, y, x)` and `(x, y, z)` give the same frame up to the order of the rows. -/
theorem onesExchangePlaced_ones_swap_zero_two (x y z t k : Fin 6) (v : Fin 6 → ZMod 2)
    (h : OnesExchangePlaced ![some z, some y, some x] t k v) :
    OnesExchangePlaced ![some x, some y, some z] t k v :=
  exists_columnNormal_onesExchangeFrame_of_rows _ _ _ _ _ (Equiv.swap 1 3)
    (fun i => by fin_cases i <;> rfl) h

/-- Labels `(x, z, y)` and `(x, y, z)` give the same frame up to the order of the rows. -/
theorem onesExchangePlaced_ones_swap_one_two (x y z t k : Fin 6) (v : Fin 6 → ZMod 2)
    (h : OnesExchangePlaced ![some x, some z, some y] t k v) :
    OnesExchangePlaced ![some x, some y, some z] t k v :=
  exists_columnNormal_onesExchangeFrame_of_rows _ _ _ _ _ (Equiv.swap 2 3)
    (fun i => by fin_cases i <;> rfl) h

/-- **One label is the exchanged coordinate** (labels `(x, y, z)`, `k = x`): the dichotomy at the
label `y`. -/
theorem onesExchangePlaced_ones_label (x y z t : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) (v : Fin 6 → ZMod 2) (hv : v t ≠ v x) :
    OnesExchangePlaced ![some x, some y, some z] t x v := by
  rcases zmodTwo_eq_or_eq (v t) (v x) (v y) hv with h | h
  · exact onesExchangePlaced_ones_free_label x y z t hxy hxz hyz htx hty htz v h.symm
      (by rw [h]; exact hv)
  · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
      (onesExchangePlaced_ones_label_free x y z t hxy hxz hyz htx hty htz v h.symm
        (by rw [h]; exact fun e => hv e.symm))

/-- **Both exchanged coordinates are labels** (labels `(x, y, z)`, `t = x`, `k = y`). -/
theorem onesExchangePlaced_ones_two (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (v : Fin 6 → ZMod 2) (hv : v x ≠ v y) : OnesExchangePlaced ![some x, some y, some z] x y v := by
  obtain ⟨q, hqx, hqy, hqz⟩ := exists_ne_ne_ne x y z
  rcases zmodTwo_eq_or_eq (v x) (v y) (v q) hv with h | h
  · exact onesExchangePlaced_ones_label_label x y z q hxy hxz hyz hqx hqy hqz v h.symm
      (by rw [h]; exact hv)
  · refine exists_columnNormal_onesExchangeFrame_comm _ _ _ _ ?_
    refine onesExchangePlaced_ones_swap_zero_one x y z y x v ?_
    exact onesExchangePlaced_ones_label_label y x z q hxy.symm hyz hxz hqy hqx hqz v h.symm
      (by rw [h]; exact fun e => hv e.symm)

/-- **Labels `(x, y, z)`**: every frame with `v_t ≠ v_k` is placed. -/
theorem onesExchangePlaced_ones (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t k : Fin 6) (v : Fin 6 → ZMod 2) (hv : v t ≠ v k) :
    OnesExchangePlaced ![some x, some y, some z] t k v := by
  have htk : t ≠ k := fun e => hv (by rw [e])
  have hlab : ∀ t' k' : Fin 6, t' ≠ x → t' ≠ y → t' ≠ z → (k' = x ∨ k' = y ∨ k' = z) →
      v t' ≠ v k' → OnesExchangePlaced ![some x, some y, some z] t' k' v := by
    intro t' k' h1 h2 h3 hk hv'
    rcases hk with hk | hk | hk <;> rw [hk] at hv' ⊢
    · exact onesExchangePlaced_ones_label x y z t' hxy hxz hyz h1 h2 h3 v hv'
    · exact onesExchangePlaced_ones_swap_zero_one x y z t' y v
        (onesExchangePlaced_ones_label y x z t' hxy.symm hyz hxz h2 h1 h3 v hv')
    · exact onesExchangePlaced_ones_swap_zero_two x y z t' z v
        (onesExchangePlaced_ones_label z y x t' hyz.symm hxz.symm hxy.symm h3 h2 h1 v hv')
  have htwo : ∀ t' k' : Fin 6, (t' = x ∨ t' = y ∨ t' = z) → (k' = x ∨ k' = y ∨ k' = z) →
      v t' ≠ v k' → OnesExchangePlaced ![some x, some y, some z] t' k' v := by
    intro t' k' ht hk hv'
    have hxz' : OnesExchangePlaced ![some x, some y, some z] x z v ∨ v x = v z := by
      by_cases e : v x = v z
      · exact Or.inr e
      · exact Or.inl (onesExchangePlaced_ones_swap_one_two x y z x z v
          (onesExchangePlaced_ones_two x z y hxz hxy hyz.symm v e))
    have hyz' : OnesExchangePlaced ![some x, some y, some z] y z v ∨ v y = v z := by
      by_cases e : v y = v z
      · exact Or.inr e
      · exact Or.inl (onesExchangePlaced_ones_swap_zero_one x y z y z v
          (onesExchangePlaced_ones_swap_one_two y x z y z v
            (onesExchangePlaced_ones_two y z x hyz hxy.symm hxz.symm v e)))
    have hxy' : OnesExchangePlaced ![some x, some y, some z] x y v ∨ v x = v y := by
      by_cases e : v x = v y
      · exact Or.inr e
      · exact Or.inl (onesExchangePlaced_ones_two x y z hxy hxz hyz v e)
    rcases ht with ht | ht | ht <;> rcases hk with hk | hk | hk <;> rw [ht, hk] at hv' ⊢
    · exact absurd rfl hv'
    · exact hxy'.resolve_right hv'
    · exact hxz'.resolve_right hv'
    · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
        (hxy'.resolve_right fun e => hv' e.symm)
    · exact absurd rfl hv'
    · exact hyz'.resolve_right hv'
    · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
        (hxz'.resolve_right fun e => hv' e.symm)
    · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
        (hyz'.resolve_right fun e => hv' e.symm)
    · exact absurd rfl hv'
  by_cases ht : t = x ∨ t = y ∨ t = z
  · by_cases hk : k = x ∨ k = y ∨ k = z
    · exact htwo t k ht hk hv
    · simp only [not_or] at hk
      exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
        (hlab k t hk.1 hk.2.1 hk.2.2 ht fun e => hv e.symm)
  · simp only [not_or] at ht
    by_cases hk : k = x ∨ k = y ∨ k = z
    · exact hlab t k ht.1 ht.2.1 ht.2.2 hk hv
    · simp only [not_or] at hk
      rcases zmodTwo_eq_or_eq (v t) (v k) (v x) hv with h | h
      · exact onesExchangePlaced_ones_free_free x y z t k hxy hxz hyz ht.1 ht.2.1 ht.2.2 hk.1
          hk.2.1 hk.2.2 htk v h.symm (by rw [h]; exact hv)
      · exact exists_columnNormal_onesExchangeFrame_comm _ _ _ _
          (onesExchangePlaced_ones_free_free x y z k t hxy hxz hyz hk.1 hk.2.1 hk.2.2 ht.1
            ht.2.1 ht.2.2 (Ne.symm htk) v h.symm (by rw [h]; exact fun e => hv e.symm))

/-- **Every frame of the class is placed**: `(J - I, B_(b 0), B_(b 1), B_(b 2), uJ_t[k → v])` with
injective labels and `v_t ≠ v_k`. -/
theorem exists_columnNormal_onesExchangeFrame (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) (t k : Fin 6) (v : Fin 6 → ZMod 2) (hv : v t ≠ v k) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (onesExchangeFrame b t k v) σ) := by
  by_cases hN : ∃ m, b m = none
  · obtain ⟨m, hm⟩ := hN
    have hne : ∀ m', m' ≠ m → ∃ x, b m' = some x := fun m' hm' =>
      Option.ne_none_iff_exists'.1 fun e => hm' (hb (e.trans hm.symm))
    rcases fin_three_cases m with rfl | rfl | rfl
    · obtain ⟨x, hx⟩ := hne 1 (by decide)
      obtain ⟨y, hy⟩ := hne 2 (by decide)
      have hxy : x ≠ y := by
        rintro rfl
        exact absurd (hb (hx.trans hy.symm)) (by decide)
      have hb' : b = ![none, some x, some y] := by
        funext m'
        rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
      rw [hb']
      exact onesExchangePlaced_unit x y hxy t k v hv
    · obtain ⟨x, hx⟩ := hne 0 (by decide)
      obtain ⟨y, hy⟩ := hne 2 (by decide)
      have hxy : x ≠ y := by
        rintro rfl
        exact absurd (hb (hx.trans hy.symm)) (by decide)
      have hb' : b = ![some x, none, some y] := by
        funext m'
        rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
      rw [hb']
      exact exists_columnNormal_onesExchangeFrame_of_rows _ ![none, some x, some y] _ _ _
        (Equiv.swap 1 2) (fun i => by fin_cases i <;> rfl)
        (onesExchangePlaced_unit x y hxy t k v hv)
    · obtain ⟨x, hx⟩ := hne 0 (by decide)
      obtain ⟨y, hy⟩ := hne 1 (by decide)
      have hxy : x ≠ y := by
        rintro rfl
        exact absurd (hb (hx.trans hy.symm)) (by decide)
      have hb' : b = ![some x, some y, none] := by
        funext m'
        rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
      rw [hb']
      exact exists_columnNormal_onesExchangeFrame_of_rows _ ![none, some x, some y] _ _ _
        (Equiv.swap 1 2 * Equiv.swap 1 3) (fun i => by fin_cases i <;> rfl)
        (onesExchangePlaced_unit x y hxy t k v hv)
  · have hs : ∀ m, ∃ x, b m = some x := fun m =>
      Option.ne_none_iff_exists'.1 fun e => hN ⟨m, e⟩
    obtain ⟨x, hx⟩ := hs 0
    obtain ⟨y, hy⟩ := hs 1
    obtain ⟨z, hz⟩ := hs 2
    have hxy : x ≠ y := by
      rintro rfl
      exact absurd (hb (hx.trans hy.symm)) (by decide)
    have hxz : x ≠ z := by
      rintro rfl
      exact absurd (hb (hx.trans hz.symm)) (by decide)
    have hyz : y ≠ z := by
      rintro rfl
      exact absurd (hb (hy.trans hz.symm)) (by decide)
    have hb' : b = ![some x, some y, some z] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hx, hy, hz]
    rw [hb']
    exact onesExchangePlaced_ones x y z hxy hxz hyz t k v hv

end RotaBinary
