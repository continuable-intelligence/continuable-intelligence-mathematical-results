import RotaBinary.LightRestLaw

/-!
# No lifting law for the occupancy profile

At a
flat `F_ab(i0) = span (A i0 '' {c | c ≠ a ∧ c ≠ b})` of a frame of four bases of `𝔽₂⁵` the
occupancy of a row `j ≠ i0` is the number of its vectors in the flat. The strata `(3, 3, 3)`
(`fullP_good`) and `(3, 3, 2)` (the full-flat law with a short row) need two other rows with at
least two vectors in the flat. A law choosing the flat so that the profile is lifted to one of these
strata does not exist.

The frame `jlaw_psi` is built from the ring `𝔽₂[x] / (x⁵ - 1)` (slot `m` is `xᵐ`) and the unit
`g = 1 + x + x²` with `g³ = x³`: row `r` is `(xᵏ g^(ε r))_k` with `ε = (0, 1, 2, 0)`. The
coordinates of a vector of row `j` in the basis of row `i` are the coefficients of
`xᵏ g^(ε j - ε i)` (`jlaw_coord`); for `ε j ≠ ε i` they have weight three, so a vector of row `j`
in a flat of row `i` is the indicator of the complement of `{a, b}`, and at most one such vector
exists.

* `jlaw_psi_sum`: the change of basis `A j k = ∑ m, C i j k m • A i m`.
* `jlaw_psi_indep`: every row of the frame is a basis.
* `jlaw_rowCoord`: the coordinates of `A j k` in the basis `A i` are `C i j k`.
* `jlaw_eq_of_three`: two vectors of `𝔽₂⁵` with at least three nonzero coordinates that vanish
  at the same `a ≠ b` are equal (rank equality `3 = 5 - 2`).
* `jlaw_occ_le_one`: for `ε i ≠ ε j` at most one vector of row `j` lies in a flat of row `i`.
* **`jlaw_lift_no`**: a frame of four bases, admissible occupied, in which at every flat at most
  one row other than the pivot row has two vectors in the flat. No flat of it has a profile
  `(3, 3, 3)` or `(3, 3, 2)`.
* `jlaw_occ_of_coord`: the same bound for any frame and any coordinate table of weight at least
  three.
* **`jlaw_lift_no_distinct`** (the lifting law for distinct rows): the frame `jlaw_psiD` with row
  `3` = `(e₀, e₁, e₂, e₃, u)`, `u` the sum of the standard basis: four bases pairwise distinct as
  sets, admissible occupied, and at every flat at most one row other than the pivot row has two
  vectors in the flat.

## decide sites

All on the one fixed frame `jlaw_psi` (constant size): `jlaw_psi_expand` (the change-of-basis
identity, `4 × 4 × 5` coordinate vectors of length five), `jlaw_psi_zero` (row `0` is the
standard basis), `jlaw_weight` (the weight three of `C i j k` for `ε i ≠ ε j`),
`jlaw_twin_unique` (only rows `0` and `3` share `ε`), and single coordinates in
`jlaw_lift_no`; on the one fixed frame `jlaw_psiD` (constant size): `jlaw_psiD_expand`,
`jlaw_weightD`, `jlaw_pairD_unique`, `jlaw_psiD_distinct` and single coordinates in
`jlaw_lift_no_distinct`. No table over flats, placements or frames.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- The exponent of `g` in row `r` of the frame, read modulo `5`. -/
def jlaw_eps : Fin 4 → Fin 5 := ![0, 1, 2, 0]

/-- The coefficients of `xᵏ g^d` in `𝔽₂[x] / (x⁵ - 1)`, `d` read modulo `5` as one of
`0, 1, 2, -2, -1` (with `g³ = x³`: `g⁻¹ = x² g²`, `g⁻² = x² g`). -/
def jlaw_vec (d k : Fin 5) : Fin 5 → ZMod 2 := fun m =>
  if d = 0 then (if m = k then 1 else 0)
  else if d = 1 then (if m = k ∨ m = k + 1 ∨ m = k + 2 then 1 else 0)
  else if d = 2 then (if m = k ∨ m = k + 2 ∨ m = k + 4 then 1 else 0)
  else if d = 4 then (if m = k + 1 ∨ m = k + 2 ∨ m = k + 4 then 1 else 0)
  else (if m = k + 2 ∨ m = k + 3 ∨ m = k + 4 then 1 else 0)

/-- The frame: row `r` is `(xᵏ g^(ε r))_k`. -/
def jlaw_psi (r : Fin 4) (k : Fin 5) : Fin 5 → ZMod 2 := jlaw_vec (jlaw_eps r) k

/-- The coordinates of `jlaw_psi j k` in the basis `jlaw_psi i`. -/
def jlaw_coord (i j : Fin 4) (k : Fin 5) : Fin 5 → ZMod 2 :=
  jlaw_vec (jlaw_eps j - jlaw_eps i) k

/-- The change-of-basis identity on the fixed frame (decide site). -/
theorem jlaw_psi_expand : ∀ i j : Fin 4, ∀ k m : Fin 5,
    jlaw_psi j k m = jlaw_coord i j k 0 * jlaw_psi i 0 m + jlaw_coord i j k 1 * jlaw_psi i 1 m +
      jlaw_coord i j k 2 * jlaw_psi i 2 m + jlaw_coord i j k 3 * jlaw_psi i 3 m +
      jlaw_coord i j k 4 * jlaw_psi i 4 m := by
  decide

theorem jlaw_psi_sum (i j : Fin 4) (k : Fin 5) :
    jlaw_psi j k = ∑ m, jlaw_coord i j k m • jlaw_psi i m := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
  exact jlaw_psi_expand i j k x

/-- Row `0` is the standard basis (decide site). -/
theorem jlaw_psi_zero : ∀ k m : Fin 5, jlaw_psi 0 k m = if k = m then 1 else 0 := by
  decide

theorem jlaw_psi_indep (i : Fin 4) : LinearIndependent (ZMod 2) (jlaw_psi i) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro x _
    have hx : x = ∑ k, x k • jlaw_psi 0 k := by
      funext m
      simp [Finset.sum_apply, jlaw_psi_zero]
    rw [hx]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rw [jlaw_psi_sum i 0 k]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · simp

theorem jlaw_rowCoord (i j : Fin 4) (k : Fin 5) :
    rowCoord (jlaw_psi i) (jlaw_psi_indep i) (jlaw_psi j k) = jlaw_coord i j k := by
  have h : jlaw_psi j k =
      ∑ m, jlaw_coord i j k m • rowBasis (jlaw_psi i) (jlaw_psi_indep i) m := by
    rw [jlaw_psi_sum i j k]
    simp [rowBasis_apply]
  rw [rowCoord, h, Module.Basis.repr_sum_self]

/-- The coordinate vectors between rows with distinct `ε` have weight three (decide site). -/
theorem jlaw_weight : ∀ i j : Fin 4, ∀ k : Fin 5, jlaw_eps i ≠ jlaw_eps j →
    3 ≤ (Finset.univ.filter fun m => jlaw_coord i j k m ≠ 0).card := by
  decide

/-- Only rows `0` and `3` share `ε` (decide site). -/
theorem jlaw_twin_unique : ∀ i0 j j' : Fin 4, j ≠ i0 → j' ≠ i0 → j ≠ j' →
    jlaw_eps i0 = jlaw_eps j → jlaw_eps i0 ≠ jlaw_eps j' := by
  decide

/-- A vector of `𝔽₂⁵` with at least three nonzero coordinates that vanishes at `a ≠ b` is `1`
off `{a, b}`. -/
theorem jlaw_val_of_three (u : Fin 5 → ZMod 2) (a b : Fin 5) (hab : a ≠ b)
    (hu : 3 ≤ (Finset.univ.filter fun m => u m ≠ 0).card) (ha : u a = 0) (hb : u b = 0)
    (m : Fin 5) (hma : m ≠ a) (hmb : m ≠ b) : u m = 1 := by
  have hsub : (Finset.univ.filter fun m => u m ≠ 0) ⊆ ({a, b} : Finset (Fin 5))ᶜ := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx (h ▸ ha), fun h => hx (h ▸ hb)⟩
  have hcard : (({a, b} : Finset (Fin 5))ᶜ).card = 3 := by
    rw [Finset.card_compl, Finset.card_pair hab]
    rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hu)
  have hm : m ∈ (Finset.univ.filter fun m => u m ≠ 0) := by
    rw [heq]
    simp [hma, hmb]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rcases zmod_two_zero_or_one (u m) with h | h
  · exact absurd h hm
  · exact h

/-- Two vectors of `𝔽₂⁵` with at least three nonzero coordinates vanishing at the same `a ≠ b`
are equal. -/
theorem jlaw_eq_of_three (u u' : Fin 5 → ZMod 2) (a b : Fin 5) (hab : a ≠ b)
    (hu : 3 ≤ (Finset.univ.filter fun m => u m ≠ 0).card)
    (hu' : 3 ≤ (Finset.univ.filter fun m => u' m ≠ 0).card)
    (ha : u a = 0) (hb : u b = 0) (ha' : u' a = 0) (hb' : u' b = 0) : u = u' := by
  funext m
  by_cases hma : m = a
  · rw [hma, ha, ha']
  by_cases hmb : m = b
  · rw [hmb, hb, hb']
  rw [jlaw_val_of_three u a b hab hu ha hb m hma hmb,
    jlaw_val_of_three u' a b hab hu' ha' hb' m hma hmb]

/-- For `ε i ≠ ε j` at most one vector of row `j` lies in a flat `F_ab` of row `i`. -/
theorem jlaw_occ_le_one (i j : Fin 4) (hij : jlaw_eps i ≠ jlaw_eps j) (a b : Fin 5) (hab : a ≠ b)
    (k k' : Fin 5)
    (hk : jlaw_psi j k ∈ span (ZMod 2) (jlaw_psi i '' {c | c ≠ a ∧ c ≠ b}))
    (hk' : jlaw_psi j k' ∈ span (ZMod 2) (jlaw_psi i '' {c | c ≠ a ∧ c ≠ b})) : k = k' := by
  have h1 := rowCoord_eq_zero_of_mem (jlaw_psi i) (jlaw_psi_indep i) hk
  have h2 := rowCoord_eq_zero_of_mem (jlaw_psi i) (jlaw_psi_indep i) hk'
  rw [jlaw_rowCoord] at h1 h2
  have he : jlaw_coord i j k = jlaw_coord i j k' :=
    jlaw_eq_of_three _ _ a b hab (jlaw_weight i j k hij) (jlaw_weight i j k' hij)
      h1.1 h1.2 h2.1 h2.2
  have hv : jlaw_psi j k = jlaw_psi j k' := by
    rw [jlaw_psi_sum i j k, jlaw_psi_sum i j k', he]
  exact (jlaw_psi_indep j).injective hv

/-- **No lifting law.** A frame of four bases of `𝔽₂⁵`, admissible occupied, in
which at every flat `F_ab(i0)` at most one row other than `i0` has two vectors in the flat; in
particular no flat has the occupancy profile `(3, 3, 3)` or `(3, 3, 2)`. -/
theorem jlaw_lift_no : ∃ A : Fin 4 → Fin 5 → Fin 5 → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) ∧ AdmissibleOccupied A ∧
    ∀ (i0 : Fin 4) (a b : Fin 5), a ≠ b → ∀ j j' : Fin 4, j ≠ i0 → j' ≠ i0 → j ≠ j' →
      (∀ k k', A j k ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) →
          A j k' ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → k = k') ∨
      (∀ k k', A j' k ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) →
          A j' k' ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → k = k') := by
  refine ⟨jlaw_psi, jlaw_psi_indep, ?_, ?_⟩
  · refine admissibleOccupied_of_three_zero jlaw_psi jlaw_psi_indep 0 3 (by decide) 0 1 2 3
      (by decide) (by decide) (by decide) ?_ ?_ ?_ <;> rw [jlaw_rowCoord] <;> decide
  · intro i0 a b hab j j' hj hj' hjj'
    by_cases h : jlaw_eps i0 = jlaw_eps j
    · exact Or.inr fun k k' hk hk' =>
        jlaw_occ_le_one i0 j' (jlaw_twin_unique i0 j j' hj hj' hjj' h) a b hab k k' hk hk'
    · exact Or.inl fun k k' hk hk' => jlaw_occ_le_one i0 j h a b hab k k' hk hk'

/-! ### Four pairwise distinct rows (the lifting law for distinct rows) -/

/-- A coordinate table of weight at least three between two rows of a frame of bases: at most one
vector of row `j` lies in a flat `F_ab` of row `i`. -/
theorem jlaw_occ_of_coord (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i j : Fin 4) (C : Fin 5 → Fin 5 → ZMod 2)
    (hC : ∀ k, A j k = ∑ m, C k m • A i m)
    (hw : ∀ k, 3 ≤ (Finset.univ.filter fun m => C k m ≠ 0).card) (a b : Fin 5) (hab : a ≠ b)
    (k k' : Fin 5) (hk : A j k ∈ span (ZMod 2) (A i '' {c | c ≠ a ∧ c ≠ b}))
    (hk' : A j k' ∈ span (ZMod 2) (A i '' {c | c ≠ a ∧ c ≠ b})) : k = k' := by
  have hr : ∀ k, rowCoord (A i) (hA i) (A j k) = C k := fun k => by
    have h : A j k = ∑ m, C k m • rowBasis (A i) (hA i) m := by
      rw [hC k]
      simp [rowBasis_apply]
    rw [rowCoord, h, Module.Basis.repr_sum_self]
  have h1 := rowCoord_eq_zero_of_mem (A i) (hA i) hk
  have h2 := rowCoord_eq_zero_of_mem (A i) (hA i) hk'
  rw [hr] at h1 h2
  have he : C k = C k' := jlaw_eq_of_three _ _ a b hab (hw k) (hw k') h1.1 h1.2 h2.1 h2.2
  have hv : A j k = A j k' := by rw [hC k, hC k', he]
  exact (hA j).injective hv

/-- The frame `Ψ'`: rows `0, 1, 2` of `jlaw_psi`, row `3` = `(e₀, e₁, e₂, e₃, u)` with `u` the
sum of the standard basis. -/
def jlaw_psiD (r : Fin 4) (k : Fin 5) : Fin 5 → ZMod 2 :=
  if r = 3 then (if k = 4 then fun _ => 1 else jlaw_vec 0 k) else jlaw_psi r k

/-- The coordinates of `jlaw_psiD j k` in the basis `jlaw_psiD i` (closed forms). -/
def jlaw_coordD (i j : Fin 4) (k : Fin 5) : Fin 5 → ZMod 2 :=
  if i = 3 then (fun m => if m = 4 then jlaw_psiD j k 4 else jlaw_psiD j k m + jlaw_psiD j k 4)
  else if j = 3 then (if k = 4 then fun _ => 1 else jlaw_vec (0 - jlaw_eps i) k)
  else jlaw_coord i j k

/-- The change-of-basis identity on `Ψ'` (decide site). -/
theorem jlaw_psiD_expand : ∀ i j : Fin 4, ∀ k m : Fin 5,
    jlaw_psiD j k m = jlaw_coordD i j k 0 * jlaw_psiD i 0 m +
      jlaw_coordD i j k 1 * jlaw_psiD i 1 m + jlaw_coordD i j k 2 * jlaw_psiD i 2 m +
      jlaw_coordD i j k 3 * jlaw_psiD i 3 m + jlaw_coordD i j k 4 * jlaw_psiD i 4 m := by
  decide

theorem jlaw_psiD_sum (i j : Fin 4) (k : Fin 5) :
    jlaw_psiD j k = ∑ m, jlaw_coordD i j k m • jlaw_psiD i m := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
  exact jlaw_psiD_expand i j k x

theorem jlaw_psiD_indep (i : Fin 4) : LinearIndependent (ZMod 2) (jlaw_psiD i) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro x _
    have hx : x = ∑ k, x k • jlaw_psiD 0 k := by
      funext m
      simp [Finset.sum_apply, jlaw_psiD, jlaw_psi_zero]
    rw [hx]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rw [jlaw_psiD_sum i 0 k]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · simp

/-- The pair of rows `{0, 3}` of `Ψ'` (they share four vectors). -/
def jlaw_pairD (i j : Fin 4) : Prop := (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

instance (i j : Fin 4) : Decidable (jlaw_pairD i j) := by
  unfold jlaw_pairD
  infer_instance

/-- Weight three between distinct rows of `Ψ'` off the pair `{0, 3}` (decide site). -/
theorem jlaw_weightD : ∀ i j : Fin 4, ∀ k : Fin 5, i ≠ j → ¬ jlaw_pairD i j →
    3 ≤ (Finset.univ.filter fun m => jlaw_coordD i j k m ≠ 0).card := by
  decide

/-- At most one of two rows other than `i0` forms the pair `{0, 3}` with `i0` (decide site). -/
theorem jlaw_pairD_unique : ∀ i0 j j' : Fin 4, j ≠ i0 → j' ≠ i0 → j ≠ j' →
    jlaw_pairD i0 j → ¬ jlaw_pairD i0 j' := by
  decide

/-- The rows of `Ψ'` are pairwise distinct as sets (decide site). -/
theorem jlaw_psiD_distinct : ∀ i j : Fin 4, i ≠ j → ∃ k, ∀ k', jlaw_psiD i k ≠ jlaw_psiD j k' := by
  decide

/-- **No lifting law for four pairwise distinct rows.** A frame of
four bases of `𝔽₂⁵`, pairwise distinct as sets and admissible occupied, in which at every flat
`F_ab(i0)` at most one row other than `i0` has two vectors in the flat; no flat has the profile
`(3, 3, 3)` or `(3, 3, 2)`. -/
theorem jlaw_lift_no_distinct : ∃ A : Fin 4 → Fin 5 → Fin 5 → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) ∧
    (∀ i j, i ≠ j → ∃ k, ∀ k', A i k ≠ A j k') ∧ AdmissibleOccupied A ∧
    ∀ (i0 : Fin 4) (a b : Fin 5), a ≠ b → ∀ j j' : Fin 4, j ≠ i0 → j' ≠ i0 → j ≠ j' →
      (∀ k k', A j k ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) →
          A j k' ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → k = k') ∨
      (∀ k k', A j' k ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) →
          A j' k' ∈ span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → k = k') := by
  have hr : ∀ i j k, rowCoord (jlaw_psiD i) (jlaw_psiD_indep i) (jlaw_psiD j k) =
      jlaw_coordD i j k := fun i j k => by
    have h : jlaw_psiD j k =
        ∑ m, jlaw_coordD i j k m • rowBasis (jlaw_psiD i) (jlaw_psiD_indep i) m := by
      rw [jlaw_psiD_sum i j k]
      simp [rowBasis_apply]
    rw [rowCoord, h, Module.Basis.repr_sum_self]
  refine ⟨jlaw_psiD, jlaw_psiD_indep, jlaw_psiD_distinct, ?_, ?_⟩
  · refine admissibleOccupied_of_three_zero jlaw_psiD jlaw_psiD_indep 0 3 (by decide) 0 1 2 3
      (by decide) (by decide) (by decide) ?_ ?_ ?_ <;> rw [hr] <;> decide
  · intro i0 a b hab j j' hj hj' hjj'
    by_cases h : jlaw_pairD i0 j
    · exact Or.inr fun k k' hk hk' =>
        jlaw_occ_of_coord jlaw_psiD jlaw_psiD_indep i0 j' (jlaw_coordD i0 j')
          (jlaw_psiD_sum i0 j') (fun k => jlaw_weightD i0 j' k (Ne.symm hj')
            (jlaw_pairD_unique i0 j j' hj hj' hjj' h)) a b hab k k' hk hk'
    · exact Or.inl fun k k' hk hk' =>
        jlaw_occ_of_coord jlaw_psiD jlaw_psiD_indep i0 j (jlaw_coordD i0 j)
          (jlaw_psiD_sum i0 j) (fun k => jlaw_weightD i0 j k (Ne.symm hj) h) a b hab k k' hk hk'

end RotaBinary
