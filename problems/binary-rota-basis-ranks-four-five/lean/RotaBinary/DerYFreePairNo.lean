import RotaBinary.ColumnKernel

/-!
# The derived Y-criterion with a free pair fails at the frame Φ

What it refutes: the split "the X-Rado step gives the pair, the derived Y-criterion groups the
rest", i.e. the derived Y-criterion with the pair as a free input.

* `derYPhiRow f`: the row `(e 0 + f', e 1 + f', e 2, e 3, e 4)` with `f' = (0, 0, f 2, f 3, f 4)`;
  `linearIndependent_derYPhiRow`: it is a basis for every `f`.
* `derYPhi`: the frame `Φ i = derYPhiRow (f_i)` with `f = (0, e 2, e 3, e 4)` (row 0 the coordinate
  basis).
* `derYPhi_hyp`: rows bases, row 0 the coordinate basis, a vector of row 1 in `P = F_01`, the
  pair `y i = 0`, `w i = 1` coupling-free with classes in `{0, cls e 0}`, `{0, cls e 1}`, and both
  X-columns independent (not the X-residue condition at `(i0, a, b) = (0, 0, 1)` with this pair).
* **`derYPhi_not_yStep`**: every placement `σ` with `σ i 0 = 0`, `σ i 1 = 1` (the pair in the
  X-columns 0, 1) has dependent column normals: every Y-entry lies in `ker e 0* ⊓ ker e 1*`
  (finrank 3), so every Y-column is dependent, for every grouping and every order of row 0.

## decide sites

`decide` only on two fixed facts of `Fin 5` in `derYPhi_not_yStep` (`0 ≠ 2`, `1 ≠ 2` after
rewriting); `fin_cases` only on one index of `Fin 5` or `Fin 4` (fixed size).
-/

set_option autoImplicit false

namespace RotaBinary

/-- Four vectors of `𝔽₂⁵` vanishing at the coordinates `0` and `1` are linearly dependent (the
two functionals `e 0*`, `e 1*` vanish on them). -/
theorem derY_not_li_of_zero01 (v : Fin 4 → Fin 5 → ZMod 2)
    (h0 : ∀ k, v k 0 = 0) (h1 : ∀ k, v k 1 = 0) : ¬ LinearIndependent (ZMod 2) v := by
  intro hv
  let b : Fin 3 → Fin 5 → ZMod 2 := ![Pi.single 2 1, Pi.single 3 1, Pi.single 4 1]
  have hsub : Submodule.span (ZMod 2) (Set.range v) ≤ Submodule.span (ZMod 2) (Set.range b) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : v k = v k 2 • b 0 + v k 3 • b 1 + v k 4 • b 2 := by
      funext j
      fin_cases j <;> simp [b, h0 k, h1 k]
    rw [hk]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hv] at hle
  have hb : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b)) ≤ 3 := by
    have h := finrank_range_le_card (R := ZMod 2) b
    unfold Set.finrank at h
    simpa using h
  simp only [Fintype.card_fin] at hle
  omega

/-- The row `(e 0 + f', e 1 + f', e 2, e 3, e 4)`, `f' = (0, 0, f 2, f 3, f 4)`. -/
def derYPhiRow (f : Fin 5 → ZMod 2) : Fin 5 → Fin 5 → ZMod 2 :=
  ![![1, 0, f 2, f 3, f 4], ![0, 1, f 2, f 3, f 4], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

theorem linearIndependent_derYPhiRow (f : Fin 5 → ZMod 2) :
    LinearIndependent (ZMod 2) (derYPhiRow f) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have c : ∀ j, (∑ i, g i • derYPhiRow f i) j = 0 := fun j => by rw [hg]; rfl
  have e0 : g 0 = 0 := by
    have h := c 0
    simp [Fin.sum_univ_five, derYPhiRow] at h
    linear_combination h
  have e1 : g 1 = 0 := by
    have h := c 1
    simp [Fin.sum_univ_five, derYPhiRow] at h
    linear_combination h
  have e2 : g 0 * f 2 + g 1 * f 2 + g 2 = 0 := by
    have h := c 2
    simp [Fin.sum_univ_five, derYPhiRow] at h
    linear_combination h
  have e3 : g 0 * f 3 + g 1 * f 3 + g 3 = 0 := by
    have h := c 3
    simp [Fin.sum_univ_five, derYPhiRow] at h
    linear_combination h
  have e4 : g 0 * f 4 + g 1 * f 4 + g 4 = 0 := by
    have h := c 4
    simp [Fin.sum_univ_five, derYPhiRow] at h
    linear_combination h
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · have h : g 2 = 0 := by linear_combination e2 - f 2 * e0 - f 2 * e1
    exact h
  · have h : g 3 = 0 := by linear_combination e3 - f 3 * e0 - f 3 * e1
    exact h
  · have h : g 4 = 0 := by linear_combination e4 - f 4 * e0 - f 4 * e1
    exact h

/-- The shifts `f = (0, e 2, e 3, e 4)` of the four rows of `Φ`. -/
def derYPhiF : Fin 4 → Fin 5 → ZMod 2 :=
  ![0, Pi.single 2 1, Pi.single 3 1, Pi.single 4 1]

/-- The frame `Φ`. -/
def derYPhi : Fin 4 → Fin 5 → Fin 5 → ZMod 2 := fun i => derYPhiRow (derYPhiF i)

/-- The entries of `Φ` outside the X-indices `0, 1` vanish at the coordinates `0` and `1`. -/
theorem derYPhi_zero01 (i : Fin 4) (k : Fin 5) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    derYPhi i k 0 = 0 ∧ derYPhi i k 1 = 0 := by
  fin_cases k
  · exact absurd rfl hk0
  · exact absurd rfl hk1
  all_goals simp [derYPhi, derYPhiRow]

/-- **The hypotheses at `Φ`.** Rows bases, row 0 the coordinate basis, a vector of row 1 in
`P = F_01`, the pair `y i = 0`, `w i = 1` coupling-free with classes in `{0, cls e 0}` and
`{0, cls e 1}`, and both X-columns independent. -/
theorem derYPhi_hyp : (∀ i, LinearIndependent (ZMod 2) (derYPhi i)) ∧
    (∀ k, derYPhi 0 k = Pi.single k 1) ∧ (derYPhi 1 2 0 = 0 ∧ derYPhi 1 2 1 = 0) ∧
    (∀ i, derYPhi i 0 1 = 0) ∧ (∀ i, derYPhi i 1 0 = 0) ∧
    LinearIndependent (ZMod 2) (fun i => derYPhi i 0) ∧
    LinearIndependent (ZMod 2) (fun i => derYPhi i 1) := by
  refine ⟨fun i => linearIndependent_derYPhiRow _, fun k => ?_, ?_, fun i => ?_, fun i => ?_,
    ?_, ?_⟩
  · funext j
    fin_cases k <;> fin_cases j <;> simp [derYPhi, derYPhiRow, derYPhiF]
  · simp [derYPhi, derYPhiRow]
  · simp [derYPhi, derYPhiRow]
  · simp [derYPhi, derYPhiRow]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have c : ∀ j, (∑ i, g i • derYPhi i 0) j = 0 := fun j => by rw [hg]; rfl
    have e0 : g 0 + g 1 + g 2 + g 3 = 0 := by
      have h := c 0
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have e2 : g 1 = 0 := by
      have h := c 2
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have e3 : g 2 = 0 := by
      have h := c 3
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have e4 : g 3 = 0 := by
      have h := c 4
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have g0 : g 0 = 0 := by linear_combination e0 - e2 - e3 - e4
    intro i
    fin_cases i
    · exact g0
    · exact e2
    · exact e3
    · exact e4
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have c : ∀ j, (∑ i, g i • derYPhi i 1) j = 0 := fun j => by rw [hg]; rfl
    have e1 : g 0 + g 1 + g 2 + g 3 = 0 := by
      have h := c 1
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have e2 : g 1 = 0 := by
      have h := c 2
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have e3 : g 2 = 0 := by
      have h := c 3
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have e4 : g 3 = 0 := by
      have h := c 4
      simp [Fin.sum_univ_four, derYPhi, derYPhiRow, derYPhiF] at h
      linear_combination h
    have g0 : g 0 = 0 := by linear_combination e1 - e2 - e3 - e4
    intro i
    fin_cases i
    · exact g0
    · exact e2
    · exact e3
    · exact e4

/-- **The derived Y-criterion with a free pair fails at `Φ`.** Every placement with the pair
`y i = 0`, `w i = 1` in the X-columns `0, 1` has dependent column normals. -/
theorem derYPhi_not_yStep (σ : Fin 4 → Equiv.Perm (Fin 5)) (hx : ∀ i, σ i 0 = 0)
    (hw : ∀ i, σ i 1 = 1) : ¬ LinearIndependent (ZMod 2) (columnNormal derYPhi σ) := by
  intro h
  have hcol := ((linearIndependent_columnNormal_iff derYPhi σ).1 h).1 2
  have hne0 : ∀ i, σ i 2 ≠ 0 := by
    intro i e
    rw [← hx i] at e
    exact absurd ((σ i).injective e) (by decide)
  have hne1 : ∀ i, σ i 2 ≠ 1 := by
    intro i e
    rw [← hw i] at e
    exact absurd ((σ i).injective e) (by decide)
  exact derY_not_li_of_zero01 _ (fun i => (derYPhi_zero01 i _ (hne0 i) (hne1 i)).1)
    (fun i => (derYPhi_zero01 i _ (hne0 i) (hne1 i)).2) hcol

end RotaBinary
