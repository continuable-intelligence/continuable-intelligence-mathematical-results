import Mathlib

/-!
# The X-part of the derived-row reduction needs a Rado condition

In the coordinates of row 0 (the coordinate basis `e 0, ..., e 4` of `𝔽₂⁵`, flat
`P = {v | v 0 = 0 ∧ v 1 = 0}`), the X-column `0` holds `e 0` and one vector `y i` with
`y i 1 = 0` from each of the rows `1, 2, 3`; it is independent iff the `P`-parts of the `y i`
form a basis of `P`, a rainbow basis (Rado's condition on the three candidate sets). Lightness
of the frame and admissibility of the pair (every row has candidates of both X-columns) see only
one row at a time.

* `not_linearIndependent_of_two_zero`: four vectors of `𝔽₂⁵` vanishing at two coordinates are
  dependent (the rank certificate: two functionals vanish on the column).
* `xiRow`, `xiFrame`: the fixed frame `Ξ` built by that law, row 0 the coordinate basis and rows
  `1, 2, 3` equal to `(e 2, e 0 + e 3, e 1, e 1 + e 4, e 0 + e 1)`, whose X-candidates of column 0
  (`e 2`, `e 0 + e 3`) vanish at coordinate `4`.
* `xiFrame_hyp`: the hypotheses of the derived-row reduction hold at `Ξ`: rows bases, a vector of
  row 1 in `P`, and every row `i ≥ 1` has a vector in `P` (so every pair of X-classes is
  admissible).
* **`xiFrame_not_xpart`**: no choice of `y` makes the X-column `0` independent at `Ξ`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Four vectors of `𝔽₂⁵` vanishing at the coordinates `1` and `4` are linearly dependent. -/
theorem not_linearIndependent_of_two_zero (v : Fin 4 → Fin 5 → ZMod 2)
    (h1 : ∀ k, v k 1 = 0) (h4 : ∀ k, v k 4 = 0) : ¬ LinearIndependent (ZMod 2) v := by
  intro hv
  let b : Fin 3 → Fin 5 → ZMod 2 := ![Pi.single 0 1, Pi.single 2 1, Pi.single 3 1]
  have hsub : Submodule.span (ZMod 2) (Set.range v) ≤ Submodule.span (ZMod 2) (Set.range b) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : v k = v k 0 • b 0 + v k 2 • b 1 + v k 3 • b 2 := by
      funext j
      fin_cases j <;> simp [b, h1 k, h4 k]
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

/-- The row `(e 2, e 0 + e 3, e 1, e 1 + e 4, e 0 + e 1)` of the frame `Ξ`. -/
def xiRow : Fin 5 → Fin 5 → ZMod 2 :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 1, 0, 0, 0]]

/-- The frame `Ξ`: row 0 the coordinate basis, rows `1, 2, 3` equal to `xiRow`. -/
def xiFrame : Fin 4 → Fin 5 → Fin 5 → ZMod 2 :=
  fun i => if i = 0 then fun k => Pi.single k 1 else xiRow

theorem linearIndependent_xiRow : LinearIndependent (ZMod 2) xiRow := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have c : ∀ j, (∑ i, g i • xiRow i) j = 0 := fun j => by rw [hg]; rfl
  have e0 : g 1 + g 4 = 0 := by
    have h := c 0
    simp [Fin.sum_univ_five, xiRow] at h
    linear_combination h
  have e1 : g 2 + g 3 + g 4 = 0 := by
    have h := c 1
    simp [Fin.sum_univ_five, xiRow] at h
    linear_combination h
  have e2 : g 0 = 0 := by
    have h := c 2
    simp [Fin.sum_univ_five, xiRow] at h
    linear_combination h
  have e3 : g 1 = 0 := by
    have h := c 3
    simp [Fin.sum_univ_five, xiRow] at h
    linear_combination h
  have e4 : g 3 = 0 := by
    have h := c 4
    simp [Fin.sum_univ_five, xiRow] at h
    linear_combination h
  have g4 : g 4 = 0 := by linear_combination e0 - e3
  have g2 : g 2 = 0 := by linear_combination e1 - e4 - e0 + e3
  intro i
  fin_cases i
  · exact e2
  · exact e3
  · exact g2
  · exact e4
  · exact g4

/-- **The hypotheses of the derived-row reduction at `Ξ`.** Rows bases, a vector of row 1 in `P`,
and every row `i ≥ 1` holds a vector of `P` (so every pair of X-classes is admissible). -/
theorem xiFrame_hyp : (∀ i, LinearIndependent (ZMod 2) (xiFrame i)) ∧
    (∀ k, xiFrame 0 k = Pi.single k 1) ∧
    ∀ i : Fin 4, i ≠ 0 → ∃ k, xiFrame i k 0 = 0 ∧ xiFrame i k 1 = 0 := by
  refine ⟨fun i => ?_, fun k => by simp [xiFrame], fun i hi => ⟨0, ?_⟩⟩
  · by_cases hi : i = 0
    · subst hi
      have : xiFrame 0 = fun k => Pi.basisFun (ZMod 2) (Fin 5) k := by
        funext k
        simp [xiFrame, Pi.basisFun_apply]
      rw [this]
      exact (Pi.basisFun (ZMod 2) (Fin 5)).linearIndependent
    · simpa [xiFrame, hi] using linearIndependent_xiRow
  · simp [xiFrame, hi, xiRow]

/-- **The X-part of the derived-row reduction fails at `Ξ`.** No vectors `y i` of the rows `1, 2, 3`
with class in `{0, cls (e 0)}` make the X-column `(e 0, y 0, y 1, y 2)` independent. -/
theorem xiFrame_not_xpart : ¬ ∃ y : Fin 3 → Fin 5, (∀ i, xiFrame i.succ (y i) 1 = 0) ∧
    LinearIndependent (ZMod 2)
      ![Pi.single 0 1, xiFrame 1 (y 0), xiFrame 2 (y 1), xiFrame 3 (y 2)] := by
  rintro ⟨y, hy, hli⟩
  have cand : ∀ k, xiRow k 1 = 0 → xiRow k 4 = 0 := by
    intro k hk
    fin_cases k <;> simp_all [xiRow]
  have h0 : xiRow (y 0) 1 = 0 := by simpa [xiFrame] using hy 0
  have h1 : xiRow (y 1) 1 = 0 := by simpa [xiFrame] using hy 1
  have h2 : xiRow (y 2) 1 = 0 := by simpa [xiFrame] using hy 2
  refine not_linearIndependent_of_two_zero _ (fun k => ?_) (fun k => ?_) hli
  · fin_cases k
    · simp
    · simpa [xiFrame] using h0
    · simpa [xiFrame] using h1
    · simpa [xiFrame] using h2
  · fin_cases k
    · simp
    · simpa [xiFrame] using cand _ h0
    · simpa [xiFrame] using cand _ h1
    · simpa [xiFrame] using cand _ h2

end RotaBinary
