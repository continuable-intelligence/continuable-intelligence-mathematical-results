import BarycenterSupport.Upper

set_option autoImplicit false

/-!
# The configuration with no barycenter on six points

Three triples of points in `E 18`, built from six orthogonal blocks of three coordinates. The
inner products across the families are `-(3 / 2)` times the tables `fa`, `fb`, `fc`, so the cost
of a cell is a sum of three potentials and `f = fa + fb + fc`. The function `f` vanishes on the
seven cells of `S` and is at least `3 / 7` off `S`; the plan `gstar` lives on `S`, and every plan
is close to `gstar` on `S` when its mass off `S` is small. The last three blocks are coordinates
of their own for each family, so the means of distinct cells are distinct.
-/

namespace BarycenterSupport

open Finset RealInnerProductSpace

/-! ### The certificate `f` -/

/-- The table on the pairs `(a, b)`. -/
noncomputable def fa : Fin 3 → Fin 3 → ℝ := ![![6 / 7, 0, 1], ![1, 4 / 7, -4 / 7], ![-2 / 7, 1, -1]]

/-- The table on the pairs `(a, c)`. -/
noncomputable def fb : Fin 3 → Fin 3 → ℝ := ![![-4 / 7, 1, -2 / 7], ![1, 0, -3 / 7], ![1, 0, 3 / 7]]

/-- The table on the pairs `(b, c)`. -/
noncomputable def fc : Fin 3 → Fin 3 → ℝ := ![![-2 / 7, 1, -1 / 7], ![1, -4 / 7, 2 / 7], ![0, 1, 1]]

/-- The pairwise certificate. -/
noncomputable def f (e : Cell) : ℝ := fa e.1 e.2.1 + fb e.1 e.2.2 + fc e.2.1 e.2.2

/-- The seven cells of the optimal plan. -/
def S : Finset Cell := {(0, 0, 0), (1, 1, 1), (0, 1, 2), (2, 0, 2), (2, 2, 0), (1, 2, 2), (2, 2, 1)}

theorem card_S : S.card = 7 := by decide

theorem f_eq_zero {e : Cell} (he : e ∈ S) : f e = 0 := by
  simp only [S, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f, fa, fb, fc] <;> norm_num

theorem f_ge {e : Cell} (he : e ∉ S) : 3 / 7 ≤ f e := by
  obtain ⟨a, b, c⟩ := e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [S, f, fa, fb, fc] <;> norm_num

/-! ### The optimal plan and the rigidity of `S` -/

/-- The optimal plan: `2 / 9` on two cells of `S`, `1 / 9` on the other five. -/
noncomputable def gstar (e : Cell) : ℝ :=
  if e = (0, 0, 0) ∨ e = (1, 1, 1) then 2 / 9 else if e ∈ S then 1 / 9 else 0

theorem isPlan_gstar : IsPlan gstar := by
  refine ⟨fun e => ?_, fun a => ?_, fun b => ?_, fun c => ?_⟩
  · unfold gstar
    split_ifs <;> norm_num
  · fin_cases a <;> simp [gstar, S, Fin.sum_univ_three] <;> norm_num
  · fin_cases b <;> simp [gstar, S, Fin.sum_univ_three] <;> norm_num
  · fin_cases c <;> simp [gstar, S, Fin.sum_univ_three] <;> norm_num

theorem sum_gstar_f : ∑ e, gstar e * f e = 0 := by
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ S
  · rw [f_eq_zero he, mul_zero]
  · have h1 : e ≠ (0, 0, 0) := fun h => he (by rw [h]; decide)
    have h2 : e ≠ (1, 1, 1) := fun h => he (by rw [h]; decide)
    simp [gstar, he, h1, h2]

/-- The indicator of the cells off `S`. -/
noncomputable def off (e : Cell) : ℝ := if e ∈ S then 0 else 1

/-- The mass of a weight off `S`. -/
noncomputable def mass (g : Cell → ℝ) : ℝ := ∑ e, g e * off e

theorem mass_le_f {g : Cell → ℝ} (hg : IsPlan g) : 3 / 7 * mass g ≤ ∑ e, g e * f e := by
  rw [mass, mul_sum]
  refine sum_le_sum fun e _ => ?_
  unfold off
  split_ifs with he
  · rw [f_eq_zero he]
    simp
  · nlinarith [hg.1 e, f_ge he]

/-- A plan with mass `t` off `S` carries at least `1 / 9 - 2 t` on each cell of `S`. -/
theorem rigid {g : Cell → ℝ} (hg : IsPlan g) {e : Cell} (he : e ∈ S) :
    1 / 9 - 2 * mass g ≤ g e := by
  obtain ⟨h0, ha, hb, hc⟩ := hg
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  simp only [Fin.sum_univ_three] at a0 a1 a2 b0 b1 b2 c0 c1 c2
  have hm : mass g = ∑ a, ∑ b, ∑ c, g (a, b, c) * off (a, b, c) := sum_cell _
  simp only [Fin.sum_univ_three, off] at hm
  simp (disch := decide) only [if_pos, if_neg, mul_zero, mul_one, zero_add, add_zero] at hm
  simp only [S, mem_insert, mem_singleton] at he
  have := fun a b c => h0 (a, b, c)
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    linarith [this 0 0 1, this 0 0 2, this 0 1 0, this 0 1 1, this 0 2 0, this 0 2 1, this 0 2 2,
      this 1 0 0, this 1 0 1, this 1 0 2, this 1 1 0, this 1 1 2, this 1 2 0, this 1 2 1,
      this 2 0 0, this 2 0 1, this 2 1 0, this 2 1 1, this 2 1 2, this 2 2 2, this 0 0 0,
      this 1 1 1, this 0 1 2, this 2 0 2, this 2 2 0, this 1 2 2, this 2 2 1]

end BarycenterSupport
