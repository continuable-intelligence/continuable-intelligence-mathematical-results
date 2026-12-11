import BarycenterSupport.Config

set_option autoImplicit false

/-!
# The points of the configuration

`ev k j` is the unit vector of coordinate `j` of block `k` in `E 18`. The points are
`px a = ev 0 a + ev 1 a + ev 3 a`, `py b = ∑ j, -(3/2) fa j b • ev 0 j + ev 2 b + ev 4 b`,
`pz c = ∑ j, -(3/2) fb j c • ev 1 j + ∑ j, -(3/2) fc j c • ev 2 j + ev 5 c`. Their inner products
across the families are `-(3 / 2)` times the tables, so the cost of a cell is a sum of three
potentials and `f`; blocks `3`, `4`, `5` read the cell off its mean.
-/

namespace BarycenterSupport

open Finset RealInnerProductSpace

/-- The cost of a cell through the norms and the inner products of its points. -/
theorem cost_eq_inner {d : ℕ} (x y z : Fin 3 → E d) (e : Cell) :
    cost x y z e = 2 / 3 * (‖x e.1‖ ^ 2 + ‖y e.2.1‖ ^ 2 + ‖z e.2.2‖ ^ 2) -
      2 / 3 * (⟪x e.1, y e.2.1⟫ + ⟪x e.1, z e.2.2⟫ + ⟪y e.2.1, z e.2.2⟫) := by
  simp only [cost, mean, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (x e.1) (y e.2.1), real_inner_comm (x e.1) (z e.2.2),
    real_inner_comm (y e.2.1) (z e.2.2)]
  ring

/-- The unit vector of coordinate `j` of block `k`. -/
noncomputable def ev (k : Fin 6) (j : Fin 3) : E 18 :=
  EuclideanSpace.single (finProdFinEquiv (k, j)) 1

theorem inner_ev (k k' : Fin 6) (j j' : Fin 3) :
    ⟪ev k j, ev k' j'⟫ = if k = k' ∧ j = j' then 1 else 0 := by
  simp [ev, EuclideanSpace.inner_single_left]

/-- The first family of points. -/
noncomputable def px (a : Fin 3) : E 18 := ev 0 a + ev 1 a + ev 3 a

/-- The second family of points. -/
noncomputable def py (b : Fin 3) : E 18 := ∑ j, (-(3 / 2) * fa j b) • ev 0 j + ev 2 b + ev 4 b

/-- The third family of points. -/
noncomputable def pz (c : Fin 3) : E 18 :=
  ∑ j, (-(3 / 2) * fb j c) • ev 1 j + ∑ j, (-(3 / 2) * fc j c) • ev 2 j + ev 5 c

theorem inner_xy (a b : Fin 3) : ⟪px a, py b⟫ = -(3 / 2) * fa a b := by
  simp [px, py, inner_add_left, inner_add_right, inner_sum, real_inner_smul_right, inner_ev]

theorem inner_xz (a c : Fin 3) : ⟪px a, pz c⟫ = -(3 / 2) * fb a c := by
  simp [px, pz, inner_add_left, inner_add_right, inner_sum, real_inner_smul_right, inner_ev]

theorem inner_yz (b c : Fin 3) : ⟪py b, pz c⟫ = -(3 / 2) * fc b c := by
  simp [py, pz, inner_add_left, inner_add_right, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right, inner_ev]

/-- The potential of the first family. -/
noncomputable def ux (a : Fin 3) : ℝ := 2 / 3 * ‖px a‖ ^ 2

/-- The potential of the second family. -/
noncomputable def uy (b : Fin 3) : ℝ := 2 / 3 * ‖py b‖ ^ 2

/-- The potential of the third family. -/
noncomputable def uz (c : Fin 3) : ℝ := 2 / 3 * ‖pz c‖ ^ 2

theorem cost_eq (e : Cell) : cost px py pz e = ux e.1 + uy e.2.1 + uz e.2.2 + f e := by
  rw [cost_eq_inner, inner_xy, inner_xz, inner_yz, ux, uy, uz, f]
  ring

/-- The common part of the values of all plans. -/
noncomputable def P : ℝ := (∑ a, ux a + ∑ b, uy b + ∑ c, uz c) / 3

theorem V_eq {g : Cell → ℝ} (hg : IsPlan g) : V (cost px py pz) g = P + ∑ e, g e * f e := by
  obtain ⟨_, ha, hb, hc⟩ := hg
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
  simp only [V, cost_eq, P, sum_cell, Fin.sum_univ_three]
  linear_combination ux 0 * a0 + ux 1 * a1 + ux 2 * a2 + uy 0 * b0 + uy 1 * b1 + uy 2 * b2 +
    uz 0 * c0 + uz 1 * c1 + uz 2 * c2

/-- The inner product of a mean with the own coordinates of the first family. -/
theorem inner_mean_x (e : Cell) (j : Fin 3) :
    ⟪mean px py pz e, ev 3 j⟫ = 1 / 3 * if e.1 = j then 1 else 0 := by
  simp [mean, px, py, pz, inner_add_left, sum_inner, real_inner_smul_left, inner_ev]

theorem inner_mean_y (e : Cell) (j : Fin 3) :
    ⟪mean px py pz e, ev 4 j⟫ = 1 / 3 * if e.2.1 = j then 1 else 0 := by
  simp [mean, px, py, pz, inner_add_left, sum_inner, real_inner_smul_left, inner_ev]

theorem inner_mean_z (e : Cell) (j : Fin 3) :
    ⟪mean px py pz e, ev 5 j⟫ = 1 / 3 * if e.2.2 = j then 1 else 0 := by
  simp [mean, px, py, pz, inner_add_left, sum_inner, real_inner_smul_left, inner_ev]

theorem ite_eq_of_third {i j : Fin 3}
    (h : (1 / 3 : ℝ) * (if i = i then 1 else 0) = 1 / 3 * if j = i then 1 else 0) : j = i := by
  by_contra hne
  simp [hne] at h

theorem mean_injective : Function.Injective (mean px py pz) := by
  intro e e' h
  have hx := ite_eq_of_third (by rw [← inner_mean_x, ← inner_mean_x, h] :
    (1 / 3 : ℝ) * (if e'.1 = e'.1 then 1 else 0) = 1 / 3 * if e.1 = e'.1 then 1 else 0)
  have hy := ite_eq_of_third (by rw [← inner_mean_y, ← inner_mean_y, h] :
    (1 / 3 : ℝ) * (if e'.2.1 = e'.2.1 then 1 else 0) = 1 / 3 * if e.2.1 = e'.2.1 then 1 else 0)
  have hz := ite_eq_of_third (by rw [← inner_mean_z, ← inner_mean_z, h] :
    (1 / 3 : ℝ) * (if e'.2.2 = e'.2.2 then 1 else 0) = 1 / 3 * if e.2.2 = e'.2.2 then 1 else 0)
  exact Prod.ext hx (Prod.ext hy hz)

/-- The points of the first family are distinct. -/
theorem px_injective : Function.Injective px := fun a a' h => by
  have h1 := @mean_injective (a, 0, 0) (a', 0, 0) (by simp [mean, h])
  exact congrArg Prod.fst h1

/-- The points of the second family are distinct. -/
theorem py_injective : Function.Injective py := fun b b' h => by
  have h1 := @mean_injective (0, b, 0) (0, b', 0) (by simp [mean, h])
  exact congrArg (fun e : Cell => e.2.1) h1

/-- The points of the third family are distinct. -/
theorem pz_injective : Function.Injective pz := fun c c' h => by
  have h1 := @mean_injective (0, 0, c) (0, 0, c') (by simp [mean, h])
  exact congrArg (fun e : Cell => e.2.2) h1

end BarycenterSupport
