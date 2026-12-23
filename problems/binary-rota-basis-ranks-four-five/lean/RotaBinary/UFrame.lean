import RotaBinary.SplitFour

/-!
# Property `R2` in dimension four: the frame with one shared plane

`uFrame_good`: rows `0, 1` place two vectors of `U = span (e 0, e 1)` spanning `U` in each of
the columns `0, 1`; in columns `2, 3` row `0` places `e 2`, `e 3` and row `1` places vectors
`y`, `y'` with `y 3 = 1`, `y' 2 = 1` (the transverse pairing: `span (e 2, y)` and
`span (e 3, y')` meet `U` only in `0`). Row `2` places `z₀, z₁` in columns `0, 1` and `v, v'`
in columns `2, 3`. Then the normal determinant is `d23 z₀ z₁ * d01 (Φ₂ v) (Φ₃ v')`, where `Φ₂`,
`Φ₃` are the projections onto `U` along `span (e 2, y)` and `span (e 3, y')` (`proj2`,
`proj3`), and the column normals are independent as soon as both factors are nonzero. The split
stratum (`splitFrame_good`) is the case `y, y' ∈ span (e 2, e 3)`, where `Φ₂ = Φ₃`.

The normal matrix is explicit: rows `(0, 0, z 3, z 2)` for `z = z₀, z₁`, the row
`(p 1, p 0, 0, p 1 * y 0 + p 0 * y 1)` with `p = Φ₂ v` and the row
`(q 1, q 0, q 1 * y' 0 + q 0 * y' 1, 0)` with `q = Φ₃ v'`; its determinant is one Laplace term
(`det_laplace_four`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The projection of `v` onto `U` along `span (e 2, y)` when `y 3 = 1`. -/
def proj2 (y v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![v 0 + v 3 * y 0, v 1 + v 3 * y 1, 0, 0]

/-- The projection of `v` onto `U` along `span (e 3, y)` when `y 2 = 1`. -/
def proj3 (y v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![v 0 + v 2 * y 0, v 1 + v 2 * y 1, 0, 0]

/-- `e k`, `y` with `y j = 1` (`j ≠ k`) and `v` whose projection onto `U` along
`span (e k, y)` is nonzero are independent; the projection is
`(v 0 + v j * y 0, v 1 + v j * y 1)`. -/
theorem li_single_proj (k j : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkj : k ≠ j)
    (y v : Fin 4 → ZMod 2) (hy : y j = 1)
    (hp : v 0 + v j * y 0 ≠ 0 ∨ v 1 + v j * y 1 ≠ 0) :
    LinearIndependent (ZMod 2) ![(Pi.single k 1 : Fin 4 → ZMod 2), y, v] := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  have e0 : t 1 * y 0 + t 2 * v 0 = 0 := by
    simpa [Fin.sum_univ_three, hk0.symm, Pi.single_apply] using congrFun ht 0
  have e1 : t 1 * y 1 + t 2 * v 1 = 0 := by
    simpa [Fin.sum_univ_three, hk1.symm, Pi.single_apply] using congrFun ht 1
  have ej : t 1 + t 2 * v j = 0 := by
    simpa [Fin.sum_univ_three, hkj.symm, Pi.single_apply, hy] using congrFun ht j
  have ek : t 0 + t 1 * y k + t 2 * v k = 0 := by
    simpa [Fin.sum_univ_three, Pi.single_apply] using congrFun ht k
  have h2 : t 2 = 0 := by
    have a0 : t 2 * (v 0 + v j * y 0) = 0 := by
      rw [← CharTwo.sub_eq_add]
      linear_combination e0 - y 0 * ej
    have a1 : t 2 * (v 1 + v j * y 1) = 0 := by
      rw [← CharTwo.sub_eq_add]
      linear_combination e1 - y 1 * ej
    rcases hp with h | h
    · exact (mul_eq_zero.1 a0).resolve_right h
    · exact (mul_eq_zero.1 a1).resolve_right h
  have h1 : t 1 = 0 := by rw [h2, zero_mul, add_zero] at ej; exact ej
  have h0 : t 0 = 0 := by rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero] at ek; exact ek
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **The frame with one shared plane.** -/
theorem uFrame_good (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (σ : Fin 3 → Equiv.Perm (Fin (3 + 1)))
    (hx0 : InU (A 0 (σ 0 0))) (hx1 : InU (A 0 (σ 0 1))) (hy0 : InU (A 1 (σ 1 0)))
    (hy1 : InU (A 1 (σ 1 1))) (h0 : d01 (A 0 (σ 0 0)) (A 1 (σ 1 0)) ≠ 0)
    (h1 : d01 (A 0 (σ 0 1)) (A 1 (σ 1 1)) ≠ 0)
    (he2 : A 0 (σ 0 2) = Pi.single 2 1) (he3 : A 0 (σ 0 3) = Pi.single 3 1)
    (hy : A 1 (σ 1 2) 3 = 1) (hy' : A 1 (σ 1 3) 2 = 1)
    (hzA : d23 (A 2 (σ 2 0)) (A 2 (σ 2 1)) ≠ 0)
    (hD : d01 (proj2 (A 1 (σ 1 2)) (A 2 (σ 2 2))) (proj3 (A 1 (σ 1 3)) (A 2 (σ 2 3))) ≠ 0) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set z0 := A 2 (σ 2 0) with hz0
  set z1 := A 2 (σ 2 1) with hz1
  set y := A 1 (σ 1 2) with hydef
  set y' := A 1 (σ 1 3) with hy'def
  set v := A 2 (σ 2 2) with hv
  set v' := A 2 (σ 2 3) with hv'
  set p := proj2 y v with hpdef
  set q := proj3 y' v' with hqdef
  have hp0 : p 0 = v 0 + v 3 * y 0 := by simp [hpdef, proj2]
  have hp1 : p 1 = v 1 + v 3 * y 1 := by simp [hpdef, proj2]
  have hq0 : q 0 = v' 0 + v' 2 * y' 0 := by simp [hqdef, proj3]
  have hq1 : q 1 = v' 1 + v' 2 * y' 1 := by simp [hqdef, proj3]
  have hp : v 0 + v 3 * y 0 ≠ 0 ∨ v 1 + v 3 * y 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (by simp [d01, hp0, hp1, h.1, h.2])
  have hq : v' 0 + v' 2 * y' 0 ≠ 0 ∨ v' 1 + v' 2 * y' 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (by simp [d01, hq0, hq1, h.1, h.2])
  have hz0' : z0 2 ≠ 0 ∨ z0 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact hzA (by simp [d23, h.1, h.2])
  have hz1' : z1 2 ≠ 0 ∨ z1 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact hzA (by simp [d23, h.1, h.2])
  have hcol : ∀ c, (fun i => A i (σ i c)) = ![A 0 (σ 0 c), A 1 (σ 1 c), A 2 (σ 2 c)] := by
    intro c
    funext i
    fin_cases i <;> rfl
  have hyA : A 1 (σ 1 2) 3 = 1 := hy
  have hyA' : A 1 (σ 1 3) 2 = 1 := hy'
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, !![0, 0, z0 3, z0 2; 0, 0, z1 3, z1 2;
    p 1, p 0, 0, p 1 * y 0 + p 0 * y 1; q 1, q 0, q 1 * y' 0 + q 0 * y' 1, 0], ?_,
    fun i c => ?_⟩
  · rw [hcol]
    fin_cases c
    · exact li_pair_plane 0 1 2 3 _ _ _ hx0.1 hx0.2 hy0.1 hy0.2 h0 hz0'
    · exact li_pair_plane 0 1 2 3 _ _ _ hx1.1 hx1.2 hy1.1 hy1.2 h1 hz1'
    · change LinearIndependent (ZMod 2) ![A 0 (σ 0 2), y, v]
      rw [he2]
      exact li_single_proj 2 3 (by simp) (by simp) (by simp) y v hy hp
    · change LinearIndependent (ZMod 2) ![A 0 (σ 0 3), y', v']
      rw [he3]
      exact li_single_proj 3 2 (by simp) (by simp) (by simp) y' v' hy' hq
  · have hg : (!![0, 0, z0 3, z0 2; 0, 0, z1 3, z1 2;
        p 1, p 0, 0, p 1 * y 0 + p 0 * y 1; q 1, q 0, q 1 * y' 0 + q 0 * y' 1, 0] :
        Matrix (Fin 4) (Fin 4) (ZMod 2)).det = d23 z0 z1 * d01 p q := by
      rw [det_laplace_four]
      simp [d01, d23]
      ring
    rw [hg]
    exact mul_ne_zero hzA hD
  · fin_cases i <;> fin_cases c <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, hx0.1, hx0.2, hx1.1, hx1.2, hy0.1, hy0.2,
        hy1.1, hy1.2, he2, he3, hyA, hyA', hp0, hp1, hq0, hq1, hz0, hz1, hydef, hy'def, hv, hv'] <;>
      ring_nf <;> reduce_mod_char

end RotaBinary
