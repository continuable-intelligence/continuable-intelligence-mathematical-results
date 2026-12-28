import RotaBinary.WindowDesign

/-!
# Cut windows at order five

A window design `WindowAt u v ω f f'` (`WindowDesign.lean`) asks that no nonzero vector has
every window in the plane of its column. Let the minor of every column on its first two window
coordinates `ω c, ω (c + 1)` be one. Then the plane of column `c` is the graph of a linear map
from the first two window coordinates to the third (`window_rec`), and a vector of all planes
obeys a recurrence of order two around the cycle `ω`. If in one column `c0` both vectors
vanish at `ω (c0 + 2)`, and the minor of column `c0 + 1` on `ω (c0 + 2), ω (c0 + 3)` is zero,
the recurrence is cut: the vector vanishes at `ω (c0 + 2)`, then at `ω (c0 + 3)`, and then
everywhere (`windowAt_of_cut`). These are eight local conditions on `(ω, f, f', c0)`; no
determinant is computed.

The pair `cutU, cutV` meets them (`windowAt_cut`, `twoFreeAt_cut`): `cutU` is the basis
`J, J + e₀, J + e₁, J + e₂, J + e₃` of `𝔽₂⁵` (`J` the all-ones vector), each vector with at
most one zero, and `cutV` is `J, J + e₁, J + e₂, J + e₃, J + e₁ + e₄`, whose last vector is the
only vector of the pair with two zeros.

## decide sites

Equalities of fixed elements of `Fin 5`; on the fixed pair `cutU, cutV` with the fixed
`ω, f, f'`: the products with the two left inverses (`cutU_det`, `cutV_det`), the two zeros of
the last vector of `cutV` (`cutV_two_zeros`), and the eight conditions (`cut_minor`,
`windowAt_cut`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

theorem winVec_zero (ω : Equiv.Perm (Fin 5)) (c : Fin 5) (w : Fin 5 → ZMod 2) :
    winVec ω c w 0 = w (ω c) := by
  have h : winVec ω c w 0 = w (ω (c + 0)) := rfl
  rw [h, add_zero]

theorem winVec_one (ω : Equiv.Perm (Fin 5)) (c : Fin 5) (w : Fin 5 → ZMod 2) :
    winVec ω c w 1 = w (ω (c + 1)) := rfl

theorem winVec_two (ω : Equiv.Perm (Fin 5)) (c : Fin 5) (w : Fin 5 → ZMod 2) :
    winVec ω c w 2 = w (ω (c + 2)) := rfl

/-- Two vectors whose minor on the first two window coordinates is one have independent
windows. -/
theorem linearIndependent_window_of_minor {ω : Equiv.Perm (Fin 5)} {c : Fin 5}
    {x y : Fin 5 → ZMod 2}
    (hd : x (ω c) * y (ω (c + 1)) + x (ω (c + 1)) * y (ω c) = 1) :
    LinearIndependent (ZMod 2) ![winVec ω c x, winVec ω c y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, winVec_zero,
    winVec_one] at h0 h1
  have two : (2 : ZMod 2) = 0 := rfl
  constructor
  · linear_combination y (ω (c + 1)) * h0 + y (ω c) * h1 - s * hd -
      t * y (ω c) * y (ω (c + 1)) * two
  · linear_combination x (ω (c + 1)) * h0 + x (ω c) * h1 - t * hd -
      s * x (ω c) * x (ω (c + 1)) * two

/-- Over `𝔽₂`, a combination `W = s X + t Y` of two vectors of `𝔽₂³` whose minor on the first
two coordinates is one has `W₂ = W₀ a + W₁ b`, with `a, b` the other two minors. -/
theorem window_identity {x0 x1 x2 y0 y1 y2 s t : ZMod 2} (hd : x0 * y1 + x1 * y0 = 1) :
    s * x2 + t * y2 =
      (s * x0 + t * y0) * (x1 * y2 + x2 * y1) + (s * x1 + t * y1) * (x0 * y2 + x2 * y0) := by
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (-(s * x2 + t * y2)) * hd +
    (s * x0 * x1 * y2 + s * x0 * x2 * y1 + s * x1 * x2 * y0 + t * x1 * y0 * y2 +
      t * x2 * y0 * y1 + t * x0 * y1 * y2 - (s * x0 + t * y0) * (x1 * y2 + x2 * y1) -
      (s * x1 + t * y1) * (x0 * y2 + x2 * y0)) * two

/-- With the minor on the first two window coordinates equal to one, a window in the plane of
its column is fixed by its first two coordinates. -/
theorem window_rec {ω : Equiv.Perm (Fin 5)} {c : Fin 5} {x y z : Fin 5 → ZMod 2}
    (hd : x (ω c) * y (ω (c + 1)) + x (ω (c + 1)) * y (ω c) = 1)
    (hz : winVec ω c z ∈ Submodule.span (ZMod 2)
      ({winVec ω c x, winVec ω c y} : Set (Fin 3 → ZMod 2))) :
    z (ω (c + 2)) =
      z (ω c) * (x (ω (c + 1)) * y (ω (c + 2)) + x (ω (c + 2)) * y (ω (c + 1))) +
        z (ω (c + 1)) * (x (ω c) * y (ω (c + 2)) + x (ω (c + 2)) * y (ω c)) := by
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hz
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  have h2 := congrFun hst 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, winVec_zero, winVec_one,
    winVec_two] at h0 h1 h2
  rw [← h0, ← h1, ← h2]
  exact window_identity hd

/-- A window in the plane of two vectors vanishing at the third window coordinate vanishes
there. -/
theorem window_third_zero {ω : Equiv.Perm (Fin 5)} {c : Fin 5} {x y z : Fin 5 → ZMod 2}
    (hx : x (ω (c + 2)) = 0) (hy : y (ω (c + 2)) = 0)
    (hz : winVec ω c z ∈ Submodule.span (ZMod 2)
      ({winVec ω c x, winVec ω c y} : Set (Fin 3 → ZMod 2))) :
    z (ω (c + 2)) = 0 := by
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hz
  have h2 := congrFun hst 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, winVec_two, hx, hy, mul_zero,
    add_zero] at h2
  exact h2.symm

/-- **Cut law.** All minors on consecutive coordinates `ω c, ω (c + 1)` equal to one, a column
`c0` whose two vectors vanish at `ω (c0 + 2)`, and a zero minor of column `c0 + 1` on
`ω (c0 + 2), ω (c0 + 3)` give a window design. -/
theorem windowAt_of_cut {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {ω f f' : Equiv.Perm (Fin 5)}
    (c0 : Fin 5)
    (hd : ∀ c, u (f c) (ω c) * v (f' c) (ω (c + 1)) + u (f c) (ω (c + 1)) * v (f' c) (ω c) = 1)
    (hu : u (f c0) (ω (c0 + 2)) = 0) (hv : v (f' c0) (ω (c0 + 2)) = 0)
    (ha : u (f (c0 + 1)) (ω (c0 + 2)) * v (f' (c0 + 1)) (ω (c0 + 3)) +
      u (f (c0 + 1)) (ω (c0 + 3)) * v (f' (c0 + 1)) (ω (c0 + 2)) = 0) :
    WindowAt u v ω f f' := by
  refine ⟨fun c => linearIndependent_window_of_minor (hd c), fun z hz => ?_⟩
  have hr : ∀ c, z (ω (c + 2)) =
      z (ω c) * (u (f c) (ω (c + 1)) * v (f' c) (ω (c + 2)) +
        u (f c) (ω (c + 2)) * v (f' c) (ω (c + 1))) +
      z (ω (c + 1)) * (u (f c) (ω c) * v (f' c) (ω (c + 2)) +
        u (f c) (ω (c + 2)) * v (f' c) (ω c)) :=
    fun c => window_rec (hd c) (hz c)
  have e11 : c0 + 1 + 1 = c0 + 2 := by rw [add_assoc, show (1 : Fin 5) + 1 = 2 by decide]
  have e12 : c0 + 1 + 2 = c0 + 3 := by rw [add_assoc, show (1 : Fin 5) + 2 = 3 by decide]
  have e21 : c0 + 2 + 1 = c0 + 3 := by rw [add_assoc, show (2 : Fin 5) + 1 = 3 by decide]
  have e22 : c0 + 2 + 2 = c0 + 4 := by rw [add_assoc, show (2 : Fin 5) + 2 = 4 by decide]
  have e31 : c0 + 3 + 1 = c0 + 4 := by rw [add_assoc, show (3 : Fin 5) + 1 = 4 by decide]
  have e32 : c0 + 3 + 2 = c0 := by
    rw [add_assoc, show (3 : Fin 5) + 2 = 0 by decide, add_zero]
  have e41 : c0 + 4 + 1 = c0 := by
    rw [add_assoc, show (4 : Fin 5) + 1 = 0 by decide, add_zero]
  have e42 : c0 + 4 + 2 = c0 + 1 := by rw [add_assoc, show (4 : Fin 5) + 2 = 1 by decide]
  have z2 : z (ω (c0 + 2)) = 0 := window_third_zero hu hv (hz c0)
  have z3 : z (ω (c0 + 3)) = 0 := by
    have h := hr (c0 + 1)
    rw [e11, e12] at h
    rw [h, ha, z2]
    ring
  have z4 : z (ω (c0 + 4)) = 0 := by
    have h := hr (c0 + 2)
    rw [e21, e22] at h
    rw [h, z2, z3]
    ring
  have z0 : z (ω c0) = 0 := by
    have h := hr (c0 + 3)
    rw [e31, e32] at h
    rw [h, z3, z4]
    ring
  have z1 : z (ω (c0 + 1)) = 0 := by
    have h := hr (c0 + 4)
    rw [e41, e42] at h
    rw [h, z4, z0]
    ring
  have hall : ∀ j : Fin 5, z (ω (c0 + j)) = 0 := by
    intro j
    fin_cases j
    · change z (ω (c0 + 0)) = 0
      rw [add_zero]
      exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
  funext k
  have hk : ω (c0 + (ω.symm k - c0)) = k := by
    rw [add_sub_cancel, Equiv.apply_symm_apply]
  rw [← hk]
  exact hall _

/-- The basis `J, J + e₀, J + e₁, J + e₂, J + e₃` of `𝔽₂⁵`, as rows. -/
def cutU : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 1, 1, 1, 1; 0, 1, 1, 1, 1; 1, 0, 1, 1, 1; 1, 1, 0, 1, 1; 1, 1, 1, 0, 1]

/-- The basis `J, J + e₁, J + e₂, J + e₃, J + e₁ + e₄` of `𝔽₂⁵`, as rows. -/
def cutV : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 1, 1, 1, 1; 1, 0, 1, 1, 1; 1, 1, 0, 1, 1; 1, 1, 1, 0, 1; 1, 0, 1, 1, 0]

theorem cutU_det : cutU.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![1, 1, 0, 0, 0; 1, 0, 1, 0, 0; 1, 0, 0, 1, 0;
    1, 0, 0, 0, 1; 1, 1, 1, 1, 1]) (by decide)

theorem cutV_det : cutV.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![0, 0, 1, 1, 1; 1, 1, 0, 0, 0; 1, 0, 1, 0, 0;
    1, 0, 0, 1, 0; 0, 1, 0, 0, 1]) (by decide)

/-- The last vector of `cutV` vanishes at the coordinates `1` and `4`. -/
theorem cutV_two_zeros : cutV 4 1 = 0 ∧ cutV 4 4 = 0 := by decide

/-- The minors of the fixed placement on consecutive coordinates. -/
theorem cut_minor : ∀ c : Fin 5,
    cutU (Equiv.swap 0 2 c) (Equiv.addRight 4 c) *
        cutV ((Equiv.swap 1 4 * Equiv.swap 0 1 : Equiv.Perm (Fin 5)) c)
          (Equiv.addRight 4 (c + 1)) +
      cutU (Equiv.swap 0 2 c) (Equiv.addRight 4 (c + 1)) *
        cutV ((Equiv.swap 1 4 * Equiv.swap 0 1 : Equiv.Perm (Fin 5)) c)
          (Equiv.addRight 4 c) = 1 := by
  decide

/-- The fixed pair has a cut window design. -/
theorem windowAt_cut :
    WindowAt cutU cutV (Equiv.addRight 4) (Equiv.swap 0 2) (Equiv.swap 1 4 * Equiv.swap 0 1) :=
  windowAt_of_cut 0 cut_minor (by decide) (by decide) (by decide)

/-- The fixed pair has a design. -/
theorem twoFreeAt_cut : TwoFreeAt cutU cutV :=
  twoFreeAt_of_windowAt windowAt_cut

end RotaBinary
