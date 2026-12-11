import Mathlib

/-! # The witness: Gaussian integer data and the exact comparison

`A = B diag(1 + 0.1989 i, 1 - 0.1989 i, 1 - 0.1989 i) B` with a Hermitian matrix `B` of
Gaussian rationals; all matrices are scaled to Gaussian integers. The data are a fixed certificate
taken from a deterministic local search and rounded to two decimals; the kernel checks the
comparison exactly.
-/

set_option autoImplicit false

namespace SectorThree

open Matrix

/-- `100 B`. -/
def Bz : Matrix (Fin 3) (Fin 3) GaussianInt :=
  !![⟨101, 0⟩, ⟨3, 4⟩, ⟨10, 10⟩; ⟨3, -4⟩, ⟨100, 0⟩, ⟨0, -9⟩; ⟨10, -10⟩, ⟨0, 9⟩, ⟨101, 0⟩]

/-- The diagonal of `10000 E`. -/
def ez : Fin 3 → GaussianInt := ![⟨10000, 1989⟩, ⟨10000, -1989⟩, ⟨10000, -1989⟩]

/-- `10^8 A`. -/
def Mz : Matrix (Fin 3) (Fin 3) GaussianInt := Bz * diagonal ez * Bz

/-- `10^16 A^2`. -/
def M2z : Matrix (Fin 3) (Fin 3) GaussianInt := Mz * Mz

/-- `10^32 A^4`. -/
def M4z : Matrix (Fin 3) (Fin 3) GaussianInt := M2z * M2z

/-- `10^64 A^8`. -/
def M8z : Matrix (Fin 3) (Fin 3) GaussianInt := M4z * M4z

/-- `100 · 10^64 (A^8 - g/100)`. -/
def lin (g : GaussianInt) : Matrix (Fin 3) (Fin 3) GaussianInt :=
  diagonal (fun _ => 100) * M8z - diagonal (fun _ => g * 10 ^ 64)

/-- The numerator, scaled. -/
def Pz : Matrix (Fin 3) (Fin 3) GaussianInt := lin ⟨244, -191⟩ * lin ⟨31, -24⟩

/-- The denominator, scaled. -/
def Qz : Matrix (Fin 3) (Fin 3) GaussianInt := lin ⟨-244, -191⟩ * lin ⟨-31, -24⟩

/-- The vector `100 w`. -/
def wz : Fin 3 → GaussianInt := ![⟨-62, -42⟩, ⟨24, 88⟩, ⟨100, -9⟩]

/-- The squared Euclidean norm. -/
def nrm (v : Fin 3 → GaussianInt) : ℤ := (v 0).norm + (v 1).norm + (v 2).norm

theorem Mz_pow : Mz ^ 8 = M8z := by
  rw [show 8 = 2 * 2 * 2 by rfl, pow_mul, pow_mul, sq, sq, sq]
  rfl

theorem Bz_herm : Bzᴴ = Bz := by decide +kernel

/-- **The exact comparison**: `‖P w‖ > 1.576 ‖Q w‖`. -/
theorem key_ineq : 197 ^ 2 * nrm (Qz *ᵥ wz) < 125 ^ 2 * nrm (Pz *ᵥ wz) := by decide +kernel

theorem nrm_pos : 0 < nrm (Qz *ᵥ wz) := by decide +kernel

theorem det_Qz : Qz.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  decide +kernel

end SectorThree
