import RotaBinary.FlatBlock

/-!
# The row of a Y-column in the flat recursion

In the flat recursion the coordinates `j` with `p j` are those of the flat `P`, the others the
classes `V / P`. A column `x` of the block `Y` gets a row of the matrix `g` of the coordinate
criterion (`flat_coord_good`) with prescribed restriction `ν` to `P` exactly when `ν` vanishes
on every combination of the column that lies in `P` (its class relations).

* **`exists_row_of_relation`**: if `ν ⬝ᵥ ∑ t i • x i = 0` for every `t` whose combination has
  zero class coordinates, some `ψ` agrees with `ν` on `P` and vanishes on every `x i`.
  The class part of `ψ` is a functional `μ` on the classes with `μ (cls x i) = ν (x i)`; it
  exists because the kernel of the class map lies in the kernel of `ν`
  (`LinearMap.range_dualMap_eq_dualAnnihilator_ker`).

Field-uniform linear algebra (here over `ZMod 2`); a tool, not the law.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- **The row of a Y-column.** -/
theorem exists_row_of_relation {N m : ℕ} (p : Fin N → Prop) (x : Fin m → Fin N → ZMod 2)
    (ν : Fin N → ZMod 2)
    (hrel : ∀ t : Fin m → ZMod 2, (∀ j, ¬ p j → (∑ i, t i • x i) j = 0) →
      ν ⬝ᵥ ∑ i, t i • x i = 0) :
    ∃ ψ : Fin N → ZMod 2, (∀ j, p j → ψ j = ν j) ∧ ∀ i, ψ ⬝ᵥ x i = 0 := by
  classical
  let S : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) := Fintype.linearCombination (ZMod 2) x
  have hS : ∀ t, S t = ∑ i, t i • x i := fun t => Fintype.linearCombination_apply (ZMod 2) x t
  let mask : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    LinearMap.pi fun j => if p j then 0 else LinearMap.proj j
  have hmask : ∀ v j, mask v j = if p j then 0 else v j := by
    intro v j
    by_cases hj : p j <;> simp [mask, hj]
  let νL : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ j, ν j • LinearMap.proj j
  have hνL : ∀ v, νL v = ν ⬝ᵥ v := by
    intro v
    simp [νL, dotProduct, LinearMap.sum_apply]
  let f := mask ∘ₗ S
  let g := νL ∘ₗ S
  have hg : g ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro t ht
    rw [LinearMap.mem_ker] at ht
    change νL (S t) = 0
    rw [hνL, hS]
    refine hrel t fun j hj => ?_
    have h := congrFun ht j
    change mask (S t) j = 0 at h
    rw [hmask, if_neg hj, hS] at h
    exact h
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hg
  obtain ⟨μ, hμ⟩ := LinearMap.mem_range.1 hg
  have key : ∀ t, μ (f t) = g t := fun t => by rw [← hμ, LinearMap.dualMap_apply]
  let c : Fin N → ZMod 2 := fun i => μ fun j => if i = j then 1 else 0
  refine ⟨fun j => ν j - (if p j then 0 else c j), fun j hj => by simp [hj], fun i => ?_⟩
  have hk := key (Pi.single i 1)
  have hSi : S (Pi.single i 1) = x i := by
    rw [hS]
    simp [Pi.single_apply]
  change μ (mask (S (Pi.single i 1))) = νL (S (Pi.single i 1)) at hk
  rw [hSi, hνL, LinearMap.pi_apply_eq_sum_univ μ] at hk
  have hsplit : (fun j => ν j - if p j then 0 else c j) ⬝ᵥ x i =
      ν ⬝ᵥ x i - ∑ j, (if p j then 0 else x i j) * c j := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j <;> simp [hj, mul_comm]
  rw [hsplit, ← hk]
  simp [hmask, c]

end RotaBinary
