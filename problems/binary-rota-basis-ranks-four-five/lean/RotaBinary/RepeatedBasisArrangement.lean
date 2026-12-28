import RotaBinary.RepeatedBasisFrame

/-!
# An arrangement of the repeated basis frame

The repeated basis frame (row `i0` the standard basis, every other row the basis
`P_t = e_t + [t ∉ {o, a, b}] (e_a + e_b)`) refutes the coupling law. Its rows are not one basis
modulo a common vector, and it has its own arrangement: the matrix `T` with columns `P_t` is an
involution, `T e_t = P_t` and `T P_t = e_t`; in a cyclic order through `a → b → o` the standard
row moves one step and the other rows move by the remaining nonzero steps.

* `exists_perm_apply_three`: a permutation with prescribed values at three distinct points.
* `pairTransvectionBasis_eq`, `pairTransvectionBasis_left`, `pairTransvectionBasis_right`,
  `colMat_pairTransvectionBasis_mulVec` (the involution law `T P_t = e_t`).
* **`repeatedBasisFrame_columnNormal`**: a placement with independent column normals for every
  `n ≥ 2` and pairwise distinct `o, a, b`; `repeatedBasisFrame_snoc_grid`: every last basis
  completes it to a grid.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A permutation with prescribed values at three distinct points. -/
theorem exists_perm_apply_three {α : Type*} {x y z a b o : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hab : a ≠ b) (hao : a ≠ o) (hbo : b ≠ o) :
    ∃ ρ : Equiv.Perm α, ρ x = a ∧ ρ y = b ∧ ρ z = o := by
  classical
  obtain ⟨ρ1, h1x⟩ : ∃ ρ1 : Equiv.Perm α, ρ1 x = a := ⟨Equiv.swap x a, Equiv.swap_apply_left x a⟩
  obtain ⟨ρ2, h2y, h2a⟩ : ∃ ρ2 : Equiv.Perm α, ρ2 (ρ1 y) = b ∧ ρ2 a = a :=
    ⟨Equiv.swap (ρ1 y) b, Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne (fun h => hxy (ρ1.injective (h1x.trans h))) hab⟩
  obtain ⟨ρ3, h3z, h3a, h3b⟩ : ∃ ρ3 : Equiv.Perm α, ρ3 (ρ2 (ρ1 z)) = o ∧ ρ3 a = a ∧ ρ3 b = b :=
    ⟨Equiv.swap (ρ2 (ρ1 z)) o, Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne
        (fun h => hxz (ρ1.injective (ρ2.injective (by rw [h1x, h2a]; exact h)))) hao,
      Equiv.swap_apply_of_ne_of_ne (fun h => hyz (ρ1.injective (ρ2.injective (h2y.trans h))))
        hbo⟩
  exact ⟨ρ1.trans (ρ2.trans ρ3), by simp [h1x, h2a, h3a], by simp [h2y, h3b], by simp [h3z]⟩

/-- `P_t = e_t + [t ∉ {o, a, b}] (e_a + e_b)`. -/
theorem pairTransvectionBasis_eq {N : ℕ} (o : Fin N) {a b : Fin N} (hab : a ≠ b) (t : Fin N) :
    pairTransvectionBasis o a b t = Pi.single t 1 +
      (if t ≠ o ∧ t ≠ a ∧ t ≠ b then Pi.single a 1 + Pi.single b 1 else 0) := by
  funext s
  simp only [pairTransvectionBasis, Pi.add_apply, Pi.single_apply, ite_apply, Pi.zero_apply]
  split_ifs <;> simp_all

theorem pairTransvectionBasis_left {N : ℕ} (o a b : Fin N) :
    pairTransvectionBasis o a b a = Pi.single a 1 := by
  funext s
  simp [pairTransvectionBasis, Pi.single_apply]

theorem pairTransvectionBasis_right {N : ℕ} (o a b : Fin N) :
    pairTransvectionBasis o a b b = Pi.single b 1 := by
  funext s
  simp [pairTransvectionBasis, Pi.single_apply]

/-- **The involution law.** The matrix with columns `P_t` sends `P_t` to `e_t`. -/
theorem colMat_pairTransvectionBasis_mulVec {N : ℕ} (o : Fin N) {a b : Fin N} (hab : a ≠ b)
    (t : Fin N) :
    colMat (pairTransvectionBasis o a b) *ᵥ pairTransvectionBasis o a b t = Pi.single t 1 := by
  have hs : ∀ u, colMat (pairTransvectionBasis o a b) *ᵥ Pi.single u 1 =
      pairTransvectionBasis o a b u := colMat_mulVec_single _
  have h2 : ∀ x : Fin N → ZMod 2, x + x = 0 := fun x =>
    funext fun s => CharTwo.add_self_eq_zero (x s)
  rw [pairTransvectionBasis_eq o hab t]
  split_ifs with hc
  · rw [mulVec_add, mulVec_add, hs, hs, hs, pairTransvectionBasis_left,
      pairTransvectionBasis_right, pairTransvectionBasis_eq o hab t, if_pos hc, add_assoc,
      h2, add_zero]
  · rw [mulVec_add, mulVec_zero, add_zero, hs, pairTransvectionBasis_eq o hab t, if_neg hc,
      add_zero]

/-- **The repeated basis frame has a placement with independent column normals** for every
`n ≥ 2`: with `ρ 0 = a`, `ρ 1 = b`, `ρ 2 = o`, row `i` puts its slot `ρ (ρ⁻¹ c + s i)` in column
`c`, where `s i0 = 1` and the other rows take the steps `2, …, n`; the normal matrix is the
involution with columns `P_t`. -/
theorem repeatedBasisFrame_columnNormal {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n) {o a b : Fin (n + 1)}
    (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (repeatedBasisFrame i0 o a b) σ) := by
  obtain ⟨p0, hv0⟩ : ∃ p : Fin (n + 1), (p : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨p1, hv1⟩ : ∃ p : Fin (n + 1), (p : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨p2, hv2⟩ : ∃ p : Fin (n + 1), (p : ℕ) = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have h01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; omega
  have h02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
  have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
  have hadd01 : p0 + p1 = p1 :=
    Fin.ext (by rw [Fin.val_add, hv0, hv1, Nat.mod_eq_of_lt (by omega)])
  have hadd11 : p1 + p1 = p2 :=
    Fin.ext (by rw [Fin.val_add, hv1, hv2, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ := exists_perm_apply_three h01 h02 h12 hab (Ne.symm hoa) (Ne.symm hob)
  obtain ⟨z, hz⟩ : ∃ z : Fin n, (z : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  set s : Fin n → Fin (n + 1) := fun i => (Equiv.swap i0 z i).succ with hsdef
  have hs_ne : ∀ i, s i ≠ 0 := fun i => Fin.succ_ne_zero _
  have hs_inj : Function.Injective s := fun i i' h =>
    (Equiv.swap i0 z).injective (Fin.succ_injective _ h)
  have hs0 : s i0 = p1 := by
    change (Equiv.swap i0 z i0).succ = p1
    rw [Equiv.swap_apply_left]
    exact Fin.ext (by rw [Fin.val_succ, hz, hv1])
  have hne : ∀ i c, ρ (ρ.symm c + s i) ≠ c := fun i c h => by
    have h' : ρ.symm c + s i = ρ.symm c + 0 := by
      rw [add_zero]
      exact (Equiv.eq_symm_apply ρ).2 h
    exact hs_ne i (add_left_cancel h')
  have hinj2 : ∀ c i j, ρ (ρ.symm c + s i) = ρ (ρ.symm c + s j) → i = j := fun c i j h =>
    hs_inj (add_left_cancel (ρ.injective h))
  set σ : Fin n → Equiv.Perm (Fin (n + 1)) := fun i =>
    (ρ.symm.trans (Equiv.addRight (s i))).trans ρ with hσdef
  have hσ : ∀ i c, σ i c = ρ (ρ.symm c + s i) := fun i c => by
    simp only [hσdef, Equiv.trans_apply, Equiv.coe_addRight]
  set T := colMat (pairTransvectionBasis o a b) with hT
  have hTdet : T.det ≠ 0 := det_colMat_ne_zero (linearIndependent_pairTransvectionBasis o hab)
  have himg : ∀ i c, T *ᵥ repeatedBasisFrame i0 o a b i (σ i c) =
      if i = i0 then pairTransvectionBasis o a b (ρ (ρ.symm c + s i))
      else Pi.single (ρ (ρ.symm c + s i)) 1 := by
    intro i c
    by_cases hi : i = i0
    · rw [if_pos hi, hi, repeatedBasisFrame_self, hσ]
      exact colMat_mulVec_single _ _
    · rw [if_neg hi, repeatedBasisFrame_of_ne o a b hi, hσ]
      exact colMat_pairTransvectionBasis_mulVec o hab _
  refine ⟨σ, (linearIndependent_columnNormal_iff_coord _ _).2
    ⟨fun c => ?_, T, hTdet, fun i c => ?_⟩⟩
  · refine LinearIndependent.of_comp (Matrix.mulVecLin T) ?_
    have e : (⇑(Matrix.mulVecLin T) ∘ fun i => repeatedBasisFrame i0 o a b i (σ i c)) =
        fun i => if i = i0 then pairTransvectionBasis o a b (ρ (ρ.symm c + s i))
          else Pi.single (ρ (ρ.symm c + s i)) 1 :=
      funext fun i => by rw [Function.comp_apply, Matrix.mulVecLin_apply, himg]
    rw [e, Fintype.linearIndependent_iff]
    intro l hl
    have hev : ∀ k, ∑ i, l i * (if i = i0 then pairTransvectionBasis o a b (ρ (ρ.symm c + s i))
        else Pi.single (ρ (ρ.symm c + s i)) 1) k = 0 := fun k => by
      have h := congrFun hl k
      rw [Finset.sum_apply] at h
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hoff : ∀ i j, j ≠ i → j ≠ i0 → l j * (if j = i0 then
        pairTransvectionBasis o a b (ρ (ρ.symm c + s j))
        else Pi.single (ρ (ρ.symm c + s j)) 1) (ρ (ρ.symm c + s i)) = 0 := by
      intro i j hji hj0
      rw [if_neg hj0, Pi.single_apply, if_neg (fun e => hji (hinj2 c i j e).symm), mul_zero]
    have hl0 : l i0 = 0 := by
      have h := hev (ρ (ρ.symm c + s i0))
      rw [Finset.sum_eq_single i0 (fun j _ hj => hoff i0 j hj hj)
        (fun h => absurd (Finset.mem_univ i0) h), if_pos rfl, pairTransvectionBasis_self,
        mul_one] at h
      exact h
    intro i
    by_cases hi : i = i0
    · rw [hi]
      exact hl0
    · have h := hev (ρ (ρ.symm c + s i))
      have hother : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i →
          l j * (if j = i0 then pairTransvectionBasis o a b (ρ (ρ.symm c + s j))
            else Pi.single (ρ (ρ.symm c + s j)) 1) (ρ (ρ.symm c + s i)) = 0 := by
        intro j _ hj
        by_cases hj0 : j = i0
        · rw [hj0, hl0, zero_mul]
        · exact hoff i j hj hj0
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h), if_neg hi,
        Pi.single_apply, if_pos rfl, mul_one] at h
      exact h
  · rw [himg]
    by_cases hi : i = i0
    · rw [if_pos hi, hi, hs0]
      have ht : ρ (ρ.symm c + p1) ≠ c := hs0 ▸ hne i0 c
      simp only [pairTransvectionBasis]
      rw [if_neg (fun h => ht h.symm), if_neg]
      rintro ⟨hc | hc, h1, -, h3⟩
      · rw [hc, ← hρ0, Equiv.symm_apply_apply, hadd01, hρ1] at h3
        exact h3 rfl
      · rw [hc, ← hρ1, Equiv.symm_apply_apply, hadd11, hρ2] at h1
        exact h1 rfl
    · rw [if_neg hi, Pi.single_apply, if_neg (Ne.symm (hne i c))]

/-- Every basis of `𝔽₂ⁿ⁺¹` as a last row completes the repeated basis frame to a grid whose
columns are bases (`exists_matching_of_normals`). -/
theorem repeatedBasisFrame_snoc_grid {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n) {o a b : Fin (n + 1)}
    (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) (B : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hB : LinearIndependent (ZMod 2) B) :
    ∃ (σ : Fin n → Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin (n + 1))), ∀ c,
      LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2)
        (fun i => repeatedBasisFrame i0 o a b i (σ i c)) (B (τ c))) := by
  obtain ⟨σ, hσ⟩ := repeatedBasisFrame_columnNormal hn i0 hoa hob hab
  obtain ⟨τ, hτ⟩ := exists_matching_of_normals _ σ hσ B hB
  exact ⟨σ, τ, hτ⟩

end RotaBinary
