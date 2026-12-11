import Mathlib

/-!
# Merging the cycles of a permutation through representatives
-/

set_option autoImplicit false

namespace PartitionPolytope

open Equiv Equiv.Perm

variable {α : Type*}

/-- If `X` contains exactly one point of every nontrivial cycle of `π` and `τ` is a cycle on `X`,
then `τ⁻¹ * π` is a cycle on the set of points moved by `π`. -/
theorem isCycleOn_inv_mul [Finite α] {π τ : Perm α} {X : Set α} (hX : X ⊆ {y | π y ≠ y})
    (hτ : τ.IsCycleOn X) (hfix : ∀ y ∉ X, τ y = y)
    (hex : ∀ y, π y ≠ y → ∃ x ∈ X, π.SameCycle x y)
    (huniq : ∀ x ∈ X, ∀ x' ∈ X, π.SameCycle x x' → x = x') :
    (τ⁻¹ * π).IsCycleOn {y | π y ≠ y} := by
  classical
  set σ := τ⁻¹ * π with hσ
  have hτinv : ∀ y ∉ X, τ⁻¹ y = y := fun y hy => by
    rw [inv_eq_iff_eq]; exact (hfix y hy).symm
  have hτX : ∀ y, y ∈ X → τ⁻¹ y ∈ X := fun y hy => by
    have := hτ.inv.1.1 hy
    exact this
  -- along the cycle of a representative
  have hrun : ∀ x ∈ X, ∀ i : ℕ, (∀ j, 0 < j → j ≤ i → (π ^ j) x ≠ x) →
      σ.SameCycle x ((π ^ i) x) := by
    intro x hx i
    induction i with
    | zero => intro _; exact SameCycle.refl _ _
    | succ i ih =>
      intro h
      have h1 := ih fun j hj hji => h j hj (hji.trans (Nat.le_succ i))
      have hne : (π ^ (i + 1)) x ∉ X := fun hmem =>
        h (i + 1) (Nat.succ_pos i) le_rfl
          (huniq _ hmem _ hx (sameCycle_pow_left.2 (SameCycle.refl _ _)))
      have h2 : σ ((π ^ i) x) = (π ^ (i + 1)) x := by
        have h3 : π ((π ^ i) x) = (π ^ (i + 1)) x := by rw [pow_succ', Perm.mul_apply]
        rw [hσ, Perm.mul_apply, h3, hτinv _ hne]
      rw [← h2, sameCycle_apply_right]
      exact h1
  -- from a representative to the next one
  have hjump : ∀ x ∈ X, σ.SameCycle x (τ⁻¹ x) := by
    intro x hx
    obtain ⟨n, hn, hpow⟩ : ∃ n, 0 < n ∧ (π ^ n) x = x := by
      refine ⟨orderOf π, orderOf_pos π, by rw [pow_orderOf_eq_one]; rfl⟩
    let k := Nat.find (⟨n, hn, hpow⟩ : ∃ n, 0 < n ∧ (π ^ n) x = x)
    obtain ⟨hk, hkx⟩ : 0 < k ∧ (π ^ k) x = x :=
      Nat.find_spec (⟨n, hn, hpow⟩ : ∃ n, 0 < n ∧ (π ^ n) x = x)
    have hmin : ∀ j, 0 < j → j ≤ k - 1 → (π ^ j) x ≠ x := fun j hj hjk he =>
      Nat.find_min (⟨n, hn, hpow⟩ : ∃ n, 0 < n ∧ (π ^ n) x = x) (m := j)
        (by change j < k; omega) ⟨hj, he⟩
    have h1 := hrun x hx (k - 1) hmin
    have h2 : σ ((π ^ (k - 1)) x) = τ⁻¹ x := by
      have h3 : π ((π ^ (k - 1)) x) = (π ^ (k - 1 + 1)) x := by rw [pow_succ', Perm.mul_apply]
      rw [hσ, Perm.mul_apply, h3, Nat.sub_add_cancel hk, hkx]
    rw [← h2, sameCycle_apply_right]
    exact h1
  have hpow : ∀ x ∈ X, ∀ i : ℕ, ((τ⁻¹) ^ i) x ∈ X ∧ σ.SameCycle x (((τ⁻¹) ^ i) x) := by
    intro x hx i
    induction i with
    | zero => exact ⟨by simpa using hx, SameCycle.refl _ _⟩
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ⟨hτX _ ih.1, ih.2.trans (hjump _ ih.1)⟩
  have hinX : ∀ x ∈ X, ∀ x' ∈ X, σ.SameCycle x x' := by
    intro x hx x' hx'
    obtain ⟨i, rfl⟩ := hτ.inv.exists_pow_eq' (Set.toFinite X) hx hx'
    exact (hpow x hx i).2
  have hall : ∀ x ∈ X, ∀ y, π y ≠ y → σ.SameCycle x y := by
    intro x hx y hy
    obtain ⟨x', hx', i, rfl⟩ : ∃ x' ∈ X, ∃ i : ℕ, (π ^ i) x' = y := by
      obtain ⟨x', hx', hc⟩ := hex y hy
      obtain ⟨i, -, hi⟩ := hc.exists_pow_eq'
      exact ⟨x', hx', i, hi⟩
    -- choose the smallest exponent
    let P : ℕ → Prop := fun j => (π ^ j) x' = (π ^ i) x'
    have hP : ∃ j, P j := ⟨i, rfl⟩
    let k := Nat.find hP
    have hk : (π ^ k) x' = (π ^ i) x' := Nat.find_spec hP
    have hmin : ∀ j, 0 < j → j ≤ k → (π ^ j) x' ≠ x' := by
      intro j hj hjk he
      refine Nat.find_min hP (m := k - j) (by change k - j < k; omega) ?_
      change (π ^ (k - j)) x' = (π ^ i) x'
      rw [← hk]
      conv_rhs => rw [← Nat.sub_add_cancel hjk, pow_add, Perm.mul_apply, he]
    have h1 := hrun x' hx' k hmin
    rw [hk] at h1
    exact (hinX x hx x' hx').trans h1
  have hmem : ∀ y, σ y ≠ y ↔ π y ≠ y := by
    intro y
    constructor
    · intro h hy
      have hyX : y ∉ X := fun hc => hX hc hy
      exact h (by rw [hσ, Perm.mul_apply, hy, hτinv _ hyX])
    · intro h hy
      have h1 : π y = τ y := by
        rw [hσ, Perm.mul_apply, inv_eq_iff_eq] at hy
        exact hy
      by_cases hyX : y ∈ X
      · have h2 : τ y ∈ X := hτ.1.1 hyX
        have h3 := huniq _ (h1 ▸ h2) _ hyX ((sameCycle_apply_left).2 (SameCycle.refl _ _))
        exact h h3
      · exact h (h1.trans (hfix y hyX))
  refine ⟨?_, ?_⟩
  · have : {y | π y ≠ y} = {y | σ y ≠ y} := by
      ext y; exact (hmem y).symm
    rw [this]
    refine ⟨fun y hy => ?_, σ.injective.injOn, fun y hy => ?_⟩
    · intro hc
      exact hy (σ.injective hc)
    · refine ⟨σ.symm y, fun hc => hy ?_, σ.apply_symm_apply y⟩
      rw [Equiv.apply_symm_apply] at hc
      exact (Equiv.eq_symm_apply σ).1 hc
  · intro y hy z hz
    obtain ⟨x, hx, -⟩ := hex y hy
    exact (hall x hx y hy).symm.trans (hall x hx z hz)

end PartitionPolytope
