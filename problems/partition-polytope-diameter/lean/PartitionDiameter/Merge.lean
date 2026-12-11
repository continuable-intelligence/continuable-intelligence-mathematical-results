import PartitionDiameter.Reach

/-!
# The algebra of linked layers

Two layers with one link take three exchanges, three layers with two links take four.
-/

set_option autoImplicit false

namespace PartitionPolytope

open Equiv Equiv.Perm

variable {α β : Type*} {p : α → β}

private theorem swap_comp [DecidableEq α] {x y : α} (h : p x = p y) (z : α) :
    p (swap x y z) = p z := by
  rcases eq_or_ne z x with rfl | hx
  · rw [swap_apply_left, h]
  · rcases eq_or_ne z y with rfl | hy
    · rw [swap_apply_right, h]
    · rw [swap_apply_of_ne_of_ne hx hy]

private theorem commute_swap [DecidableEq α] {f : Perm α} {x y : α} (hx : f x = x) (hy : f y = y) :
    f * swap x y = swap x y * f := by
  rw [mul_swap_eq_swap_mul, hx, hy]

/-- Two layers with a link. -/
theorem reach_two_linked [Finite α] {π₁ π₂ : Perm α} {X₁ X₂ : Set α}
    (hb₁ : Balanced p π₁) (hb₂ : Balanced p π₂) (h12 : π₁.Disjoint π₂)
    (hX₁ : IsTransversal π₁ X₁) (hX₂ : IsTransversal π₂ X₂) (hinj : Set.InjOn p (X₁ ∪ X₂))
    {x₁ y₂ : α} (hx₁ : x₁ ∈ X₁) (hy₂ : π₂ y₂ ∈ X₂) (hp : p x₁ = p y₂) :
    Reach p 3 (π₂ * π₁) := by
  classical
  obtain ⟨τ₁, hτ₁, hτX₁, hσ₁, hσX₁⟩ := hX₁.exists_cycle
  obtain ⟨τ₂, hτ₂, hτX₂, hσ₂, hσX₂⟩ := hX₂.exists_cycle
  set σ₁ := τ₁⁻¹ * π₁ with hs₁
  set σ₂ := τ₂⁻¹ * π₂ with hs₂
  have hX12 : Disjoint X₁ X₂ := Set.disjoint_left.2 fun y h1 h2 =>
    (h12 y).elim (hX₁.1 h1) (hX₂.1 h2)
  set z₂ := σ₂ y₂ with hz₂
  have hz₂X : z₂ ∈ X₂ := by
    have : τ₂⁻¹ (π₂ y₂) ∈ X₂ := hτ₂.inv.1.1 hy₂
    simpa [hz₂, hs₂] using this
  have hfix1 : π₂ x₁ = x₁ := (h12 x₁).resolve_left (hX₁.1 hx₁)
  obtain ⟨hρ, hρX⟩ := isCycleOn_mul_swap hτ₁ hτ₂ hτX₁ hτX₂ hX12 hx₁ hz₂X
  set a := swap x₁ y₂ with ha
  set s := swap x₁ z₂ with hs
  set ρ := τ₁ * τ₂ * s with hρd
  have hac : ∀ y, p (a y) = p y := swap_comp hp
  have hainv : a⁻¹ = a := swap_inv _ _
  have hσa : σ₂ * a = s * σ₂ := by
    rw [ha, mul_swap_eq_swap_mul, hσX₂ x₁ hfix1]
  have hcomm : π₂ * τ₁ = τ₁ * π₂ := by
    have : τ₁.Disjoint π₂ := fun y => by
      by_cases hy : y ∈ X₁
      · exact Or.inr ((h12 y).resolve_left (hX₁.1 hy))
      · exact Or.inl (hτX₁ y hy)
    exact this.commute.eq.symm
  have hmain : π₂ * π₁ = a * (a * ρ * a⁻¹ * (a * σ₂ * a⁻¹ * σ₁)) := by
    have e1 : a * (a * ρ * a⁻¹ * (a * σ₂ * a⁻¹ * σ₁)) = (a * a) * ρ * (σ₂ * a⁻¹) * σ₁ := by
      group
    have haa : a * a = 1 := swap_mul_self _ _
    have hss : s * s = 1 := swap_mul_self _ _
    rw [e1, hainv, hσa, haa, one_mul, hρd]
    calc π₂ * π₁ = π₂ * (τ₁ * σ₁) := by rw [hs₁, mul_inv_cancel_left]
      _ = τ₁ * (τ₂ * σ₂) * σ₁ := by rw [← mul_assoc, hcomm, hs₂, mul_inv_cancel_left]
      _ = τ₁ * τ₂ * (s * s) * σ₂ * σ₁ := by rw [hss, mul_one]; group
      _ = τ₁ * τ₂ * s * (s * σ₂) * σ₁ := by group
  have hoff : ∀ {i : Perm α}, ∀ y, y ∉ {y | i y ≠ y} → i y = y := fun y hy => not_not.1 hy
  have r1 := (Reach.one p 0).mul (eq_one_or_isCycle hσ₁ fun y hy => hσX₁ y (hoff y hy))
    (Balanced.of_injOn (fun y hy => hσX₁ y (hoff y hy)) hb₁)
  have r2 := r1.mul ((eq_one_or_isCycle hσ₂ fun y hy => hσX₂ y (hoff y hy)).imp
    (fun h => show a * σ₂ * a⁻¹ = 1 by rw [h, mul_one, mul_inv_cancel]) fun h => h.conj)
    ((Balanced.of_injOn (fun y hy => hσX₂ y (hoff y hy)) hb₂).conj hac)
  have r3 := r2.mul ((eq_one_or_isCycle hρ hρX).imp
    (fun h => show a * ρ * a⁻¹ = 1 by rw [h, mul_one, mul_inv_cancel]) fun h => h.conj)
    ((Balanced.of_injOn hρX hinj).conj hac)
  refine r3.congr ?_
  rw [hmain, mul_one]
  funext y
  exact (hac _).symm

/-- Three layers with two links: `π₁ → π₂`, and `π₃` linked from `π₁` or `π₂`. -/
theorem reach_three_linked [Finite α] {π₁ π₂ π₃ : Perm α} {X₁ X₂ X₃ : Set α}
    (hb₁ : Balanced p π₁) (hb₂ : Balanced p π₂) (hb₃ : Balanced p π₃)
    (h12 : π₁.Disjoint π₂) (h13 : π₁.Disjoint π₃) (h23 : π₂.Disjoint π₃)
    (hX₁ : IsTransversal π₁ X₁) (hX₂ : IsTransversal π₂ X₂) (hX₃ : IsTransversal π₃ X₃)
    (hinj : Set.InjOn p (X₁ ∪ X₂ ∪ X₃))
    {x₁ y₂ x y₃ : α} (hx₁ : x₁ ∈ X₁) (hy₂ : π₂ y₂ ∈ X₂) (hp : p x₁ = p y₂)
    (hx : x ∈ X₁ ∪ X₂) (hy₃ : π₃ y₃ ∈ X₃) (hp' : p x = p y₃) :
    Reach p 4 (π₃ * (π₂ * π₁)) := by
  classical
  obtain ⟨τ₁, hτ₁, hτX₁, hσ₁, hσX₁⟩ := hX₁.exists_cycle
  obtain ⟨τ₂, hτ₂, hτX₂, hσ₂, hσX₂⟩ := hX₂.exists_cycle
  obtain ⟨τ₃, hτ₃, hτX₃, hσ₃, hσX₃⟩ := hX₃.exists_cycle
  set σ₁ := τ₁⁻¹ * π₁ with hs₁
  set σ₂ := τ₂⁻¹ * π₂ with hs₂
  set σ₃ := τ₃⁻¹ * π₃ with hs₃
  have hX12 : Disjoint X₁ X₂ := Set.disjoint_left.2 fun y h1 h2 =>
    (h12 y).elim (hX₁.1 h1) (hX₂.1 h2)
  have hX123 : Disjoint (X₁ ∪ X₂) X₃ := Set.disjoint_left.2 fun y h1 h2 =>
    h1.elim (fun h1 => (h13 y).elim (hX₁.1 h1) (hX₃.1 h2))
      (fun h1 => (h23 y).elim (hX₂.1 h1) (hX₃.1 h2))
  set z₂ := σ₂ y₂ with hz₂
  set z₃ := σ₃ y₃ with hz₃
  have hz₂X : z₂ ∈ X₂ := by
    have : τ₂⁻¹ (π₂ y₂) ∈ X₂ := hτ₂.inv.1.1 hy₂
    simpa [hz₂, hs₂] using this
  have hz₃X : z₃ ∈ X₃ := by
    have : τ₃⁻¹ (π₃ y₃) ∈ X₃ := hτ₃.inv.1.1 hy₃
    simpa [hz₃, hs₃] using this
  have hfix1 : π₂ x₁ = x₁ := (h12 x₁).resolve_left (hX₁.1 hx₁)
  have hfix13 : π₃ x₁ = x₁ := (h13 x₁).resolve_left (hX₁.1 hx₁)
  have hfix3 : π₃ x = x := hx.elim (fun h => (h13 x).resolve_left (hX₁.1 h))
    (fun h => (h23 x).resolve_left (hX₂.1 h))
  have hfixz : π₃ z₂ = z₂ := (h23 z₂).resolve_left (hX₂.1 hz₂X)
  obtain ⟨hρ', hρX'⟩ := isCycleOn_mul_swap hτ₁ hτ₂ hτX₁ hτX₂ hX12 hx₁ hz₂X
  obtain ⟨hρ, hρX⟩ := isCycleOn_mul_swap hρ' hτ₃ hρX' hτX₃ hX123 hx hz₃X
  set a := swap x₁ y₂ with ha
  set s := swap x₁ z₂ with hs
  set h := swap x y₃ with hh
  set s' := swap x z₃ with hs'
  set ρ := τ₁ * τ₂ * s * τ₃ * s' with hρd
  set c := a * h with hc
  have hac : ∀ y, p (a y) = p y := swap_comp hp
  have hhc : ∀ y, p (h y) = p y := swap_comp hp'
  have hcc : ∀ y, p (c y) = p y := fun y => by rw [hc, Perm.mul_apply, hac, hhc]
  have haa : a * a = 1 := swap_mul_self _ _
  have hhh : h * h = 1 := swap_mul_self _ _
  have hss : s * s = 1 := swap_mul_self _ _
  have hss' : s' * s' = 1 := swap_mul_self _ _
  have hσa : σ₂ * a = s * σ₂ := by
    rw [ha, mul_swap_eq_swap_mul, hσX₂ x₁ hfix1]
  have hσh : σ₃ * h = s' * σ₃ := by
    rw [hh, mul_swap_eq_swap_mul, hσX₃ x hfix3]
  have hcomm : ∀ {τ π π' : Perm α} {X : Set α}, IsTransversal π X → π.Disjoint π' →
      (∀ y ∉ X, τ y = y) → π' * τ = τ * π' := by
    intro τ π π' X hX hd hτX
    have : τ.Disjoint π' := fun y => by
      by_cases hy : y ∈ X
      · exact Or.inr ((hd y).resolve_left (hX.1 hy))
      · exact Or.inl (hτX y hy)
    exact this.commute.eq.symm
  have c21 : π₂ * τ₁ = τ₁ * π₂ := hcomm hX₁ h12 hτX₁
  have c31 : π₃ * τ₁ = τ₁ * π₃ := hcomm hX₁ h13 hτX₁
  have c32 : π₃ * τ₂ = τ₂ * π₃ := hcomm hX₂ h23 hτX₂
  have c3s : π₃ * s = s * π₃ := commute_swap hfix13 hfixz
  have hmain : π₃ * (π₂ * π₁) =
      c⁻¹ * (c * ρ * c⁻¹ * (c * σ₃ * c⁻¹ * (a * σ₂ * a⁻¹ * σ₁))) := by
    have hainv : a⁻¹ = a := swap_inv _ _
    have hcinv : c⁻¹ * a = h := by
      rw [hc, mul_inv_rev, hainv, mul_assoc, haa, mul_one, swap_inv]
    have e1 : c⁻¹ * (c * ρ * c⁻¹ * (c * σ₃ * c⁻¹ * (a * σ₂ * a⁻¹ * σ₁))) =
        ρ * (σ₃ * (c⁻¹ * a)) * (σ₂ * a⁻¹) * σ₁ := by group
    rw [e1, hainv, hσa, hcinv, hσh, hρd]
    calc π₃ * (π₂ * π₁) = π₃ * (π₂ * (τ₁ * σ₁)) := by rw [hs₁, mul_inv_cancel_left]
      _ = π₃ * (π₂ * τ₁ * σ₁) := by group
      _ = π₃ * τ₁ * (τ₂ * σ₂) * σ₁ := by
        rw [c21, hs₂, mul_inv_cancel_left]; group
      _ = τ₁ * (π₃ * τ₂) * σ₂ * σ₁ := by rw [c31]; group
      _ = τ₁ * τ₂ * (s * s) * π₃ * σ₂ * σ₁ := by rw [c32, hss]; group
      _ = τ₁ * τ₂ * s * (s * π₃) * σ₂ * σ₁ := by group
      _ = τ₁ * τ₂ * s * (τ₃ * σ₃) * s * σ₂ * σ₁ := by
        rw [← c3s, hs₃, mul_inv_cancel_left]; group
      _ = τ₁ * τ₂ * s * τ₃ * (s' * s') * σ₃ * s * σ₂ * σ₁ := by rw [hss']; group
      _ = τ₁ * τ₂ * s * τ₃ * s' * (s' * σ₃) * (s * σ₂) * σ₁ := by group
  have hoff : ∀ {i : Perm α}, ∀ y, y ∉ {y | i y ≠ y} → i y = y := fun y hy => not_not.1 hy
  have r1 := (Reach.one p 0).mul (eq_one_or_isCycle hσ₁ fun y hy => hσX₁ y (hoff y hy))
    (Balanced.of_injOn (fun y hy => hσX₁ y (hoff y hy)) hb₁)
  have r2 := r1.mul ((eq_one_or_isCycle hσ₂ fun y hy => hσX₂ y (hoff y hy)).imp
    (fun h => show a * σ₂ * a⁻¹ = 1 by rw [h, mul_one, mul_inv_cancel]) fun h => h.conj)
    ((Balanced.of_injOn (fun y hy => hσX₂ y (hoff y hy)) hb₂).conj hac)
  have r3 := r2.mul ((eq_one_or_isCycle hσ₃ fun y hy => hσX₃ y (hoff y hy)).imp
    (fun h => show c * σ₃ * c⁻¹ = 1 by rw [h, mul_one, mul_inv_cancel]) fun h => h.conj)
    ((Balanced.of_injOn (fun y hy => hσX₃ y (hoff y hy)) hb₃).conj hcc)
  have r4 := r3.mul ((eq_one_or_isCycle hρ hρX).imp
    (fun h => show c * ρ * c⁻¹ = 1 by rw [h, mul_one, mul_inv_cancel]) fun h => h.conj)
    ((Balanced.of_injOn hρX hinj).conj hcc)
  refine r4.congr ?_
  rw [hmain, mul_one]
  funext y
  rw [Function.comp_apply, Function.comp_apply, Perm.mul_apply c⁻¹, ← hcc (c⁻¹ _),
    show c (c⁻¹ ((c * ρ * c⁻¹ * (c * σ₃ * c⁻¹ * (a * σ₂ * a⁻¹ * σ₁))) y)) = _ from
      c.apply_symm_apply _]

end PartitionPolytope
