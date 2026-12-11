import PartitionDiameter.Definitions
import PartitionDiameter.Cycles

/-!
# Products of `p`-cycles and walks

`Reach p t S` says that `p ∘ S` is at distance at most `t` from `p`. A product of `t` factors,
each of them a `p`-cycle or the identity, gives `Reach p t`.
-/

set_option autoImplicit false

namespace PartitionPolytope

open Equiv Equiv.Perm

variable {α β : Type*} {p : α → β}

/-- `p ∘ S` can be reached from `p` by at most `t` cyclic exchanges. -/
def Reach (p : α → β) (t : ℕ) (S : Perm α) : Prop :=
  ∃ w : (exchangeGraph α β).Walk p (p ∘ S), w.length ≤ t

theorem Reach.one (p : α → β) (t : ℕ) : Reach p t (1 : Perm α) :=
  ⟨SimpleGraph.Walk.nil, by simp⟩

theorem Reach.congr {t : ℕ} {S S' : Perm α} (h : Reach p t S) (hS : p ∘ S = p ∘ S') :
    Reach p t S' := by
  unfold Reach at *
  rwa [← hS]

theorem Reach.mono {t t' : ℕ} {S : Perm α} (h : Reach p t S) (ht : t ≤ t') : Reach p t' S := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans ht⟩

/-- One more `p`-cycle, applied on the left. -/
theorem Reach.mul {t : ℕ} {S σ : Perm α} (h : Reach p t S) (hσ : σ = 1 ∨ σ.IsCycle)
    (hb : Balanced p σ) : Reach p (t + 1) (σ * S) := by
  rcases hσ with rfl | hσ
  · rw [one_mul]
    exact h.mono (Nat.le_succ t)
  · obtain ⟨w, hw⟩ := h
    have hadj : (exchangeGraph α β).Adj (p ∘ S) (p ∘ (σ * S : Perm α)) := by
      refine ⟨S⁻¹ * σ * S⁻¹⁻¹, hσ.conj, ?_, ?_⟩
      · have hm : ∀ j, (S⁻¹ * σ * S⁻¹⁻¹) j ≠ j → σ (S j) ≠ S j := by
          intro j hj h'
          apply hj
          simp [h']
        intro j hj k hk hjk
        exact S.injective (hb (hm j hj) (hm k hk) hjk)
      · funext j
        simp
    refine ⟨w.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.length_concat]
    exact Nat.succ_le_succ hw

/-- A permutation that is a cycle on `X` and the identity elsewhere is a cycle or the identity. -/
theorem eq_one_or_isCycle {τ : Perm α} {X : Set α} (hτ : τ.IsCycleOn X)
    (hfix : ∀ y ∉ X, τ y = y) : τ = 1 ∨ τ.IsCycle := by
  by_cases h : ∃ y, τ y ≠ y
  · obtain ⟨y, hy⟩ := h
    have hmem : ∀ z, τ z ≠ z → z ∈ X := fun z hz => by
      by_contra hc
      exact hz (hfix z hc)
    exact Or.inr ⟨y, hy, fun z hz => hτ.2 (hmem y hy) (hmem z hz)⟩
  · left
    ext y
    by_contra hc
    exact h ⟨y, hc⟩

theorem Balanced.of_injOn {τ : Perm α} {X : Set α} (hfix : ∀ y ∉ X, τ y = y)
    (hX : Set.InjOn p X) : Balanced p τ := by
  refine hX.mono fun y hy => ?_
  by_contra hc
  exact hy (hfix y hc)

theorem Balanced.conj {σ c : Perm α} (h : Balanced p σ) (hc : ∀ y, p (c y) = p y) :
    Balanced p (c * σ * c⁻¹) := by
  have hm : ∀ j, (c * σ * c⁻¹) j ≠ j → σ (c⁻¹ j) ≠ c⁻¹ j := by
    intro j hj h'
    apply hj
    rw [Perm.mul_apply, Perm.mul_apply, h']
    exact c.apply_symm_apply j
  have hp : ∀ j, p (c⁻¹ j) = p j := fun j => by
    rw [← hc (c⁻¹ j)]
    exact congrArg p (c.apply_symm_apply j)
  intro j hj k hk hjk
  exact c⁻¹.injective (h (hm j hj) (hm k hk) (by rw [hp, hp, hjk]))

theorem bijOn_of_fix {f : Perm α} {X : Set α} (h : ∀ y ∉ X, f y = y) : Set.BijOn f X X := by
  have hmaps : Set.MapsTo f X X := fun y hy => by
    by_contra hc
    have h1 : f y = y := f.injective (h _ hc)
    rw [h1] at hc
    exact hc hy
  refine ⟨hmaps, f.injective.injOn, fun y hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
  by_contra hc
  have h1 := h _ hc
  rw [Equiv.apply_symm_apply] at h1
  exact hc (h1 ▸ hy)

/-- Two disjoint cycles are merged by a transposition. -/
theorem isCycleOn_mul_swap [Finite α] [DecidableEq α] {f g : Perm α} {s t : Set α} {a b : α}
    (hf : f.IsCycleOn s)
    (hg : g.IsCycleOn t) (hfs : ∀ y ∉ s, f y = y) (hgt : ∀ y ∉ t, g y = y)
    (hst : Disjoint s t) (ha : a ∈ s) (hb : b ∈ t) :
    (f * g * swap a b).IsCycleOn (s ∪ t) ∧ ∀ y ∉ s ∪ t, (f * g * swap a b) y = y := by
  set h := f * g * swap a b with hh
  have hsnt : ∀ y ∈ s, y ∉ t := fun y hy hy' => Set.disjoint_left.1 hst hy hy'
  have htns : ∀ y ∈ t, y ∉ s := fun y hy hy' => Set.disjoint_left.1 hst hy' hy
  have hne : a ≠ b := fun hc => hsnt a ha (hc ▸ hb)
  have hhs : ∀ y ∈ s, y ≠ a → h y = f y := by
    intro y hy hya
    rw [hh, Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne hya (fun hc : y = b => hsnt y hy (hc ▸ hb)), hgt y (hsnt y hy)]
  have hgm : ∀ y ∈ t, g y ∈ t := fun y hy => hg.1.1 hy
  have hfm : ∀ y ∈ s, f y ∈ s := fun y hy => hf.1.1 hy
  have hht : ∀ y ∈ t, y ≠ b → h y = g y := by
    intro y hy hyb
    rw [hh, Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne (fun hc : y = a => htns y hy (hc ▸ ha)) hyb, hfs _ (htns _ (hgm y hy))]
  have hha : h a = g b := by
    rw [hh, Perm.mul_apply, Perm.mul_apply, swap_apply_left, hfs _ (htns _ (hgm b hb))]
  have hhb : h b = f a := by
    rw [hh, Perm.mul_apply, Perm.mul_apply, swap_apply_right, hgt a (hsnt a ha)]
  have hfix : ∀ y ∉ s ∪ t, h y = y := by
    intro y hy
    rw [Set.mem_union, not_or] at hy
    rw [hh, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne
      (fun hc : y = a => hy.1 (hc ▸ ha)) (fun hc : y = b => hy.2 (hc ▸ hb)), hgt y hy.2, hfs y hy.1]
  have hrunf : ∀ i : ℕ, h.SameCycle b ((f ^ (i + 1)) a) ∧ (f ^ (i + 1)) a ∈ s := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, by simpa using hfm a ha⟩
      rw [zero_add, pow_one, ← hhb, sameCycle_apply_right]
    | succ i ih =>
      have e : (f ^ (i + 1 + 1)) a = f ((f ^ (i + 1)) a) := by
        rw [pow_succ' f (i + 1), Perm.mul_apply]
      rw [e]
      refine ⟨?_, hfm _ ih.2⟩
      by_cases hc : (f ^ (i + 1)) a = a
      · rw [hc, ← hhb, sameCycle_apply_right]
      · rw [← hhs _ ih.2 hc, sameCycle_apply_right]
        exact ih.1
  have hrung : ∀ i : ℕ, h.SameCycle a ((g ^ (i + 1)) b) ∧ (g ^ (i + 1)) b ∈ t := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, by simpa using hgm b hb⟩
      rw [zero_add, pow_one, ← hha, sameCycle_apply_right]
    | succ i ih =>
      have e : (g ^ (i + 1 + 1)) b = g ((g ^ (i + 1)) b) := by
        rw [pow_succ' g (i + 1), Perm.mul_apply]
      rw [e]
      refine ⟨?_, hgm _ ih.2⟩
      by_cases hc : (g ^ (i + 1)) b = b
      · rw [hc, ← hha, sameCycle_apply_right]
      · rw [← hht _ ih.2 hc, sameCycle_apply_right]
        exact ih.1
  have hs : ∀ y ∈ s, h.SameCycle b y := by
    intro y hy
    obtain ⟨i, hi⟩ := hf.exists_pow_eq' (Set.toFinite s) (hfm a ha) hy
    have h1 := (hrunf i).1
    rw [pow_succ, Perm.mul_apply, hi] at h1
    exact h1
  have ht : ∀ y ∈ t, h.SameCycle a y := by
    intro y hy
    obtain ⟨i, hi⟩ := hg.exists_pow_eq' (Set.toFinite t) (hgm b hb) hy
    have h1 := (hrung i).1
    rw [pow_succ, Perm.mul_apply, hi] at h1
    exact h1
  have hall : ∀ y ∈ s ∪ t, h.SameCycle b y := by
    rintro y (hy | hy)
    · exact hs y hy
    · exact (hs a ha).trans (ht y hy)
  exact ⟨⟨bijOn_of_fix hfix, fun y hy z hz => (hall y hy).symm.trans (hall z hz)⟩, hfix⟩

/-- `X` contains exactly one point of every nontrivial cycle of `π`. -/
def IsTransversal (π : Perm α) (X : Set α) : Prop :=
  X ⊆ {y | π y ≠ y} ∧ (∀ y, π y ≠ y → ∃ x ∈ X, π.SameCycle x y) ∧
    ∀ x ∈ X, ∀ x' ∈ X, π.SameCycle x x' → x = x'

/-- The correction cycle of a transversal. -/
theorem IsTransversal.exists_cycle [Finite α] {π : Perm α} {X : Set α} (hX : IsTransversal π X) :
    ∃ τ : Perm α, τ.IsCycleOn X ∧ (∀ y ∉ X, τ y = y) ∧
      (τ⁻¹ * π).IsCycleOn {y | π y ≠ y} ∧ ∀ y, π y = y → (τ⁻¹ * π) y = y := by
  classical
  cases nonempty_fintype α
  obtain ⟨τ, hτ, hsupp⟩ := X.toFinset.exists_cycleOn
  rw [Set.coe_toFinset] at hτ
  have hfix : ∀ y ∉ X, τ y = y := by
    intro y hy
    by_contra hc
    exact hy (Set.mem_toFinset.1 (hsupp (Perm.mem_support.2 hc)))
  refine ⟨τ, hτ, hfix, isCycleOn_inv_mul hX.1 hτ hfix hX.2.1 hX.2.2, fun y hy => ?_⟩
  rw [Perm.mul_apply, hy, inv_eq_iff_eq]
  exact (hfix y fun hc => hX.1 hc hy).symm

theorem exists_isTransversal [Finite α] (π : Perm α) : ∃ X, IsTransversal π X := by
  classical
  let q : α → Quotient (SameCycle.setoid π) := Quotient.mk _
  refine ⟨{y | π y ≠ y ∧ (q y).out = y}, fun y hy => hy.1, fun y hy => ?_, ?_⟩
  · have h : π.SameCycle (q y).out y := Quotient.exact (Quotient.out_eq (q y))
    refine ⟨(q y).out, ⟨fun hc => hy ((h.apply_eq_self_iff).1 hc), ?_⟩, h⟩
    exact congrArg Quotient.out (Quotient.out_eq (q y))
  · rintro x ⟨-, hx⟩ x' ⟨-, hx'⟩ h
    have : q x = q x' := Quotient.sound h
    rw [← hx, ← hx', this]

/-- One balanced permutation takes two exchanges (Lemma 2.5 of the source). -/
theorem reach_one_layer [Finite α] {π : Perm α} (hb : Balanced p π) : Reach p 2 π := by
  obtain ⟨X, hX⟩ := exists_isTransversal π
  obtain ⟨τ, hτ, hτX, hσ, hσX⟩ := hX.exists_cycle
  have h1 := (Reach.one p 0).mul (eq_one_or_isCycle hσ fun y hy => hσX y (not_not.1 hy))
    (Balanced.of_injOn (fun y hy => hσX y (not_not.1 hy)) hb)
  have h2 := h1.mul (eq_one_or_isCycle hτ hτX) (Balanced.of_injOn hτX (hb.mono hX.1))
  refine h2.congr ?_
  rw [mul_one, mul_inv_cancel_left]

end PartitionPolytope
