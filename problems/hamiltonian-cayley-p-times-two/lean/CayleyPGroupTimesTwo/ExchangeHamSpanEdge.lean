import CayleyPGroupTimesTwo.ExchangeHamSpan
import CayleyPGroupTimesTwo.ExchangeSign

set_option autoImplicit false

/-!
# What the Hamiltonian span law forces: edge-Hamiltonicity of the quotient, and the label `1`

Step `HamSpanCOV`. The Hamiltonian span law,
`HamSpanLaw`, asks that every functional vanishing on all one-cycle labellings with labels in
`S ∪ S⁻¹` be a potential there.

* **`exists_oneCycle_of_hamSpanLaw`**: over `ZMod n` with `(1: ZMod n) ≠ 0` forces every
  label `x ∈ S ∪ S⁻¹` to be used, at every vertex `q₀`, by some one-cycle labelling: the
  indicator of `(q₀, x)` would otherwise vanish on all of them, hence be a potential, hence vanish
  on the constant (bijective) labelling `fun _ => x`, where it takes the value `1`. So asks
  for edge-Hamiltonicity of the labelled quotient digraph.
* **`not_hamSpanLaw_of_one_mem`** (One): with `1 ∈ S` and at least two vertices, fails (the
  label `1` is a loop, never used by a one-cycle labelling).
* **`hamSpanLaw_sdiff_one`**: at `S` implies at `S \ {1}` (one-cycle labellings never
  use the label `1`); the repaired step `HamSpanCOVOne` is weaker than `HamSpanCOV`.

Uniform in the groups, the labellings and the functionals; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeHamSpanEdge

variable {G Q : Type} [Group G] [Group Q]

/-- Under `HamSpanLaw` every label is used at every vertex by a one-cycle labelling. -/
theorem exists_oneCycle_of_hamSpanLaw [Fintype Q] {n : ℕ}
    (φ : G →* Q) (S : Set G) (hHS : HamSpanLaw n φ S) (hn : (1 : ZMod n) ≠ 0) (x : G)
    (hx : x ∈ S ∨ x⁻¹ ∈ S) (q₀ : Q) :
    ∃ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) ∧ IsOneCycle (succMap φ lab) ∧
      lab q₀ = x := by
  classical
  by_contra hne
  let y : Q → G → ZMod n := fun q z => if q = q₀ ∧ z = x then 1 else 0
  have hy : ∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
      ∑ q, y q (lab q) = 0 := by
    intro lab hl hc
    refine Finset.sum_eq_zero (fun q _ => ?_)
    refine if_neg ?_
    rintro ⟨rfl, h⟩
    exact hne ⟨lab, hl, hc, h⟩
  obtain ⟨u, w, huw, hpot⟩ := hHS y hy
  have hb : Function.Bijective (succMap φ (fun _ => x)) := (Equiv.mulRight (φ x)).bijective
  have h0 := sum_potential_of_bijective φ (fun _ => x) hb u w huw
  have h1 : ∑ q, (u q + w (q * φ x)) = ∑ q, y q x :=
    Finset.sum_congr rfl (fun q _ => (hpot q x hx).symm)
  have h2 : ∑ q, y q x = 1 := by simp [y]
  exact hn (h2 ▸ h1 ▸ h0)

/-- **(One)**: with the label `1` in `S` and at least two vertices, fails. -/
theorem not_hamSpanLaw_of_one_mem [Fintype Q] {n : ℕ}
    (φ : G →* Q) (S : Set G) (h1 : (1 : G) ∈ S) (hQ : 2 ≤ Fintype.card Q)
    (hn : (1 : ZMod n) ≠ 0) : ¬ HamSpanLaw n φ S := fun hHS => by
  obtain ⟨lab, -, hc, hl⟩ := exists_oneCycle_of_hamSpanLaw φ S hHS hn 1 (Or.inl h1) 1
  exact hc.ne_self hQ 1 (by simp [succMap, hl])

/-- A one-cycle labelling never uses the label `1`. -/
theorem label_ne_one_of_isOneCycle [Fintype Q] (φ : G →* Q) (lab : Q → G)
    (hc : IsOneCycle (succMap φ lab)) (hQ : 2 ≤ Fintype.card Q) (q : Q) : lab q ≠ 1 := by
  intro h
  exact hc.ne_self hQ q (by simp [succMap, h])

/-- **`HamSpanLaw` passes from `S` to `S \ {1}`.** -/
theorem hamSpanLaw_sdiff_one [Fintype Q] {n : ℕ} (φ : G →* Q) (S : Set G)
    (hQ : 2 ≤ Fintype.card Q) (hHS : HamSpanLaw n φ S) : HamSpanLaw n φ (S \ {1}) := by
  intro y hy
  have hy' : ∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
      ∑ q, y q (lab q) = 0 := by
    intro lab hl hc
    refine hy lab (fun q => ?_) hc
    have hne := label_ne_one_of_isOneCycle φ lab hc hQ q
    rcases hl q with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, fun h' => hne (inv_eq_one.1 h')⟩
  obtain ⟨u, w, huw, hpot⟩ := hHS y hy'
  refine ⟨u, w, huw, fun q x hx => hpot q x ?_⟩
  rcases hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

end ExchangeHamSpanEdge

end CayleyPGroupTimesTwo
