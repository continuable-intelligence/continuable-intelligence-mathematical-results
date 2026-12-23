import CayleyPGroupTimesTwo.ExchangeFredholm
import CayleyPGroupTimesTwo.ExchangeBaseRef

set_option autoImplicit false

/-!
# The Hamiltonian span law: a value-free certificate of the dual form

Step on `r ≥ 2`. A functional
`y: Q → G → ZMod p` is a *potential* on the labels `S ∪ S⁻¹` when `y q x = u q + w (q φ x)` there,
with `Σ u + Σ w = 0`; a potential vanishes on every labelling whose successor map is a bijection
(`sum_potential_of_bijective`).

* **`HamSpanLaw`** at `(φ, S)`: every functional vanishing on all one-cycle labellings with
  labels in `S ∪ S⁻¹` is a potential on those labels. It is a statement on the quotient Cayley
  digraph alone; no voltage enters.
* **`jointCoverAt_of_hamSpan`**: and a bijective labelling `κ` with labels in `S ∪ S⁻¹` and
  `V(κ) ≠ 1` give `JointCoverAt` at every one-cycle `ℓ` (through `jointCoverAt_of_annihilator`).
* **`jointCoverAt_of_hamSpan_gen`**: the labelling `κ` is supplied by the base-label law
  (`exists_factorVolt_ne_of_label`) when `S` generates `G` and `|ker φ|` is an odd prime; so
  alone gives `JointCoverAt`.

Uniform in the groups, the labellings and the functionals; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeHamSpan

variable {G Q : Type} [Group G] [Group Q]

/-- **The span law**: functionals vanishing on the one-cycle labellings are potentials on the
labels. -/
def HamSpanLaw [Fintype Q] (n : ℕ) (φ : G →* Q) (S : Set G) : Prop :=
  ∀ y : Q → G → ZMod n,
    (∀ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) → IsOneCycle (succMap φ lab) →
      ∑ q, y q (lab q) = 0) →
    ∃ u w : Q → ZMod n, ∑ q, u q + ∑ q, w q = 0 ∧
      ∀ q x, (x ∈ S ∨ x⁻¹ ∈ S) → y q x = u q + w (q * φ x)

/-- A potential vanishes on a labelling with bijective successor map. -/
theorem sum_potential_of_bijective [Fintype Q] {R : Type} [CommRing R] (φ : G →* Q)
    (κ : Q → G) (hκ : Function.Bijective (succMap φ κ)) (u w : Q → R)
    (huw : ∑ q, u q + ∑ q, w q = 0) :
    ∑ q, (u q + w (q * φ (κ q))) = 0 := by
  rw [Finset.sum_add_distrib]
  have h : ∑ q, w (q * φ (κ q)) = ∑ q, w q :=
    Equiv.sum_comp (Equiv.ofBijective _ hκ) w
  rw [h, huw]

/-- **`HamSpanLaw` gives `JointCoverAt`** with a bijective target of voltage `≠ 1`. -/
theorem jointCoverAt_of_hamSpan [Fintype Q] [Finite G] [DecidableEq Q] [DecidableEq G]
    (φ : G →* Q) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ)) (κ : Q → G)
    (hκS : ∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S) (hκb : Function.Bijective (succMap φ κ))
    (hκ : factorVolt φ s hs hker κ ≠ 1) (hHS : HamSpanLaw (Nat.card φ.ker) φ S) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  refine jointCoverAt_of_annihilator φ S s hs hker hp ℓ hℓ hcyc κ hκ (fun y hy => ?_)
  obtain ⟨u, w, huw, hpot⟩ := hHS y hy
  rw [Finset.sum_congr rfl (fun q _ => hpot q (κ q) (hκS q))]
  exact sum_potential_of_bijective φ κ hκb u w huw

/-- **`HamSpanLaw` alone gives `JointCoverAt`**: the target is supplied by the base-label law. -/
theorem jointCoverAt_of_hamSpan_gen [Fintype Q] [Finite G] [DecidableEq Q] [DecidableEq G]
    (φ : G →* Q) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime)
    (hodd : Odd (Nat.card φ.ker)) (hgen : Subgroup.closure S = ⊤) (t : G) (ht : t ∈ S)
    (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ))
    (hHS : HamSpanLaw (Nat.card φ.ker) φ S) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  obtain ⟨κ, hκT, hκb, hκ⟩ := exists_factorVolt_ne_of_label φ s hs hker hodd hp.one_lt
    {x | x ∈ S ∨ x⁻¹ ∈ S} (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inr (by rwa [inv_inv])
      · exact Or.inl hx)
    (eq_top_iff.2 (hgen ▸ Subgroup.closure_mono (fun x hx => Or.inl hx))) t (Or.inl ht) 1
  exact jointCoverAt_of_hamSpan φ S s hs hker hp ℓ hℓ hcyc κ hκT hκb hκ hHS

end ExchangeHamSpan

end CayleyPGroupTimesTwo
