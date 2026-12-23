import CayleyPGroupTimesTwo.ExchangeTranslation

set_option autoImplicit false

/-!
# Linear functionals on the edge identity of a joint family (step on `r ≥ 2`)

Step on `r ≥ 2`, the dual form. A
functional on pairs `(q, label)` is a map `y: Q → G → R` into a commutative ring; its value on a
labelling `λ` is `Σ_q y q (λ q)`.

* **`jointCover_functional`** (the functional law (Y)): for the data of `jointCover_count` (a
  target `κ`, switched labellings `switchLabel (U i) (κi i) ℓ`, coefficients with (h1), (h0),
  (h0y), net multiplicity `M`), every functional vanishing on `ℓ` and on every switched labelling
  of the family has `M · y(κ) = 0`.
* `functional_eq_zero_of_jointCover`: over `ZMod p` with `p ∤ M`, `y(κ) = 0`.
* **`not_jointCoverAt_of_functional`** (obstruction certificate over `ZMod p`, Farkas form): a
  functional vanishing on `ℓ` and on every one-cycle switched labelling with labels in
  `S ∪ S⁻¹`, and nonzero on every labelling of voltage `≠ 1`, refutes `JointCoverAt` at `ℓ`.

The law holds over every commutative ring `R`. certificate of the alternative over `F_p` is in
`ExchangeFredholm.lean`.

Uniform in the groups, the families, the coefficients and the ring; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeFunctional

variable {G Q : Type} [Group G] [Group Q]

omit [Group G] [Group Q] in
/-- **The functional law (Y).** A functional vanishing on `ℓ` and on the switched labellings of a
joint family vanishes on `M` times the target. -/
theorem jointCover_functional {ι R : Type} [Fintype Q] [Finite G] [DecidableEq G]
    [DecidableEq Q] [CommRing R] (ℓ κ : Q → G) (I : Finset ι) (U O : ι → Finset Q)
    (κi : ι → Q → G) (c : ι → ℤ) (M : ℤ)
    (hagree : ∀ i ∈ I, ∀ q, q ∉ O i → κi i q = κ q)
    (h1 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∉ O i then c i else 0) = M)
    (h0 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i then c i else 0) = 0)
    (h0y : ∀ q y, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i ∧ κi i q = y then c i else 0) = 0)
    (y : Q → G → R) (hℓ : ∑ q, y q (ℓ q) = 0)
    (hsw : ∀ i ∈ I, ∑ q, y q (switchLabel (U i) (κi i) ℓ q) = 0) :
    (M : R) * ∑ q, y q (κ q) = 0 := by
  have : Fintype G := Fintype.ofFinite G
  have hE := jointCover_edge ℓ κ I U O κi c M hagree h1 h0 h0y
  have key : ∀ q, (M : R) * y q (κ q) = ∑ o ∈ Finset.insertNone I,
      (jointCoef I c M o : R) * y q (jointLab ℓ U κi o q) := by
    intro q
    calc (M : R) * y q (κ q) = ∑ x, ((if κ q = x then M else 0 : ℤ) : R) * y q x := by
          simp
      _ = ∑ x, ∑ o ∈ Finset.insertNone I,
            ((if jointLab ℓ U κi o q = x then jointCoef I c M o else 0 : ℤ) : R) * y q x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← hE q x]
          push_cast
          rw [Finset.sum_mul]
      _ = ∑ o ∈ Finset.insertNone I, ∑ x,
            ((if jointLab ℓ U κi o q = x then jointCoef I c M o else 0 : ℤ) : R) * y q x :=
          Finset.sum_comm
      _ = ∑ o ∈ Finset.insertNone I, (jointCoef I c M o : R) * y q (jointLab ℓ U κi o q) := by
          refine Finset.sum_congr rfl (fun o _ => ?_)
          simp
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun q _ => key q), Finset.sum_comm,
    Finset.sum_insertNone]
  simp only [jointCoef, jointLab, Option.elim, ← Finset.mul_sum, hℓ, mul_zero, zero_add]
  exact Finset.sum_eq_zero (fun i hi => by rw [hsw i hi, mul_zero])

omit [Group G] [Group Q] in
/-- Over `ZMod p` with `p ∤ M`, the functional vanishes on the target. -/
theorem functional_eq_zero_of_jointCover {ι : Type} [Fintype Q] [Finite G] [DecidableEq G]
    [DecidableEq Q] (p : ℕ) [Fact p.Prime] (ℓ κ : Q → G) (I : Finset ι) (U O : ι → Finset Q)
    (κi : ι → Q → G) (c : ι → ℤ) (M : ℤ)
    (hagree : ∀ i ∈ I, ∀ q, q ∉ O i → κi i q = κ q)
    (h1 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∉ O i then c i else 0) = M)
    (h0 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i then c i else 0) = 0)
    (h0y : ∀ q y, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i ∧ κi i q = y then c i else 0) = 0)
    (hM : ¬ (p : ℤ) ∣ M) (y : Q → G → ZMod p) (hℓ : ∑ q, y q (ℓ q) = 0)
    (hsw : ∀ i ∈ I, ∑ q, y q (switchLabel (U i) (κi i) ℓ q) = 0) :
    ∑ q, y q (κ q) = 0 := by
  have h := jointCover_functional ℓ κ I U O κi c M hagree h1 h0 h0y y hℓ hsw
  have hM' : (M : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_eq_zero.1 h).resolve_left hM'

/-- **Obstruction certificate over `ZMod p` (Farkas form).** A functional vanishing on `ℓ` and on
every one-cycle switched labelling with labels in `S ∪ S⁻¹`, and nonzero on every labelling of
voltage `≠ 1`, refutes `JointCoverAt` at `ℓ`. -/
theorem not_jointCoverAt_of_functional [Fintype Q] [Finite G] [DecidableEq Q] [DecidableEq G]
    (φ : G →* Q) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) [Fact (Nat.card φ.ker).Prime]
    (y : Q → G → ZMod (Nat.card φ.ker)) (hℓ : ∑ q, y q (ℓ q) = 0)
    (hgen : ∀ (U : Finset Q) (κ' : Q → G), (∀ q, κ' q ∈ S ∨ (κ' q)⁻¹ ∈ S) →
      IsOneCycle (succMap φ (switchLabel U κ' ℓ)) → ∑ q, y q (switchLabel U κ' ℓ q) = 0)
    (hne : ∀ κ : Q → G, factorVolt φ s hs hker κ ≠ 1 → ∑ q, y q (κ q) ≠ 0) :
    ¬ JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ := by
  rintro ⟨κ, hκ, ι, I, U, O, κi, c, M, hlab, hagree, hcyc, h1, h0, h0y, hM⟩
  exact hne κ hκ (functional_eq_zero_of_jointCover (Nat.card φ.ker) ℓ κ I U O κi c M hagree h1
    h0 h0y hM y hℓ (fun i hi => hgen (U i) (κi i) (hlab i hi) (hcyc i hi)))

end ExchangeFunctional

end CayleyPGroupTimesTwo
