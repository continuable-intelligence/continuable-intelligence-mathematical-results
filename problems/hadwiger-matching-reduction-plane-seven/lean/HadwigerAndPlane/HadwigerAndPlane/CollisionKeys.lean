import Mathlib

set_option autoImplicit false

/-!
# The key space and the accepted key measures of a query

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7, the key space `𝒦_n`, the query and its accepted measures and the
Fubini identity of the pruning step. Definitions and proofs are ours, from mathlib alone; the Lean
code of the claim is not used.

* `KeyTuple ι N`: one plus and one minus vector of `𝔽₂^N` at every paired slot `i : ι`
  (a slot is a position and a component); `k = 2 |ι|` vectors in all.
* `IsKey comp β q`: the prescribed paired diagonal bit `β i` at every slot, and every off-position
  plus/minus product within a component zero (Section 7); `keySpace` is `𝒦_n`.
* `card_keySpace_le`: `|𝒦_n| ≤ 2 ^ (k N)` (eq:key-space-size, Section 7).
* `acceptedMass`: the accepted key mass `α(q)` of a query whose unit and parameter draw `x` has law
  `μ` (Section 7); `sum_acceptedMass_le`: the accepted measure is a subprobability measure (Section
  7, Section 7).
* `collision_eq_sum_mul`: for independent sides, the probability that both are accepted with
  equal keys in `𝒦_n` is `∑_q α(q) β(q)`.
* `overlap_eq_card_mul`: with `ν_n` uniform and densities `d = |𝒦_n| α`, the overlap
  `∫ d_A d_B dν_n` is `|𝒦_n|` times that collision probability (Section 7).
* `zero_mem_keySpace`, `acceptedMass_hyps_witness`: fixed instances (regression guards, not
  evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

section KeySpace

variable {ι C : Type*} [Fintype ι] [DecidableEq ι]

/-- A key tuple: a plus vector (`true`) and a minus vector (`false`) of `𝔽₂^N` at every paired
slot. -/
abbrev KeyTuple (ι : Type*) (N : ℕ) := ι → Bool → Fin N → ZMod 2

/-- The conditions of `𝒦_n` (Section 7): the prescribed paired diagonal bit at every slot, and zero
off-position plus/minus products within a component. -/
def IsKey (comp : ι → C) (β : ι → ZMod 2) {N : ℕ} (q : KeyTuple ι N) : Prop :=
  (∀ i, q i true ⬝ᵥ q i false = β i) ∧
    ∀ i i', i ≠ i' → comp i = comp i' → q i true ⬝ᵥ q i' false = 0

/-- The key space `𝒦_n`. -/
noncomputable def keySpace (comp : ι → C) (β : ι → ZMod 2) (N : ℕ) : Finset (KeyTuple ι N) := by
  classical
  exact Finset.univ.filter (fun q => IsKey comp β q)

theorem mem_keySpace {comp : ι → C} {β : ι → ZMod 2} {N : ℕ} {q : KeyTuple ι N} :
    q ∈ keySpace comp β N ↔ IsKey comp β q := by
  classical
  simp [keySpace]

/-- eq:key-space-size (Section 7): `|𝒦_n| ≤ 2 ^ (k N)` with `k = 2 |ι|`. -/
theorem card_keySpace_le (comp : ι → C) (β : ι → ZMod 2) (N : ℕ) :
    (keySpace comp β N).card ≤ 2 ^ (2 * Fintype.card ι * N) := by
  classical
  refine (Finset.card_le_univ _).trans (le_of_eq ?_)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

/-- With all prescribed bits zero, the zero tuple is a key (regression guard, not evidence). -/
theorem zero_mem_keySpace (comp : ι → C) (N : ℕ) :
    (0 : KeyTuple ι N) ∈ keySpace comp (fun _ => 0) N := by
  rw [mem_keySpace]
  exact ⟨fun _ => by simp, fun _ _ _ _ => by simp⟩

end KeySpace

section Query

variable {X Y K : Type*} [Fintype X] [Fintype Y] [DecidableEq K]

open Classical in
/-- The accepted key mass `α(q)` of a query: `x` is the unit together with its fresh parameter draw,
with law `μ` (Section 7); `acc` collects all acceptance conditions; `key x` is the key tuple
evaluated at `x`. -/
noncomputable def acceptedMass (μ : X → ℝ) (acc : X → Prop) (key : X → K) (q : K) : ℝ :=
  ∑ x, if acc x ∧ key x = q then μ x else 0

open Classical in
/-- The accepted measure is a subprobability measure (Section 7, Section 7): its mass on any key set
`S` (in particular `𝒦_n`) is at most one. -/
theorem sum_acceptedMass_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (acc : X → Prop) (key : X → K) (S : Finset K) :
    ∑ q ∈ S, acceptedMass μ acc key q ≤ 1 := by
  unfold acceptedMass
  rw [Finset.sum_comm, ← hμ1]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases ha : acc x
  · simp only [ha, true_and]
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hμ x
  · simp [ha, hμ x]

open Classical in
/-- For independent sides `x ~ μ`, `y ~ μ'`, the probability that both are accepted with
equal keys in `S` is `∑_{q ∈ S} α(q) β(q)`. -/
theorem collision_eq_sum_mul (μ : X → ℝ) (μ' : Y → ℝ) (acc : X → Prop) (acc' : Y → Prop)
    (key : X → K) (key' : Y → K) (S : Finset K) :
    ∑ x, ∑ y, (if acc x ∧ acc' y ∧ key x = key' y ∧ key x ∈ S then μ x * μ' y else 0) =
      ∑ q ∈ S, acceptedMass μ acc key q * acceptedMass μ' acc' key' q := by
  unfold acceptedMass
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases ha : acc x
  · by_cases hb : acc' y
    · by_cases he : key x = key' y
      · simp only [ha, hb, he, true_and, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      · simp only [ha, hb, he, true_and, false_and, if_false, ite_mul, zero_mul, mul_ite,
          mul_zero]
        rw [eq_comm]
        apply Finset.sum_eq_zero
        intro q _
        split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.trans h1.symm) he
    · simp [ha, hb]
  · simp [ha]

omit [DecidableEq K] in
/-- The overlap identity (Section 7): with `ν_n` uniform on `S` and the densities `d_A = |S| α`,
`d_B = |S| β`, `∫ d_A d_B dν_n = |S| ∑_q α(q) β(q)`. No hypothesis on `S`. -/
theorem overlap_eq_card_mul (S : Finset K) (α β : K → ℝ) :
    ∑ q ∈ S, (1 / (S.card : ℝ)) * ((S.card : ℝ) * α q) * ((S.card : ℝ) * β q) =
      (S.card : ℝ) * ∑ q ∈ S, α q * β q := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hc : (S.card : ℝ) = 0
  · simp [hc]
  · field_simp

omit [DecidableEq K] in
/-- The density integrates to the accepted mass: `∫ d_A dν_n = ∑_q α(q)` (Section 7). -/
theorem integral_density_eq (S : Finset K) (α : K → ℝ) (hS : S.Nonempty) :
    ∑ q ∈ S, (1 / (S.card : ℝ)) * ((S.card : ℝ) * α q) = ∑ q ∈ S, α q := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  refine Finset.sum_congr rfl fun q _ => ?_
  field_simp

/-- The hypotheses of `sum_acceptedMass_le` hold for the point law on `Unit` (regression guard,
not evidence). -/
theorem acceptedMass_hyps_witness :
    (∀ x : Unit, (0 : ℝ) ≤ (fun _ => 1) x) ∧ ∑ x : Unit, (fun _ => (1 : ℝ)) x = 1 :=
  ⟨fun _ => zero_le_one, by simp⟩

end Query

end HadwigerAndPlane
