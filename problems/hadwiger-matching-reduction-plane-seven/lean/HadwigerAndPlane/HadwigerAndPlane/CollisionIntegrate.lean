import Mathlib
import HadwigerAndPlane.CollisionLedger

set_option autoImplicit false

/-!
# Integration of the cell agreement into the four-hole probability

Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `retainedColl`: the retained accepted key collision probability `collR`, averaged over the
  parameter pairs; `fourHoleProb`: the four-hole probability `P~` under `σ̃²`.
* `sum_fiber_pair`: a double sum split by the cells of the two sides.
* `retained_agree_le`: at one parameter pair, an agreement at least `ρ` on every retained cell
  pair gives an agreement mass at least `ρ` times the retained collision mass.
* `retained_integrate`: with the containment of the successful query event in the four-hole event
  (Section 7), `ρ collR ≤ P~`.
* `collision_assembly_integrated`: `collision_assembly` with its hypothesis `hPt` replaced by
  the agreement on retained cell pairs at `ρ = 2 ^ (-.02 N)` and the containment.
* `retained_integrate_hyps_witness`: a fixed instance (regression guard, not evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

section Integrate

variable {P ΩA ΩB RA RB : Type*} [Fintype P] [Fintype ΩA] [Fintype ΩB] [DecidableEq RA]
  [DecidableEq RB]

/-- The retained accepted key collision probability (Section 7, 172-179): parameter pairs `p` with
law `π`, orientations with the leaf laws `σA`, `σB`, record cells `cA p`, `cB p`, and `col p c d`
when both cells are retained with equal keys in `𝒦_n`. -/
noncomputable def retainedColl (π : P → ℝ) (σA : ΩA → ℝ) (σB : ΩB → ℝ) (cA : P → ΩA → RA)
    (cB : P → ΩB → RB) (col : P → RA → RB → Prop) [∀ p c d, Decidable (col p c d)] : ℝ :=
  ∑ p, π p * ∑ x, ∑ y, if col p (cA p x) (cB p y) then σA x * σB y else 0

omit [DecidableEq RA] [DecidableEq RB] in
/-- The four-hole probability `P~` under `σ̃²`. -/
noncomputable def fourHoleProb (σA : ΩA → ℝ) (σB : ΩB → ℝ) (holes : ΩA → ΩB → Prop)
    [∀ x y, Decidable (holes x y)] : ℝ :=
  ∑ x, ∑ y, if holes x y then σA x * σB y else 0

omit [Fintype P] in
/-- A double sum split by the cells `gA`, `gB` of the two sides. -/
theorem sum_fiber_pair [Fintype RA] [Fintype RB] (gA : ΩA → RA) (gB : ΩB → RB) (f : ΩA → ΩB → ℝ) :
    ∑ x, ∑ y, f x y =
      ∑ c, ∑ d, ∑ x ∈ univ.filter (fun x => gA x = c),
        ∑ y ∈ univ.filter (fun y => gB y = d), f x y := by
  rw [← Finset.sum_fiberwise univ gA]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset RB)) (t := univ.filter (fun x => gA x = c))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Finset.sum_fiberwise univ gB (f x)).symm

omit [Fintype P] in
/-- Section 7 at one parameter pair: an agreement at least `ρ` on every retained cell pair gives an
agreement mass at least `ρ` times the retained collision mass. -/
theorem retained_agree_le [Finite RA] [Finite RB] (σA : ΩA → ℝ) (σB : ΩB → ℝ) (gA : ΩA → RA)
    (gB : ΩB → RB)
    (col : RA → RB → Prop) [∀ c d, Decidable (col c d)] (agree : ΩA → ΩB → Prop)
    [∀ x y, Decidable (agree x y)] (ρ : ℝ)
    (hcell : ∀ c d, col c d → ρ * ∑ x ∈ univ.filter (fun x => gA x = c),
        ∑ y ∈ univ.filter (fun y => gB y = d), σA x * σB y ≤
      ∑ x ∈ univ.filter (fun x => gA x = c), ∑ y ∈ univ.filter (fun y => gB y = d),
        if agree x y then σA x * σB y else 0) :
    ρ * ∑ x, ∑ y, (if col (gA x) (gB y) then σA x * σB y else 0) ≤
      ∑ x, ∑ y, if col (gA x) (gB y) ∧ agree x y then σA x * σB y else 0 := by
  let := Fintype.ofFinite RA
  let := Fintype.ofFinite RB
  rw [sum_fiber_pair gA gB, sum_fiber_pair gA gB, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have e1 : ∑ x ∈ univ.filter (fun x => gA x = c), ∑ y ∈ univ.filter (fun y => gB y = d),
      (if col (gA x) (gB y) then σA x * σB y else 0) =
      if col c d then ∑ x ∈ univ.filter (fun x => gA x = c),
        ∑ y ∈ univ.filter (fun y => gB y = d), σA x * σB y else 0 := by
    split_ifs with h
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2, if_pos h]
    · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2, if_neg h]
  have e2 : ∑ x ∈ univ.filter (fun x => gA x = c), ∑ y ∈ univ.filter (fun y => gB y = d),
      (if col (gA x) (gB y) ∧ agree x y then σA x * σB y else 0) =
      if col c d then ∑ x ∈ univ.filter (fun x => gA x = c),
        ∑ y ∈ univ.filter (fun y => gB y = d), (if agree x y then σA x * σB y else 0)
      else 0 := by
    split_ifs with h
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
      simp only [h, true_and]
    · refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
      simp only [h, false_and, if_false]
  rw [e1, e2]
  split_ifs with h
  · exact hcell c d h
  · simp

/-- Section 7: the agreement at least `ρ` on every retained cell pair, integrated over the parameter
pairs and the cells, with the containment of the successful query event in the four-hole event
(Section 7), gives `ρ collR ≤ P~`. -/
theorem retained_integrate [Finite RA] [Finite RB] (π : P → ℝ) (σA : ΩA → ℝ) (σB : ΩB → ℝ)
    (cA : P → ΩA → RA)
    (cB : P → ΩB → RB) (col : P → RA → RB → Prop) [∀ p c d, Decidable (col p c d)]
    (agree : P → ΩA → ΩB → Prop) [∀ p x y, Decidable (agree p x y)]
    (holes : ΩA → ΩB → Prop) [∀ x y, Decidable (holes x y)] (ρ : ℝ)
    (hπ : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1) (hσA : ∀ x, 0 ≤ σA x) (hσB : ∀ y, 0 ≤ σB y)
    (hcell : ∀ p c d, col p c d → ρ * ∑ x ∈ univ.filter (fun x => cA p x = c),
        ∑ y ∈ univ.filter (fun y => cB p y = d), σA x * σB y ≤
      ∑ x ∈ univ.filter (fun x => cA p x = c), ∑ y ∈ univ.filter (fun y => cB p y = d),
        if agree p x y then σA x * σB y else 0)
    (hsucc : ∀ p x y, col p (cA p x) (cB p y) → agree p x y → holes x y) :
    ρ * retainedColl π σA σB cA cB col ≤ fourHoleProb σA σB holes := by
  unfold retainedColl fourHoleProb
  calc ρ * ∑ p, π p * ∑ x, ∑ y, (if col p (cA p x) (cB p y) then σA x * σB y else 0)
      = ∑ p, π p * (ρ * ∑ x, ∑ y, if col p (cA p x) (cB p y) then σA x * σB y else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ ≤ ∑ p, π p * ∑ x, ∑ y,
          (if col p (cA p x) (cB p y) ∧ agree p x y then σA x * σB y else 0) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (retained_agree_le σA σB (cA p) (cB p) (col p) (agree p) ρ (hcell p)) (hπ p)
    _ ≤ ∑ p, π p * ∑ x, ∑ y, (if holes x y then σA x * σB y else 0) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hπ p)
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hsucc p x y h1.1 h1.2) h2
        · exact mul_nonneg (hσA x) (hσB y)
        · exact le_rfl
    _ = ∑ x, ∑ y, (if holes x y then σA x * σB y else 0) := by
        rw [← Finset.sum_mul, hπ1, one_mul]

/-- `collision_assembly` with its hypothesis `hPt` replaced by the agreement `2 ^ (-.02 N)` on every
retained cell pair (Section 7) and the containment of the successful query event in the four-hole
event (Section 7). -/
theorem collision_assembly_integrated [Finite RA] [Finite RB] {kmax k N Kc B e1 e2 coll P' : ℝ}
    (π : P → ℝ)
    (σA : ΩA → ℝ) (σB : ΩB → ℝ) (cA : P → ΩA → RA) (cB : P → ΩB → RB)
    (col : P → RA → RB → Prop) [∀ p c d, Decidable (col p c d)]
    (agree : P → ΩA → ΩB → Prop) [∀ p x y, Decidable (agree p x y)]
    (holes : ΩA → ΩB → Prop) [∀ x y, Decidable (holes x y)] (hk : k ≤ kmax)
    (hN : 0 ≤ N) (hK0 : 0 < Kc) (hK : Kc ≤ 2 ^ (k * N)) (hB : 1 ≤ B) (he2 : 0 ≤ e2)
    (hcoll : 2 ^ (-e2) / (B * Kc) ≤ coll)
    (hR : coll - 2 ^ (-(N / 200)) / Kc ≤ retainedColl π σA σB cA cB col)
    (hprune : B * 2 ^ (e2 + 1) ≤ 2 ^ (N / 200))
    (hπ : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1) (hσA : ∀ x, 0 ≤ σA x) (hσB : ∀ y, 0 ≤ σB y)
    (hcell : ∀ p c d, col p c d → 2 ^ (-(2 / 100) * N) *
        ∑ x ∈ univ.filter (fun x => cA p x = c), ∑ y ∈ univ.filter (fun y => cB p y = d),
          σA x * σB y ≤
      ∑ x ∈ univ.filter (fun x => cA p x = c), ∑ y ∈ univ.filter (fun y => cB p y = d),
        if agree p x y then σA x * σB y else 0)
    (hsucc : ∀ p x y, col p (cA p x) (cB p y) → agree p x y → holes x y)
    (hP : 2 ^ (-(2 * e1)) * fourHoleProb σA σB holes ≤ P') :
    2 ^ (-((kmax + 3 / 100) * N + (2 * e1 + e2 + 1))) ≤ P' :=
  collision_assembly hk hN hK0 hK hB he2 hcoll hR hprune
    (retained_integrate π σA σB cA cB col agree holes _ hπ hπ1 hσA hσB hcell hsucc) hP

end Integrate

/-- The hypotheses of `retained_integrate` at `ρ = 2 ^ (-.02 N)` hold on `Unit` with `N = 0`,
`π = σA = σB = 1`, identity cell maps and `col`, `agree`, `holes` always true (regression
guard, not evidence). -/
theorem retained_integrate_hyps_witness :
    (∑ _p : Unit, (1 : ℝ)) = 1 ∧
      (∀ (p c d : Unit), True → (2 : ℝ) ^ (-(2 / 100) * (0 : ℝ)) *
          ∑ _x ∈ univ.filter (fun x : Unit => (fun _ z => z) p x = c),
            ∑ _y ∈ univ.filter (fun y : Unit => (fun _ z => z) p y = d), (1 : ℝ) * 1 ≤
        ∑ _x ∈ univ.filter (fun x : Unit => (fun _ z => z) p x = c),
          ∑ _y ∈ univ.filter (fun y : Unit => (fun _ z => z) p y = d),
            if True then (1 : ℝ) * 1 else 0) ∧
      ∀ (_p _x _y : Unit), True → True → True := by
  refine ⟨by simp, fun p c d _ => ?_, fun _ _ _ _ _ => trivial⟩
  simp

end HadwigerAndPlane
