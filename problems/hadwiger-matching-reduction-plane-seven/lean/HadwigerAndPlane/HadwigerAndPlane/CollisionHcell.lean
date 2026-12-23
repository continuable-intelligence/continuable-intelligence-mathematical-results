import Mathlib
import HadwigerAndPlane.CollisionCharacters
import HadwigerAndPlane.CollisionSplit
import HadwigerAndPlane.CollisionBilinear
import HadwigerAndPlane.CollisionIntegrate

set_option autoImplicit false

/-!
# Agreement on a retained cell pair from the character dichotomy

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7, testing the remaining scalar Gram entries. Definitions and
proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `testedEntry`: the tested cross entry `uA x (α i) ⬝ vB y (β i) + τ i` (actual plus target).
* `CharDichotomy`: the source's case split for one character `S` (Section 7): identically zero phase
  on the cell pair (zero quotient), or a rank factorization `coeffMat = ∑_j p_j ⊗ q_j + E_A + E_B`
  with frozen parts constant on the cells and the hypotheses of `cellLaw_le` for the concatenated
  images.
* `cell_hcell_of_bilinear`: the dichotomy for every character gives agreement mass at least
  `2 ^ (-.02 n)` times the cell pair mass (Section 7).
* `hcell_of_bilinear`: the hypothesis `hcell` of `collision_assembly_integrated`.
* `collision_assembly_of_bilinear`: `collision_assembly_integrated` with `hcell` replaced.
* `cell_hcell_of_bilinear_hyps_witness`, `charDichotomy_split_witness`,
  `hcell_of_bilinear_hyps_witness`: fixed instances (regression guards, not evidence).

No `decide`, no `fin_cases`, no `omega` (0 of each in this file).
-/

namespace HadwigerAndPlane

open Finset

section Hcell

variable {IA IB : Type*} [Fintype IA] [Fintype IB] [DecidableEq IA] [DecidableEq IB]

/-- The tested cross entry `i`: actual pairing `uA x (α i) ⬝ vB y (β i)` plus the target bit. -/
def testedEntry {ι XA XB : Type*} {n : ℕ} (α : ι → IA) (β : ι → IB) (τ : ι → ZMod 2)
    (uA : XA → IA → Fin n → ZMod 2) (vB : XB → IB → Fin n → ZMod 2) (i : ι) (x : XA)
    (y : XB) : ZMod 2 :=
  uA x (α i) ⬝ᵥ vB y (β i) + τ i

/-- Section 7: the character `S` has identically zero phase on `cA × cB`, or its coefficient matrix
splits as `∑_j p_j ⊗ q_j + E_A + E_B` (`t ≥ 1`) with frozen parts constant on the cells and the
hypotheses of `cellLaw_le` for the concatenated images on both sides. -/
def CharDichotomy {ι XA XB : Type*} [DecidableEq XA] [DecidableEq XB] {n : ℕ} (kmax : ℝ)
    (σA : XA → ℝ) (σB : XB → ℝ) (cA : Finset XA) (cB : Finset XB) (α : ι → IA) (β : ι → IB)
    (τ : ι → ZMod 2) (uA : XA → IA → Fin n → ZMod 2) (vB : XB → IB → Fin n → ZMod 2)
    (S : Finset ι) : Prop :=
  (∀ x ∈ cA, ∀ y ∈ cB, ∑ i ∈ S, testedEntry α β τ uA vB i x y = 0) ∨
  ∃ t : ℕ, 1 ≤ t ∧ ∃ (p : Fin t → IA → ZMod 2) (q : Fin t → IB → ZMod 2)
    (EA EB : IA → IB → ZMod 2) (fA : IB → Fin n → ZMod 2) (fB : IA → Fin n → ZMod 2)
    (SA : Finset XA) (SB : Finset XB) (EvA : (Fin (t * n) → ZMod 2) → Finset XA)
    (EvB : (Fin (t * n) → ZMod 2) → Finset XB) (kA kB : ℝ),
    (∀ a b, coeffMat α β S a b = ∑ j, p j a * q j b + EA a b + EB a b) ∧
    (∀ x ∈ cA, ∀ b, ∑ a, EA a b • uA x a = fA b) ∧
    (∀ y ∈ cB, ∀ a, ∑ b, EB a b • vB y b = fB a) ∧
    kA ≤ kmax ∧ kB ≤ kmax ∧ 0 < ∑ x ∈ SA, σA x ∧ 0 < ∑ y ∈ SB, σB y ∧
    (∀ v, cA.filter (fun x => concatImg p uA x = v) ⊆ SA ∩ EvA v) ∧
    (∀ v, cB.filter (fun y => concatImg q vB y = v) ⊆ SB ∩ EvB v) ∧
    (∀ v, ∑ x ∈ SA ∩ EvA v, σA x ≤
      2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (kA + t) * n) * ∑ x ∈ SA, σA x) ∧
    (∀ v, ∑ y ∈ SB ∩ EvB v, σB y ≤
      2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (kB + t) * n) * ∑ y ∈ SB, σB y) ∧
    2 ^ (-((kA + 1 / 100) * n)) * ∑ x ∈ SA, σA x ≤ ∑ x ∈ cA, σA x ∧
    2 ^ (-((kB + 1 / 100) * n)) * ∑ y ∈ SB, σB y ≤ ∑ y ∈ cB, σB y

/-- Section 7: with `s ≤ n / 100` tested entries, `n ≥ 100`, and the dichotomy for every character,
the agreement mass on `cA × cB` is at least `2 ^ (-.02 n)` times the cell pair mass. -/
theorem cell_hcell_of_bilinear {ι XA XB : Type*} [Fintype ι] [DecidableEq XA] [DecidableEq XB]
    {n : ℕ} {kmax : ℝ} (hkmax : 1 ≤ kmax) (σA : XA → ℝ) (σB : XB → ℝ) (hσA : ∀ x, 0 ≤ σA x)
    (hσB : ∀ y, 0 ≤ σB y) (cA : Finset XA) (cB : Finset XB) (α : ι → IA) (β : ι → IB)
    (τ : ι → ZMod 2) (uA : XA → IA → Fin n → ZMod 2) (vB : XB → IB → Fin n → ZMod 2)
    (hs : (Fintype.card ι : ℝ) ≤ (n : ℝ) / 100) (hn : 100 ≤ (n : ℝ))
    (hχ : ∀ S : Finset ι, CharDichotomy kmax σA σB cA cB α β τ uA vB S) :
    (2 : ℝ) ^ (-(2 / 100) * (n : ℝ)) * ∑ x ∈ cA, ∑ y ∈ cB, σA x * σB y ≤
      ∑ x ∈ cA, ∑ y ∈ cB,
        if ∀ i, testedEntry α β τ uA vB i x y = 0 then σA x * σB y else 0 := by
  refine cell_agree_lower cA cB (fun x y => σA x * σB y)
    (fun x y => mul_nonneg (hσA x) (hσB y)) (fun i x y => testedEntry α β τ uA vB i x y) hs hn ?_
  intro S
  rcases hχ S with h0 | ⟨t, ht, p, q, EA, EB, fA, fB, SA, SB, EvA, EvB, kA, kB, hC, hEA, hEB,
    hkA, hkB, hSA, hSB, hEvA, hEvB, hfinA, hfinB, hcellA, hcellB⟩
  · exact Or.inl h0
  · right
    have hsplit : ∀ x ∈ cA, ∀ y ∈ cB, ∑ i ∈ S, testedEntry α β τ uA vB i x y =
        concatImg p uA x ⬝ᵥ concatImg q vB y + (∑ a, uA x a ⬝ᵥ fB a) +
          (∑ b, fA b ⬝ᵥ vB y b) + ∑ i ∈ S, τ i := by
      intro x hx y hy
      unfold testedEntry
      rw [character_phase_eq α β τ S (uA x) (vB y),
        bilinear_phase_split uA vB (coeffMat α β S) p q EA EB hC cA cB fA fB hEA hEB x hx y hy]
    exact character_mean_le_of_split t n ht σA σB hσA hσB SA cA SB cB (concatImg p uA)
      (concatImg q vB) EvA EvB hkmax hkA hkB hSA hSB hEvA hEvB hfinA hfinB hcellA hcellB
      (fun x y => ∑ i ∈ S, testedEntry α β τ uA vB i x y) (fun x => ∑ a, uA x a ⬝ᵥ fB a)
      (fun y => ∑ b, fA b ⬝ᵥ vB y b) (∑ i ∈ S, τ i) hsplit

variable {P ΩA ΩB RA RB : Type*} [Fintype ΩA] [Fintype ΩB] [DecidableEq ΩA] [DecidableEq ΩB]
  [DecidableEq RA] [DecidableEq RB]

/-- The character dichotomy on every retained cell pair, with the agreement event equal to the event
that every tested entry vanishes, gives the hypothesis `hcell` of `collision_assembly_integrated` at
`N = n`. -/
theorem hcell_of_bilinear {ι : P → RA → RB → Type*} [∀ p c d, Fintype (ι p c d)] {n : ℕ}
    {kmax : ℝ} (hkmax : 1 ≤ kmax) (σA : ΩA → ℝ) (σB : ΩB → ℝ) (hσA : ∀ x, 0 ≤ σA x)
    (hσB : ∀ y, 0 ≤ σB y) (cA : P → ΩA → RA) (cB : P → ΩB → RB) (col : P → RA → RB → Prop)
    (agree : P → ΩA → ΩB → Prop) [∀ p x y, Decidable (agree p x y)]
    (α : ∀ p c d, ι p c d → IA) (β : ∀ p c d, ι p c d → IB) (τ : ∀ p c d, ι p c d → ZMod 2)
    (uA : ΩA → IA → Fin n → ZMod 2) (vB : ΩB → IB → Fin n → ZMod 2)
    (hs : ∀ p c d, col p c d → (Fintype.card (ι p c d) : ℝ) ≤ (n : ℝ) / 100)
    (hn : 100 ≤ (n : ℝ))
    (hχ : ∀ p c d, col p c d → ∀ S, CharDichotomy kmax σA σB (univ.filter fun x => cA p x = c)
      (univ.filter fun y => cB p y = d) (α p c d) (β p c d) (τ p c d) uA vB S)
    (hagree : ∀ p c d, col p c d → ∀ x, cA p x = c → ∀ y, cB p y = d →
      (agree p x y ↔ ∀ i, testedEntry (α p c d) (β p c d) (τ p c d) uA vB i x y = 0)) :
    ∀ p c d, col p c d → (2 : ℝ) ^ (-(2 / 100) * (n : ℝ)) *
        ∑ x ∈ univ.filter (fun x => cA p x = c), ∑ y ∈ univ.filter (fun y => cB p y = d),
          σA x * σB y ≤
      ∑ x ∈ univ.filter (fun x => cA p x = c), ∑ y ∈ univ.filter (fun y => cB p y = d),
        if agree p x y then σA x * σB y else 0 := by
  intro p c d hcol
  refine (cell_hcell_of_bilinear hkmax σA σB hσA hσB (univ.filter fun x => cA p x = c)
    (univ.filter fun y => cB p y = d) (α p c d) (β p c d) (τ p c d) uA vB (hs p c d hcol) hn
    (hχ p c d hcol)).trans (le_of_eq ?_)
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [mem_filter] at hx hy
  have h := hagree p c d hcol x hx.2 y hy.2
  by_cases ha : agree p x y
  · rw [if_pos (h.mp ha), if_pos ha]
  · rw [if_neg (fun h' => ha (h.mpr h')), if_neg ha]

/-- `collision_assembly_integrated` at `N = n` with its hypothesis `hcell` supplied by
`hcell_of_bilinear`. -/
theorem collision_assembly_of_bilinear [Fintype P] [Finite RA] [Finite RB]
    {ι : P → RA → RB → Type*} [∀ p c d, Fintype (ι p c d)] {n : ℕ}
    {kmax k Kc B e1 e2 coll P' : ℝ} (hkmax : 1 ≤ kmax) (π : P → ℝ) (σA : ΩA → ℝ) (σB : ΩB → ℝ)
    (cA : P → ΩA → RA) (cB : P → ΩB → RB)
    (col : P → RA → RB → Prop) [∀ p c d, Decidable (col p c d)]
    (agree : P → ΩA → ΩB → Prop)
    (holes : ΩA → ΩB → Prop) [∀ x y, Decidable (holes x y)] (hk : k ≤ kmax)
    (hK0 : 0 < Kc) (hK : Kc ≤ 2 ^ (k * n)) (hB : 1 ≤ B) (he2 : 0 ≤ e2)
    (hcoll : 2 ^ (-e2) / (B * Kc) ≤ coll)
    (hR : coll - 2 ^ (-((n : ℝ) / 200)) / Kc ≤ retainedColl π σA σB cA cB col)
    (hprune : B * 2 ^ (e2 + 1) ≤ 2 ^ ((n : ℝ) / 200))
    (hπ : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1) (hσA : ∀ x, 0 ≤ σA x) (hσB : ∀ y, 0 ≤ σB y)
    (α : ∀ p c d, ι p c d → IA) (β : ∀ p c d, ι p c d → IB) (τ : ∀ p c d, ι p c d → ZMod 2)
    (uA : ΩA → IA → Fin n → ZMod 2) (vB : ΩB → IB → Fin n → ZMod 2)
    (hs : ∀ p c d, col p c d → (Fintype.card (ι p c d) : ℝ) ≤ (n : ℝ) / 100)
    (hn : 100 ≤ (n : ℝ))
    (hχ : ∀ p c d, col p c d → ∀ S, CharDichotomy kmax σA σB (univ.filter fun x => cA p x = c)
      (univ.filter fun y => cB p y = d) (α p c d) (β p c d) (τ p c d) uA vB S)
    (hagree : ∀ p c d, col p c d → ∀ x, cA p x = c → ∀ y, cB p y = d →
      (agree p x y ↔ ∀ i, testedEntry (α p c d) (β p c d) (τ p c d) uA vB i x y = 0))
    (hsucc : ∀ p x y, col p (cA p x) (cB p y) → agree p x y → holes x y)
    (hP : 2 ^ (-(2 * e1)) * fourHoleProb σA σB holes ≤ P') :
    2 ^ (-((kmax + 3 / 100) * (n : ℝ) + (2 * e1 + e2 + 1))) ≤ P' := by
  classical
  exact collision_assembly_integrated π σA σB cA cB col agree holes hk (Nat.cast_nonneg n) hK0 hK hB
    he2 hcoll hR hprune hπ hπ1 hσA hσB
    (hcell_of_bilinear hkmax σA σB hσA hσB cA cB col agree α β τ uA vB hs hn hχ hagree) hsucc hP

end Hcell

/-- The hypotheses of `cell_hcell_of_bilinear` hold with no tested entry (`ι = Empty`), `Unit`
cells and slots, `n = 100`, `kmax = 1`, unit weights and the first branch (regression guard,
not evidence). -/
theorem cell_hcell_of_bilinear_hyps_witness :
    (1 : ℝ) ≤ 1 ∧ (Fintype.card Empty : ℝ) ≤ ((100 : ℕ) : ℝ) / 100 ∧
      (100 : ℝ) ≤ ((100 : ℕ) : ℝ) ∧
      ∀ S : Finset Empty, CharDichotomy (n := 100) 1 (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => (1 : ℝ)) univ univ (fun e : Empty => (e.elim : Unit))
        (fun e : Empty => (e.elim : Unit)) (fun e : Empty => (e.elim : ZMod 2))
        (fun _ _ => 0) (fun _ _ => 0) S := by
  refine ⟨le_rfl, by simp, by norm_num, fun S => Or.inl fun _ _ _ _ => ?_⟩
  rw [Finset.eq_empty_of_isEmpty S, sum_empty]

/-- The second branch of `CharDichotomy` is satisfiable: `Unit` cells and slots, `n = 0`,
`t = 1`, `p = q = E_A = E_B = 0`, the empty character, `S_A = c_A = univ` (regression guard,
not evidence). -/
theorem charDichotomy_split_witness :
    CharDichotomy (n := 0) 1 (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) univ univ
      (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ : Unit => (0 : ZMod 2))
      (fun _ _ => 0) (fun _ _ => 0) ∅ := by
  refine Or.inr ⟨1, le_rfl, 0, 0, 0, 0, 0, 0, univ, univ, fun _ => univ, fun _ => univ, 0, 0,
    ?_, ?_, ?_, by norm_num, by norm_num, by simp, by simp,
    fun _ x _ => mem_inter.mpr ⟨mem_univ x, mem_univ x⟩,
    fun _ x _ => mem_inter.mpr ⟨mem_univ x, mem_univ x⟩, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp [coeffMat]

/-- The hypotheses `hs` and `hagree` of `hcell_of_bilinear` hold with `P = RA = RB = Unit`, no
tested entry, `n = 100`, `col` and `agree` always true (regression guard, not evidence); `hχ`
there is `cell_hcell_of_bilinear_hyps_witness` on the fibre cells `univ`. -/
theorem hcell_of_bilinear_hyps_witness :
    (∀ (_p _c _d : Unit), True → (Fintype.card Empty : ℝ) ≤ ((100 : ℕ) : ℝ) / 100) ∧
      (∀ (_p _c _d : Unit), True → ∀ x : Unit, ∀ y : Unit,
        (True ↔ ∀ i : Empty, testedEntry (n := 100) (fun e : Empty => (e.elim : Unit))
          (fun e : Empty => (e.elim : Unit)) (fun e : Empty => (e.elim : ZMod 2))
          (fun _ _ => 0 : Unit → Unit → Fin 100 → ZMod 2)
          (fun _ _ => 0 : Unit → Unit → Fin 100 → ZMod 2) i x y = 0)) := by
  refine ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => ⟨fun _ i => i.elim, fun _ => trivial⟩⟩

end HadwigerAndPlane
