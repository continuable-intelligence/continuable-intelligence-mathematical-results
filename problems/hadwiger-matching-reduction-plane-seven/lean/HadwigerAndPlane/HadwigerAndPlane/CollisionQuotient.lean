import Mathlib
import HadwigerAndPlane.CollisionBilinear

set_option autoImplicit false

/-!
# Quotient rank factorization of a character's coefficient matrix

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7, the quotient of a character's coefficient tensor by pins and
keys and its rank factorization. Definitions and proofs are ours, from mathlib alone; the Lean code
of the claim is not used.

* `exists_indep_factor`: a matrix with columns in `W_A` and rows in `W_B` is `∑_j p_j ⊗ q_j`
  with `p` independent in `W_A` and `q` independent in `W_B`.
* `quotient_rank_split`: for subspaces `V_A`, `V_B`, every matrix is `∑_j p_j ⊗ q_j + E_A + E_B`
  with the columns of `E_A` in `V_A`, the rows of `E_B` in `V_B`, and `p`, `q` independent modulo
  `V_A`, `V_B` (`t = 0` is the zero-quotient case).
* `frozenSpace`: the coefficient vectors whose combination of nominal vectors is constant on a
  cell (the frozen directions: pins and keys).
* `bilinear_split_of_frozen`: the split hypotheses `hC`, `hEA`, `hEB` of
  `bilinear_phase_split` and `CharDichotomy` for every coefficient matrix, with `p`, `q`
  independent modulo the frozen spaces of the two cells.

No hypothesis beyond data. No `decide`, no `fin_cases`, no `omega` (0 of each in this file).
-/

namespace HadwigerAndPlane

open Finset Matrix

section QuotientSplit

variable {K IA IB : Type*} [Field K] [Finite IA] [Finite IB]

omit [Finite IB] in
/-- Columns in `W_A` and rows in `W_B` give `D = ∑_j p_j ⊗ q_j` with `p` a basis of the column
span (inside `W_A`) and `q j ∈ W_B`, both families linearly independent. -/
theorem exists_indep_factor (WA : Submodule K (IA → K)) (WB : Submodule K (IB → K))
    (D : IA → IB → K) (hcol : ∀ b, (fun a => D a b) ∈ WA)
    (hrow : ∀ a, (fun b => D a b) ∈ WB) :
    ∃ (t : ℕ) (p : Fin t → IA → K) (q : Fin t → IB → K),
      (∀ a b, D a b = ∑ j, p j a * q j b) ∧ (∀ j, p j ∈ WA) ∧ (∀ j, q j ∈ WB) ∧
      LinearIndependent K p ∧ LinearIndependent K q := by
  classical
  obtain ⟨_⟩ := nonempty_fintype IA
  set U : Submodule K (IA → K) := Submodule.span K (Set.range fun b => fun a => D a b) with hU
  let e := Module.finBasis K U
  choose ψ hψ using fun j => LinearMap.exists_extend (e.coord j)
  have hψe : ∀ j (z : U), ψ j (z : IA → K) = e.repr z j := fun j z => by
    have := LinearMap.congr_fun (hψ j) z
    simpa using this
  have hmem : ∀ b, (fun a => D a b) ∈ U := fun b => Submodule.subset_span ⟨b, rfl⟩
  refine ⟨Module.finrank K U, fun j => (e j : IA → K), fun j b => ψ j (fun a => D a b), ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a b
    have h3 := congrArg (fun z : U => (z : IA → K) a) (e.sum_repr ⟨_, hmem b⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : ψ j (fun a => D a b) = e.repr ⟨_, hmem b⟩ j := hψe j ⟨_, hmem b⟩
    dsimp only
    rw [h4, mul_comm]
  · intro j
    have hUW : U ≤ WA := Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hcol b)
    exact hUW (e j).2
  · intro j
    have hq : (fun b => ψ j (fun a => D a b)) =
        ∑ a, ψ j (fun k => if a = k then 1 else 0) • (fun b => D a b) := by
      funext b
      rw [Finset.sum_apply]
      conv_lhs => rw [pi_eq_sum_univ (fun a => D a b)]
      simp only [map_sum, map_smul, smul_eq_mul, Pi.smul_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    change (fun b => ψ j (fun a => D a b)) ∈ WB
    rw [hq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hrow a)
  · exact e.linearIndependent.map' U.subtype U.ker_subtype
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    set Λ : (IA → K) →ₗ[K] K := ∑ j, c j • ψ j with hΛdef
    have hΛ : ∀ b, Λ (fun a => D a b) = 0 := fun b => by
      have := congrFun hc b
      simpa [hΛdef, Finset.sum_apply, LinearMap.sum_apply] using this
    have hker : U ≤ LinearMap.ker Λ :=
      Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hΛ b)
    have h0 := hker (e k).2
    rw [LinearMap.mem_ker] at h0
    have hk : ∀ j, ψ j (e k : IA → K) = if k = j then 1 else 0 := fun j => by
      rw [hψe j (e k), Module.Basis.repr_self, Finsupp.single_apply]
    simpa [hΛdef, LinearMap.sum_apply, hk] using h0

/-- Section 7: every coefficient matrix is `∑_j p_j ⊗ q_j + E_A + E_B` with the columns of `E_A` in
`V_A`, the rows of `E_B` in `V_B`, and `p`, `q` independent modulo `V_A`, `V_B`. -/
theorem quotient_rank_split (VA : Submodule K (IA → K)) (VB : Submodule K (IB → K))
    (C : IA → IB → K) :
    ∃ (t : ℕ) (p : Fin t → IA → K) (q : Fin t → IB → K) (EA EB : IA → IB → K),
      (∀ a b, C a b = ∑ j, p j a * q j b + EA a b + EB a b) ∧
      (∀ b, (fun a => EA a b) ∈ VA) ∧ (∀ a, (fun b => EB a b) ∈ VB) ∧
      LinearIndependent K (fun j => VA.mkQ (p j)) ∧
      LinearIndependent K (fun j => VB.mkQ (q j)) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype IA
  obtain ⟨_⟩ := nonempty_fintype IB
  obtain ⟨WA, hA⟩ := VA.exists_isCompl
  obtain ⟨WB, hB⟩ := VB.exists_isCompl
  set MA := LinearMap.toMatrix' (WA.projection VA hA.symm) with hMA
  set MB := LinearMap.toMatrix' (WB.projection VB hB.symm) with hMB
  have hmvA : ∀ v, MA *ᵥ v = WA.projection VA hA.symm v := fun v => LinearMap.toMatrix'_mulVec _ v
  have hmvB : ∀ v, MB *ᵥ v = WB.projection VB hB.symm v := fun v => LinearMap.toMatrix'_mulVec _ v
  set D1 : Matrix IA IB K := MA * Matrix.of C with hD1
  set D : Matrix IA IB K := D1 * MBᵀ with hD
  have colD1 : ∀ b, (fun a => D1 a b) = MA *ᵥ (fun a => C a b) := fun b => by
    funext a
    simp [hD1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have rowD : ∀ a, (fun b => D a b) = MB *ᵥ (fun b => D1 a b) := fun a => by
    funext b
    simp [hD, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have colD : ∀ b, (fun a => D a b) = MA *ᵥ (fun a => (Matrix.of C * MBᵀ) a b) := fun b => by
    funext a
    rw [hD, hD1, Matrix.mul_assoc]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  obtain ⟨t, p, q, hDf, hpW, hqW, hp, hq⟩ := exists_indep_factor WA WB D
    (fun b => by rw [colD, hmvA]; exact Submodule.projection_apply_mem _ _)
    (fun a => by rw [rowD, hmvB]; exact Submodule.projection_apply_mem _ _)
  refine ⟨t, p, q, fun a b => C a b - D1 a b, fun a b => D1 a b - D a b, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [← hDf]
    ring
  · intro b
    have h : (fun a => C a b - D1 a b) =
        (fun a => C a b) - WA.projection VA hA.symm (fun a => C a b) := by
      rw [← hmvA, ← colD1]
      rfl
    rw [h]
    exact Submodule.sub_projection_mem _ _
  · intro a
    have h : (fun b => D1 a b - D a b) =
        (fun b => D1 a b) - WB.projection VB hB.symm (fun b => D1 a b) := by
      rw [← hmvB, ← rowD]
      rfl
    rw [h]
    exact Submodule.sub_projection_mem _ _
  · refine hp.map (f := VA.mkQ) ?_
    rw [Submodule.ker_mkQ]
    exact hA.symm.disjoint.mono_left
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hpW j))
  · refine hq.map (f := VB.mkQ) ?_
    rw [Submodule.ker_mkQ]
    exact hB.symm.disjoint.mono_left
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hqW j))

end QuotientSplit

section Frozen

variable {IA IB : Type*} [Fintype IA] [Fintype IB]

/-- The frozen directions of a cell `c`: coefficient vectors `λ` whose combination
`∑_a λ_a u x a` of nominal vectors is the same for all units `x` of the cell. -/
def frozenSpace {X I : Type*} [Fintype I] {n : ℕ} (c : Finset X) (u : X → I → Fin n → ZMod 2) :
    Submodule (ZMod 2) (I → ZMod 2) where
  carrier := {l | ∀ x ∈ c, ∀ x' ∈ c, ∑ a, l a • u x a = ∑ a, l a • u x' a}
  add_mem' := by
    intro l l' hl hl' x hx x' hx'
    have h1 := hl x hx x' hx'
    have h2 := hl' x hx x' hx'
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [h1, h2]
  zero_mem' := by
    intro x _ x' _
    simp
  smul_mem' := by
    intro r l hl x hx x' hx'
    have h1 := hl x hx x' hx'
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, h1]

theorem mem_frozenSpace {X I : Type*} [Fintype I] {n : ℕ} (c : Finset X)
    (u : X → I → Fin n → ZMod 2) (l : I → ZMod 2) :
    l ∈ frozenSpace c u ↔ ∀ x ∈ c, ∀ x' ∈ c, ∑ a, l a • u x a = ∑ a, l a • u x' a :=
  Iff.rfl

/-- On cells: every coefficient matrix splits as in `bilinear_phase_split` (hypotheses `hC`, `hEA`,
`hEB`), with `p`, `q` independent modulo the frozen spaces of `cA` and `cB`. -/
theorem bilinear_split_of_frozen {XA XB : Type*} {n : ℕ} (cA : Finset XA) (cB : Finset XB)
    (uA : XA → IA → Fin n → ZMod 2) (vB : XB → IB → Fin n → ZMod 2) (C : IA → IB → ZMod 2) :
    ∃ (t : ℕ) (p : Fin t → IA → ZMod 2) (q : Fin t → IB → ZMod 2) (EA EB : IA → IB → ZMod 2)
      (fA : IB → Fin n → ZMod 2) (fB : IA → Fin n → ZMod 2),
      (∀ a b, C a b = ∑ j, p j a * q j b + EA a b + EB a b) ∧
      (∀ x ∈ cA, ∀ b, ∑ a, EA a b • uA x a = fA b) ∧
      (∀ y ∈ cB, ∀ a, ∑ b, EB a b • vB y b = fB a) ∧
      LinearIndependent (ZMod 2) (fun j => (frozenSpace cA uA).mkQ (p j)) ∧
      LinearIndependent (ZMod 2) (fun j => (frozenSpace cB vB).mkQ (q j)) := by
  classical
  obtain ⟨t, p, q, EA, EB, hC, hEA, hEB, hp, hq⟩ :=
    quotient_rank_split (frozenSpace cA uA) (frozenSpace cB vB) C
  refine ⟨t, p, q, EA, EB,
    fun b => if h : cA.Nonempty then ∑ a, EA a b • uA h.choose a else 0,
    fun a => if h : cB.Nonempty then ∑ b, EB a b • vB h.choose b else 0, hC, ?_, ?_, hp, hq⟩
  · intro x hx b
    have hne : cA.Nonempty := ⟨x, hx⟩
    dsimp only
    rw [dif_pos hne]
    exact (mem_frozenSpace cA uA _).mp (hEA b) x hx _ hne.choose_spec
  · intro y hy a
    have hne : cB.Nonempty := ⟨y, hy⟩
    dsimp only
    rw [dif_pos hne]
    exact (mem_frozenSpace cB vB _).mp (hEB a) y hy _ hne.choose_spec

end Frozen

end HadwigerAndPlane
