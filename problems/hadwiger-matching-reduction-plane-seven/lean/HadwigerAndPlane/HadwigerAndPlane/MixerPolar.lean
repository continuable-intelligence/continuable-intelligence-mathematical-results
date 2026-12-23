import Mathlib
import HadwigerAndPlane.MixerCodimSum

set_option autoImplicit false

/-!
# The polar rank of the formal quadratic

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the forms of the indexed matrices are regarded as separate formal
variables, each forward or reverse pair contributes a bilinear product with nonsingular middle
matrix, these products use disjoint formal variables, and since `x ≠ 0` every `j` has a nonzero
product, so the formal quadratic has polar rank at least `2J` (Section 5). Definitions and proofs
are ours, from mathlib alone; the Lean code of the claim is not used.

* `rank_blockDiagonal'_ge`: the ranks of independent blocks add, `∑ k, rank (M k) ≤
  rank (blockDiagonal' M)`.
* `rank_fromBlocks_anti_ge`: `2 rank G ≤ rank (fromBlocks 0 G Gᵀ 0)`, the polar matrix of one
  bilinear product `uᵀ G w` on disjoint variables `u`, `w`.
* `formalPolar G`: the polar matrix of `∑ k, u_kᵀ G_k w_k` on the disjoint formal variables
  `Σ k, Fin (a k) ⊕ Fin (b k)`, with `two_mul_sum_rank_le_formalPolar`.
* `formal_polar_rank`: if every `j : Fin J` has an index `k` with `idx k = j` and a nonzero middle
  matrix, then `2 J ≤ rank (formalPolar G)`.
* `formal_polar_rank_hyps_witness`: the hypothesis holds at one fixed instance (regression guard,
  not evidence).
-/

namespace HadwigerAndPlane

open Matrix

section MixerPolar

variable {F : Type*} [Field F]

/-- The ranks of independent diagonal blocks add. -/
theorem rank_blockDiagonal'_ge {κ : Type*} [Fintype κ] [DecidableEq κ] {m' n' : κ → Type*}
    [∀ k, Fintype (n' k)] (M : (k : κ) → Matrix (m' k) (n' k) F) :
    ∑ k, (M k).rank ≤ (blockDiagonal' M).rank := by
  let V : ((k : κ) → LinearMap.range (M k).mulVecLin) →ₗ[F] ((Σ k, m' k) → F) :=
    LinearMap.pi fun c => LinearMap.proj c.2 ∘ₗ (LinearMap.range (M c.1).mulVecLin).subtype ∘ₗ
      LinearMap.proj c.1
  have hV : Function.Injective V := by
    intro y z h
    funext k
    apply Subtype.ext
    funext i
    exact congrFun h ⟨k, i⟩
  have hle : LinearMap.range V ≤ LinearMap.range (blockDiagonal' M).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    choose x hx using fun k => LinearMap.mem_range.1 (y k).2
    refine ⟨fun c => x c.1 c.2, funext fun c => ?_⟩
    obtain ⟨k, i⟩ := c
    have hxk := congrFun (hx k) i
    rw [Matrix.mulVecLin_apply] at hxk
    rw [Matrix.mulVecLin_apply]
    change _ = ((y k : m' k → F) i)
    rw [← hxk]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp only [blockDiagonal'_apply_eq]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun j _ => by
        rw [blockDiagonal'_apply_ne M i j (Ne.symm hk'), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  calc ∑ k, (M k).rank = Module.finrank F ((k : κ) → LinearMap.range (M k).mulVecLin) := by
        rw [Module.finrank_pi_fintype]
        rfl
    _ = Module.finrank F (LinearMap.range V) := (LinearMap.finrank_range_of_inj hV).symm
    _ ≤ (blockDiagonal' M).rank := Submodule.finrank_mono hle

/-- The polar matrix of one bilinear product `uᵀ G w` on disjoint variables has rank
`2 rank G` at least. -/
theorem rank_fromBlocks_anti_ge {a b : ℕ} (G : Matrix (Fin a) (Fin b) F) :
    2 * G.rank ≤ (fromBlocks 0 G Gᵀ 0).rank := by
  let V : (LinearMap.range G.mulVecLin × LinearMap.range Gᵀ.mulVecLin) →ₗ[F]
      (Fin a ⊕ Fin b → F) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) F F).symm.toLinearMap ∘ₗ
      LinearMap.prodMap (LinearMap.range G.mulVecLin).subtype
        (LinearMap.range Gᵀ.mulVecLin).subtype
  have hV : Function.Injective V := by
    intro y z h
    have h' := congrArg (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) F F) h
    simp only [V, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply, Submodule.coe_subtype] at h'
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hle : LinearMap.range V ≤ LinearMap.range (fromBlocks 0 G Gᵀ 0).mulVecLin := by
    rintro _ ⟨⟨y, z⟩, rfl⟩
    obtain ⟨q, hq⟩ := LinearMap.mem_range.1 y.2
    obtain ⟨p, hp⟩ := LinearMap.mem_range.1 z.2
    refine ⟨Sum.elim p q, ?_⟩
    rw [Matrix.mulVecLin_apply, fromBlocks_mulVec]
    rw [Matrix.mulVecLin_apply] at hq hp
    funext c
    cases c with
    | inl i => simp [V, hq, LinearEquiv.sumArrowLequivProdArrow]
    | inr i => simp [V, hp, LinearEquiv.sumArrowLequivProdArrow]
  calc 2 * G.rank = G.rank + Gᵀ.rank := by rw [rank_transpose]; ring
    _ = Module.finrank F (LinearMap.range G.mulVecLin × LinearMap.range Gᵀ.mulVecLin) := by
        rw [Module.finrank_prod]
        rfl
    _ = Module.finrank F (LinearMap.range V) := (LinearMap.finrank_range_of_inj hV).symm
    _ ≤ (fromBlocks 0 G Gᵀ 0).rank := Submodule.finrank_mono hle

/-- The polar matrix of the formal quadratic `∑ k, u_kᵀ G_k w_k` on the disjoint formal variables
`Σ k, Fin (a k) ⊕ Fin (b k)` (Section 5). -/
def formalPolar {κ : Type*} [DecidableEq κ] {a b : κ → ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (b k)) F) :
    Matrix (Σ k, Fin (a k) ⊕ Fin (b k)) (Σ k, Fin (a k) ⊕ Fin (b k)) F :=
  blockDiagonal' fun k => fromBlocks 0 (G k) (G k)ᵀ 0

theorem two_mul_sum_rank_le_formalPolar {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ → ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (b k)) F) :
    2 * ∑ k, (G k).rank ≤ (formalPolar G).rank :=
  calc 2 * ∑ k, (G k).rank = ∑ k, 2 * (G k).rank := Finset.mul_sum _ _ _
    _ ≤ ∑ k, (fromBlocks 0 (G k) (G k)ᵀ 0).rank :=
        Finset.sum_le_sum fun k _ => rank_fromBlocks_anti_ge (G k)
    _ ≤ (formalPolar G).rank := rank_blockDiagonal'_ge _

/-- (Section 5): if every `j : Fin J` has a product `k` with `idx k = j` and a nonzero middle
matrix, the formal quadratic has polar rank at least `2 J`. -/
theorem formal_polar_rank {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ → ℕ} {J : ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (b k)) F) (idx : κ → Fin J)
    (h : ∀ j, ∃ k, idx k = j ∧ 1 ≤ (G k).rank) :
    2 * J ≤ (formalPolar G).rank := by
  have hJ : J ≤ ∑ k, (G k).rank := by
    calc J = ∑ _j : Fin J, 1 := by simp
      _ ≤ ∑ j : Fin J, ∑ k ∈ Finset.univ.filter (fun k => idx k = j), (G k).rank :=
          Finset.sum_le_sum fun j _ => by
            obtain ⟨k, hk, hr⟩ := h j
            exact hr.trans (Finset.single_le_sum (f := fun k => (G k).rank)
              (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩))
      _ = ∑ k, (G k).rank := Finset.sum_fiberwise _ _ _
  exact (Nat.mul_le_mul_left 2 hJ).trans (two_mul_sum_rank_le_formalPolar G)

/-- Satisfiability of the hypothesis of `formal_polar_rank` at one fixed instance (regression
guard, not evidence): `J = 1`, `κ = Fin 1`, `idx = id`, `G k = 1` of size `1`. -/
theorem formal_polar_rank_hyps_witness :
    ∀ j : Fin 1, ∃ k : Fin 1, k = j ∧ 1 ≤ (1 : Matrix (Fin 1) (Fin 1) F).rank := by
  intro j
  refine ⟨j, rfl, ?_⟩
  rw [Matrix.rank_one, Fintype.card_fin]

end MixerPolar

end HadwigerAndPlane
