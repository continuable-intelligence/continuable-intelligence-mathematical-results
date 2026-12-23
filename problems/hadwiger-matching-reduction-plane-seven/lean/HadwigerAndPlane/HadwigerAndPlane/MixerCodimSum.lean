import Mathlib
import HadwigerAndPlane.MixerCodim

set_option autoImplicit false

/-!
# The codimension of the read-off of a family of independent matrices

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: over all the independently chosen matrices `L_j^{ef}`, `R_j^{ef}` the
domination factor of the forward and reverse forms is at most `2^{2JK^2}`, only matrices with both
relevant incidences contributing a compatibility term (Section 5). Definitions and proofs are ours,
from mathlib alone; the Lean code of the claim is not used.

* `finrank_range_pi_ge`: for maps `f k` acting on independent coordinates, the ranks of the
  ranges add: `∑ k, finrank (range (f k)) ≤ finrank (range (pi (f k ∘ proj k)))`.
* `readPairPi A C V`: `L ↦ (k ↦ readPair (A k) (C k) V (L k))`, one matrix `L k` per index.
* `codim_readoff_pi_le`:
  `∑ k, (r k n + n r' k) ≤ ∑ k, r k r' k + finrank (range (readPairPi A C V))`.
* `sum_rank_pair_le`: over the indices `(j, L/R, e, f)`, `∑ k, r k r' k ≤ 2 J K^2` when `r k ≤ ρ e`,
  `r' k ≤ ρ f` and `∑ e, ρ e ≤ K`.
* `codim_readoff_family_le`: the two parts together, the codimension bound `c = 2 J K^2`.
* `codim_readoff_family_hyps_witness`: the hypotheses hold at one fixed instance (regression
  guard, not evidence).
-/

namespace HadwigerAndPlane

open Matrix

section MixerCodimSum

/-- Second part (Section 5): over the indices `(j, L/R, e, f)`, with `r k ≤ ρ e`, `r' k ≤ ρ f` and
total component rank `∑ e, ρ e ≤ K`, the compatibility terms add up to at most `2 J K^2`. -/
theorem sum_rank_pair_le {E : Type*} [Fintype E] {J K : ℕ} (ρ : E → ℕ) (hρ : ∑ e, ρ e ≤ K)
    (r r' : Fin J × Bool × E × E → ℕ) (hr : ∀ k, r k ≤ ρ k.2.2.1)
    (hr' : ∀ k, r' k ≤ ρ k.2.2.2) :
    ∑ k, r k * r' k ≤ 2 * J * K ^ 2 := by
  have h1 : ∑ k, r k * r' k ≤ ∑ k : Fin J × Bool × E × E, ρ k.2.2.1 * ρ k.2.2.2 :=
    Finset.sum_le_sum fun k _ => Nat.mul_le_mul (hr k) (hr' k)
  have h2 : ∑ k : Fin J × Bool × E × E, ρ k.2.2.1 * ρ k.2.2.2 = J * (2 * (∑ e, ρ e) ^ 2) := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, sq, Finset.sum_mul_sum]
  have h3 : (∑ e, ρ e) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hρ 2
  calc ∑ k, r k * r' k ≤ J * (2 * (∑ e, ρ e) ^ 2) := h1.trans h2.le
    _ ≤ J * (2 * K ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 2 * J * K ^ 2 := by ring

variable {F : Type*} [Field F]

/-- For linear maps acting on independent coordinates, the dimensions of the ranges add. -/
theorem finrank_range_pi_ge {κ : Type*} [Fintype κ] {M N : κ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module F (M k)] [∀ k, AddCommGroup (N k)]
    [∀ k, Module F (N k)] [∀ k, FiniteDimensional F (N k)] (f : (k : κ) → M k →ₗ[F] N k) :
    ∑ k, Module.finrank F (LinearMap.range (f k)) ≤
      Module.finrank F (LinearMap.range (LinearMap.pi fun k => f k ∘ₗ LinearMap.proj k)) := by
  let g : ((k : κ) → LinearMap.range (f k)) →ₗ[F] ((k : κ) → N k) :=
    LinearMap.pi fun k => (LinearMap.range (f k)).subtype ∘ₗ LinearMap.proj k
  have hg : Function.Injective g := by
    intro y z h
    funext k
    exact Subtype.ext (congrFun h k)
  have hle : LinearMap.range g ≤
      LinearMap.range (LinearMap.pi fun k => f k ∘ₗ LinearMap.proj k) := by
    rintro _ ⟨y, rfl⟩
    choose L hL using fun k => LinearMap.mem_range.1 (y k).2
    exact ⟨L, funext fun k => hL k⟩
  rw [← Module.finrank_pi_fintype, ← LinearMap.finrank_range_of_inj hg]
  exact Submodule.finrank_mono hle

/-- The read-off of a family of independent matrices, one matrix `L k` per index `k` (Section 5). -/
def readPairPi {κ : Type*} {d n : ℕ} {r r' : κ → ℕ}
    (A : (k : κ) → Matrix (Fin d) (Fin (r k)) F) (C : (k : κ) → Matrix (Fin d) (Fin (r' k)) F)
    (V : Matrix (Fin d) (Fin n) F) :
    (κ → Matrix (Fin d) (Fin d) F) →ₗ[F]
      ((k : κ) → Matrix (Fin (r k)) (Fin n) F × Matrix (Fin n) (Fin (r' k)) F) :=
  LinearMap.pi fun k => readPair (A k) (C k) V ∘ₗ LinearMap.proj k

/-- First part (Section 5): over independent matrices the codimensions of the read-offs add. -/
theorem codim_readoff_pi_le {κ : Type*} [Fintype κ] {d n : ℕ} {r r' : κ → ℕ}
    (A : (k : κ) → Matrix (Fin d) (Fin (r k)) F) (C : (k : κ) → Matrix (Fin d) (Fin (r' k)) F)
    (V : Matrix (Fin d) (Fin n) F) (hA : ∀ k, (A k).rank = r k) (hC : ∀ k, (C k).rank = r' k)
    (hV : V.rank = n) :
    ∑ k, (r k * n + n * r' k) ≤
      ∑ k, r k * r' k + Module.finrank F (LinearMap.range (readPairPi A C V)) := by
  have hpi := finrank_range_pi_ge (F := F) fun k => readPair (A k) (C k) V
  calc ∑ k, (r k * n + n * r' k) ≤
        ∑ k, (r k * r' k + Module.finrank F (LinearMap.range (readPair (A k) (C k) V))) :=
        Finset.sum_le_sum fun k _ => codim_readoff_le (A k) (C k) V (hA k) (hC k) hV
    _ = ∑ k, r k * r' k + ∑ k, Module.finrank F (LinearMap.range (readPair (A k) (C k) V)) :=
        Finset.sum_add_distrib
    _ ≤ ∑ k, r k * r' k + Module.finrank F (LinearMap.range (readPairPi A C V)) :=
        Nat.add_le_add_left hpi _

/-- (Section 5): the read-off of the independent matrices indexed by `(j, L/R, e, f)` has range of
codimension at most `c = 2 J K^2` in the space of all lists, when `r k ≤ ρ e`, `r' k ≤ ρ f` and the
total component rank is at most `K`. -/
theorem codim_readoff_family_le {E : Type*} [Fintype E] {d n J K : ℕ} (ρ : E → ℕ)
    (hρ : ∑ e, ρ e ≤ K) {r r' : Fin J × Bool × E × E → ℕ}
    (A : (k : Fin J × Bool × E × E) → Matrix (Fin d) (Fin (r k)) F)
    (C : (k : Fin J × Bool × E × E) → Matrix (Fin d) (Fin (r' k)) F)
    (V : Matrix (Fin d) (Fin n) F) (hA : ∀ k, (A k).rank = r k) (hC : ∀ k, (C k).rank = r' k)
    (hV : V.rank = n) (hr : ∀ k, r k ≤ ρ k.2.2.1) (hr' : ∀ k, r' k ≤ ρ k.2.2.2) :
    ∑ k, (r k * n + n * r' k) ≤
      2 * J * K ^ 2 + Module.finrank F (LinearMap.range (readPairPi A C V)) :=
  (codim_readoff_pi_le A C V hA hC hV).trans
    (Nat.add_le_add_right (sum_rank_pair_le ρ hρ r r' hr hr') _)

/-- Satisfiability of the hypotheses of `codim_readoff_family_le` at one fixed instance
(regression guard, not evidence): `J = 1`, `E = Fin 1`, `ρ = 1`, `K = 1`, `r = r' = 1`,
`d = n = 1`, `A k = C k = V = 1`. -/
theorem codim_readoff_family_hyps_witness :
    (∑ _e : Fin 1, (1 : ℕ)) ≤ 1 ∧ (1 : Matrix (Fin 1) (Fin 1) F).rank = 1 ∧
      ∀ _k : Fin 1 × Bool × Fin 1 × Fin 1, (1 : ℕ) ≤ 1 := by
  refine ⟨by simp, by rw [Matrix.rank_one, Fintype.card_fin], fun _ => le_refl 1⟩

end MixerCodimSum

end HadwigerAndPlane
