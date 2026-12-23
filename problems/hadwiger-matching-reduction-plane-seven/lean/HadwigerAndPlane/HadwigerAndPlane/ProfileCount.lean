import Mathlib
import HadwigerAndPlane.MixerRankCount

set_option autoImplicit false

/-!
# The count of low-rank cut profiles

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 5 and the parameters eq:mixer-parameters (Section 5),
`d_B = p_* (1 + (g ^ 2 + 3) n)`. Definitions and proofs are ours, from mathlib alone; the Lean code
of the claim is not used.

* `card_sum_rank_le_le`: at most `(k + 1) ^ m |K| ^ ((a + b) k)` tuples of `m` matrices of size
  `a × b` have total rank at most `k`.
* `card_sum_rank_le_le_fintype`: the same over any finite index type of components.
* `card_profiles_le_rate`: at side `d = p (1 + c n)` the count has the form `|K| ^ (A' n) G₀` of
  `mixer_hcount_of_le`, with `A' = 2 p k c` and `G₀` independent of `n`.
* `profile_rate_lt`: at the paper's `c = g ^ 2 + 3`, `A = 10 (K + 1) p (g ^ 2 + 5)` and
  `s₀ = 4 A`, the rate `A' = 2 p K (g ^ 2 + 3)` is below `s₀ + 1`.
-/

namespace HadwigerAndPlane

open Matrix

section ProfileCount

variable {K : Type*} [Field K]

/-- (Section 5): at most `(k + 1) ^ m |K| ^ ((a + b) k)` tuples of `m` matrices of size `a × b` have
total rank at most `k`. -/
theorem card_sum_rank_le_le [Fintype K] (a b : ℕ) : ∀ m k : ℕ,
    (Finset.univ.filter (fun x : Fin m → Matrix (Fin a) (Fin b) K => ∑ i, (x i).rank ≤ k)).card ≤
      (k + 1) ^ m * Fintype.card K ^ ((a + b) * k)
  | 0, k => by
    have hq : 0 < Fintype.card K := Fintype.card_pos
    calc _ ≤ (Finset.univ : Finset (Fin 0 → Matrix (Fin a) (Fin b) K)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := by simp
      _ ≤ (k + 1) ^ 0 * Fintype.card K ^ ((a + b) * k) := by
          rw [pow_zero, one_mul]
          exact Nat.one_le_pow _ _ hq
  | m + 1, k => by
    classical
    have hsub : Finset.univ.filter (fun x : Fin (m + 1) → Matrix (Fin a) (Fin b) K =>
          ∑ i, (x i).rank ≤ k) ⊆
        (Finset.range (k + 1)).biUnion (fun j =>
          ((Finset.univ.filter (fun M : Matrix (Fin a) (Fin b) K => M.rank ≤ j)) ×ˢ
            (Finset.univ.filter (fun y : Fin m → Matrix (Fin a) (Fin b) K =>
              ∑ i, (y i).rank ≤ k - j))).image
            (fun p => (Fin.cons p.1 p.2 : Fin (m + 1) → Matrix (Fin a) (Fin b) K))) := by
      intro x hx
      rw [Finset.mem_filter, Fin.sum_univ_succ] at hx
      refine Finset.mem_biUnion.2 ⟨(x 0).rank, Finset.mem_range.2 (by omega), ?_⟩
      refine Finset.mem_image.2 ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨le_rfl, ?_⟩
      simp only [Fin.tail]
      omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (((Finset.univ.filter (fun M : Matrix (Fin a) (Fin b) K => M.rank ≤ j)) ×ˢ
              (Finset.univ.filter (fun y : Fin m → Matrix (Fin a) (Fin b) K =>
                ∑ i, (y i).rank ≤ k - j))).image
              (fun p => (Fin.cons p.1 p.2 : Fin (m + 1) → Matrix (Fin a) (Fin b) K))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (k + 1), (Fintype.card K ^ ((a + b) * j) *
            ((k - j + 1) ^ m * Fintype.card K ^ ((a + b) * (k - j)))) := by
          apply Finset.sum_le_sum
          intro j _
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul (card_rank_le_le a b j) (card_sum_rank_le_le a b m (k - j))
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ((k + 1) ^ m * Fintype.card K ^ ((a + b) * k)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have he : Fintype.card K ^ ((a + b) * j) * Fintype.card K ^ ((a + b) * (k - j)) =
              Fintype.card K ^ ((a + b) * k) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          calc Fintype.card K ^ ((a + b) * j) *
                ((k - j + 1) ^ m * Fintype.card K ^ ((a + b) * (k - j)))
              = (k - j + 1) ^ m * Fintype.card K ^ ((a + b) * k) := by rw [← he]; ring
            _ ≤ (k + 1) ^ m * Fintype.card K ^ ((a + b) * k) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) m)
      _ = (k + 1) ^ (m + 1) * Fintype.card K ^ ((a + b) * k) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]
          ring

theorem card_sum_rank_le_le_fintype [Fintype K] {E : Type*} [Fintype E] [DecidableEq E]
    (a b k : ℕ) :
    (Finset.univ.filter (fun x : E → Matrix (Fin a) (Fin b) K => ∑ e, (x e).rank ≤ k)).card ≤
      (k + 1) ^ Fintype.card E * Fintype.card K ^ ((a + b) * k) := by
  classical
  set σ := Fintype.equivFin E
  refine le_trans ?_ (card_sum_rank_le_le a b (Fintype.card E) k)
  refine Finset.card_le_card_of_injOn (fun x => x ∘ σ.symm) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    calc ∑ i, ((x ∘ σ.symm) i).rank = ∑ e, (x e).rank :=
          Equiv.sum_comp σ.symm (fun e => (x e).rank)
      _ ≤ k := hx
  · intro x _ y _ hxy
    funext e
    simpa using congrFun hxy (σ e)

theorem card_profiles_le_rate [Fintype K] {E : Type*} [Fintype E] [DecidableEq E]
    (p c n k : ℕ) :
    (Finset.univ.filter (fun x : E → Matrix (Fin (p * (1 + c * n))) (Fin (p * (1 + c * n))) K =>
        ∑ e, (x e).rank ≤ k)).card ≤
      Fintype.card K ^ (2 * p * k * c * n) *
        ((k + 1) ^ Fintype.card E * Fintype.card K ^ (2 * p * k)) := by
  refine (card_sum_rank_le_le_fintype _ _ k).trans (le_of_eq ?_)
  have h : (p * (1 + c * n) + p * (1 + c * n)) * k = 2 * p * k * c * n + 2 * p * k := by ring
  rw [h, pow_add]
  ring

theorem profile_rate_lt (p K g : ℕ) :
    2 * p * K * (g ^ 2 + 3) < 4 * (10 * (K + 1) * p * (g ^ 2 + 5)) + 1 := by
  have h1 : 2 * p * K * (g ^ 2 + 3) ≤ 10 * (K + 1) * p * (g ^ 2 + 5) := by
    calc 2 * p * K * (g ^ 2 + 3) = p * (2 * K) * (g ^ 2 + 3) := by ring
      _ ≤ p * (10 * (K + 1)) * (g ^ 2 + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left p (by omega)) (by omega)
      _ = 10 * (K + 1) * p * (g ^ 2 + 5) := by ring
  omega

end ProfileCount

end HadwigerAndPlane
