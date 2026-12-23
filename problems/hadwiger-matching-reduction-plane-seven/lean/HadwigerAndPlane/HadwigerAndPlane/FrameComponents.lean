import Mathlib
import HadwigerAndPlane.FrameInjective

set_option autoImplicit false

/-!
# Prescription bounds multiply over components

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:frame-images (c) (Section 4): "Perform this argument
componentwise. There is a fixed total conditioning factor bounded, for example, by 4^|ℰ|, and the
resulting bound is 4^|ℰ| 2^(-t₊N-(N-2(d+h))t₋)". Definitions and proofs are ours, from mathlib
alone; the Lean code of the claim is not used.

* `card_pi_event_le`: per-component bounds `|A_e| D_e ≤ c |Ω_e|` give
  `|Π A_e| Π D_e ≤ c ^ |ι| |Π Ω_e|` on the product of independent components.
* `prod_pow_ranks`: the product of the per-component prescription weights
  `q ^ (t₊(e) N + (N - s) t₋(e))` is `q ^ (t₊ N + (N - s) t₋)` with `t± = Σ_e t±(e)`.
* `card_pi_prescription_le`: the two combined, the form consumed by eq:reference-image-cap.
-/

namespace HadwigerAndPlane

section Components

/-- (Section 4): bounds on events of independent components multiply. -/
theorem card_pi_event_le {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ e, Finite (Ω e)]
    (A : ∀ e, Ω e → Prop) (D : ι → ℕ) (c : ℕ)
    (h : ∀ e, Nat.card {x // A e x} * D e ≤ c * Nat.card (Ω e)) :
    Nat.card {f : ∀ e, Ω e // ∀ e, A e (f e)} * ∏ e, D e ≤
      c ^ Fintype.card ι * Nat.card (∀ e, Ω e) := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := A)), Nat.card_pi, Nat.card_pi,
    ← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun e _ => h e

/-- The per-component prescription weights multiply to the weight of the total ranks. -/
theorem prod_pow_ranks {ι : Type*} [Fintype ι] (q N s : ℕ) (tp tm : ι → ℕ) :
    ∏ e, q ^ (tp e * N + (N - s) * tm e) = q ^ ((∑ e, tp e) * N + (N - s) * ∑ e, tm e) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

/-- Prescription form: per-component bounds `|A_e| q ^ (t₊(e) N + (N - s) t₋(e)) ≤ c |Ω_e|` give
`|Π A_e| q ^ (t₊ N + (N - s) t₋) ≤ c ^ |ι| |Π Ω_e|`. -/
theorem card_pi_prescription_le {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ e, Finite (Ω e)]
    (A : ∀ e, Ω e → Prop) (q N s c : ℕ) (tp tm : ι → ℕ)
    (h : ∀ e, Nat.card {x // A e x} * q ^ (tp e * N + (N - s) * tm e) ≤ c * Nat.card (Ω e)) :
    Nat.card {f : ∀ e, Ω e // ∀ e, A e (f e)} *
        q ^ ((∑ e, tp e) * N + (N - s) * ∑ e, tm e) ≤
      c ^ Fintype.card ι * Nat.card (∀ e, Ω e) := by
  rw [← prod_pow_ranks]
  exact card_pi_event_le A _ c h

/-- Satisfiability witness of the hypothesis of `card_pi_prescription_le` (regression guard, one
fixed instance): one component `Fin 2`, the event `· = 0`, `q = 2`, `N = 1`, `s = 0`,
`t₊ = 1`, `t₋ = 0`, `c = 1`: `1 · 2 ≤ 1 · 2`. -/
theorem card_pi_prescription_witness :
    ∀ _e : Unit,
      Nat.card {x : Fin 2 // x = 0} * 2 ^ (1 * 1 + (1 - 0) * 0) ≤ 1 * Nat.card (Fin 2) := by
  intro _
  rw [Nat.card_unique, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

end Components

end HadwigerAndPlane
