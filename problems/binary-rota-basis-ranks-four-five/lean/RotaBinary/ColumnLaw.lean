import Mathlib.Combinatorics.Hall.Basic
import RotaBinary.TwoZeroStratum

/-!
# The general column law and the Hall form of zero transversals

* **`cons_single_indep_iff_restrict`** (the column law): over any field, for `c ≠ d` and vectors
  `x j` with `x j c = 0`, the family `(e d, x 0, …, x (m - 1))` is linearly independent iff the
  restrictions of the `x j` to the coordinates other than `c` and `d` are. The weight-three column
  law `linearIndependent_cons_twoZeroVec` is its weight-3 case.
* **`exists_zero_transversal_iff_hall`** (the Hall form): a row with coordinates `y` has a zero
  transversal (a permutation `τ` with `y (τ c) c = 0` for every `c`) iff Hall's condition holds for
  the zero sets of the columns.

No decide site.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **The general column law.** -/
theorem cons_single_indep_iff_restrict {K : Type*} [Field K] {n m : ℕ} (c d : Fin n) (hcd : c ≠ d)
    (x : Fin m → Fin n → K) (hx : ∀ j, x j c = 0) :
    LinearIndependent K (Fin.cons (Pi.single d 1) x : Fin (m + 1) → Fin n → K) ↔
      LinearIndependent K (fun j (t : {t : Fin n // t ≠ c ∧ t ≠ d}) => x j t) := by
  classical
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  have hsum : ∀ (g : Fin (m + 1) → K) (t : Fin n),
      (∑ i, g i • (Fin.cons (Pi.single d 1) x : Fin (m + 1) → Fin n → K) i) t =
        g 0 * (Pi.single d 1 : Fin n → K) t + ∑ j, g j.succ * x j t := by
    intro g t
    rw [Finset.sum_apply, Fin.sum_univ_succ]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro hli h hh j
    have key := hli (Fin.cons (-(∑ i, h i * x i d)) h) ?_ j.succ
    · simpa using key
    funext t
    rw [hsum, Pi.zero_apply]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases htc : t = c
    · subst htc
      simp [hx, hcd]
    by_cases htd : t = d
    · subst htd
      simp
    · have h1 := congrFun hh ⟨t, htc, htd⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Pi.single_apply, if_neg htd, mul_zero, zero_add]
      exact h1
  · intro hT g hg
    have hs : ∀ j : Fin m, g j.succ = 0 := by
      apply hT (fun j : Fin m => g j.succ)
      funext t
      have h1 := congrFun hg t.1
      rw [hsum, Pi.single_apply, if_neg t.2.2, mul_zero, zero_add, Pi.zero_apply] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h1
    have h0 : g 0 = 0 := by
      have h1 := congrFun hg d
      rw [hsum] at h1
      simpa [hs] using h1
    intro i
    exact Fin.cases h0 (fun j => hs j) i

/-- **Zero transversals, Hall form.** -/
theorem exists_zero_transversal_iff_hall {n : ℕ} (y : Fin n → Fin n → ZMod 2) :
    (∃ τ : Equiv.Perm (Fin n), ∀ c, y (τ c) c = 0) ↔
      ∀ s : Finset (Fin n), s.card ≤ (s.biUnion fun c => univ.filter fun k => y k c = 0).card := by
  classical
  rw [all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, τ.injective, fun c => by simp [hτ c]⟩
  · rintro ⟨f, hf, hft⟩
    refine ⟨Equiv.ofBijective f hf.bijective_of_finite, fun c => ?_⟩
    have h := hft c
    simp only [mem_filter, mem_univ, true_and] at h
    exact h

end RotaBinary
