import DualMeanValueTwo.RowThree
import DualMeanValueTwo.RowTwoSmall

set_option autoImplicit false

/-!
# Classes of polynomials closed in the kernel

The conclusion of `Statement` for every polynomial in `P_n` with exactly two distinct critical
points one of which has multiplicity at most `3` (`statement_of_mult_le_three`), and for the larger
class where in addition the two multiplicities may differ by at most `1`
(`statement_of_mult_le_three_or_close`).
-/

namespace DualMeanValueTwo

/-- The key inequality for every pair with a multiplicity at most `3`. -/
theorem key_of_min_le_three (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (h : k ≤ 3 ∨ m ≤ 3) (v : ℂ) :
    KeyAt k m v := by
  by_cases h2 : k ≤ 2 ∨ m ≤ 2
  · exact key_of_min_le_two k m hk hm h2 v
  · rcases h with h | h
    · obtain rfl : k = 3 := by omega
      exact key_three m (by omega) v
    · obtain rfl : m = 3 := by omega
      exact key_swap k 3 v (key_three k (by omega) v⁻¹)

/-- The dual mean value conjecture for every polynomial with exactly two distinct critical points
one of which has multiplicity at most `3` (all degrees `n`, the other multiplicity arbitrary). -/
theorem statement_of_mult_le_three (n : ℕ) (f : Polynomial ℂ) (hf : InPn n f)
    (h2 : TwoCriticalValues f)
    (hmult : ∃ z ∈ (Polynomial.derivative f).roots,
      (Polynomial.derivative f).roots.count z ≤ 3) :
    ∃ ζ ∈ (Polynomial.derivative f).roots, (1 : ℝ) / n ≤ ‖f.eval ζ / ζ‖ := by
  refine statement_of_key_on (fun k m => k ≤ 3 ∨ m ≤ 3)
    (fun k m hk hm h v _ _ => key_of_min_le_three k m hk hm h v) n f hf h2 ?_
  intro u v _ hS
  obtain ⟨z, hz, hc⟩ := hmult
  have hz' : z ∈ ({u, v} : Finset ℂ) := by rw [← hS]; exact Multiset.mem_toFinset.mpr hz
  rcases Finset.mem_insert.mp hz' with h | h
  · left; rw [← h]; exact hc
  · right; rw [Finset.mem_singleton.mp h] at hc; exact hc

/-- The dual mean value conjecture for every polynomial with exactly two distinct critical points
whose multiplicities differ by at most `1`, or one of which is at most `3`. -/
theorem statement_of_mult_le_three_or_close (n : ℕ) (f : Polynomial ℂ) (hf : InPn n f)
    (h2 : TwoCriticalValues f)
    (hmult : (∃ z ∈ (Polynomial.derivative f).roots,
        (Polynomial.derivative f).roots.count z ≤ 3) ∨
      ∀ x ∈ (Polynomial.derivative f).roots, ∀ y ∈ (Polynomial.derivative f).roots,
        (Polynomial.derivative f).roots.count x ≤ (Polynomial.derivative f).roots.count y + 1) :
    ∃ ζ ∈ (Polynomial.derivative f).roots, (1 : ℝ) / n ≤ ‖f.eval ζ / ζ‖ := by
  rcases hmult with h | hclose
  · exact statement_of_mult_le_three n f hf h2 h
  refine statement_of_key_on (fun k m => k ≤ m + 1 ∧ m ≤ k + 1)
    (fun k m _ _ h v _ _ => key_of_close k m h.1 h.2 v) n f hf h2 ?_
  intro u v _ hS
  have hu : u ∈ (Polynomial.derivative f).roots := by
    have : u ∈ ({u, v} : Finset ℂ) := by simp
    rw [← hS] at this; exact Multiset.mem_toFinset.mp this
  have hv : v ∈ (Polynomial.derivative f).roots := by
    have : v ∈ ({u, v} : Finset ℂ) := by simp
    rw [← hS] at this; exact Multiset.mem_toFinset.mp this
  exact ⟨hclose u hu v hv, hclose v hv u hu⟩

end DualMeanValueTwo
