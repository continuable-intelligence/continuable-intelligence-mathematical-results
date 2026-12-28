import CoprimeDensity.Covering
import CoprimeDensity.Seven

/-!
# The least number of primes for a complete covering with bound below one

The original classes cover every nonmultiple of 4096. Scaling the five classes of
the covering on moduli 2, 3, 4, 6 and 12 by 4096 covers the remaining integers.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- The original moduli together with the five scaled moduli. -/
def extendedModuli : Finset ℕ :=
  eightModuli ∪ ({8192, 12288, 16384, 24576, 49152} : Finset ℕ)

/-- Keep the old residues and use the scaled covering on the five new moduli. -/
def extendedResidues (m : ℕ) : ℕ :=
  if m ∈ ({8192, 12288, 16384, 24576, 49152} : Finset ℕ) then
    4096 * residue (m / 4096)
  else half m

theorem extended_valid {m : ℕ} (hm : m ∈ extendedModuli) : 1 < m := by
  rcases mem_union.mp hm with h | h
  · exact one_lt_eight h
  · simp only [mem_insert, mem_singleton] at h
    omega

theorem scaled_disjoint :
    Disjoint eightModuli ({8192, 12288, 16384, 24576, 49152} : Finset ℕ) := by
  refine disjoint_left.mpr fun m hm hs => ?_
  simp only [mem_insert, mem_singleton] at hs
  rcases mem_union.mp hm with h | h
  · have hd := even_dvd_total h
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  · have h2 : 2 ∣ m := by omega
    have hd := h2.trans (odd_dvd_total h)
    norm_num [coreNumber] at hd

/-- The extension preserves every old class. -/
theorem extended_old {m : ℕ} (hm : m ∈ eightModuli) : extendedResidues m = half m :=
  if_neg (disjoint_left.mp scaled_disjoint hm)

/-- The five new classes cover all multiples of 4096. -/
theorem extended_complete : ∀ x : ℕ, ∃ m ∈ extendedModuli, x ≡ extendedResidues m [MOD m] := by
  intro x
  by_cases h : ∃ m ∈ eightModuli, x ≡ half m [MOD m]
  · obtain ⟨m, hm, hx⟩ := h
    exact ⟨m, mem_union_left _ hm, by rw [extended_old hm]; exact hx⟩
  push Not at h
  obtain ⟨y, rfl⟩ := (show 4096 ∣ x from dvd_of_uncovered h 12 le_rfl)
  obtain ⟨d, hd, hy⟩ := covered y
  have hs : 4096 * d ∈ ({8192, 12288, 16384, 24576, 49152} : Finset ℕ) := by
    simp only [base, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨4096 * d, mem_union_right _ hs, ?_⟩
  rw [extendedResidues, if_pos hs, Nat.mul_div_cancel_left _ (by decide)]
  exact hy.mul_left' 4096

private theorem old_period_dvd : eightModuli.lcm id ∣ extendedModuli.lcm id := by
  refine lcm_dvd fun m hm => ?_
  have hm' : m ∈ extendedModuli := mem_union_left _ hm
  exact dvd_lcm (f := id) hm'

private theorem scaled_period_dvd : 49152 ∣ 4 * eightModuli.lcm id := by
  rw [lcm_eight]
  unfold coreNumber
  decide

private theorem new_period_dvd : extendedModuli.lcm id ∣ 4 * eightModuli.lcm id := by
  refine lcm_dvd fun m hm => ?_
  rcases mem_union.mp hm with h | h
  · exact (dvd_lcm (f := id) h).trans (dvd_mul_left _ _)
  · have hd : m ∣ 49152 := by
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    exact hd.trans scaled_period_dvd

private theorem same_primes {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (lower : a ∣ b) (upper : b ∣ 4 * a)
    (h : a.primeFactors = {2, 3, 5, 7, 11, 13, 17, 19}) :
    b.primeFactors = {2, 3, 5, 7, 11, 13, 17, 19} := by
  have h4 : (4 : ℕ) ≠ 0 := by decide
  have hu := Nat.primeFactors_mono upper (mul_ne_zero h4 ha)
  have hl := Nat.primeFactors_mono lower hb
  have pf4 : Nat.primeFactors 4 = {2} :=
    Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  rw [Nat.primeFactors_mul h4 ha, pf4, h] at hu
  rw [h] at hl
  exact Subset.antisymm (Subset.trans hu (by decide)) hl

/-- The old period divides the new period, which divides four times the old period. -/
theorem extended_primeFactors :
    (extendedModuli.lcm id).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19} := by
  have he : eightModuli.lcm id ≠ 0 := (lcm_pos fun _ hm => one_lt_eight hm).ne'
  have hx : extendedModuli.lcm id ≠ 0 := (lcm_pos fun _ hm => extended_valid hm).ne'
  exact same_primes he hx old_period_dvd new_period_dvd primeFactors_eight

theorem extended_primes : (extendedModuli.lcm id).primeFactors.card = 8 := by
  rw [extended_primeFactors]
  decide

/-- At an even modulus only old odd moduli can be coprime neighbours.
At a power of two all the old odd moduli are neighbours. -/
private theorem extended_neighbours {d : ℕ} (hd : 2 ∣ d) :
    trunc (coprimeTo eightModuli d) 2 ≤
      if d = 8192 ∨ d = 16384 then 0 else 101 / 80 := by
  have sub : coprimeTo eightModuli d ⊆ oddModuli := by
    intro m hm
    obtain ⟨hm, hc⟩ := mem_filter.1 hm
    exact (mem_union.1 hm).resolve_left fun he =>
      Nat.not_coprime_of_dvd_of_dvd one_lt_two hd (two_dvd he) hc
  split
  · rename_i h
    have eq : coprimeTo eightModuli d = oddModuli := by
      refine Subset.antisymm sub fun m hm => mem_filter.2 ⟨mem_union_right _ hm, ?_⟩
      have hc : Nat.Coprime 2 m := Nat.Coprime.of_dvd
        (show 2 ∣ 2 ^ 12 * 19 by norm_num) (odd_dvd_total hm) coprime_total
      rcases h with rfl | rfl
      · exact hc.pow_left 13
      · exact hc.pow_left 14
    rw [eq, trunc_two, trunc_one, sum_odd]
    linarith only [pairs_odd]
  · have h1 := coprimeSum_nonneg (coprimeTo eightModuli d) 1
    have h2 := (coprimeSum_mono sub 2).trans pairs_odd
    rw [trunc_two, trunc_one, ← coprimeSum_one]
    linarith only [h1, h2]

/-- The five extra moduli preserve the strict bound below one. -/
theorem extended_bound : bound extendedModuli < 1 := by
  let A : Finset ℕ := {8192, 12288, 16384, 24576, 49152}
  have ha : ∀ d ∈ A, 2 ∣ d := by
    intro d hd
    simp only [A, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have dis : Disjoint A eightModuli := scaled_disjoint.symm
  have hp := pivot (f := fun F => trunc F 3) (g := fun F => trunc F 2)
    (fun _ _ hm => trunc_insert hm 2) dis fun m hm n hn =>
      Nat.not_coprime_of_dvd_of_dvd one_lt_two (ha m hm) (ha n hn)
  have step : ∑ d ∈ A, 1 / (d : ℚ) * trunc (coprimeTo eightModuli d) 2 < 1 / 4096 := by
    calc
      _ ≤ ∑ d ∈ A, 1 / (d : ℚ) * (if d = 8192 ∨ d = 16384 then 0 else 101 / 80) :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
          (extended_neighbours (ha d hd)) (by positivity)
      _ < 1 / 4096 := by norm_num [A]
  change bound (eightModuli ∪ A) < 1
  rw [bound_eq, union_comm, hp]
  exact sub_lt_self _ (sub_pos.2 (step.trans trunc_eight))

/-- The five additional classes give a covering on the whole integer line. -/
theorem extended_integers (x : ℤ) :
    ∃ m ∈ extendedModuli, x ≡ extendedResidues m [ZMOD m] := by
  let L := extendedModuli.lcm id
  have pos : 0 < L := lcm_pos fun _ hm => extended_valid hm
  have nz : (L : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
  obtain ⟨m, hm, hy⟩ := extended_complete (x % (L : ℤ)).toNat
  have hd : m ∣ L := dvd_lcm (f := id) hm
  have hx := Int.natCast_modEq_iff.mpr hy
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)] at hx
  refine ⟨m, hm, ?_⟩
  exact ((Int.mod_modEq x L).symm.of_dvd (show (m : ℤ) ∣ L by exact_mod_cast hd)).trans hx

/-- Among complete coverings violating the bound, eight prime factors are necessary
and sufficient. The minimum counts the distinct prime factors of the common period. -/
theorem complete_cover_minimum :
    IsLeast {k : ℕ | ∃ (M : Finset ℕ) (r : ℕ → ℕ), (∀ m ∈ M, 1 < m) ∧
      (∀ x : ℤ, ∃ m ∈ M, x ≡ r m [ZMOD m]) ∧ bound M < 1 ∧
      (M.lcm id).primeFactors.card = k} 8 := by
  constructor
  · exact ⟨extendedModuli, extendedResidues, fun _ hm => extended_valid hm,
      extended_integers, extended_bound, extended_primes⟩
  · rintro k ⟨M, r, valid, covers, hb, rfl⟩
    by_contra! h
    have hL : ((M.lcm id : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (lcm_pos valid).ne'
    -- Complete coverage forces density one on the common period.
    have full : density M r = 1 := by
      unfold density
      rw [filter_true_of_mem fun x _ => ?_, card_range, div_self hL]
      obtain ⟨m, hm, hx⟩ := covers x
      exact ⟨m, hm, Int.natCast_modEq_iff.mp hx⟩
    exact (density_lt_one valid (by omega) hb (r := r)).ne full

end CoprimeDensity
