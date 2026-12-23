import Mathlib
import HadwigerAndPlane.MixerAbstract

set_option autoImplicit false

/-!
# The count condition of the uniform mixing forms for all large `n`

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: eq:mixer-parameters (Section 5), the corank bound and the union over at
most `2 ^ (A n) g 2 ^ b` choices (Section 5), the rank bound of part (ii) and the final union
(Section 5). Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not
used.

* `mixer_hcount_part_one`: the bad mass of part (i) is below one half once
  `c + m₀ (s + 1) + log_q G + 2 ≤ (s + 1 - A) n`.
* `mixer_hcount_part_two`: the bad mass of part (ii) on a `d × d` block with `2 r < d` is at most
  one half once `c' + log_q G' + 2 ≤ d`.
* `mixerN0` and `mixer_hcount_of_le`: the count condition `hcount` of `generic_mixers_abstract`
  holds for all `n ≥ mixerN0 …` (a closed form) with one square size `d = n / 2` and
  `r = ⌈n / 5⌉ - 1` in part (ii).
* `paper_mixer_params`: the source's parameters satisfy `A < s₀ + 1 ≤ m₀`.
* `generic_mixers_large_n`: `generic_mixers_abstract` for all `n ≥ mixerN0 …`.
* `mixer_hcount_hyps_witness`, `generic_mixers_large_n_hyps_witness`: the hypotheses hold at
  one fixed instance (regression guards, not evidence).
-/

namespace HadwigerAndPlane

open Matrix

section MixerCount

/-- (Section 5): with `A < s + 1 ≤ m₀` and at most `q ^ (A n) G` read-offs, twice the bad count of
part (i) stays below `q ^ (m₀ n)` once `c + m₀ (s + 1) + log_q G + 2 ≤ (s + 1 - A) n`. -/
theorem mixer_hcount_part_one {q A s m₀ c n N G : ℕ} (hq : 2 ≤ q) (hm : s + 1 ≤ m₀)
    (hN : N ≤ q ^ (A * n) * G)
    (hn : c + m₀ * (s + 1) + Nat.log q G + 2 ≤ (s + 1 - A) * n) :
    2 * (N * (q ^ c * (q ^ (m₀ * (s + 1)) * q ^ ((m₀ - (s + 1)) * n)))) < q ^ (m₀ * n) := by
  have hq1 : 1 < q := by omega
  have hqpos : 0 < q := by omega
  have hG : G < q ^ (Nat.log q G + 1) := Nat.lt_pow_succ_log_self hq1 G
  have hX := pow_pos hqpos (c + m₀ * (s + 1))
  have hkey : 2 * (G * q ^ (c + m₀ * (s + 1))) < q ^ ((s + 1 - A) * n) := by
    calc 2 * (G * q ^ (c + m₀ * (s + 1)))
        ≤ q * (G * q ^ (c + m₀ * (s + 1))) := Nat.mul_le_mul_right _ hq
      _ < q * (q ^ (Nat.log q G + 1) * q ^ (c + m₀ * (s + 1))) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hG hX) hqpos
      _ = q ^ (c + m₀ * (s + 1) + Nat.log q G + 2) := by ring
      _ ≤ q ^ ((s + 1 - A) * n) := Nat.pow_le_pow_right hqpos hn
  have hexp : m₀ * n = A * n + (s + 1 - A) * n + (m₀ - (s + 1)) * n := by
    rw [← add_mul, ← add_mul]
    congr 1
    have : A ≤ s + 1 := by
      by_contra h
      have h' : s + 1 - A = 0 := by omega
      rw [h', zero_mul] at hn
      omega
    omega
  calc 2 * (N * (q ^ c * (q ^ (m₀ * (s + 1)) * q ^ ((m₀ - (s + 1)) * n))))
      ≤ 2 * (q ^ (A * n) * G * (q ^ c * (q ^ (m₀ * (s + 1)) * q ^ ((m₀ - (s + 1)) * n)))) := by
        gcongr
    _ = q ^ (A * n) * (2 * (G * q ^ (c + m₀ * (s + 1)))) * q ^ ((m₀ - (s + 1)) * n) := by
        rw [pow_add]
        ring
    _ < q ^ (A * n) * q ^ ((s + 1 - A) * n) * q ^ ((m₀ - (s + 1)) * n) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hkey (pow_pos hqpos _))
          (pow_pos hqpos _)
    _ = q ^ (m₀ * n) := by rw [hexp, pow_add, pow_add]

/-- (Section 5): on a `d × d` block with `2 r < d` and at most `G'` read-offs, twice the bad count
of part (ii) is at most `q ^ (d d)` once `c' + log_q G' + 2 ≤ d`. -/
theorem mixer_hcount_part_two {q d r c' N' G' : ℕ} (hq : 2 ≤ q) (hr : 2 * r < d)
    (hd : c' + Nat.log q G' + 2 ≤ d) (hN' : N' ≤ G') :
    2 * (N' * (q ^ c' * q ^ ((d + d) * r))) ≤ q ^ (d * d) := by
  have hq1 : 1 < q := by omega
  have hqpos : 0 < q := by omega
  have hG : G' < q ^ (Nat.log q G' + 1) := Nat.lt_pow_succ_log_self hq1 G'
  obtain ⟨t, rfl⟩ : ∃ t, d = 2 * r + t + 1 := ⟨d - 2 * r - 1, by omega⟩
  set d := 2 * r + t + 1 with hd'
  have hX := pow_pos hqpos c'
  have hkey : 2 * (G' * q ^ c') < q ^ d := by
    calc 2 * (G' * q ^ c') ≤ q * (G' * q ^ c') := Nat.mul_le_mul_right _ hq
      _ < q * (q ^ (Nat.log q G' + 1) * q ^ c') :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hG hX) hqpos
      _ = q ^ (c' + Nat.log q G' + 2) := by ring
      _ ≤ q ^ d := Nat.pow_le_pow_right hqpos hd
  have hexp : d * d = (d + d) * r + d * (t + 1) := by rw [hd']; ring
  have hle : q ^ d ≤ q ^ (d * (t + 1)) :=
    Nat.pow_le_pow_right hqpos (Nat.le_mul_of_pos_right d (Nat.succ_pos t))
  calc 2 * (N' * (q ^ c' * q ^ ((d + d) * r)))
      ≤ 2 * (G' * (q ^ c' * q ^ ((d + d) * r))) := by gcongr
    _ = 2 * (G' * q ^ c') * q ^ ((d + d) * r) := by ring
    _ ≤ q ^ d * q ^ ((d + d) * r) := Nat.mul_le_mul_right _ hkey.le
    _ ≤ q ^ (d * (t + 1)) * q ^ ((d + d) * r) := Nat.mul_le_mul_right _ hle
    _ = q ^ (d * d) := by rw [hexp, pow_add, mul_comm]

/-- Two halves of the count: `2 a < X`, `2 b ≤ Y` and `0 < Y` give `a Y + b X < X Y`. -/
theorem add_mul_lt_of_halves {X Y a b : ℕ} (ha : 2 * a < X) (hb : 2 * b ≤ Y) (hY : 0 < Y) :
    a * Y + b * X < X * Y := by
  nlinarith

def mixerN0 (q A s m₀ c c' G G' : ℕ) : ℕ :=
  max ((c + m₀ * (s + 1) + Nat.log q G + 2 + (s + 1 - A - 1)) / (s + 1 - A))
    (2 * (c' + Nat.log q G' + 2))

/-- (Section 5): for every `n ≥ mixerN0 q A s m₀ c c' G G'` the count condition `hcount` of
`generic_mixers_abstract` holds with `N ≤ q ^ (A n) G` read-offs in part (i) and `N' ≤ G'` read-offs
in part (ii) on blocks of side `d = n / 2` with `r = ⌈n / 5⌉ - 1`. -/
theorem mixer_hcount_of_le {q A s m₀ c c' G G' n N N' : ℕ} (hq : 2 ≤ q) (hA : A < s + 1)
    (hm : s + 1 ≤ m₀) (hN : N ≤ q ^ (A * n) * G) (hN' : N' ≤ G')
    (hn : mixerN0 q A s m₀ c c' G G' ≤ n) :
    N * (q ^ c * (q ^ (m₀ * (s + 1)) * q ^ ((m₀ - (s + 1)) * n))) * q ^ (n / 2 * (n / 2)) +
        N' * (q ^ c' * q ^ ((n / 2 + n / 2) * ((n + 4) / 5 - 1))) * q ^ (m₀ * n) <
      q ^ (m₀ * n) * q ^ (n / 2 * (n / 2)) := by
  have hδ : 0 < s + 1 - A := by omega
  have h1 := le_of_max_le_left hn
  have h2 := le_of_max_le_right hn
  have hn1 : c + m₀ * (s + 1) + Nat.log q G + 2 ≤ (s + 1 - A) * n := by
    rw [Nat.div_le_iff_le_mul_add_pred hδ] at h1
    omega
  refine add_mul_lt_of_halves (mixer_hcount_part_one hq hm hN hn1)
    (mixer_hcount_part_two hq (by omega) (by omega) hN') (pow_pos (by omega) _)

theorem paper_mixer_params {A K g J : ℕ} (hg : 2 ≤ g) (hK : 1 ≤ K)
    (hJ : 100 * (4 * A + K ^ 2 + 1) < J) :
    A < 4 * A + 1 ∧ 4 * A + 1 ≤ 4 * J * (g - 1) * K := by
  refine ⟨by omega, ?_⟩
  have hg1 : 1 ≤ g - 1 := by omega
  have hJ' : 4 * A + 1 ≤ J := by nlinarith
  calc 4 * A + 1 ≤ J := hJ'
    _ ≤ J * (4 * (g - 1) * K) :=
        Nat.le_mul_of_pos_right J (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    _ = 4 * J * (g - 1) * K := by ring

/-- Satisfiability of the hypotheses of `mixer_hcount_of_le` at one fixed instance (regression
guard, not evidence): `q = 2`, `A = s = c = c' = 0`, `m₀ = 1`, `G = G' = N = N' = 1`, `n = 4`. -/
theorem mixer_hcount_hyps_witness :
    2 ≤ 2 ∧ 0 < 0 + 1 ∧ 0 + 1 ≤ 1 ∧ 1 ≤ 2 ^ (0 * 4) * 1 ∧ 1 ≤ 1 ∧
      mixerN0 2 0 0 1 0 0 1 1 ≤ 4 := by
  refine ⟨le_rfl, Nat.one_pos, le_rfl, by norm_num, le_rfl, ?_⟩
  simp [mixerN0, Nat.log_one_right]

variable {K : Type*} [Field K]

theorem generic_mixers_large_n [Fintype K] {Ω ι ι' : Type*} [AddCommGroup Ω] [Module K Ω]
    [Finite Ω] {A m₀ n s c c' G G' : ℕ} (I : Finset ι) (I' : Finset ι')
    (φ : ι → Ω →ₗ[K] Matrix (Fin m₀) (Fin n) K) (P : ι → Matrix (Fin m₀) (Fin m₀) K)
    (χ : ι' → Ω →ₗ[K] Matrix (Fin (n / 2)) (Fin (n / 2)) K)
    (hφ : ∀ i ∈ I, m₀ * n ≤ c + Module.finrank K (LinearMap.range (φ i)))
    (hχ : ∀ i ∈ I', n / 2 * (n / 2) ≤ c' + Module.finrank K (LinearMap.range (χ i)))
    (hA : A < s + 1) (hm : s + 1 ≤ m₀)
    (hI : I.card ≤ Fintype.card K ^ (A * n) * G) (hI' : I'.card ≤ G')
    (hn : mixerN0 (Fintype.card K) A s m₀ c c' G G' ≤ n) :
    ∃ ω : Ω, (∀ i ∈ I, m₀ - (φ i ω).rank ≤ s ∧
        (P i).rank ≤ ((φ i ω)ᵀ * P i * φ i ω).rank + 2 * s) ∧
      ∀ i ∈ I', (n + 4) / 5 - 1 < (χ i ω).rank := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  exact generic_mixers_abstract I I' φ P χ hφ hχ (mixer_hcount_of_le hq hA hm hI hI' hn)

/-- Satisfiability of the hypotheses of `generic_mixers_large_n` at one fixed instance (regression
guard, not evidence): `K = ZMod 2`, `n = 4`, `Ω = K^(1 × 4) × K^(2 × 2)`, `φ = fst`,
`χ = snd`, one index in each part, `m₀ = 1`, `A = s = c = c' = 0`, `G = G' = 1`. -/
theorem generic_mixers_large_n_hyps_witness :
    (1 * 4 ≤ 0 + Module.finrank (ZMod 2) (LinearMap.range
        (LinearMap.fst (ZMod 2) (Matrix (Fin 1) (Fin 4) (ZMod 2))
          (Matrix (Fin (4 / 2)) (Fin (4 / 2)) (ZMod 2))))) ∧
    (4 / 2 * (4 / 2) ≤ 0 + Module.finrank (ZMod 2) (LinearMap.range
        (LinearMap.snd (ZMod 2) (Matrix (Fin 1) (Fin 4) (ZMod 2))
          (Matrix (Fin (4 / 2)) (Fin (4 / 2)) (ZMod 2))))) ∧
    0 < 0 + 1 ∧ 0 + 1 ≤ 1 ∧
    (Finset.univ : Finset Unit).card ≤ Fintype.card (ZMod 2) ^ (0 * 4) * 1 ∧
    (Finset.univ : Finset Unit).card ≤ 1 ∧
    mixerN0 (Fintype.card (ZMod 2)) 0 0 1 0 0 1 1 ≤ 4 := by
  refine ⟨?_, ?_, Nat.one_pos, le_rfl, by simp, by simp, ?_⟩
  · rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, Module.finrank_matrix]
    simp
  · rw [LinearMap.range_eq_top.2 LinearMap.snd_surjective, finrank_top, Module.finrank_matrix]
    simp
  · simp [mixerN0, ZMod.card, Nat.log_one_right]

end MixerCount

end HadwigerAndPlane
