import Mathlib
import HadwigerAndPlane.RawSupersat

set_option autoImplicit false

/-!
# The exponent ledger of the collision criterion

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of prop:collision in Section 7 (pruning 136-179, eq:cell-pmax
181-202, the Gram characters 204-257, averaging and the exponent 259-291). Every "sufficiently large
n" and every `o(N)` of the source is an explicit hypothesis or an explicit term here. Definitions
and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `pruning_loss_le` (Section 7): the mass lost by discarding the cells of mass below `τ` is at most
  `L τ`.
* `fubini_pruning_exp`, `fubini_pruning_small` (eq:fubini-pruning):
  `2 |𝒦_n| L_n τ_n ≤ 2 ^ (1 + C n - N / 100) ≤ 2 ^ (-N / 200)` when `1 + C n ≤ N / 200`.
* `cell_pmax_le` (eq:cell-pmax): a point mass below `2 ^ (-(1 - 2ζ)(k + t) N)`, divided by a
  cell mass at least `τ_n`, is at most `2 ^ (-.95 t N)`, for `ζ = 1 / (1000 k_max)`.
* `gram_character_exp` (eq:gram-character-bound).
* `agreement_of_characters`, `agreement_lower` (Section 7): the agreement probability is at least
  `2 ^ (-s) (1 - 2 ^ s ε)`, and at least `2 ^ (-.02 N)` when `s ≤ N / 100`, `N ≥ 100`.
* `collision_assembly` (Section 7): the four-hole probability is at least
  `2 ^ (-((k_max + .03) N + (2 e₁ + e₂ + 1)))`, with the restriction loss `e₁`, the overlap loss
  `e₂` and `B` numerical options; `collision_contradiction`: with `assembly_margin` this exceeds
  `2 ^ (-100 g N)` when `2 e₁ + e₂ + 1 < (100 g - k_max - .03) N`.
* `cell_pmax_hyps_witness`, `agreement_hyps_witness`, `collision_assembly_hyps_witness`: fixed
  instances (regression guards, not evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

/-- Section 7: discarding, at every key `q`, the cells of mass below `τ` loses at most `L τ β(q)`
there, hence at most `L τ` after summing over keys with `∑ β ≤ 1`. -/
theorem pruning_loss_le {K R : Type*} [Fintype R] (S : Finset K) (a : K → R → ℝ) (β : K → ℝ)
    (L τ : ℝ) (hR : (Fintype.card R : ℝ) ≤ L) (hβ : ∀ q ∈ S, 0 ≤ β q)
    (hβ1 : ∑ q ∈ S, β q ≤ 1) (hτ : 0 ≤ τ) :
    ∑ q ∈ S, ∑ c ∈ univ.filter (fun c => a q c < τ), a q c * β q ≤ L * τ := by
  have hL : 0 ≤ L := le_trans (Nat.cast_nonneg _) hR
  calc ∑ q ∈ S, ∑ c ∈ univ.filter (fun c => a q c < τ), a q c * β q
      ≤ ∑ q ∈ S, L * τ * β q := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hβ q hq)
        calc ∑ c ∈ univ.filter (fun c => a q c < τ), a q c
            ≤ ∑ _c ∈ univ.filter (fun c => a q c < τ), τ :=
              Finset.sum_le_sum fun c hc => (Finset.mem_filter.1 hc).2.le
          _ = ((univ.filter (fun c => a q c < τ)).card : ℝ) * τ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ L * τ := by
              refine mul_le_mul_of_nonneg_right ?_ hτ
              exact le_trans (by exact_mod_cast Finset.card_le_univ _) hR
    _ = L * τ * ∑ q ∈ S, β q := by rw [Finset.mul_sum]
    _ ≤ L * τ * 1 := mul_le_mul_of_nonneg_left hβ1 (mul_nonneg hL hτ)
    _ = L * τ := mul_one _

/-- eq:fubini-pruning, first inequality: with `|𝒦_n| ≤ 2 ^ (k N)`, `L_n ≤ 2 ^ (C n)` and
`τ_n = 2 ^ (-(k + .01) N)`, `2 |𝒦_n| L_n τ_n ≤ 2 ^ (1 + C n - N / 100)`. -/
theorem fubini_pruning_exp {Kc Lc k C n N : ℝ} (hK : Kc ≤ 2 ^ (k * N)) (hL0 : 0 ≤ Lc)
    (hL : Lc ≤ 2 ^ (C * n)) :
    2 * Kc * Lc * (2 : ℝ) ^ (-((k + 1 / 100) * N)) ≤ 2 ^ (1 + C * n - N / 100) := by
  have hKL : Kc * Lc ≤ 2 ^ (k * N) * 2 ^ (C * n) := mul_le_mul hK hL hL0 (by positivity)
  calc 2 * Kc * Lc * (2 : ℝ) ^ (-((k + 1 / 100) * N))
      = 2 * (Kc * Lc) * (2 : ℝ) ^ (-((k + 1 / 100) * N)) := by ring
    _ ≤ 2 * (2 ^ (k * N) * 2 ^ (C * n)) * (2 : ℝ) ^ (-((k + 1 / 100) * N)) := by gcongr
    _ = 2 ^ (1 + C * n - N / 100) := by
        rw [show 1 + C * n - N / 100 = 1 + k * N + C * n + -((k + 1 / 100) * N) by ring,
          Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
        ring

/-- eq:fubini-pruning, second inequality: `2 ^ (1 + C n - N / 100) ≤ 2 ^ (-N / 200)` once
`1 + C n ≤ N / 200` (the source's "sufficiently large M₀ and n", made explicit). -/
theorem fubini_pruning_small {C n N : ℝ} (h : 1 + C * n ≤ N / 200) :
    (2 : ℝ) ^ (1 + C * n - N / 100) ≤ 2 ^ (-(N / 200)) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- eq:cell-pmax: with `ζ = 1 / (1000 k_max)`, `k ≤ k_max` and `t ≥ 1`, a point mass at most
`2 ^ (-(1 - 2ζ)(k + t) N)` divided by a cell mass at least `τ_n = 2 ^ (-(k + .01) N)` is at
most `2 ^ (-.95 t N)`. -/
theorem cell_pmax_le {kmax k t N p m : ℝ} (hkmax : 1 ≤ kmax) (hk : k ≤ kmax) (ht : 1 ≤ t)
    (hN : 0 ≤ N) (hp : p ≤ 2 ^ (-(1 - 2 * (1 / (1000 * kmax))) * (k + t) * N))
    (hm : 2 ^ (-((k + 1 / 100) * N)) ≤ m) :
    p / m ≤ 2 ^ (-(95 / 100) * t * N) := by
  set z := 1 / (1000 * kmax) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzk : z * kmax = 1 / 1000 := by
    rw [hz]
    field_simp
  have hz1 : z ≤ 1 / 1000 := by nlinarith
  have h1 : z * k ≤ 1 / 1000 := by nlinarith
  have h2 : z * t ≤ t / 1000 := by nlinarith
  have key : 0 ≤ 5 / 100 * t - 2 * (z * k) - 2 * (z * t) - 1 / 100 := by linarith
  have hexp : -(1 - 2 * z) * (k + t) * N ≤ -(95 / 100) * t * N + -((k + 1 / 100) * N) := by
    nlinarith [mul_nonneg hN key]
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [div_le_iff₀ hmpos]
  calc p ≤ 2 ^ (-(1 - 2 * z) * (k + t) * N) := hp
    _ ≤ 2 ^ (-(95 / 100) * t * N + -((k + 1 / 100) * N)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    _ = 2 ^ (-(95 / 100) * t * N) * 2 ^ (-((k + 1 / 100) * N)) := Real.rpow_add two_pos _ _
    _ ≤ 2 ^ (-(95 / 100) * t * N) * m := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The hypotheses of `cell_pmax_le` hold at `k_max = k = t = 1`, `N = 0`, `p = m = 1`
(regression guard, not evidence). -/
theorem cell_pmax_hyps_witness :
    (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 - 2 * (1 / (1000 * (1 : ℝ)))) * (1 + 1) * 0) ∧
      (2 : ℝ) ^ (-((1 + 1 / 100) * (0 : ℝ))) ≤ 1 := by
  constructor <;> simp

/-- eq:gram-character-bound:
`2 ^ (t N / 2) (2 ^ (-.95 t N) 2 ^ (-.95 t N)) ^ (1/2) = 2 ^ (-.45 t N)`,
and this is at most `2 ^ (-.45 N)` for `t ≥ 1`. -/
theorem gram_character_exp {t N : ℝ} (ht : 1 ≤ t) (hN : 0 ≤ N) :
    (2 : ℝ) ^ (t * N / 2) * ((2 : ℝ) ^ (-(95 / 100) * t * N) * 2 ^ (-(95 / 100) * t * N)) ^
        (1 / 2 : ℝ) = 2 ^ (-(45 / 100) * t * N) ∧
      (2 : ℝ) ^ (-(45 / 100) * t * N) ≤ 2 ^ (-(45 / 100) * N) := by
  constructor
  · rw [← Real.rpow_add two_pos, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add two_pos]
    congr 1
    ring
  · exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith [mul_nonneg hN (sub_nonneg.2 ht)])

/-- Section 7: the agreement indicator of `s` tested bits is `2 ^ (-s)` times the sum of the
character means; with at most `2 ^ s` characters, the trivial one of mean one, and every other mean
either one or of absolute value at most `ε`, the agreement is at least `2 ^ (-s) (1 - 2 ^ s ε)`. -/
theorem agreement_of_characters {Ch : Type*} [Fintype Ch] (s ε : ℝ) (χ₀ : Ch)
    (mean : Ch → ℝ) (hcard : (Fintype.card Ch : ℝ) ≤ 2 ^ s) (hε : 0 ≤ ε) (h0 : mean χ₀ = 1)
    (hm : ∀ χ, mean χ = 1 ∨ |mean χ| ≤ ε) :
    2 ^ (-s) * (1 - 2 ^ s * ε) ≤ 2 ^ (-s) * ∑ χ, mean χ := by
  classical
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ χ₀), h0]
  have hb : ∀ χ ∈ univ.erase χ₀, -ε ≤ mean χ := fun χ _ => by
    rcases hm χ with h | h
    · rw [h]
      linarith
    · exact (abs_le.1 h).1
  have hsum := Finset.sum_le_sum hb
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hc : ((Fintype.card Ch - 1 : ℕ) : ℝ) ≤ 2 ^ s :=
    le_trans (by exact_mod_cast Nat.sub_le _ _) hcard
  nlinarith [mul_le_mul_of_nonneg_right hc hε]

/-- Section 7 in finitary form: for `s ≤ N / 100` and `N ≥ 100`,
`2 ^ (-s) (1 - 2 ^ s 2 ^ (-.45 N)) ≥ 2 ^ (-s - 1) ≥ 2 ^ (-.02 N)`. -/
theorem agreement_lower {s N : ℝ} (hs : s ≤ N / 100) (hN : 100 ≤ N) :
    (2 : ℝ) ^ (-(2 / 100) * N) ≤ 2 ^ (-s) * (1 - 2 ^ s * 2 ^ (-(45 / 100) * N)) := by
  have h1 : (2 : ℝ) ^ s * 2 ^ (-(45 / 100) * N) ≤ 1 / 2 := by
    rw [← Real.rpow_add two_pos]
    calc (2 : ℝ) ^ (s + -(45 / 100) * N) ≤ 2 ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by
          rw [Real.rpow_neg_one]
          norm_num
  calc (2 : ℝ) ^ (-(2 / 100) * N) ≤ 2 ^ (-s + -1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 2 ^ (-s) * (1 / 2) := by
        rw [Real.rpow_add two_pos, Real.rpow_neg_one]
        norm_num
    _ ≤ 2 ^ (-s) * (1 - 2 ^ s * 2 ^ (-(45 / 100) * N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The hypotheses of `agreement_of_characters` hold on `Unit` with `s = ε = 0` and mean one
(regression guard, not evidence). -/
theorem agreement_hyps_witness :
    ((Fintype.card Unit : ℕ) : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) ∧
      ∀ χ : Unit, (fun _ => (1 : ℝ)) χ = 1 ∨ |(fun _ => (1 : ℝ)) χ| ≤ 0 := by
  constructor
  · simp
  · intro _
    left
    rfl

/-- Section 7, finitary: the overlap loss `e₂` (one option of `B`), the pruning loss of
eq:fubini-pruning, the agreement `2 ^ (-.02 N)` on retained cells and the restriction of relative
mass `2 ^ (-e₁)` (two draws) give four cross holes with probability at least
`2 ^ (-((k_max + .03) N + (2 e₁ + e₂ + 1)))`. Here `coll` is the accepted key collision probability
(`overlap = |𝒦_n| coll`, `overlap_eq_card_mul`), `collR` the retained one, `Pt` the four-hole
probability under `σ̃²` and `P` under `σ²`. -/
theorem collision_assembly {kmax k N Kc B e1 e2 coll collR Pt P : ℝ} (hk : k ≤ kmax)
    (hN : 0 ≤ N) (hK0 : 0 < Kc) (hK : Kc ≤ 2 ^ (k * N)) (hB : 1 ≤ B) (he2 : 0 ≤ e2)
    (hcoll : 2 ^ (-e2) / (B * Kc) ≤ coll) (hR : coll - 2 ^ (-(N / 200)) / Kc ≤ collR)
    (hprune : B * 2 ^ (e2 + 1) ≤ 2 ^ (N / 200)) (hPt : 2 ^ (-(2 / 100) * N) * collR ≤ Pt)
    (hP : 2 ^ (-(2 * e1)) * Pt ≤ P) :
    2 ^ (-((kmax + 3 / 100) * N + (2 * e1 + e2 + 1))) ≤ P := by
  set a := (2 : ℝ) ^ (e2 + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : 1 ≤ a := Real.one_le_rpow one_le_two (by linarith)
  have hB0 : 0 < B := by linarith
  have hb0 : (0 : ℝ) < 2 ^ (N / 200) := by positivity
  have he2' : (2 : ℝ) ^ (-e2) = 2 / a := by
    rw [ha, show -e2 = 1 - (e2 + 1) by ring, Real.rpow_sub two_pos, Real.rpow_one]
  have hloss : 2 ^ (-(N / 200)) / Kc ≤ 1 / (a * (B * Kc)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hprune hK0.le]
  have hcoll' : 2 ^ (-e2) / (B * Kc) = 2 * (1 / (a * (B * Kc))) := by
    rw [he2', div_div]
    ring
  have hcollR : 1 / (a * (B * Kc)) ≤ collR := by linarith
  have hBle : B ≤ 2 ^ (N / 100) := by
    have h1 : B ≤ 2 ^ (N / 200) := by nlinarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have hKle : Kc ≤ 2 ^ (kmax * N) :=
    hK.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
  have hBK : a * (B * Kc) ≤ a * (2 ^ (N / 100) * 2 ^ (kmax * N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hBle hKle hK0.le (by positivity)) ha0.le
  have hsplit : (2 : ℝ) ^ (-((kmax + 3 / 100) * N + (2 * e1 + e2 + 1))) =
      2 ^ (-(2 * e1)) * (2 ^ (-(2 / 100) * N) * (1 / (a * (2 ^ (N / 100) * 2 ^ (kmax * N))))) := by
    rw [ha, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, one_div,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [hsplit]
  calc 2 ^ (-(2 * e1)) * (2 ^ (-(2 / 100) * N) * (1 / (a * (2 ^ (N / 100) * 2 ^ (kmax * N)))))
      ≤ 2 ^ (-(2 * e1)) * (2 ^ (-(2 / 100) * N) * (1 / (a * (B * Kc)))) := by
        gcongr
    _ ≤ 2 ^ (-(2 * e1)) * (2 ^ (-(2 / 100) * N) * collR) := by gcongr
    _ ≤ 2 ^ (-(2 * e1)) * Pt := by gcongr
    _ ≤ P := hP

/-- The contradiction of Section 7 with Section 14: once `2 e₁ + e₂ + 1 < (100 g - k_max - .03) N`,
the bound of `collision_assembly` exceeds `2 ^ (-100 g N)`. -/
theorem collision_contradiction {g kmax N e1 e2 P : ℝ}
    (hP : 2 ^ (-((kmax + 3 / 100) * N + (2 * e1 + e2 + 1))) ≤ P)
    (he : 2 * e1 + e2 + 1 < (100 * g - kmax - 3 / 100) * N) :
    (2 : ℝ) ^ (-(100 * g * N)) < P :=
  (assembly_margin he).trans_le hP

/-- The hypotheses of `collision_assembly` hold at `k_max = k = e₁ = e₂ = 0`, `N = 400`,
`|𝒦_n| = B = coll = 1` (regression guard, not evidence). -/
theorem collision_assembly_hyps_witness :
    ∃ kmax k N Kc B e1 e2 coll collR Pt P : ℝ, k ≤ kmax ∧ 0 ≤ N ∧ 0 < Kc ∧
      Kc ≤ 2 ^ (k * N) ∧ 1 ≤ B ∧ 0 ≤ e2 ∧ 2 ^ (-e2) / (B * Kc) ≤ coll ∧
      coll - 2 ^ (-(N / 200)) / Kc ≤ collR ∧ B * 2 ^ (e2 + 1) ≤ 2 ^ (N / 200) ∧
      2 ^ (-(2 / 100) * N) * collR ≤ Pt ∧ 2 ^ (-(2 * e1)) * Pt ≤ P := by
  refine ⟨0, 0, 400, 1, 1, 0, 0, 1, 1 - 2 ^ (-((400 : ℝ) / 200)) / 1,
    2 ^ (-(2 / 100) * (400 : ℝ)) * (1 - 2 ^ (-((400 : ℝ) / 200)) / 1),
    2 ^ (-(2 * (0 : ℝ))) * (2 ^ (-(2 / 100) * (400 : ℝ)) * (1 - 2 ^ (-((400 : ℝ) / 200)) / 1)),
    le_rfl, by norm_num, one_pos, by simp, le_rfl, le_rfl, by simp, le_rfl, ?_, le_rfl, le_rfl⟩
  rw [show (0 : ℝ) + 1 = 1 by norm_num, show (400 : ℝ) / 200 = 1 + 1 by norm_num,
    Real.rpow_add two_pos, Real.rpow_one]
  norm_num

end HadwigerAndPlane
