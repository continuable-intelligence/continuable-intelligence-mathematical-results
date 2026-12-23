import Mathlib
import HadwigerAndPlane.Supersaturation

set_option autoImplicit false

/-!
# The count law at the paper's parameters, and the quantitative core of the two peelings

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: eq:early-constants, eq:parameter-order and eq:raw-space-size (Section 2),
and Lemma lem:peeling with its proof (Section 4). Definitions and proofs are ours, from mathlib
alone; the Lean code of the claim is not used. All parameters are arguments.

* Count law (used by `hcount_of_params`, hence the count condition of
  `exists_cm_lt_of_supersaturation_units`): `ceil_log_div_le` bounds the fingerprint length,
  `paper_hL` proves `100 (w L + 1) < 2 ^ (c N)` for all large `N` when `w = a N ^ 2 + b`,
  `B = 2 ^ (D N)` and `ε = 2 ^ (-e N)` with `0 < e < c`, and `hcount_paper` gives the whole count
  condition for every raw space with `log₂ |Ω| ≤ a N ^ 2 + b`, at `m = 2 ^ (c N)`,
  `A = 2 ^ 1000`, `4 c ≤ D`. The paper's values are `c = 1000 g`, `e = 100 g`, `D = 4000 g`,
  `g = 10 ^ 9 + 1` (`paper_params_witness`).
* Peeling, part (a): `peeling_rank_lt` (eq:peeling-rank-comparison, `(ζ - ε) u < D + ζ`) and
  `leaf_density_le` (a leaf of rank at most `K₁` has density at most `2 ^ ((D + K₁ + 1) N)`).
* Peeling, part (b): `trim_discard_le` (the discarded leaves carry at most `θ` of the
  restricted mass) and `trim_leaf_minentropy` (renormalizing by a retained mass at least
  `2 ^ (-ζ N)` turns `2 ^ (-(1 - ζ) t N)` into `2 ^ (-(1 - 2 ζ) t N)`).
* Fixed instances (regression guards, not evidence): `paper_params_witness`,
  `peeling_hyps_witness`, `trim_hyps_witness`.
-/

namespace HadwigerAndPlane

open Real Filter

section CountLaw

/-- `x ≤ -log (1 - x)` for `x < 1`. -/
theorem le_neg_log_one_sub {x : ℝ} (hx : x < 1) : x ≤ -log (1 - x) := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.2 hx)
  linarith

/-- The fingerprint length of the paper: with `B = 2 ^ (D N)` and `ε = 2 ^ (-e N)`,
`⌈log B / (-log (1 - ε))⌉₊ ≤ D N 2 ^ (e N)`. -/
theorem ceil_log_div_le (D e N : ℕ) (he : 0 < e) (hN : 0 < N) :
    ⌈log ((2 : ℝ) ^ (D * N)) / (-log (1 - ((2 : ℝ) ^ (e * N))⁻¹))⌉₊ ≤ D * N * 2 ^ (e * N) := by
  have hpow : (1 : ℝ) < 2 ^ (e * N) := one_lt_pow₀ one_lt_two (Nat.mul_pos he hN).ne'
  have hx0 : (0 : ℝ) < ((2 : ℝ) ^ (e * N))⁻¹ := by positivity
  have hx1 : ((2 : ℝ) ^ (e * N))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  have hden := le_neg_log_one_sub hx1
  have hl2 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < log 2 := log_pos one_lt_two
  apply Nat.ceil_le.2
  rw [Real.log_pow]
  calc ((D * N : ℕ) : ℝ) * log 2 / (-log (1 - ((2 : ℝ) ^ (e * N))⁻¹))
      ≤ ((D * N : ℕ) : ℝ) * log 2 / ((2 : ℝ) ^ (e * N))⁻¹ :=
        div_le_div_of_nonneg_left (by positivity) hx0 hden
    _ ≤ ((D * N : ℕ) : ℝ) * 1 / ((2 : ℝ) ^ (e * N))⁻¹ := by gcongr
    _ = ((D * N * 2 ^ (e * N) : ℕ) : ℝ) := by
        rw [div_inv_eq_mul, mul_one]
        push_cast
        ring

/-- A cubic is eventually below `2 ^ N`. -/
theorem eventually_mul_pow_three_lt (K : ℝ) : ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ 3 < 2 ^ N := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 3 (by norm_num : (1 : ℝ) < 2)
  have hK : 0 < |K| + 1 := by positivity
  filter_upwards [h.bound (inv_pos.2 hK)] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hN
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have e1 : K * (N : ℝ) ^ 3 ≤ |K| * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self K) hN3
  have e2 : |K| * (N : ℝ) ^ 3 ≤ |K| * ((|K| + 1)⁻¹ * 2 ^ N) :=
    mul_le_mul_of_nonneg_left hN (abs_nonneg K)
  have e3 : |K| * ((|K| + 1)⁻¹ * 2 ^ N) < 2 ^ N := by
    rw [← mul_assoc, ← div_eq_mul_inv]
    have h4 : |K| / (|K| + 1) < 1 := (div_lt_one hK).2 (by linarith)
    calc |K| / (|K| + 1) * 2 ^ N < 1 * 2 ^ N := mul_lt_mul_of_pos_right h4 h2
      _ = 2 ^ N := one_mul _
  linarith

theorem paper_hL (a b c e D : ℕ) (he : 0 < e) (hec : e < c) :
    ∀ᶠ N : ℕ in atTop, 100 * ((a * N ^ 2 + b) *
      (1 + ⌈log ((2 : ℝ) ^ (D * N)) / (-log (1 - ((2 : ℝ) ^ (e * N))⁻¹))⌉₊) + 1) <
      2 ^ (c * N) := by
  filter_upwards [eventually_mul_pow_three_lt (((100 * ((a + b) * (1 + D) + 1) : ℕ) : ℝ)),
    eventually_ge_atTop 1] with N hN hN1
  have hQ := ceil_log_div_le D e N he hN1
  generalize ⌈log ((2 : ℝ) ^ (D * N)) / (-log (1 - ((2 : ℝ) ^ (e * N))⁻¹))⌉₊ = Q at hQ ⊢
  have hE : 1 ≤ 2 ^ (e * N) := Nat.one_le_two_pow
  generalize hEdef : 2 ^ (e * N) = E at hQ hE
  have hcN : 2 ^ (c * N) ≥ 2 ^ N * E := by
    rw [← hEdef, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have hN' : 100 * ((a + b) * (1 + D) + 1) * N ^ 3 < 2 ^ N := by exact_mod_cast hN
  have hA : a * N ^ 2 + b ≤ (a + b) * N ^ 2 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
    nlinarith
  have hB : 1 + D * N ≤ (1 + D) * N := by nlinarith
  have hC : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
  have hP : (a * N ^ 2 + b) * (1 + D * N) + 1 ≤ ((a + b) * (1 + D) + 1) * N ^ 3 :=
    calc (a * N ^ 2 + b) * (1 + D * N) + 1 ≤ (a + b) * N ^ 2 * ((1 + D) * N) + N ^ 3 :=
          add_le_add (Nat.mul_le_mul hA hB) hC
      _ = ((a + b) * (1 + D) + 1) * N ^ 3 := by ring
  have h1 : (a * N ^ 2 + b) * (1 + Q) + 1 ≤ ((a * N ^ 2 + b) * (1 + D * N) + 1) * E := by
    have h2 : (a * N ^ 2 + b) * (1 + Q) ≤ (a * N ^ 2 + b) * (1 + D * N * E) := by gcongr
    have h3 : (a * N ^ 2 + b) * (1 + D * N * E) + 1 ≤
        ((a * N ^ 2 + b) * (1 + D * N) + 1) * E := by
      have h4 : a * N ^ 2 + b ≤ (a * N ^ 2 + b) * E := Nat.le_mul_of_pos_right _ hE
      nlinarith
    omega
  calc 100 * ((a * N ^ 2 + b) * (1 + Q) + 1)
      ≤ 100 * (((a * N ^ 2 + b) * (1 + D * N) + 1) * E) := by gcongr
    _ ≤ 100 * ((((a + b) * (1 + D) + 1) * N ^ 3) * E) := by gcongr
    _ = (100 * ((a + b) * (1 + D) + 1) * N ^ 3) * E := by ring
    _ < 2 ^ N * E := Nat.mul_lt_mul_of_pos_right hN' (by omega)
    _ ≤ 2 ^ (c * N) := hcN

/-- `|Ω| ≤ 2 ^ s` gives the hypothesis `|Ω| ^ 2 + 1 ≤ 2 ^ w` of `hcount_of_params` at
`w = 2 s + 1`. -/
theorem sq_add_one_le_two_pow {n s : ℕ} (h : n ≤ 2 ^ s) : n ^ 2 + 1 ≤ 2 ^ (2 * s + 1) := by
  have h1 : 1 ≤ (2 ^ s) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos s)
  calc n ^ 2 + 1 ≤ (2 ^ s) ^ 2 + (2 ^ s) ^ 2 := by gcongr
    _ = 2 ^ (2 * s + 1) := by ring

theorem hcount_paper (a b c e D : ℕ) (he : 0 < e) (hec : e < c) (hD : 4 * c ≤ D) :
    ∀ᶠ N : ℕ in atTop, ∀ (Ω : Type) [Fintype Ω], Fintype.card Ω ≤ 2 ^ (a * N ^ 2 + b) →
      ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log ((2 : ℝ) ^ (D * N)) / (-log (1 - ((2 : ℝ) ^ (e * N))⁻¹))⌉₊).card : ℝ) *
        (((2 ^ (c * N)).choose ⌈((2 ^ (c * N) : ℕ) : ℚ) / 200⌉₊ : ℝ) /
            ((2 : ℝ) ^ 1000) ^ ⌈((2 ^ (c * N) : ℕ) : ℚ) / 200⌉₊ +
          ((2 ^ (c * N) : ℕ) : ℝ) ^ (2 * ⌈((2 ^ (c * N) : ℕ) : ℚ) / 200⌉₊) /
            ((2 : ℝ) ^ (D * N)) ^ ⌈((2 ^ (c * N) : ℕ) : ℚ) / 200⌉₊) < 1 := by
  filter_upwards [paper_hL (2 * a) (2 * b + 1) c e D he hec, eventually_ge_atTop 1] with N hL hN1
  intro Ω _ hΩ
  have hw := sq_add_one_le_two_pow hΩ
  have hwe : 2 * (a * N ^ 2 + b) + 1 = 2 * a * N ^ 2 + (2 * b + 1) := by ring
  rw [hwe] at hw
  have hm : 2 ≤ 2 ^ (c * N) :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (c * N) := Nat.pow_le_pow_right two_pos (Nat.mul_pos (by omega) hN1)
  have hB : (((2 ^ (c * N) : ℕ) : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (D * N) := by
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by nlinarith)
  have hA : (2 : ℝ) ^ 400 ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ one_le_two (by norm_num)
  exact hcount_of_params hA hB hm hw hL

/-- Fixed instance (regression guard, not evidence): the hypotheses of `paper_hL` and
`hcount_paper` hold at the paper's values `e = 100 g`, `c = 1000 g`, `D = 4000 g`,
`g = 10 ^ 9 + 1` (eq:early-constants), and the raw-space bound holds for a one-point space. -/
theorem paper_params_witness :
    0 < 100 * (10 ^ 9 + 1) ∧ 100 * (10 ^ 9 + 1) < 1000 * (10 ^ 9 + 1) ∧
      4 * (1000 * (10 ^ 9 + 1)) ≤ 4000 * (10 ^ 9 + 1) ∧ Fintype.card (Fin 1) ≤ 2 ^ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by simp⟩

end CountLaw

section Peel

variable {X : Type*}

/-- Lemma lem:peeling (a), eq:peeling-rank-comparison (Section 4): a part `S` of cumulative rank `u`
whose mass exceeds `2 ^ (-ζ N - (1 - ζ) u N)`, under the density cap `σ ≤ 2 ^ (D N) ν` and the
reference image cap `ν(S) ≤ 2 ^ (-(1 - ε) u N)`, has `(ζ - ε) u < D + ζ`. -/
theorem peeling_rank_lt {σ ν : X → ℝ} {S : Finset X} {D ζ ε u N : ℝ} (hN : 0 < N)
    (hcap : ∀ x ∈ S, σ x ≤ (2 : ℝ) ^ (D * N) * ν x)
    (href : ∑ x ∈ S, ν x ≤ (2 : ℝ) ^ (-(1 - ε) * u * N))
    (hmass : (2 : ℝ) ^ (-ζ * N - (1 - ζ) * u * N) < ∑ x ∈ S, σ x) :
    (ζ - ε) * u < D + ζ := by
  have h1 : ∑ x ∈ S, σ x ≤ (2 : ℝ) ^ (D * N) * ∑ x ∈ S, ν x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcap
  have h2 : (2 : ℝ) ^ (D * N) * ∑ x ∈ S, ν x ≤ (2 : ℝ) ^ (D * N + -(1 - ε) * u * N) := by
    rw [Real.rpow_add two_pos]
    exact mul_le_mul_of_nonneg_left href (by positivity)
  have h3 := (Real.rpow_lt_rpow_left_iff one_lt_two).1 (lt_of_lt_of_le hmass (h1.trans h2))
  have h4 : (-ζ - (1 - ζ) * u) * N < (D - (1 - ε) * u) * N := by linarith
  have h5 := lt_of_mul_lt_mul_right h4 hN.le
  linarith

/-- Lemma lem:peeling (a), the leaf density (Section 4): a leaf of rank `u ≤ K₁` with mass above
`2 ^ (-ζ N - (1 - ζ) u N)` has normalized law at most `2 ^ ((D + K₁ + 1) N) ν`. -/
theorem leaf_density_le {σ ν : X → ℝ} {S : Finset X} {D ζ u K₁ N : ℝ} (hN : 0 ≤ N)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hu0 : 0 ≤ u) (hu : u ≤ K₁) (hν : ∀ x ∈ S, 0 ≤ ν x)
    (hcap : ∀ x ∈ S, σ x ≤ (2 : ℝ) ^ (D * N) * ν x)
    (hmass : (2 : ℝ) ^ (-ζ * N - (1 - ζ) * u * N) < ∑ x ∈ S, σ x) :
    ∀ x ∈ S, σ x / ∑ y ∈ S, σ y ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x := by
  intro x hx
  have hpos : 0 < (2 : ℝ) ^ (-ζ * N - (1 - ζ) * u * N) := by positivity
  have hS : 0 < ∑ y ∈ S, σ y := hpos.trans hmass
  rw [div_le_iff₀ hS]
  have hexp : -((K₁ + 1) * N) ≤ -ζ * N - (1 - ζ) * u * N := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hζ1) hN) (sub_nonneg.2 hu),
      mul_nonneg (mul_nonneg hζ0 hN) (hu0.trans hu), mul_nonneg (sub_nonneg.2 hζ1) hN]
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x :=
    mul_nonneg (by positivity) (hν x hx)
  have hsplit : (2 : ℝ) ^ (D * N) * ν x =
      (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x * (2 : ℝ) ^ (-((K₁ + 1) * N)) := by
    rw [mul_right_comm, ← Real.rpow_add two_pos,
      show (D + K₁ + 1) * N + -((K₁ + 1) * N) = D * N by ring]
  calc σ x ≤ (2 : ℝ) ^ (D * N) * ν x := hcap x hx
    _ = (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x * (2 : ℝ) ^ (-((K₁ + 1) * N)) := hsplit
    _ ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x * (2 : ℝ) ^ (-ζ * N - (1 - ζ) * u * N) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp) hA
    _ ≤ (2 : ℝ) ^ ((D + K₁ + 1) * N) * ν x * ∑ y ∈ S, σ y :=
        mul_le_mul_of_nonneg_left hmass.le hA

/-- Lemma lem:peeling (b), the discard (Section 4): for leaf weights summing to one and retained
fractions `q`, the leaves with `q λ < θ` carry at most `θ` of the restricted mass, hence at most
`θ / q̄` of the restricted law, `q̄ = ∑ w q`. -/
theorem trim_discard_le {ι : Type*} (s : Finset ι) (w q : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hq : 0 < ∑ i ∈ s, w i * q i) :
    ∑ i ∈ s.filter (fun i => q i < θ), w i * q i ≤ θ ∧
      (∑ i ∈ s.filter (fun i => q i < θ), w i * q i) / ∑ i ∈ s, w i * q i ≤
        θ / ∑ i ∈ s, w i * q i := by
  have h : ∑ i ∈ s.filter (fun i => q i < θ), w i * q i ≤ θ :=
    calc ∑ i ∈ s.filter (fun i => q i < θ), w i * q i
        ≤ ∑ i ∈ s.filter (fun i => q i < θ), w i * θ := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          exact mul_le_mul_of_nonneg_left hi.2.le (hw i hi.1)
      _ = (∑ i ∈ s.filter (fun i => q i < θ), w i) * θ := by rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ s, w i) * θ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i hi _ => hw i hi) hθ
      _ = θ := by rw [hsum, one_mul]
  exact ⟨h, div_le_div_of_nonneg_right h hq.le⟩

/-- Lemma lem:peeling (b), the min-entropy after trimming (Section 4): an event of leaf probability
at most `2 ^ (-(1 - ζ) t N)`, renormalized by a retained mass `q ≥ 2 ^ (-ζ N)`, has probability at
most `2 ^ (-(1 - 2 ζ) t N)` for `t ≥ 1`. -/
theorem trim_leaf_minentropy {p q ζ t N : ℝ} (hN : 0 ≤ N) (hζ : 0 ≤ ζ) (ht : 1 ≤ t)
    (hp : p ≤ (2 : ℝ) ^ (-(1 - ζ) * t * N)) (hq : (2 : ℝ) ^ (-ζ * N) ≤ q) :
    p / q ≤ (2 : ℝ) ^ (-(1 - 2 * ζ) * t * N) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  calc p / q ≤ (2 : ℝ) ^ (-(1 - ζ) * t * N) / q := div_le_div_of_nonneg_right hp hq0.le
    _ ≤ (2 : ℝ) ^ (-(1 - ζ) * t * N) / (2 : ℝ) ^ (-ζ * N) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (2 : ℝ) ^ (-(1 - ζ) * t * N - -ζ * N) := (Real.rpow_sub two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ (-(1 - 2 * ζ) * t * N) := by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        nlinarith [mul_nonneg (mul_nonneg hζ hN) (sub_nonneg.2 ht)]

/-- Fixed instance (regression guard, not evidence): the hypotheses of `peeling_rank_lt` and
`leaf_density_le` hold on one point with `σ = ν = 1`, `D = N = ζ = 1`, `ε = u = K₁ = 0`. -/
theorem peeling_hyps_witness :
    (∀ x ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) * 1) * 1) ∧
      ∑ _x ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 - 0) * (0 : ℝ) * 1) ∧
      (2 : ℝ) ^ (-(1 : ℝ) * 1 - (1 - 1) * 0 * 1) <
        ∑ _x ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) := by
  refine ⟨fun _ _ => by norm_num, by simp, ?_⟩
  rw [show (-(1 : ℝ) * 1 - (1 - 1) * 0 * 1) = -1 by norm_num]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- Fixed instance (regression guard, not evidence): the hypotheses of `trim_discard_le` hold on
one leaf with `w = q = 1`, `θ = 0`, and those of `trim_leaf_minentropy` at `p = 0`, `q = 1`,
`ζ = N = 0`, `t = 1`. -/
theorem trim_hyps_witness :
    (∑ _i ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) = 1 ∧
      0 < ∑ _i ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) * 1) ∧
      ((0 : ℝ) ≤ (2 : ℝ) ^ (-(1 - 0) * (1 : ℝ) * 0) ∧ (2 : ℝ) ^ (-(0 : ℝ) * 0) ≤ 1) := by
  refine ⟨⟨by simp, by simp⟩, by positivity, by simp⟩

end Peel

end HadwigerAndPlane
