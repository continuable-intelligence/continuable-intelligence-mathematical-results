import Mathlib

set_option autoImplicit false

/-!
# Entropy minimizer

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, Lemma
lem:entropy-support, Section 3, a finite form of Csiszar's information projection) is read as
literature and credited. The claim's Lean is not read. Our proofs avoid derivatives: the right
derivative `-∞` of the paper is replaced by an exact mixture bound with an explicit step, and the
first-order condition by a tangent bound and a limit of a finite sum.

All parameters are arguments: a finite type `Ω`, a reference vector `q > 0` (its total mass is not
used), and a nonempty compact convex set `P` of probability vectors (`P ⊆ stdSimplex ℝ Ω`).

* `relEnt ρ q = ∑ x, ρ x * log (ρ x / q x)` (mathlib's `Real.log 0 = 0` gives `0 log 0 = 0`).
* `exists_isMinOn_relEnt`: a minimizer exists (continuity and compactness).
* `relEnt_mix_le`: `D(ρ_t) ≤ (1 - t) D(ρ) + t D(ρ') + t log t · ρ'(ρ = 0)`.
* `pos_of_isMinOn_relEnt` (support assertion), `firstOrder_of_isMinOn`,
  `relEnt_sub_eq` (exact identity), `relEnt_le_sub_of_isMinOn` (three-point inequality),
  `neg_log_le_relEnt` (restriction bound), `neg_log_le_relEnt_sub` (the entropy increment used by
  the fingerprints), `entropy_support_of_isMinOn` and `entropy_support` (the lemma, bundled).
* `entropy_support_hyps_witness`: the hypotheses are satisfiable (a fixed instance, a regression
  guard).
-/

namespace HadwigerAndPlane

open Real Filter Topology

/-- Relative entropy of finite vectors, `D(ρ ‖ q) = ∑ x, ρ x log (ρ x / q x)`. -/
noncomputable def relEnt {Ω : Type*} [Fintype Ω] (ρ q : Ω → ℝ) : ℝ :=
  ∑ x, ρ x * log (ρ x / q x)

/-- `a log (a / b) = a log a - a log b` for `b ≠ 0` and every real `a`. -/
theorem mul_log_div_eq (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    a * log (a / b) = a * log a - a * log b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [log_div ha hb]; ring

theorem relEnt_eq {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) {q : Ω → ℝ} (hq : ∀ x, q x ≠ 0) :
    relEnt ρ q = ∑ x, ρ x * log (ρ x) - ∑ x, ρ x * log (q x) := by
  rw [relEnt, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => mul_log_div_eq _ (hq x)

theorem continuous_relEnt {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : ∀ x, q x ≠ 0) :
    Continuous fun ρ : Ω → ℝ => relEnt ρ q := by
  simp_rw [relEnt_eq _ hq]
  exact (continuous_finsetSum _ fun x _ => Real.continuous_mul_log.comp (continuous_apply x)).sub
    (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)

/-- A minimizer of `D(· ‖ q)` on a nonempty compact set exists. -/
theorem exists_isMinOn_relEnt {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)} (hPc : IsCompact P)
    (hPn : P.Nonempty) {q : Ω → ℝ} (hq : ∀ x, 0 < q x) :
    ∃ ρ ∈ P, IsMinOn (fun σ => relEnt σ q) P ρ :=
  hPc.exists_isMinOn hPn (continuous_relEnt fun x => (hq x).ne').continuousOn

/-- Pointwise mixture bound: convexity of `y log y` where `a > 0`, and the exact identity
`(t b) log (t b) = t (b log b) + t b log t` where `a = 0`. -/
theorem mul_log_mix_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) * log ((1 - t) * a + t * b) ≤
      (1 - t) * (a * log a) + t * (b * log b) + (if a = 0 then t * b * log t else 0) := by
  split_ifs with h
  · subst h
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rcases eq_or_ne b 0 with rfl | hb'
    · simp
    refine le_of_eq ?_
    rw [show (1 - t) * 0 + t * b = t * b by ring, log_mul ht hb']
    ring
  · have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
      (sub_nonneg.2 ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    linarith

/-- Mixture bound (a finite form of the right derivative `-∞` at new support points):
`D(ρ_t ‖ q) ≤ (1 - t) D(ρ ‖ q) + t D(ρ' ‖ q) + t log t · c` with `c = ∑_{ρ x = 0} ρ' x`. -/
theorem relEnt_mix_le {Ω : Type*} [Fintype Ω] {ρ ρ' q : Ω → ℝ} (hq : ∀ x, q x ≠ 0)
    (hρ : ∀ x, 0 ≤ ρ x) (hρ' : ∀ x, 0 ≤ ρ' x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    relEnt ((1 - t) • ρ + t • ρ') q ≤ (1 - t) * relEnt ρ q + t * relEnt ρ' q +
      t * log t * ∑ x, (if ρ x = 0 then ρ' x else 0) := by
  rw [relEnt_eq _ hq, relEnt_eq _ hq, relEnt_eq _ hq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ x, ((1 - t) * ρ x + t * ρ' x) * log ((1 - t) * ρ x + t * ρ' x) ≤
      (1 - t) * (ρ x * log (ρ x)) + t * (ρ' x * log (ρ' x)) +
        t * log t * (if ρ x = 0 then ρ' x else 0) := by
    intro x
    have := mul_log_mix_le (hρ x) (hρ' x) ht0 ht1
    split_ifs at this ⊢ <;> linarith
  have h2 : ∑ x, ((1 - t) * ρ x + t * ρ' x) * log ((1 - t) * ρ x + t * ρ' x) ≤
      (1 - t) * ∑ x, ρ x * log (ρ x) + t * ∑ x, ρ' x * log (ρ' x) +
        t * log t * ∑ x, (if ρ x = 0 then ρ' x else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => h1 x
  have h3 : ∑ x, ((1 - t) * ρ x + t * ρ' x) * log (q x) =
      (1 - t) * ∑ x, ρ x * log (q x) + t * ∑ x, ρ' x * log (q x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3]
  linarith

/-- (i), support assertion: a minimizer is positive wherever some member of `P` is. -/
theorem pos_of_isMinOn_relEnt {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPv : Convex ℝ P) {q : Ω → ℝ} (hq : ∀ x, 0 < q x)
    {ρ : Ω → ℝ} (hρP : ρ ∈ P) (hmin : IsMinOn (fun σ => relEnt σ q) P ρ)
    {ρ' : Ω → ℝ} (hρ'P : ρ' ∈ P) {x : Ω} (hx : 0 < ρ' x) : 0 < ρ x := by
  have hρ0 := (hPs hρP).1
  have hρ'0 := (hPs hρ'P).1
  refine lt_of_le_of_ne (hρ0 x) fun h0 => ?_
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ y, (if ρ y = 0 then ρ' y else 0) := ⟨_, rfl⟩
  have hcx : ρ' x ≤ c := by
    have h := Finset.single_le_sum (f := fun y => if ρ y = 0 then ρ' y else 0)
      (fun y _ => by split_ifs; exacts [hρ'0 y, le_rfl]) (Finset.mem_univ x)
    simpa [hc, h0.symm] using h
  have hcpos : 0 < c := lt_of_lt_of_le hx hcx
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = relEnt ρ' q - relEnt ρ q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = exp (-(|Δ| + 1) / c) := ⟨_, rfl⟩
  have habs := le_abs_self Δ
  have ht0 : 0 < t := ht ▸ exp_pos _
  have ht1 : t < 1 := by
    rw [ht, exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith [abs_nonneg Δ]) hcpos
  have hlog : log t * c = -(|Δ| + 1) := by
    rw [ht, log_exp, div_mul_cancel₀ _ hcpos.ne']
  have hmix : (1 - t) • ρ + t • ρ' ∈ P := hPv hρP hρ'P (by linarith) ht0.le (by ring)
  have hm : relEnt ρ q ≤ relEnt ((1 - t) • ρ + t • ρ') q := isMinOn_iff.mp hmin _ hmix
  have hb := relEnt_mix_le (fun y => (hq y).ne') hρ0 hρ'0 ht0.le ht1.le
  rw [← hc] at hb
  have key : 0 ≤ t * (Δ + log t * c) := by rw [hΔ]; nlinarith
  rw [hlog] at key
  have hneg : Δ + -(|Δ| + 1) < 0 := by linarith
  exact absurd key (not_le.2 (mul_neg_of_pos_of_neg ht0 hneg))

/-- Absolute continuity of every member of `P` with respect to a minimizer. -/
theorem eq_zero_of_isMinOn_relEnt {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPv : Convex ℝ P) {q : Ω → ℝ} (hq : ∀ x, 0 < q x)
    {ρ : Ω → ℝ} (hρP : ρ ∈ P) (hmin : IsMinOn (fun σ => relEnt σ q) P ρ)
    {ρ' : Ω → ℝ} (hρ'P : ρ' ∈ P) (x : Ω) (h0 : ρ x = 0) : ρ' x = 0 := by
  by_contra hne
  have := pos_of_isMinOn_relEnt hPs hPv hq hρP hmin hρ'P
    (lt_of_le_of_ne ((hPs hρ'P).1 x) (Ne.symm hne))
  linarith

/-- Tangent bound for `y log y`: `y log y - a log a ≤ (y - a)(log y + 1)` for `a ≥ 0 < y`. -/
theorem mul_log_sub_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    y * log y - a * log a ≤ (y - a) * (log y + 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [show (y - 0) * (log y + 1) = y * log y - 0 * log 0 + y by ring]
    linarith
  · have h := log_le_sub_one_of_pos (div_pos hy ha')
    rw [log_div hy.ne' ha'.ne'] at h
    have h2 : a * (log y - log a) ≤ a * (y / a - 1) := mul_le_mul_of_nonneg_left h ha
    have h3 : a * (y / a - 1) = y - a := by field_simp
    rw [h3] at h2
    linarith

/-- First-order condition at a minimizer: `0 ≤ ∑ x, (ρ' x - ρ x) log (ρ x / q x)`. -/
theorem firstOrder_of_isMinOn {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPv : Convex ℝ P) {q : Ω → ℝ} (hq : ∀ x, 0 < q x)
    {ρ : Ω → ℝ} (hρP : ρ ∈ P) (hmin : IsMinOn (fun σ => relEnt σ q) P ρ)
    {ρ' : Ω → ℝ} (hρ'P : ρ' ∈ P) :
    0 ≤ ∑ x, (ρ' x - ρ x) * log (ρ x / q x) := by
  have hρ0 := (hPs hρP).1
  have hρ'0 := (hPs hρ'P).1
  have hsum : ∑ x, ρ x = 1 := (hPs hρP).2
  have hsum' : ∑ x, ρ' x = 1 := (hPs hρ'P).2
  have hac := eq_zero_of_isMinOn_relEnt hPs hPv hq hρP hmin hρ'P
  have hq' : ∀ x, q x ≠ 0 := fun x => (hq x).ne'
  let F : ℝ → ℝ := fun t => ∑ x, (ρ' x - ρ x) * (log ((1 - t) * ρ x + t * ρ' x) - log (q x))
  have hF0 : F 0 = ∑ x, (ρ' x - ρ x) * log (ρ x / q x) := by
    simp only [F, sub_zero, one_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_ne (ρ x) 0 with h | h
    · simp [h, hac x h]
    · rw [log_div h (hq' x)]
  have hFpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F t := by
    rintro t ⟨ht0, ht1⟩
    have hmix : (1 - t) • ρ + t • ρ' ∈ P := hPv hρP hρ'P (by linarith) ht0.le (by ring)
    have hm : relEnt ρ q ≤ relEnt ((1 - t) • ρ + t • ρ') q := isMinOn_iff.mp hmin _ hmix
    rw [relEnt_eq _ hq', relEnt_eq _ hq'] at hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
    have hpt : ∀ x, ((1 - t) * ρ x + t * ρ' x) * log ((1 - t) * ρ x + t * ρ' x) -
        ρ x * log (ρ x) ≤ t * ((ρ' x - ρ x) * (log ((1 - t) * ρ x + t * ρ' x) + 1)) := by
      intro x
      rcases eq_or_ne (ρ x) 0 with h | h
      · simp [h, hac x h]
      · have hpos : 0 < ρ x := lt_of_le_of_ne (hρ0 x) (Ne.symm h)
        have hy : 0 < (1 - t) * ρ x + t * ρ' x := by
          have : 0 < (1 - t) * ρ x := mul_pos (by linarith) hpos
          nlinarith [hρ'0 x]
        have := mul_log_sub_le (hρ0 x) hy
        calc _ ≤ _ := this
          _ = _ := by ring
    have hsumpt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsumpt
    have hlin : ∑ x, (ρ' x - ρ x) * (log ((1 - t) * ρ x + t * ρ' x) + 1) =
        F t + ∑ x, (ρ' x - ρ x) * log (q x) := by
      have h1 : ∑ x, (ρ' x - ρ x) = 0 := by rw [Finset.sum_sub_distrib, hsum, hsum']; ring
      have h2 : ∀ x, (ρ' x - ρ x) * (log ((1 - t) * ρ x + t * ρ' x) + 1) =
          (ρ' x - ρ x) * (log ((1 - t) * ρ x + t * ρ' x) - log (q x)) +
            (ρ' x - ρ x) * log (q x) + (ρ' x - ρ x) := fun x => by ring
      simp only [F, h2, Finset.sum_add_distrib, h1, add_zero]
    have hlq : ∑ x, ((1 - t) * ρ x + t * ρ' x) * log (q x) =
        ∑ x, ρ x * log (q x) + t * ∑ x, (ρ' x - ρ x) * log (q x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hlin] at hsumpt
    rw [hlq] at hm
    have key : t * 0 ≤ t * F t := by linarith
    exact le_of_mul_le_mul_left key ht0
  have hcont : Tendsto F (𝓝 0) (𝓝 (F 0)) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    rcases eq_or_ne (ρ x) 0 with h | h
    · simp only [h, hac x h, sub_self, zero_mul]
      exact tendsto_const_nhds
    · refine ContinuousAt.mul continuousAt_const (ContinuousAt.sub (ContinuousAt.log ?_ ?_)
        continuousAt_const)
      · fun_prop
      · simpa using h
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ F t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht using hFpos t ht
  rw [← hF0]
  exact ge_of_tendsto (hcont.mono_left nhdsWithin_le_nhds) hev

/-- Exact identity: `D(ρ' ‖ q) - D(ρ ‖ q) = D(ρ' ‖ ρ) + ∑ x, (ρ' x - ρ x) log (ρ x / q x)` when `ρ'`
vanishes wherever `ρ` does. -/
theorem relEnt_sub_eq {Ω : Type*} [Fintype Ω] {ρ ρ' q : Ω → ℝ} (hq : ∀ x, q x ≠ 0)
    (hac : ∀ x, ρ x = 0 → ρ' x = 0) :
    relEnt ρ' q - relEnt ρ q = relEnt ρ' ρ + ∑ x, (ρ' x - ρ x) * log (ρ x / q x) := by
  simp only [relEnt, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_ne (ρ x) 0 with h | h
  · simp [h, hac x h]
  · rw [mul_log_div_eq _ (hq x), mul_log_div_eq _ (hq x), mul_log_div_eq _ h, log_div h (hq x)]
    ring

/-- (ii), three-point inequality: `D(ρ' ‖ ρ) ≤ D(ρ' ‖ q) - D(ρ ‖ q)` at a minimizer `ρ`. -/
theorem relEnt_le_sub_of_isMinOn {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPv : Convex ℝ P) {q : Ω → ℝ} (hq : ∀ x, 0 < q x)
    {ρ : Ω → ℝ} (hρP : ρ ∈ P) (hmin : IsMinOn (fun σ => relEnt σ q) P ρ)
    {ρ' : Ω → ℝ} (hρ'P : ρ' ∈ P) :
    relEnt ρ' ρ ≤ relEnt ρ' q - relEnt ρ q := by
  rw [relEnt_sub_eq (fun x => (hq x).ne') (eq_zero_of_isMinOn_relEnt hPs hPv hq hρP hmin hρ'P)]
  linarith [firstOrder_of_isMinOn hPs hPv hq hρP hmin hρ'P]

/-- (iii), restriction bound: if `ρ'` is a probability vector supported in `S` and `ρ > 0` wherever
`ρ' > 0`, then `-log ρ(S) ≤ D(ρ' ‖ ρ)`. -/
theorem neg_log_le_relEnt {Ω : Type*} [Fintype Ω] {ρ ρ' : Ω → ℝ} (S : Finset Ω)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ'0 : ∀ x, 0 ≤ ρ' x) (hsum' : ∑ x, ρ' x = 1)
    (hac : ∀ x, 0 < ρ' x → 0 < ρ x) (hS : ∀ x, ρ' x ≠ 0 → x ∈ S) :
    -log (∑ x ∈ S, ρ x) ≤ relEnt ρ' ρ := by
  have hoff : ∀ x, x ∉ S → ρ' x = 0 := fun x hx => by
    by_contra h
    exact hx (hS x h)
  have hS1 : ∑ x ∈ S, ρ' x = 1 := by
    rw [← hsum']
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hoff x hx
  have hD : relEnt ρ' ρ = ∑ x ∈ S, ρ' x * log (ρ' x / ρ x) := by
    rw [relEnt]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hoff x hx]).symm
  obtain ⟨x0, hx0S, hx0⟩ : ∃ x ∈ S, 0 < ρ' x := by
    by_contra! h
    have : ∑ x ∈ S, ρ' x ≤ 0 := Finset.sum_nonpos h
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ x ∈ S, ρ x := ⟨_, rfl⟩
  have hspos : 0 < s :=
    hs ▸ lt_of_lt_of_le (hac x0 hx0) (Finset.single_le_sum (fun x _ => hρ0 x) hx0S)
  have hpt : ∀ x ∈ S, ρ' x * (1 - log s) - ρ x / s ≤ ρ' x * log (ρ' x / ρ x) := by
    intro x _
    rcases eq_or_lt_of_le (hρ'0 x) with h | h
    · rw [← h]
      have := div_nonneg (hρ0 x) hspos.le
      simp only [zero_mul, zero_div, log_zero, mul_zero, zero_sub]
      linarith
    · have hρx := hac x h
      have hz : 0 < ρ x / (s * ρ' x) := by positivity
      have hl := log_le_sub_one_of_pos hz
      rw [log_div hρx.ne' (by positivity), log_mul hspos.ne' h.ne'] at hl
      rw [log_div h.ne' hρx.ne']
      have h2 : ρ' x * (log (ρ x) - (log s + log (ρ' x))) ≤ ρ' x * (ρ x / (s * ρ' x) - 1) :=
        mul_le_mul_of_nonneg_left hl h.le
      have h3 : ρ' x * (ρ x / (s * ρ' x) - 1) = ρ x / s - ρ' x := by field_simp
      rw [h3] at h2
      linarith
  have hL : ∑ x ∈ S, (ρ' x * (1 - log s) - ρ x / s) = -log s := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hS1, ← hs,
      div_self hspos.ne']
    ring
  rw [hD, ← hs]
  linarith [Finset.sum_le_sum hpt]

/-- The entropy increment of the fingerprints (Section 3): at a minimizer `ρ`, every `ρ' ∈ P`
supported in `S` has `D(ρ' ‖ q) - D(ρ ‖ q) ≥ -log ρ(S)`. -/
theorem neg_log_le_relEnt_sub {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPv : Convex ℝ P) {q : Ω → ℝ} (hq : ∀ x, 0 < q x)
    {ρ : Ω → ℝ} (hρP : ρ ∈ P) (hmin : IsMinOn (fun σ => relEnt σ q) P ρ)
    {ρ' : Ω → ℝ} (hρ'P : ρ' ∈ P) (S : Finset Ω) (hS : ∀ x, ρ' x ≠ 0 → x ∈ S) :
    -log (∑ x ∈ S, ρ x) ≤ relEnt ρ' q - relEnt ρ q :=
  (neg_log_le_relEnt S (hPs hρP).1 (hPs hρ'P).1 (hPs hρ'P).2
    (fun _ hx => pos_of_isMinOn_relEnt hPs hPv hq hρP hmin hρ'P hx) hS).trans
    (relEnt_le_sub_of_isMinOn hPs hPv hq hρP hmin hρ'P)

/-- lem:entropy-support (Section 3) for a given minimizer `ρ`: (i) `ρ` is positive on the union of
the supports of `P`; (ii) `D(ρ' ‖ q) - D(ρ ‖ q) ≥ D(ρ' ‖ ρ)`; (iii) `D(ρ' ‖ ρ) ≥ -log ρ(S)` for `ρ'`
supported in `S`. -/
theorem entropy_support_of_isMinOn {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPv : Convex ℝ P) {q : Ω → ℝ} (hq : ∀ x, 0 < q x)
    {ρ : Ω → ℝ} (hρP : ρ ∈ P) (hmin : IsMinOn (fun σ => relEnt σ q) P ρ) :
    (∀ ρ' ∈ P, ∀ x, 0 < ρ' x → 0 < ρ x) ∧
      (∀ ρ' ∈ P, relEnt ρ' ρ ≤ relEnt ρ' q - relEnt ρ q) ∧
      (∀ ρ' ∈ P, ∀ S : Finset Ω, (∀ x, ρ' x ≠ 0 → x ∈ S) →
        -log (∑ x ∈ S, ρ x) ≤ relEnt ρ' ρ) :=
  ⟨fun _ hρ'P _ hx => pos_of_isMinOn_relEnt hPs hPv hq hρP hmin hρ'P hx,
    fun _ hρ'P => relEnt_le_sub_of_isMinOn hPs hPv hq hρP hmin hρ'P,
    fun _ hρ'P S hS => neg_log_le_relEnt S (hPs hρP).1 (hPs hρ'P).1 (hPs hρ'P).2
      (fun _ hx => pos_of_isMinOn_relEnt hPs hPv hq hρP hmin hρ'P hx) hS⟩

/-- lem:entropy-support with the existence of the minimizer. -/
theorem entropy_support {Ω : Type*} [Fintype Ω] {P : Set (Ω → ℝ)}
    (hPs : P ⊆ stdSimplex ℝ Ω) (hPc : IsCompact P) (hPv : Convex ℝ P) (hPn : P.Nonempty)
    {q : Ω → ℝ} (hq : ∀ x, 0 < q x) :
    ∃ ρ ∈ P, IsMinOn (fun σ => relEnt σ q) P ρ ∧
      (∀ ρ' ∈ P, ∀ x, 0 < ρ' x → 0 < ρ x) ∧
      (∀ ρ' ∈ P, relEnt ρ' ρ ≤ relEnt ρ' q - relEnt ρ q) ∧
      (∀ ρ' ∈ P, ∀ S : Finset Ω, (∀ x, ρ' x ≠ 0 → x ∈ S) →
        -log (∑ x ∈ S, ρ x) ≤ relEnt ρ' ρ) := by
  obtain ⟨ρ, hρP, hmin⟩ := exists_isMinOn_relEnt hPc hPn hq
  exact ⟨ρ, hρP, hmin, entropy_support_of_isMinOn hPs hPv hq hρP hmin⟩

/-- The hypotheses of `entropy_support` are satisfiable: the whole simplex on `Fin 2` with the
uniform reference vector (fixed instance, a regression guard). -/
theorem entropy_support_hyps_witness :
    stdSimplex ℝ (Fin 2) ⊆ stdSimplex ℝ (Fin 2) ∧ IsCompact (stdSimplex ℝ (Fin 2)) ∧
      Convex ℝ (stdSimplex ℝ (Fin 2)) ∧ (stdSimplex ℝ (Fin 2)).Nonempty ∧
      ∀ x : Fin 2, 0 < (fun _ => (1 / 2 : ℝ)) x :=
  ⟨subset_rfl, isCompact_stdSimplex ℝ (Fin 2), convex_stdSimplex ℝ (Fin 2),
    ⟨_, single_mem_stdSimplex ℝ 0⟩, fun _ => by norm_num⟩

end HadwigerAndPlane
