import LiebThirringSum.BlochJoint

/-!
# Potentials as certificates of the joint inequality on Dirichlet boxes

The constrained kinetic energy of a density is the supremum over potentials `W` of
`∫ W ρ - Tr(-d² - W)₋`. A potential enters the kernel through a form certificate: functions
`e_i` of norm at most one, numbers `λ_i ≤ 0` and the form inequality
`∫ ‖v'‖² - ∫ W ‖v‖² ≥ ∑_i λ_i ‖⟨e_i, v⟩‖²` for every admissible `v` vanishing at the ends of
the box. Bessel's inequality then gives `∑_j ν_j ∫ ‖u_j'‖² ≥ ∫ W ρ + ∑_i λ_i` for every
orthonormal family with occupations in `[0, 1]` whose members vanish at the ends; the spectral
content of `W` (the number and the size of the negative eigenvalues of `-d² - W`) lives in the
form inequality alone.

A density that vanishes at the integers cuts the line into Dirichlet boxes, so one certificate on
`[0, 1]`, translated to every period, proves `JointLattice` at that density once
`K₃^cl X³ ≤ 3 N² (∫₀¹ W φ² + ∑_i λ_i)`.

* `integral_window`: a function vanishing off `(a, b)` has the same integral over the window;
* `shift_integral`: `∫₀¹ f(x + k) = ∫ₖ^{k+1} f`;
* `box_dual`: the dual law on one box;
* `BoxCertificate`: a form certificate on `[0, 1]`;
* `jointLattice_of_boxCertificate`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- A continuous function vanishing off `(a, b)`, `0 ≤ a ≤ b ≤ L`, has the same integral over
`[0, L]` and over `[a, b]`. -/
theorem integral_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) {F : ℝ → E} (hF : Continuous F)
    (h0 : ∀ x, x ∉ Ioo a b → F x = 0) :
    ∫ x in (0 : ℝ)..L, F x = ∫ x in a..b, F x := by
  have h1 : ∫ x in (0 : ℝ)..a, F x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun x hx ↦ ?_]
    · simp
    rw [uIcc_of_le ha] at hx
    exact h0 x fun h ↦ by linarith [h.1, hx.2]
  have h2 : ∫ x in b..L, F x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun x hx ↦ ?_]
    · simp
    rw [uIcc_of_le hb] at hx
    exact h0 x fun h ↦ by linarith [h.2, hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a)
      (hF.intervalIntegrable a L),
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a b)
      (hF.intervalIntegrable b L), h1, h2, zero_add, add_zero]

/-- The dual law on a Dirichlet box `[a, b]` inside the window `[0, L]`: a form certificate
`(W, e, λ)` for the members with `ν_j ≠ 0` gives `∫ₐᵇ W ρ + ∑_i λ_i ≤ ∑_j ν_j ∫ₐᵇ ‖u_j'‖²`. -/
theorem box_dual {L a b : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hb : b ≤ L) {m K : ℕ}
    (u u' : Fin m → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1)
    {W : ℝ → ℝ} (hW : IntervalIntegrable W volume a b)
    (e : Fin K → ℝ → ℂ) (he : ∀ i, Continuous (e i)) (he0 : ∀ i x, x ∉ Ioo a b → e i x = 0)
    (he1 : ∀ i, ∫ x in a..b, ‖e i x‖ ^ 2 ≤ 1) (lam : Fin K → ℝ) (hlam : ∀ i, lam i ≤ 0)
    (hform : ∀ j, ν j ≠ 0 →
      ∑ i, lam i * ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2
        ≤ (∫ x in a..b, ‖u' j x‖ ^ 2) - ∫ x in a..b, W x * ‖u j x‖ ^ 2) :
    (∫ x in a..b, W x * ∑ j, ν j * ‖u j x‖ ^ 2) + ∑ i, lam i
      ≤ ∑ j, ν j * ∫ x in a..b, ‖u' j x‖ ^ 2 := by
  have hbes : ∀ i, ∑ j, ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2 ≤ 1 := by
    intro i
    have hb0 := bessel_interval hL u hu horth (he i)
    have hc : ∀ j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (e i x) * u j x
        = ∫ x in a..b, starRingEnd ℂ (e i x) * u j x := fun j ↦
      integral_window ha hb ((Complex.continuous_conj.comp (he i)).mul (hu j))
        fun x hx ↦ by simp [he0 i x hx]
    have hn : ∫ x in (0 : ℝ)..L, ‖e i x‖ ^ 2 = ∫ x in a..b, ‖e i x‖ ^ 2 :=
      integral_window ha hb ((he i).norm.pow 2) fun x hx ↦ by simp [he0 i x hx]
    simp only [hc, hn] at hb0
    exact hb0.trans (he1 i)
  have hj : ∀ j, ν j * ∑ i, lam i * ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2
      ≤ ν j * ((∫ x in a..b, ‖u' j x‖ ^ 2) - ∫ x in a..b, W x * ‖u j x‖ ^ 2) := by
    intro j
    by_cases h : ν j = 0
    · rw [h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hform j h) (hν0 j)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj j
  have hlow : ∑ i, lam i
      ≤ ∑ j, ν j * ∑ i, lam i * ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2 := by
    have hswap : ∑ j, ν j * ∑ i, lam i * ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2
        = ∑ i, lam i * ∑ j, ν j * ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs : ∑ j, ν j * ‖∫ x in a..b, starRingEnd ℂ (e i x) * u j x‖ ^ 2 ≤ 1 :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hν1 j)).trans (hbes i)
    nlinarith [hlam i]
  have hWu : ∀ j, IntervalIntegrable (fun x ↦ W x * ‖u j x‖ ^ 2) volume a b := fun j ↦
    hW.mul_continuousOn ((hu j).norm.pow 2).continuousOn
  have hρ : ∫ x in a..b, W x * ∑ j, ν j * ‖u j x‖ ^ 2
      = ∑ j, ν j * ∫ x in a..b, W x * ‖u j x‖ ^ 2 := by
    have e1 : ∀ j, ν j * ∫ x in a..b, W x * ‖u j x‖ ^ 2
        = ∫ x in a..b, ν j * (W x * ‖u j x‖ ^ 2) :=
      fun j ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [Finset.sum_congr rfl fun j _ ↦ e1 j,
      ← intervalIntegral.integral_finsetSum fun j _ ↦ (hWu j).const_mul (ν j)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : ∑ j, ν j * ((∫ x in a..b, ‖u' j x‖ ^ 2) - ∫ x in a..b, W x * ‖u j x‖ ^ 2)
      = (∑ j, ν j * ∫ x in a..b, ‖u' j x‖ ^ 2) - ∑ j, ν j * ∫ x in a..b, W x * ‖u j x‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hρ]
  linarith

/-- Translation of an integral over one period: `∫₀¹ f (x + k) = ∫ₖ^{k+1} f`. -/
theorem shift_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (k : ℝ) : ∫ x in (0 : ℝ)..1, f (x + k) = ∫ x in k..k + 1, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]

/-- A form certificate of the potential `W` on the Dirichlet box `[0, 1]`: continuous `e_i`
vanishing off `(0, 1)` with `∫₀¹ ‖e_i‖² ≤ 1`, numbers `λ_i ≤ 0`, and for every continuous `v`
with derivative `v'` off a countable set, `v'` and `‖v'‖²` integrable on `[0, 1]` and
`v 0 = v 1 = 0`, the form inequality `∑_i λ_i ‖∫₀¹ ē_i v‖² ≤ ∫₀¹ ‖v'‖² - ∫₀¹ W ‖v‖²`. -/
def BoxCertificate (W : ℝ → ℝ) {K : ℕ} (e : Fin K → ℝ → ℂ) (lam : Fin K → ℝ) : Prop :=
  IntervalIntegrable W volume 0 1 ∧ (∀ i, Continuous (e i)) ∧
    (∀ i x, x ∉ Ioo (0 : ℝ) 1 → e i x = 0) ∧ (∀ i, ∫ x in (0 : ℝ)..1, ‖e i x‖ ^ 2 ≤ 1) ∧
    (∀ i, lam i ≤ 0) ∧
    ∀ (S : Set ℝ) (v v' : ℝ → ℂ), S.Countable → Continuous v →
      (∀ x ∉ S, HasDerivAt v (v' x) x) → IntervalIntegrable v' volume 0 1 →
      IntervalIntegrable (fun x ↦ ‖v' x‖ ^ 2) volume 0 1 → v 0 = 0 → v 1 = 0 →
      ∑ i, lam i * ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (e i x) * v x‖ ^ 2
        ≤ (∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2) - ∫ x in (0 : ℝ)..1, W x * ‖v x‖ ^ 2

/-- The cover of Dirichlet-separated densities: a `1`-periodic `φ` with `φ 0 = 0`, a box
certificate `(W, e, λ)` and `K₃^cl X³ ≤ 3 N² (∫₀¹ W φ² + ∑_i λ_i)` give `JointLattice φ`. -/
theorem jointLattice_of_boxCertificate {φ W : ℝ → ℝ} {K : ℕ} {e : Fin K → ℝ → ℂ}
    {lam : Fin K → ℝ} (hper : Function.Periodic φ 1) (hz : φ 0 = 0)
    (hc : BoxCertificate W e lam)
    (hnum : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * ((∫ x in (0 : ℝ)..1, W x * φ x ^ 2) + ∑ i, lam i)) :
    JointLattice φ := by
  obtain ⟨hW, he, he0, he1, hlam, hform⟩ := hc
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpk : ∀ (k : ℕ) (x : ℝ), φ (x + k) = φ x := fun k x ↦ by
    simpa using (hper.nat_mul k) x
  have hzero : ∀ j, ν j ≠ 0 → ∀ k : ℕ, u j k = 0 := by
    intro j hj k
    have h0 : φ k = 0 := by simpa [hz] using hpk k 0
    have hs : ∑ i, ν i * ‖u i k‖ ^ 2 = 0 := by rw [hρ, h0]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hν0 i) (sq_nonneg ‖u i k‖)).1 hs j (Finset.mem_univ j)
    rcases mul_eq_zero.1 hall with h | h
    · exact absurd h hj
    · simpa using h
  have hbox : ∀ k : ℕ, k < n →
      (∫ x in (0 : ℝ)..1, W x * φ x ^ 2) + ∑ i, lam i
        ≤ ∑ j, ν j * ∫ x in (k : ℝ)..k + 1, ‖u' j x‖ ^ 2 := by
    intro k hk
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hW' : IntervalIntegrable (fun x ↦ W (x - k)) volume k (k + 1) := by
      simpa [add_comm] using hW.comp_sub_right (k : ℝ)
    have he' : ∀ i, Continuous fun x ↦ e i (x - k) := fun i ↦
      (he i).comp (continuous_sub_right _)
    have he0' : ∀ i x, x ∉ Ioo (k : ℝ) (k + 1) → e i (x - k) = 0 := fun i x hx ↦
      he0 i (x - k) fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have he1' : ∀ i, ∫ x in (k : ℝ)..k + 1, ‖e i (x - k)‖ ^ 2 ≤ 1 := by
      intro i
      have s := shift_integral (fun y ↦ ‖e i (y - k)‖ ^ 2) (k : ℝ)
      simp only [add_sub_cancel_right] at s
      rw [← s]
      exact he1 i
    have hform' : ∀ j, ν j ≠ 0 →
        ∑ i, lam i * ‖∫ x in (k : ℝ)..k + 1, starRingEnd ℂ (e i (x - k)) * u j x‖ ^ 2
          ≤ (∫ x in (k : ℝ)..k + 1, ‖u' j x‖ ^ 2)
            - ∫ x in (k : ℝ)..k + 1, W (x - k) * ‖u j x‖ ^ 2 := by
      intro j hj
      have h := hform ((fun x ↦ x + (k : ℝ)) ⁻¹' S) (fun x ↦ u j (x + k))
        (fun x ↦ u' j (x + k)) (hS.preimage (add_left_injective (k : ℝ)))
        ((hu j).comp (continuous_add_const _))
        (fun x hx ↦ HasDerivAt.comp_add_const x (k : ℝ) (hd j (x + k) hx))
        (by simpa using (hi j (0 + k) (1 + k)).comp_add_right (k : ℝ))
        (by simpa using (hi2 j (0 + k) (1 + k)).comp_add_right (k : ℝ))
        (by simpa using hzero j hj k)
        (by simpa [add_comm] using hzero j hj (k + 1))
      have s1 := shift_integral (fun y ↦ ‖u' j y‖ ^ 2) (k : ℝ)
      have s2 := shift_integral (fun y ↦ W (y - k) * ‖u j y‖ ^ 2) (k : ℝ)
      have s3 : ∀ i, ∫ x in (0 : ℝ)..1, starRingEnd ℂ (e i x) * u j (x + k)
          = ∫ x in (k : ℝ)..k + 1, starRingEnd ℂ (e i (x - k)) * u j x := fun i ↦ by
        have s := shift_integral (fun y ↦ starRingEnd ℂ (e i (y - k)) * u j y) (k : ℝ)
        simpa only [add_sub_cancel_right] using s
      simp only [add_sub_cancel_right] at s2
      simp only [s3] at h
      rw [s1, s2] at h
      exact h
    have hb := box_dual hnR hk0 hkn u u' hu horth ν hν0 hν1
      hW' (fun i x ↦ e i (x - k)) he' he0' he1' lam hlam hform'
    have s5 := shift_integral (fun y ↦ W (y - k) * φ y ^ 2) (k : ℝ)
    simp only [add_sub_cancel_right, hpk] at s5
    have hρ' : ∫ x in (k : ℝ)..k + 1, W (x - k) * ∑ j, ν j * ‖u j x‖ ^ 2
        = ∫ x in (k : ℝ)..k + 1, W (x - k) * φ x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by simp only [hρ]
    rw [hρ', ← s5] at hb
    exact hb
  have hT : ∀ j, ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2
      = ∑ k ∈ Finset.range n, ∫ x in (k : ℝ)..k + 1, ‖u' j x‖ ^ 2 := by
    intro j
    have h2 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ)) (n := n) (f := fun x ↦ ‖u' j x‖ ^ 2)
      (μ := volume) fun k _ ↦ hi2 j _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h2
    exact h2.symm
  have hTot : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2
      = ∑ k ∈ Finset.range n, ∑ j, ν j * ∫ x in (k : ℝ)..k + 1, ‖u' j x‖ ^ 2 := by
    simp only [hT, Finset.mul_sum]
    exact Finset.sum_comm
  have hlow : (n : ℝ) * ((∫ x in (0 : ℝ)..1, W x * φ x ^ 2) + ∑ i, lam i)
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
    rw [hTot]
    have h := Finset.sum_le_sum fun k hk ↦ hbox k (Finset.mem_range.1 hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hs : 0 ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hν0 j)
  have hW1 : (∫ x in (0 : ℝ)..1, W x * φ x ^ 2) + ∑ i, lam i
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n := by
    rw [le_div_iff₀ hnR]
    linarith
  exact hnum.trans (mul_le_mul_of_nonneg_left hW1 (by positivity))

end LiebThirringSum
