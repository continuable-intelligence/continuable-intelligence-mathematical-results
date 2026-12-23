import G1AbsStability.Sanity
import G1AbsStability.K73.Main

set_option autoImplicit false

/-!
# The upper end and the bounds on `κ_abs(G₁)`

(U) For every `κ ≥ 73/34` the member `phiStar` of `Δ₁(0, κ)` of
the package `kalman-discrete-period-three` of the collection (P. Seiler and
J. Carrasco, arXiv:2009.02468v1, Proposition 1, credited there) gives a well-posed loop with a free
oscillation, and the loop is not robustly stable: the response to an input with two nonzero
samples is `3`-periodic and nonzero, so its energy grows without bound.

(K) The bounds `107/50 ≤ κ_abs(G₁) ≤ 73/34` follow from the first two conjuncts.

`statement_of_lower`: the whole `Statement` follows from robust stability at `κ = 107/50`,
proved in `CertN5/Lower.lean`.
-/

namespace G1AbsStability

/-- `cutNorm` is the square root of the energies of the first `N + 1` samples. -/
theorem cutNorm_eq (N : ℕ) (f g : ℕ → ℝ) :
    cutNorm N f g =
      Real.sqrt (KalmanPeriodThree.energy (N + 1) f + KalmanPeriodThree.energy (N + 1) g) := by
  unfold cutNorm KalmanPeriodThree.energy
  rw [Finset.sum_add_distrib]

/-- A bound in the sense of `RobustlyStable` (samples `0, …, N`) gives `Bounded` in the sense of
`KalmanPeriodThree` (samples `0, …, N - 1`). -/
theorem bounded_of_cut {φ : ℝ → ℝ} {γ β : ℝ}
    (h : ∀ u₁ u₂ e₁ e₂ : ℕ → ℝ, Loop φ u₁ u₂ e₁ e₂ → ∀ N : ℕ,
      cutNorm N e₁ e₂ ≤ γ * cutNorm N u₁ u₂ + β) :
    KalmanPeriodThree.Bounded φ := by
  refine ⟨γ, max β 0, fun u₁ u₂ e₁ e₂ hl N => ?_⟩
  cases N with
  | zero =>
    simp only [KalmanPeriodThree.energy, Finset.range_zero, Finset.sum_empty, add_zero,
      Real.sqrt_zero, mul_zero, zero_add]
    exact le_max_right _ _
  | succ M =>
    have hM := h u₁ u₂ e₁ e₂ ((loop_iff _ _ _ _ _).mpr hl) M
    rw [cutNorm_eq, cutNorm_eq] at hM
    linarith [le_max_left β 0]

/-- (U) For `κ ≥ 73/34`: a free oscillation of a member of the class. -/
theorem hasFreeOscillation {κ : ℝ} (hκ : 73 / 34 ≤ κ) : HasFreeOscillation κ :=
  ⟨KalmanPeriodThree.phiStar, (slopeRestricted_iff _ _).mpr
      (KalmanPeriodThree.slopeRestricted_phiStar hκ),
    total _, causal _, KalmanPeriodThree.inputStar, KalmanPeriodThree.respE₁,
    KalmanPeriodThree.respE₂, KalmanPeriodThree.inputStar_eq_zero,
    (loop_iff _ _ _ _ _).mpr KalmanPeriodThree.resp_loop, KalmanPeriodThree.resp_periodic,
    KalmanPeriodThree.respE₁_two⟩

/-- (U) For `κ ≥ 73/34` the loop is not robustly stable. -/
theorem not_robustlyStable {κ : ℝ} (hκ : 73 / 34 ≤ κ) : ¬ RobustlyStable κ := by
  rintro ⟨-, γ, hγ⟩
  obtain ⟨β, hβ⟩ := hγ KalmanPeriodThree.phiStar
    ((slopeRestricted_iff _ _).mpr (KalmanPeriodThree.slopeRestricted_phiStar hκ))
  exact KalmanPeriodThree.not_bounded_phiStar (bounded_of_cut hβ)

/-- Robust stability forces `κ < 73/34`. -/
theorem lt_of_robustlyStable {κ : ℝ} (h : RobustlyStable κ) : κ < 73 / 34 := by
  by_contra hk
  exact not_robustlyStable (le_of_not_gt hk) h

/-- (K) `κ_abs(G₁) ≤ 73/34`. -/
theorem kappaAbs_le : kappaAbs ≤ 73 / 34 :=
  Real.sSup_le (fun _ hκ => (lt_of_robustlyStable hκ.2).le) (by norm_num)

/-- (K) Robust stability at `κ₀ > 0` gives `κ₀ ≤ κ_abs(G₁)`. -/
theorem le_kappaAbs {κ₀ : ℝ} (h0 : 0 < κ₀) (h : RobustlyStable κ₀) : κ₀ ≤ kappaAbs :=
  le_csSup ⟨73 / 34, fun _ hκ => (lt_of_robustlyStable hκ.2).le⟩ ⟨h0, h⟩

/-- The statement reduced to its lower end: robust stability at `κ = 107/50` gives `Statement`. -/
theorem statement_of_lower (h : RobustlyStable (107 / 50)) : Statement :=
  ⟨fun _ hκ => RobustlyStable.mono h hκ,
    fun _ hκ => ⟨hasFreeOscillation hκ, not_robustlyStable hκ⟩,
    le_kappaAbs (by norm_num) h, kappaAbs_le⟩

end G1AbsStability
