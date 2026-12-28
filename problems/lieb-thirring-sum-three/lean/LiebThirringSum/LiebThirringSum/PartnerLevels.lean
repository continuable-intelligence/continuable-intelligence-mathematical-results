import Mathlib
import LiebThirringSum.PartnerLine

set_option autoImplicit false

/-!
# The levels of a potential and of its partner

For `W` vanishing on `|x| ≥ R`, a bound state of `-d² - W` at the level `-μ²` (`μ > 0`) is a
nonzero solution of `ψ'' = (μ² - W) ψ` on the line with `ψ' = μ ψ` on `(-∞, -R]` and
`ψ' = -μ ψ` on `[R, ∞)`, that is `ψ = c e^{μx}` and `ψ = c' e^{-μx}` on the two half-lines: an
eigenfunction of `-d² - W` in `L²(ℝ)` with eigenvalue `-μ²`.

Let `F` solve `F' = V - κ² + F²` on the line with `F² = κ²` on `|x| ≥ R`, and let
`Ṽ = V - 2 (V - κ² + F²)` be the partner potential. With `A = d/dx + F` and `A* = -d/dx + F`:

* `isBoundState_partner`: for `μ² ≠ κ²`, `A` maps a bound state of `V` at `-μ²` to a bound
  state of `Ṽ` at `-μ²` (`A* A = -d² - V + κ²` keeps `A ψ` away from zero);
* `isBoundState_of_partner`: `A*` maps a bound state of `Ṽ` at `-μ²` to one of `V`;
* `boundState_energy_identity`: `∫ (ψ' + F ψ)² = (κ² - μ²) ∫ ψ² + (κ - μ) (ψ(R)² + ψ(-R)²)` on
  `[-R, R]` when `F` runs from `-κ` to `κ`;
* `le_of_isBoundState`: then every level `-μ²` of `V` has `μ ≤ κ`, `-κ²` lies below every
  level;
* `exists_partner_levels`: for the class of `exists_ground_state_riccati`, a `κ > 0` with
  `-κ²` below every level, the partner potential of the same class with
  `∫ Ṽ² = ∫ V² - (16/3) κ³`, and the levels of `V` other than `-κ²` are exactly the levels of
  `Ṽ` other than `-κ²`.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LiebThirringSum

/-- `ψ` is a bound state of `-d² - W` at the level `-μ²`, for `W` vanishing on `|x| ≥ R`:
`μ > 0`, `ψ` is not identically zero, `ψ' = dψ` and `dψ' = (μ² - W) ψ` on the line (the
equation `-ψ'' - W ψ = -μ² ψ`), `dψ = μ ψ` on `(-∞, -R]` and `dψ = -μ ψ` on `[R, ∞)` (the
decaying tails, so that `ψ ∈ L²(ℝ)`). -/
def IsBoundState (W : ℝ → ℝ) (R μ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  0 < μ ∧ (∃ x, ψ x ≠ 0) ∧ ∃ dψ : ℝ → ℝ, (∀ x, HasDerivAt ψ (dψ x) x) ∧
    (∀ x, HasDerivAt dψ ((μ ^ 2 - W x) * ψ x) x) ∧
    (∀ x, x ≤ -R → dψ x = μ * ψ x) ∧ (∀ x, R ≤ x → dψ x = -(μ * ψ x))

theorem IsBoundState.congr {W W' ψ : ℝ → ℝ} {R μ : ℝ} (h : IsBoundState W R μ ψ)
    (hW : ∀ x, W x = W' x) : IsBoundState W' R μ ψ := by
  obtain ⟨hμ, hne, dψ, h1, h2, hl, hr⟩ := h
  exact ⟨hμ, hne, dψ, h1, fun x => by rw [← hW x]; exact h2 x, hl, hr⟩

/-- `A ψ = ψ' + F ψ` maps a bound state of `V` at `-μ²`, `μ² ≠ κ²`, to a bound state of the
partner potential `Ṽ = V - 2 (V - κ² + F²)` at `-μ²`. -/
theorem isBoundState_partner {V F ψ : ℝ → ℝ} {κ R μ : ℝ}
    (hF : ∀ x, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hFt : ∀ x, R ≤ |x| → F x ^ 2 = κ ^ 2) (hμκ : μ ^ 2 ≠ κ ^ 2)
    (hψ : IsBoundState V R μ ψ) :
    ∃ φ, IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) R μ φ := by
  obtain ⟨hμ, ⟨x0, hx0⟩, dψ, h1, h2, hl, hr⟩ := hψ
  set D : ℝ → ℝ := fun x => F x * (dψ x + F x * ψ x) - (κ ^ 2 - μ ^ 2) * ψ x with hD
  have hA : ∀ x, HasDerivAt (fun y => dψ y + F y * ψ y) (D x) x := fun x =>
    ((h2 x).add ((hF x).mul (h1 x))).congr_deriv (by simp only [hD]; ring)
  have hDd : ∀ x, HasDerivAt D ((μ ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2))) *
      (dψ x + F x * ψ x)) x := fun x =>
    (((hF x).mul (hA x)).sub ((h1 x).const_mul (κ ^ 2 - μ ^ 2))).congr_deriv
      (by simp only [hD]; ring)
  refine ⟨fun y => dψ y + F y * ψ y, hμ, ?_, D, hA, hDd, ?_, ?_⟩
  · by_contra hz
    push Not at hz
    have hzero : (fun y => dψ y + F y * ψ y) = fun _ => (0 : ℝ) := funext hz
    have h0 := hA x0
    rw [hzero] at h0
    have hD0 : D x0 = 0 := h0.unique (hasDerivAt_const x0 0)
    have hz0 : dψ x0 + F x0 * ψ x0 = 0 := hz x0
    have e : D x0 = F x0 * (dψ x0 + F x0 * ψ x0) - (κ ^ 2 - μ ^ 2) * ψ x0 := by rw [hD]
    rw [e, hz0] at hD0
    have hprod : (κ ^ 2 - μ ^ 2) * ψ x0 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · exact hμκ (by linarith)
    · exact hx0 h
  · intro x hx
    have ht := hFt x (le_abs.mpr (Or.inr (by linarith)))
    simp only [hD, hl x hx]
    linear_combination ψ x * ht
  · intro x hx
    have ht := hFt x (hx.trans (le_abs_self x))
    simp only [hD, hr x hx]
    linear_combination ψ x * ht

/-- `A* φ = -φ' + F φ` maps a bound state of the partner potential at `-μ²`, `μ² ≠ κ²`, to a
bound state of `V` at `-μ²`: `-F` solves the Riccati equation of `Ṽ`, whose partner is `V`. -/
theorem isBoundState_of_partner {V F φ : ℝ → ℝ} {κ R μ : ℝ}
    (hF : ∀ x, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hFt : ∀ x, R ≤ |x| → F x ^ 2 = κ ^ 2) (hμκ : μ ^ 2 ≠ κ ^ 2)
    (hφ : IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) R μ φ) :
    ∃ ψ, IsBoundState V R μ ψ := by
  obtain ⟨ψ, hψ⟩ := isBoundState_partner (V := fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2))
    (F := fun y => -F y) (fun x => partner_riccati (hF x))
    (fun x hx => by rw [neg_sq]; exact hFt x hx) hμκ hφ
  exact ⟨ψ, hψ.congr fun x => by ring⟩

/-- A tail `ψ' = -μ ψ` on `[R, ∞)` with `ψ R = 0` vanishes on `[R, ∞)`. -/
theorem tail_eq_zero_right {ψ dψ : ℝ → ℝ} {μ R : ℝ} (h1 : ∀ x, HasDerivAt ψ (dψ x) x)
    (hr : ∀ x, R ≤ x → dψ x = -(μ * ψ x)) (h0 : ψ R = 0) (x : ℝ) (hx : R ≤ x) : ψ x = 0 := by
  set g : ℝ → ℝ := fun y => ψ y * Real.exp (μ * y) with hg
  have hgd : ∀ y, HasDerivAt g (dψ y * Real.exp (μ * y) + ψ y * (Real.exp (μ * y) * μ)) y := by
    intro y
    have he : HasDerivAt (fun y => Real.exp (μ * y)) (Real.exp (μ * y) * μ) y := by
      have := ((hasDerivAt_id y).const_mul μ).exp
      simpa using this
    exact (h1 y).mul he
  have hc : ∀ y ∈ Icc R x, g y = g R := by
    apply constant_of_has_deriv_right_zero
    · exact fun y _ => (hgd y).continuousAt.continuousWithinAt
    · intro y hy
      have h := (hgd y).hasDerivWithinAt (s := Ici y)
      rw [hr y hy.1] at h
      convert h using 1
      ring
  have h2 := hc x ⟨hx, le_rfl⟩
  have e : ψ x * Real.exp (μ * x) = 0 := by
    simp only [hg, h0, zero_mul] at h2
    linarith
  exact (mul_eq_zero.mp e).resolve_right (Real.exp_pos _).ne'

/-- A tail `ψ' = μ ψ` on `(-∞, -R]` with `ψ (-R) = 0` vanishes on `(-∞, -R]`. -/
theorem tail_eq_zero_left {ψ dψ : ℝ → ℝ} {μ R : ℝ} (h1 : ∀ x, HasDerivAt ψ (dψ x) x)
    (hl : ∀ x, x ≤ -R → dψ x = μ * ψ x) (h0 : ψ (-R) = 0) (x : ℝ) (hx : x ≤ -R) :
    ψ x = 0 := by
  set g : ℝ → ℝ := fun y => ψ y * Real.exp (-(μ * y)) with hg
  have hgd : ∀ y, HasDerivAt g
      (dψ y * Real.exp (-(μ * y)) + ψ y * (Real.exp (-(μ * y)) * -μ)) y := by
    intro y
    have he : HasDerivAt (fun y => Real.exp (-(μ * y))) (Real.exp (-(μ * y)) * -μ) y := by
      have := ((hasDerivAt_id y).const_mul μ).neg.exp
      simpa using this
    exact (h1 y).mul he
  have hc : ∀ y ∈ Icc x (-R), g y = g x := by
    apply constant_of_has_deriv_right_zero
    · exact fun y _ => (hgd y).continuousAt.continuousWithinAt
    · intro y hy
      have h := (hgd y).hasDerivWithinAt (s := Ici y)
      rw [hl y hy.2.le] at h
      convert h using 1
      ring
  have h2 := hc (-R) ⟨hx, le_rfl⟩
  have e : ψ x * Real.exp (-(μ * x)) = 0 := by
    simp only [hg, h0, zero_mul] at h2
    linarith
  exact (mul_eq_zero.mp e).resolve_right (Real.exp_pos _).ne'

/-- The factorization on `[-R, R]` at a bound state, `F` running from `-κ` to `κ`:
`∫ (ψ' + F ψ)² = (κ² - μ²) ∫ ψ² + (κ - μ) (ψ(R)² + ψ(-R)²)`. -/
theorem boundState_energy_identity {V F ψ dψ : ℝ → ℝ} {κ R μ : ℝ}
    (hV : ContinuousOn V (uIcc (-R) R))
    (hF : ∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (ha : F (-R) = -κ) (hb : F R = κ)
    (h1 : ∀ x, HasDerivAt ψ (dψ x) x) (h2 : ∀ x, HasDerivAt dψ ((μ ^ 2 - V x) * ψ x) x)
    (hl : dψ (-R) = μ * ψ (-R)) (hr : dψ R = -(μ * ψ R)) :
    ∫ x in (-R)..R, (dψ x + F x * ψ x) ^ 2 =
      (κ ^ 2 - μ ^ 2) * (∫ x in (-R)..R, ψ x ^ 2) + (κ - μ) * (ψ R ^ 2 + ψ (-R) ^ 2) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hdc : Continuous dψ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have hfac := factorization_interval hV hdc.continuousOn hF (fun x _ => h1 x)
  have hq : IntervalIntegrable (fun x => dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2)
      volume (-R) R :=
    (((hdc.continuousOn.pow 2).sub (hV.mul (hψc.continuousOn.pow 2))).add
      (continuousOn_const.mul (hψc.continuousOn.pow 2))).intervalIntegrable
  have hibp : ∫ x in (-R)..R, (dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2) =
      ψ R * dψ R - ψ (-R) * dψ (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((h1 x).mul (h2 x)).congr_deriv (by ring)) hq
  have hs : IntervalIntegrable (fun x => (κ ^ 2 - μ ^ 2) * ψ x ^ 2) volume (-R) R :=
    (continuousOn_const.mul (hψc.continuousOn.pow 2)).intervalIntegrable
  have hsplit : ∫ x in (-R)..R, (dψ x ^ 2 - V x * ψ x ^ 2 + κ ^ 2 * ψ x ^ 2) =
      (∫ x in (-R)..R, (dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2)) +
        (κ ^ 2 - μ ^ 2) * ∫ x in (-R)..R, ψ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hq hs]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [hfac, hsplit, hibp, ha, hb, hl, hr]
  ring

/-- `-κ²` lies below every level: a Riccati solution on `[-R, R]` running from `-κ` to `κ`
gives `μ ≤ κ` for every bound state of `V` at `-μ²`. -/
theorem le_of_isBoundState {V F ψ : ℝ → ℝ} {κ R μ : ℝ} (hR : 0 < R) (hκ : 0 < κ)
    (hV : ContinuousOn V (uIcc (-R) R))
    (hF : ∀ x ∈ uIcc (-R) R, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (ha : F (-R) = -κ) (hb : F R = κ) (hψ : IsBoundState V R μ ψ) : μ ≤ κ := by
  obtain ⟨hμ, ⟨x0, hx0⟩, dψ, h1, h2, hl, hr⟩ := hψ
  by_contra hlt
  push Not at hlt
  have hid := boundState_energy_identity hV hF ha hb h1 h2 (hl (-R) le_rfl) (hr R le_rfl)
  have hA : 0 ≤ ∫ x in (-R)..R, (dψ x + F x * ψ x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
  have hI : 0 ≤ ∫ x in (-R)..R, ψ x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
  have hB : 0 ≤ ψ R ^ 2 + ψ (-R) ^ 2 := by positivity
  have hk2 : κ ^ 2 - μ ^ 2 < 0 := by nlinarith
  have hk1 : κ - μ < 0 := by linarith
  have p1 : (κ ^ 2 - μ ^ 2) * (∫ x in (-R)..R, ψ x ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hk2.le hI
  have p2 : (κ - μ) * (ψ R ^ 2 + ψ (-R) ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk1.le hB
  have e1 : (κ - μ) * (ψ R ^ 2 + ψ (-R) ^ 2) = 0 := by linarith
  have e2 : (κ ^ 2 - μ ^ 2) * (∫ x in (-R)..R, ψ x ^ 2) = 0 := by linarith
  have hBz : ψ R ^ 2 + ψ (-R) ^ 2 = 0 := (mul_eq_zero.mp e1).resolve_left hk1.ne
  have hIz : ∫ x in (-R)..R, ψ x ^ 2 = 0 := (mul_eq_zero.mp e2).resolve_left hk2.ne
  have hR0 : ψ R = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg (ψ R), sq_nonneg (ψ (-R))])
  have hL0 : ψ (-R) = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg (ψ R), sq_nonneg (ψ (-R))])
  apply hx0
  rcases le_or_gt x0 (-R) with h | h
  · exact tail_eq_zero_left h1 hl hL0 x0 h
  rcases le_or_gt R x0 with h' | h'
  · exact tail_eq_zero_right h1 hr hR0 x0 h'
  by_contra hne
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hpos : 0 < ∫ x in (-R)..R, ψ x ^ 2 :=
    intervalIntegral.integral_pos (by linarith) (hψc.pow 2).continuousOn
      (fun x _ => sq_nonneg _)
      ⟨x0, ⟨h.le, h'.le⟩, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))⟩
  linarith

/-- The spectral step of the commutation method for the class of
`exists_ground_state_riccati`: a `κ > 0` with `-κ²` below every level of `V`, a Riccati
solution `F` on the line, and the partner potential `Ṽ = V - 2 (V - κ² + F²)`, continuous and
vanishing on `|x| ≥ R`, with `∫ Ṽ² = ∫ V² - (16/3) κ³`, whose levels other than `-κ²` are the
levels of `V` other than `-κ²`. -/
theorem exists_partner_levels {V : ℝ → ℝ} (hV : Continuous V) {R L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) {u du : ℝ → ℝ}
    (hdu : ContinuousOn du (uIcc (-L) L)) (hu : ∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x)
    (hua : u (-L) = 0) (hub : u L = 0)
    (hneg : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ κ > 0, ∃ F : ℝ → ℝ,
      Continuous (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ∧
      (∀ x, R ≤ |x| → V x - 2 * (V x - κ ^ 2 + F x ^ 2) = 0) ∧
      (∫ x, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) = (∫ x, V x ^ 2) - 16 / 3 * κ ^ 3 ∧
      (∀ μ ψ, IsBoundState V R μ ψ → μ ≤ κ) ∧
      (∀ μ ψ, IsBoundState V R μ ψ → μ ≠ κ →
        ∃ φ, IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) R μ φ) ∧
      (∀ μ φ, IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) R μ φ → μ ≠ κ →
        ∃ ψ, IsBoundState V R μ ψ) := by
  obtain ⟨κ, hκ, F, hF, ha, hb⟩ :=
    exists_ground_state_riccati hV hR hRL hsupp hdu hu hua hub hneg
  have hG := hasDerivAt_riccatiExtension hR hsupp hF ha hb
  have hGt : ∀ x, R ≤ |x| → riccatiExtension F κ R x ^ 2 = κ ^ 2 :=
    riccatiExtension_sq_of_le_abs hR
  have hsq : ∀ μ : ℝ, 0 < μ → μ ≠ κ → μ ^ 2 ≠ κ ^ 2 := by
    intro μ hμ hne h
    have e : (μ - κ) * (μ + κ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp e with h' | h'
    · exact hne (by linarith)
    · linarith
  have hid := commutation_identity_extension hV hR hsupp hF ha hb
  refine ⟨κ, hκ, riccatiExtension F κ R,
    continuous_partner hV (continuous_riccatiExtension hR hsupp hF ha hb),
    partner_eq_zero_of_le_abs hsupp hGt, by linarith,
    fun μ ψ hψ => le_of_isBoundState hR hκ hV.continuousOn hF ha hb hψ, ?_, ?_⟩
  · intro μ ψ hψ hne
    exact isBoundState_partner hG hGt (hsq μ hψ.1 hne) hψ
  · intro μ φ hφ hne
    exact isBoundState_of_partner hG hGt (hsq μ hφ.1 hne) hφ

end LiebThirringSum
