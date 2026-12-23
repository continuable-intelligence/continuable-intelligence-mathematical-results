import MubTenMaximum.EtEigen

set_option autoImplicit false

/-!
# Circles of flat eigenvectors through `v₊` and `v₋`

An order-3 Lyapunov-Schmidt reduction of the system `|u_x| = 1`, `|(turynTenᴴ u)_j| = 1` at the
eigen points `v±` (an exact computation outside the kernel, not used in any proof) points to the
stars `S` of the circle law: `v∘1_S` and `v∘1_{Sᶜ}` are eigenvectors of `paley9` with the eigenvalue
of `v`. So the vectors `u(ω) = a + ω b` (`|ω| = 1`)
form a circle of flat eigenvectors through `v`, flat to `turynTen` by `flat_turyn_of_eigen`.

* `circVec_eigen`: `C a = l a`, `C b = l b` give `C (a + ω b) = l (a + ω b)`.
* `circPlus_flatPair`, `circMinus_flatPair`: the circles lie in `FlatPair` (the set `V` of vectors
  flat to `1` and to `turynTen`).
* `not_isolated_of_circle`, `vPlus_not_isolated`, `vMinus_not_isolated`: arbitrarily close to
  `v±` (entrywise) there are points of `FlatPair` not proportional to `v±`; so `v±` are not
  isolated in `V` modulo phase and `V` is not finite modulo phase (exact obstruction to an isolation
  certificate at `v±` and to a finiteness formula for `V`).
* `circle_hyps_witness`: the hypotheses of `not_isolated_of_circle` hold together at `v₊`
  (a check, not used in any proof).

Decide sites: none (the four eigen certificates are checked by `fin_cases` and `rfl` on fixed
integer vectors and the fixed certificate `paley9`).
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-- The two conditions of the set `V` in unnormalised form: `u` is unimodular and so is
`turynTenᴴ u`. -/
def FlatPair (u : Fin 10 → ℂ) : Prop :=
  (∀ x, ‖u x‖ = 1) ∧ ∀ j, ‖(turynTenᴴ *ᵥ u) j‖ ^ 2 = 1

/-- `v₊` off the star `{0, 1, 2, 3}`. -/
def circAPlus : Fin 10 → ℤ := ![0, 0, 0, 0, -1, -1, -1, 1, 1, 1]

/-- `v₊` on the star `{0, 1, 2, 3}`. -/
def circBPlus : Fin 10 → ℤ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0]

/-- `v₋` off the star `{5, 6, 8, 9}`. -/
def circAMinus : Fin 10 → ℤ := ![1, 1, -1, -1, -1, 0, 0, -1, 0, 0]

/-- `v₋` on the star `{5, 6, 8, 9}`. -/
def circBMinus : Fin 10 → ℤ := ![0, 0, 0, 0, 0, 1, -1, 0, -1, 1]

theorem paley9_circAPlus : paley9 *ᵥ circAPlus = (3 : ℤ) • circAPlus := by
  funext j
  fin_cases j <;> rfl

theorem paley9_circBPlus : paley9 *ᵥ circBPlus = (3 : ℤ) • circBPlus := by
  funext j
  fin_cases j <;> rfl

theorem paley9_circAMinus : paley9 *ᵥ circAMinus = (-3 : ℤ) • circAMinus := by
  funext j
  fin_cases j <;> rfl

theorem paley9_circBMinus : paley9 *ᵥ circBMinus = (-3 : ℤ) • circBMinus := by
  funext j
  fin_cases j <;> rfl

/-- The circle `u(ω) = a + ω b`. -/
def circVec (a b : Fin 10 → ℤ) (ω : ℂ) : Fin 10 → ℂ := fun x => (a x : ℂ) + ω * b x

theorem circVec_eigen {a b : Fin 10 → ℤ} {l : ℤ} (ha : paley9 *ᵥ a = l • a)
    (hb : paley9 *ᵥ b = l • b) (ω : ℂ) :
    confC paley9 *ᵥ circVec a b ω = ((l : ℝ) : ℂ) • circVec a b ω := by
  have e : circVec a b ω = (fun x => (a x : ℂ)) + ω • (fun x => (b x : ℂ)) := by
    funext x
    simp [circVec]
  rw [e, mulVec_add, mulVec_smul, confC_mulVec_cast, confC_mulVec_cast, ha, hb]
  funext x
  simp
  ring

theorem circPlus_one : circVec circAPlus circBPlus 1 = fun x => (vPlus x : ℂ) := by
  funext x
  fin_cases x <;> norm_num [circVec, circAPlus, circBPlus, vPlus]

theorem circMinus_one : circVec circAMinus circBMinus 1 = fun x => (vMinus x : ℂ) := by
  funext x
  fin_cases x <;> norm_num [circVec, circAMinus, circBMinus, vMinus]

/-- `flat_turyn_of_eigen` on a circle of eigenvectors: unimodular entries give a point of `FlatPair`. -/
theorem flatPair_of_circle {a b : Fin 10 → ℤ} {l : ℤ} (hl : (l : ℝ) ^ 2 = ((10 : ℕ) : ℝ) - 1)
    (ha : paley9 *ᵥ a = l • a) (hb : paley9 *ᵥ b = l • b) {ω : ℂ}
    (hu : ∀ x, ‖circVec a b ω x‖ = 1) : FlatPair (circVec a b ω) := by
  refine ⟨hu, fun j => ?_⟩
  have h := flat_turyn_of_eigen paley9_isConference hl (circVec_eigen ha hb ω) j
  rw [turynTen, h, hu j, one_pow]

theorem circPlus_flatPair {ω : ℂ} (hω : ‖ω‖ = 1) : FlatPair (circVec circAPlus circBPlus ω) :=
  flatPair_of_circle (by norm_num) paley9_circAPlus paley9_circBPlus fun x => by
    fin_cases x <;> simp [circVec, circAPlus, circBPlus, hω]

theorem circMinus_flatPair {ω : ℂ} (hω : ‖ω‖ = 1) :
    FlatPair (circVec circAMinus circBMinus ω) :=
  flatPair_of_circle (by norm_num) paley9_circAMinus paley9_circBMinus fun x => by
    fin_cases x <;> simp [circVec, circAMinus, circBMinus, hω]

theorem circPlus_eq_one {ω c : ℂ}
    (h : circVec circAPlus circBPlus ω = c • circVec circAPlus circBPlus 1) : ω = 1 := by
  have h4 : (-1 : ℂ) = c * (-1) := by
    simpa [circVec, circAPlus, circBPlus] using congrFun h 4
  have h0 : ω = c := by
    simpa [circVec, circAPlus, circBPlus] using congrFun h 0
  linear_combination h0 + h4

theorem circMinus_eq_one {ω c : ℂ}
    (h : circVec circAMinus circBMinus ω = c • circVec circAMinus circBMinus 1) : ω = 1 := by
  have h0 : (1 : ℂ) = c * 1 := by
    simpa [circVec, circAMinus, circBMinus] using congrFun h 0
  have h5 : ω = c := by
    simpa [circVec, circAMinus, circBMinus] using congrFun h 5
  linear_combination h5 - h0

/-- A circle of `FlatPair` through `u(1)` on which `u(ω)` is proportional to `u(1)` only at
`ω = 1`: arbitrarily close to `u(1)` there are points of `FlatPair` not proportional to it. -/
theorem not_isolated_of_circle {a b : Fin 10 → ℤ}
    (hflat : ∀ ω : ℂ, ‖ω‖ = 1 → FlatPair (circVec a b ω)) (hb : ∀ x, ‖(b x : ℂ)‖ ≤ 1)
    (hinj : ∀ ω c : ℂ, circVec a b ω = c • circVec a b 1 → ω = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, FlatPair u ∧ (∀ c : ℂ, u ≠ c • circVec a b 1) ∧
      ∀ x, ‖u x - circVec a b 1 x‖ ≤ ε := by
  set t : ℝ := min ε 1 with ht
  have ht0 : 0 < t := lt_min hε one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  set ω : ℂ := exp (I * t) with hωdef
  have hω : ‖ω‖ = 1 := by rw [hωdef, mul_comm]; exact norm_exp_ofReal_mul_I t
  have hne : ω ≠ 1 := by
    intro h1
    have h2 := norm_exp_I_mul_ofReal_sub_one t
    rw [← hωdef, h1, sub_self, norm_zero, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have hs : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos hs] at h2
    norm_num at h2
    linarith
  have hclose : ‖ω - 1‖ ≤ t := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rwa [Real.norm_eq_abs, abs_of_pos ht0] at this
  refine ⟨circVec a b ω, hflat ω hω, fun c hc => hne (hinj ω c hc), fun x => ?_⟩
  have e : circVec a b ω x - circVec a b 1 x = (ω - 1) * b x := by
    simp only [circVec]
    ring
  rw [e, norm_mul]
  calc ‖ω - 1‖ * ‖(b x : ℂ)‖ ≤ t * 1 :=
        mul_le_mul hclose (hb x) (norm_nonneg _) ht0.le
    _ ≤ ε := by rw [mul_one]; exact min_le_left _ _

/-- `v₊` is not isolated in `FlatPair` modulo phase. -/
theorem vPlus_not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ u, FlatPair u ∧ (∀ c : ℂ, u ≠ c • fun x => (vPlus x : ℂ)) ∧
      ∀ x, ‖u x - (vPlus x : ℂ)‖ ≤ ε := by
  have h := not_isolated_of_circle (fun ω hω => circPlus_flatPair hω)
    (fun x => by fin_cases x <;> simp [circBPlus]) (fun ω c hc => circPlus_eq_one hc) hε
  rw [circPlus_one] at h
  exact h

/-- `v₋` is not isolated in `FlatPair` modulo phase. -/
theorem vMinus_not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ u, FlatPair u ∧ (∀ c : ℂ, u ≠ c • fun x => (vMinus x : ℂ)) ∧
      ∀ x, ‖u x - (vMinus x : ℂ)‖ ≤ ε := by
  have h := not_isolated_of_circle (fun ω hω => circMinus_flatPair hω)
    (fun x => by fin_cases x <;> simp [circBMinus]) (fun ω c hc => circMinus_eq_one hc) hε
  rw [circMinus_one] at h
  exact h

/-- A check, not used in any proof: the three hypotheses of
`not_isolated_of_circle` hold together at the star `{0, 1, 2, 3}` of `v₊`. -/
theorem circle_hyps_witness :
    (∀ ω : ℂ, ‖ω‖ = 1 → FlatPair (circVec circAPlus circBPlus ω)) ∧
      (∀ x, ‖(circBPlus x : ℂ)‖ ≤ 1) ∧
      ∀ ω c : ℂ, circVec circAPlus circBPlus ω = c • circVec circAPlus circBPlus 1 → ω = 1 :=
  ⟨fun _ hω => circPlus_flatPair hω, fun x => by fin_cases x <;> simp [circBPlus],
    fun _ _ hc => circPlus_eq_one hc⟩

end MubTenMaximum
