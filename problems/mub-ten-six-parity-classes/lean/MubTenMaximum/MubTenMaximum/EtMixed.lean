import MubTenMaximum.EtCircle

set_option autoImplicit false

/-!
# Mixed circles in `V` off the eigen strata

For a conference matrix `C` of order `n` and `a² = n - 1`, let `p` lie in
`ker (C - a)` and `m` in `ker (C + a)`. Where `p` and `m` have disjoint supports, the Turyn
basis keeps every modulus of `p + m` (`flat_turyn_of_split`): on the support of `p` it acts as
`(a - i)/√n`, on the support of `m` as `-(a + i)/√n`. This is the stratum `t ≡ 0` of the split law
`n |((turyn C)ᴴ u)_j|² - n |u_j|² = -4a Re((a - i) p_j conj m_j)` (`EtSplit`).

At `d = 10` the stratum is not empty: `p = 1_{0123}` (`circBPlus`, eigenvalue `3`) and
`m = m1 + ρ m2` (`ρ = e^{2πi/3}`, `m1`, `m2` integer eigenvectors of eigenvalue `-3` supported on
`{4, ..., 9}`) give the circle `u(ω) = p + ω m` of `FlatPair` points.

* `flat_turyn_of_split`, `flatPair_of_split`: the law and its form for the set `V` (`FlatPair`).
* `mixVec_flatPair`: `u(ω) ∈ V` for `|ω| = 1`.
* `mixVec_not_eigen`: `u(ω)` (`ω ≠ 0`) lies neither in `E₊` nor in `E₋`, so the circle lies in
  `V \ (Flat E₊ ∪ Flat E₋)`.
* `mixVec_eq_of_smul`: `u(ω) = c u(ω')` only for `ω = ω'`.
* `mixVec_not_isolated`: arbitrarily close to `u(1)` there are non-eigen points of `V` not
  proportional to `u(1)`; so `V' = closure (V \ (Flat E₊ ∪ Flat E₋))` is not finite modulo phase.
* `split_hyps_witness`: the hypotheses of `flat_turyn_of_split` hold together at every `j` at
  `paley9` (a check, not used in any proof).

Decide sites: none (the two eigen certificates are checked by `fin_cases` and `rfl` on fixed
integer vectors and the fixed certificate `paley9`).
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

/-- The mixed law: eigenvectors of opposite eigenvalues `±a` with disjoint supports give a vector
whose moduli the Turyn basis keeps. -/
theorem flat_turyn_of_split {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) {p m : Fin n → ℂ}
    (hp : confC C *ᵥ p = (a : ℂ) • p) (hm : confC C *ᵥ m = ((-a : ℝ) : ℂ) • m)
    (j : Fin n) (hpm : p j = 0 ∨ m j = 0) :
    ‖((turyn C)ᴴ *ᵥ (p + m)) j‖ ^ 2 = ‖(p + m) j‖ ^ 2 := by
  have ha' : (-a) ^ 2 = (n : ℝ) - 1 := by rw [neg_sq]; exact ha
  have hzero : ∀ (v : Fin n → ℂ) (b : ℝ), confC C *ᵥ v = (b : ℂ) • v → v j = 0 →
      ((turyn C)ᴴ *ᵥ v) j = 0 := by
    intro v b hv h0
    rw [turynH_mulVec hC, hv]
    simp [h0]
  rw [mulVec_add, Pi.add_apply, Pi.add_apply]
  rcases hpm with h | h
  · rw [hzero p a hp h, h, zero_add, zero_add, flat_turyn_of_eigen hC ha' hm j]
  · rw [hzero m (-a) hm h, h, add_zero, add_zero, flat_turyn_of_eigen hC ha hp j]

/-- The mixed law for the set `V` (`d = 10`, `a = 3`). -/
theorem flatPair_of_split {p m : Fin 10 → ℂ}
    (hp : confC paley9 *ᵥ p = ((3 : ℝ) : ℂ) • p) (hm : confC paley9 *ᵥ m = ((-3 : ℝ) : ℂ) • m)
    (hpm : ∀ x, p x = 0 ∨ m x = 0) (hu : ∀ x, ‖(p + m) x‖ = 1) : FlatPair (p + m) := by
  refine ⟨hu, fun j => ?_⟩
  have h := flat_turyn_of_split paley9_isConference (a := 3) (by norm_num) hp hm j (hpm j)
  rw [turynTen, h, hu j, one_pow]

/-- An integer eigenvector of eigenvalue `-3` on `{4, ..., 9}`. -/
def mixM1 : Fin 10 → ℤ := ![0, 0, 0, 0, 1, -1, 0, -1, 1, 0]

/-- The second integer eigenvector of eigenvalue `-3` on `{4, ..., 9}`. -/
def mixM2 : Fin 10 → ℤ := ![0, 0, 0, 0, 1, 0, -1, -1, 0, 1]

theorem paley9_mixM1 : paley9 *ᵥ mixM1 = (-3 : ℤ) • mixM1 := by
  funext j
  fin_cases j <;> rfl

theorem paley9_mixM2 : paley9 *ᵥ mixM2 = (-3 : ℤ) • mixM2 := by
  funext j
  fin_cases j <;> rfl

/-- The primitive cube root of unity `ρ = e^{2πi/3}`. -/
noncomputable def rho3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem norm_eq_one_of_normSq {z : ℂ} (h : normSq z = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 ^ 2 := by rw [Complex.sq_norm, h, one_pow]
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one two_ne_zero).1 h2

theorem rho3_norm : ‖rho3‖ = 1 := by
  apply norm_eq_one_of_normSq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [normSq_apply]
  simp only [rho3]
  nlinarith [h3]

theorem one_add_rho3_norm : ‖1 + rho3‖ = 1 := by
  apply norm_eq_one_of_normSq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [normSq_apply]
  simp only [rho3, add_re, add_im, one_re, one_im]
  nlinarith [h3]

/-- The unimodular eigenvector `m = m1 + ρ m2` of eigenvalue `-3` on `{4, ..., 9}`. -/
noncomputable def mixM : Fin 10 → ℂ := fun x => (mixM1 x : ℂ) + rho3 * mixM2 x

/-- The `E₊` part `p = 1_{0123}`. -/
def mixP : Fin 10 → ℂ := fun x => (circBPlus x : ℂ)

/-- The mixed circle `u(ω) = p + ω m`. -/
noncomputable def mixVec (ω : ℂ) : Fin 10 → ℂ := mixP + ω • mixM

theorem paley9_mixP : confC paley9 *ᵥ mixP = ((3 : ℝ) : ℂ) • mixP := by
  change confC paley9 *ᵥ (fun x => (circBPlus x : ℂ)) = ((3 : ℝ) : ℂ) • fun x => (circBPlus x : ℂ)
  rw [confC_mulVec_cast, paley9_circBPlus]
  funext j
  simp

theorem paley9_mixM : confC paley9 *ᵥ mixM = ((-3 : ℝ) : ℂ) • mixM := by
  have e : mixM = (fun x => (mixM1 x : ℂ)) + rho3 • (fun x => (mixM2 x : ℂ)) := by
    funext x
    simp [mixM]
  rw [e, mulVec_add, mulVec_smul, confC_mulVec_cast, confC_mulVec_cast, paley9_mixM1,
    paley9_mixM2]
  funext x
  simp
  ring

theorem paley9_smul_mixM (ω : ℂ) :
    confC paley9 *ᵥ (ω • mixM) = ((-3 : ℝ) : ℂ) • (ω • mixM) := by
  rw [mulVec_smul, paley9_mixM, smul_comm]

theorem mix_disjoint (ω : ℂ) (x : Fin 10) : mixP x = 0 ∨ (ω • mixM) x = 0 := by
  fin_cases x <;> simp [mixP, mixM, circBPlus, mixM1, mixM2]

theorem mixVec_norm {ω : ℂ} (hω : ‖ω‖ = 1) (x : Fin 10) : ‖mixVec ω x‖ = 1 := by
  have h7 : ‖(-1 : ℂ) + -rho3‖ = 1 := by
    rw [show (-1 : ℂ) + -rho3 = -(1 + rho3) by ring, norm_neg, one_add_rho3_norm]
  fin_cases x <;>
    simp [mixVec, mixP, mixM, circBPlus, mixM1, mixM2, hω, rho3_norm, one_add_rho3_norm, h7]

/-- The mixed circle lies in `V`. -/
theorem mixVec_flatPair {ω : ℂ} (hω : ‖ω‖ = 1) : FlatPair (mixVec ω) :=
  flatPair_of_split paley9_mixP (paley9_smul_mixM ω) (mix_disjoint ω) (mixVec_norm hω)

theorem paley9_mixVec (ω : ℂ) :
    confC paley9 *ᵥ mixVec ω = ((3 : ℝ) : ℂ) • mixP + ((-3 : ℝ) : ℂ) • (ω • mixM) := by
  rw [mixVec, mulVec_add, paley9_mixP, paley9_smul_mixM]

/-- The points of the mixed circle are eigenvectors of neither eigenvalue. -/
theorem mixVec_not_eigen {ω : ℂ} (hω : ω ≠ 0) :
    confC paley9 *ᵥ mixVec ω ≠ ((3 : ℝ) : ℂ) • mixVec ω ∧
      confC paley9 *ᵥ mixVec ω ≠ ((-3 : ℝ) : ℂ) • mixVec ω := by
  refine ⟨fun h => hω ?_, fun h => ?_⟩
  · have h5 := congrFun h 5
    rw [paley9_mixVec] at h5
    simp [mixVec, mixP, mixM, circBPlus, mixM1, mixM2] at h5
    linear_combination h5 / 6
  · have h0 := congrFun h 0
    rw [paley9_mixVec] at h0
    norm_num [mixVec, mixP, mixM, circBPlus, mixM1, mixM2] at h0

/-- `u(ω)` is proportional to `u(ω')` only for `ω = ω'`. -/
theorem mixVec_eq_of_smul {ω ω' c : ℂ} (h : mixVec ω = c • mixVec ω') : ω = ω' := by
  have h0 : (1 : ℂ) = c * 1 := by
    simpa [mixVec, mixP, mixM, circBPlus, mixM1, mixM2] using congrFun h 0
  have h5 : ω = c * ω' := by
    simpa [mixVec, mixP, mixM, circBPlus, mixM1, mixM2] using congrFun h 5
  linear_combination h5 - ω' * h0

/-- Non-isolation of `u(1)` inside the non-eigen part of `V`: `V'` is not finite modulo phase. -/
theorem mixVec_not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ u, FlatPair u ∧ confC paley9 *ᵥ u ≠ ((3 : ℝ) : ℂ) • u ∧
      confC paley9 *ᵥ u ≠ ((-3 : ℝ) : ℂ) • u ∧ (∀ c : ℂ, u ≠ c • mixVec 1) ∧
      ∀ x, ‖u x - mixVec 1 x‖ ≤ ε := by
  set t : ℝ := min ε 1 with ht
  have ht0 : 0 < t := lt_min hε one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  set ω : ℂ := exp (I * t) with hωdef
  have hω : ‖ω‖ = 1 := by rw [hωdef, mul_comm]; exact norm_exp_ofReal_mul_I t
  have hω0 : ω ≠ 0 := fun h0 => by rw [h0, norm_zero] at hω; exact zero_ne_one hω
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
  have hm : ∀ x, ‖mixM x‖ ≤ 1 := fun x => by
    have := mixVec_norm (ω := 1) norm_one x
    have hp := mix_disjoint 1 x
    rcases hp with hp | hp
    · simp only [mixVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, hp, zero_add] at this
      exact this.le
    · simp only [Pi.smul_apply, smul_eq_mul, one_mul] at hp
      rw [hp, norm_zero]
      exact zero_le_one
  refine ⟨mixVec ω, mixVec_flatPair hω, (mixVec_not_eigen hω0).1, (mixVec_not_eigen hω0).2,
    fun c hc => hne (mixVec_eq_of_smul hc), fun x => ?_⟩
  have e : mixVec ω x - mixVec 1 x = (ω - 1) * mixM x := by
    simp only [mixVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, norm_mul]
  calc ‖ω - 1‖ * ‖mixM x‖ ≤ t * 1 := mul_le_mul hclose (hm x) (norm_nonneg _) ht0.le
    _ ≤ ε := by rw [mul_one]; exact min_le_left _ _

/-- A check, not used in any proof: the hypotheses of
`flat_turyn_of_split` hold together at `paley9`, `a = 3`, `p = 1_{0123}`, `m = m1 + ρ m2`, for
every `j`. -/
theorem split_hyps_witness : IsConference paley9 ∧ (3 : ℝ) ^ 2 = ((10 : ℕ) : ℝ) - 1 ∧
    confC paley9 *ᵥ mixP = ((3 : ℝ) : ℂ) • mixP ∧
    confC paley9 *ᵥ mixM = ((-3 : ℝ) : ℂ) • mixM ∧ ∀ j, mixP j = 0 ∨ mixM j = 0 :=
  ⟨paley9_isConference, by norm_num, paley9_mixP, paley9_mixM, fun j => by
    simpa using mix_disjoint 1 j⟩

end MubTenMaximum
