import Mathlib
import LiebThirringSum.GapDescent
import LiebThirringSum.PartnerLine
import LiebThirringSum.TrialForm

set_option autoImplicit false

/-!
# The gap of the form outside finitely many levels

For `V` continuous and vanishing on `|x| ≥ R` and for every `m > 0` there is a finite set `S`
of levels `-μ²`, `μ > m`, with bound states `ψ_μ` such that every decaying `u` orthogonal to
every `ψ_μ` satisfies `∫ (u'² - V u²) ≥ -m² ∫ u²`.

* `form_interval_le_of_decaying`: for `L ≥ R` the form on `[-L, L]` is at most the form on
  the line;
* `exists_negative_dirichlet_of_decaying`: a decaying function with negative form gives a
  function vanishing at `±L` with negative Dirichlet form (the affine cut);
* `isBoundState_groundProfile`: `ψ₀ = exp (-∫₀ˣ G)` is a bound state at `-κ²`;
* `isBoundState_adjoint_partner`: `A* φ = -φ' + G φ` carries a level `ν ≠ κ` of the partner
  potential to the same level of `V`;
* `exists_levels_form_gap_aux`: the descent on `n` with `(3/16) ∫ V² < n m³`;
* `exists_levels_form_gap`: the gap `-m²` outside finitely many levels above `m`.
-/

open MeasureTheory Set Filter Topology

namespace LiebThirringSum

/-- For `0 ≤ R ≤ L`, `∫_{-L}^{L} (u'² - V u²) ≤ ∫ (u'² - V u²)`: `V` vanishes off `[-R, R]`. -/
theorem form_interval_le_of_decaying {V u du : ℝ → ℝ} {R L : ℝ} (hV : Continuous V)
    (hR : 0 ≤ R) (hRL : R ≤ L) (hsupp : ∀ x, R ≤ |x| → V x = 0) (hu : IsDecaying u du) :
    ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
  have huc : Continuous u := hu.continuous
  have hduc : Continuous du := hu.2.1
  have hi1 : Integrable fun x => du x ^ 2 := hu.2.2.2.sq.integrable (hduc.pow 2)
  have hi2 : Integrable fun x => V x * u x ^ 2 :=
    (hu.2.2.1.sq.mul_bounded (bounded_of_support hV hsupp)).integrable (hV.mul (huc.pow 2))
  have e1 := integral_eq_tails_add hi1 L
  have e2 := integral_eq_tails_add hi2 L
  have t1 : 0 ≤ ∫ x in Iic (-L), du x ^ 2 :=
    setIntegral_nonneg measurableSet_Iic fun x _ => sq_nonneg _
  have t2 : 0 ≤ ∫ x in Ioi L, du x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  have t3 : ∫ x in Iic (-L), V x * u x ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      have hx' : x ≤ -L := hx
      rw [hsupp x (by rw [abs_of_nonpos (by linarith)]; linarith), zero_mul]
  have t4 : ∫ x in Ioi L, V x * u x ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      have hx' : L < x := hx
      rw [hsupp x (by rw [abs_of_nonneg (by linarith)]; linarith), zero_mul]
  have ei : ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) =
      (∫ x in (-L)..L, du x ^ 2) - ∫ x in (-L)..L, V x * u x ^ 2 :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => du x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => V x * u x ^ 2).intervalIntegrable _ _)
  rw [integral_sub hi1 hi2, ei]
  linarith

/-- The affine cut: a decaying `u` with `∫ (u'² - V u²) < 0` gives, on one `[-L, L]` with
`L ≥ R`, the function `w = u - ℓ` (`ℓ` affine, `w (±L) = 0`) with `∫ (w'² - V w²) < 0`. -/
theorem exists_negative_dirichlet_of_decaying {V u du : ℝ → ℝ} {R : ℝ} (hV : Continuous V)
    (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → V x = 0) (hu : IsDecaying u du)
    (hneg : ∫ x, (du x ^ 2 - V x * u x ^ 2) < 0) :
    ∃ L, R ≤ L ∧ ∃ w dw : ℝ → ℝ, ContinuousOn dw (uIcc (-L) L) ∧
      (∀ x ∈ uIcc (-L) L, HasDerivAt w (dw x) x) ∧ w (-L) = 0 ∧ w L = 0 ∧
      ∫ x in (-L)..L, (dw x ^ 2 - V x * w x ^ 2) < 0 := by
  have huc : Continuous u := hu.continuous
  have hduc : Continuous du := hu.2.1
  obtain ⟨M, c, hc, hM⟩ := hu.2.2.1
  set Q := ∫ x, (du x ^ 2 - V x * u x ^ 2) with hQ
  set C := ∫ x in (-R)..R, |V x| * (2 * |u x| + 1) with hC
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  set δ := min 1 (-Q / (C + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hlin : Tendsto (fun L : ℝ => c * L) atTop atTop := tendsto_id.const_mul_atTop hc
  have htend : Tendsto (fun L : ℝ => M * Real.exp (-(c * L))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul M
    simpa [Function.comp_def] using h
  obtain ⟨L, hLδ, hRL⟩ :=
    ((htend.eventually (gt_mem_nhds hδpos)).and (eventually_ge_atTop R)).exists
  have hLpos : 0 < L := by linarith
  have hub : |u L| < δ := by
    have h := hM L
    rw [abs_of_pos hLpos] at h
    exact lt_of_le_of_lt h hLδ
  have hua : |u (-L)| < δ := by
    have h := hM (-L)
    rw [abs_neg, abs_of_pos hLpos] at h
    exact lt_of_le_of_lt h hLδ
  set m := max |u (-L)| |u L| with hm
  have hmδ : m < δ := max_lt hua hub
  have hm1 : m ≤ 1 := le_trans hmδ.le (min_le_left _ _)
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmC : m * C < -Q := by
    have h5 : m * (C + 1) < -Q := by
      have h6 : m < -Q / (C + 1) := lt_of_lt_of_le hmδ (min_le_right _ _)
      rwa [lt_div_iff₀ (by linarith)] at h6
    nlinarith
  set c0 := (u (-L) + u L) / 2 with hc0
  set s := (u L - u (-L)) / (2 * L) with hs
  have hsL : 2 * L * s = u L - u (-L) := by
    rw [hs]
    field_simp
  refine ⟨L, hRL, fun x => u x - (c0 + s * x), fun x => du x - s,
    (hduc.sub continuous_const).continuousOn, fun x _ => ?_, ?_, ?_, ?_⟩
  · exact ((hu.1 x).sub (((hasDerivAt_id' x).const_mul s).const_add c0)).congr_deriv (by ring)
  · simp only [hc0, hs]
    field_simp
    ring
  · simp only [hc0, hs]
    field_simp
    ring
  have hf1 : Continuous fun x => du x ^ 2 - V x * u x ^ 2 := by fun_prop
  have hf2 : Continuous fun x => -2 * s * du x + s ^ 2 := by fun_prop
  have hf3 : Continuous fun x => V x * (2 * u x * (c0 + s * x) - (c0 + s * x) ^ 2) := by
    fun_prop
  have hsum : ∫ x in (-L)..L, ((du x - s) ^ 2 - V x * (u x - (c0 + s * x)) ^ 2) =
      ∫ x in (-L)..L, ((du x ^ 2 - V x * u x ^ 2) + (-2 * s * du x + s ^ 2) +
        V x * (2 * u x * (c0 + s * x) - (c0 + s * x) ^ 2)) :=
    intervalIntegral.integral_congr fun x _ => by ring
  have hadd : ∫ x in (-L)..L, ((du x ^ 2 - V x * u x ^ 2) + (-2 * s * du x + s ^ 2) +
        V x * (2 * u x * (c0 + s * x) - (c0 + s * x) ^ 2)) =
      (∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2)) +
        (∫ x in (-L)..L, (-2 * s * du x + s ^ 2)) +
        ∫ x in (-L)..L, V x * (2 * u x * (c0 + s * x) - (c0 + s * x) ^ 2) := by
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x =>
        (du x ^ 2 - V x * u x ^ 2) + (-2 * s * du x + s ^ 2)).intervalIntegrable _ _)
      (hf3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hf1.intervalIntegrable _ _) (hf2.intervalIntegrable _ _)]
  have hderiv : ∀ x ∈ uIcc (-L) L, HasDerivAt (fun y => -2 * s * u y + s ^ 2 * y)
      (-2 * s * du x + s ^ 2) x := fun x _ =>
    (((hu.1 x).const_mul (-2 * s)).add ((hasDerivAt_id' x).const_mul (s ^ 2))).congr_deriv
      (by ring)
  have hmid : ∫ x in (-L)..L, (-2 * s * du x + s ^ 2) = -(2 * L * s ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf2.intervalIntegrable _ _)]
    linear_combination (2 * s) * hsL
  have hE : ∫ x in (-L)..L, V x * (2 * u x * (c0 + s * x) - (c0 + s * x) ^ 2) ≤ m * C := by
    rw [integral_eq_of_vanish hf3 hR.le hRL (fun x hx => by rw [hsupp x hx, zero_mul]), hC,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hf3.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => m * (|V x| * (2 * |u x| + 1))).intervalIntegrable _ _)
    intro x hx
    have hxL : x ∈ Icc (-L) L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact mul_sub_sq_le (abs_affine_le hLpos hxL) hm1
  have hI := form_interval_le_of_decaying hV hR.le hRL hsupp hu
  have hs2 : 0 ≤ 2 * L * s ^ 2 := by positivity
  beta_reduce
  rw [hsum, hadd, hmid]
  linarith

/-- For `G' = V - κ² + G²` with `G = -κ` on `x ≤ -R` and `G = κ` on `x ≥ R`, the ground
profile `ψ₀ = exp (-∫₀ˣ G)` is a bound state of `V` at `-κ²`. -/
theorem isBoundState_groundProfile {V G : ℝ → ℝ} {κ R : ℝ} (hκ : 0 < κ)
    (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hr : ∀ x, R ≤ x → G x = κ) (hl : ∀ x, x ≤ -R → G x = -κ) :
    IsBoundState V R κ (groundProfile G) := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have hψ := hasDerivAt_groundProfile hGc
  refine ⟨hκ, ⟨0, (groundProfile_pos G 0).ne'⟩, fun x => -G x * groundProfile G x, hψ,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((hG x).neg.mul (hψ x)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  · beta_reduce
    rw [hl x hx]
    ring
  · beta_reduce
    rw [hr x hx]
    ring

/-- `A* φ = -φ' + G φ` maps a bound state of the partner potential
`Ṽ = V - 2 (V - κ² + G²)` at `-ν²`, `ν ≠ κ`, to a bound state of `V` at `-ν²`. -/
theorem isBoundState_adjoint_partner {V G φ : ℝ → ℝ} {κ R ν : ℝ}
    (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hr : ∀ x, R ≤ x → G x = κ) (hl : ∀ x, x ≤ -R → G x = -κ) (hκ : 0 < κ) (hνκ : ν ≠ κ)
    (hφ : IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + G x ^ 2)) R ν φ) :
    IsBoundState V R ν (fun x => -deriv φ x + G x * φ x) := by
  obtain ⟨hν, ⟨x0, hx0⟩, dφ, h1, h2, hl', hr'⟩ := hφ
  have hfun : (fun x => -deriv φ x + G x * φ x) = fun y => -dφ y + G y * φ y :=
    funext fun x => by rw [(h1 x).deriv]
  rw [hfun]
  set D : ℝ → ℝ := fun x => -G x * (-dφ x + G x * φ x) + (κ ^ 2 - ν ^ 2) * φ x with hD
  have hA : ∀ x, HasDerivAt (fun y => -dφ y + G y * φ y) (D x) x := fun x =>
    ((h2 x).neg.add ((hG x).mul (h1 x))).congr_deriv (by simp only [hD]; ring)
  have hDd : ∀ x, HasDerivAt D ((ν ^ 2 - V x) * (-dφ x + G x * φ x)) x := fun x =>
    (((hG x).neg.mul (hA x)).add ((h1 x).const_mul (κ ^ 2 - ν ^ 2))).congr_deriv
      (by simp only [hD, Pi.neg_apply]; ring)
  have hk : κ ^ 2 - ν ^ 2 ≠ 0 := by
    intro h
    have h' : (κ - ν) * (κ + ν) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h3 | h3
    · exact hνκ (by linarith)
    · linarith
  refine ⟨hν, ?_, D, hA, hDd, fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hz
    push Not at hz
    have hzero : (fun y => -dφ y + G y * φ y) = fun _ => (0 : ℝ) := funext hz
    have h0 := hA x0
    rw [hzero] at h0
    have hD0 : D x0 = 0 := h0.unique (hasDerivAt_const x0 0)
    have e : D x0 = -G x0 * (-dφ x0 + G x0 * φ x0) + (κ ^ 2 - ν ^ 2) * φ x0 := by rw [hD]
    rw [e, hz x0, mul_zero, zero_add] at hD0
    rcases mul_eq_zero.mp hD0 with h | h
    · exact hk h
    · exact hx0 h
  · simp only [hD]
    rw [hl x hx, hl' x hx]
    ring
  · simp only [hD]
    rw [hr x hx, hr' x hx]
    ring

/-- The descent with the measure `n`: if `(3/16) ∫ V² < n m³`, then there is a finite set of
levels above `m` whose states leave the gap `-m²` of the form on the decaying class. -/
theorem exists_levels_form_gap_aux (n : ℕ) :
    ∀ (V : ℝ → ℝ) (R m : ℝ), Continuous V → 0 < R → (∀ x, R ≤ |x| → V x = 0) → 0 < m →
      3 / 16 * (∫ x, V x ^ 2) < n * m ^ 3 →
      ∃ (S : Finset ℝ) (ψ : ℝ → ℝ → ℝ), (∀ μ ∈ S, m < μ ∧ IsBoundState V R μ (ψ μ)) ∧
        ∀ u du, IsDecaying u du → (∀ μ ∈ S, ∫ x, ψ μ x * u x = 0) →
          -(m ^ 2 * ∫ x, u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
  induction n with
  | zero =>
    intro V R m _ _ _ _ hn
    have hI : 0 ≤ ∫ x, V x ^ 2 := integral_nonneg fun x => sq_nonneg _
    norm_num at hn
    linarith
  | succ n ih =>
    intro V R m hV hR hsupp hm hn
    by_cases hall : ∀ u du, IsDecaying u du →
        -(m ^ 2 * ∫ x, u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2)
    · exact ⟨∅, fun _ _ => 0, fun μ hμ => absurd hμ (Finset.notMem_empty μ),
        fun u du hu _ => hall u du hu⟩
    push Not at hall
    obtain ⟨u, du, hu, hlt⟩ := hall
    have hX : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hneg : ∫ x, (du x ^ 2 - V x * u x ^ 2) < 0 := by nlinarith
    obtain ⟨L, hRL, w, dw, hdw, hw, hwa, hwb, hwneg⟩ :=
      exists_negative_dirichlet_of_decaying hV hR hsupp hu hneg
    obtain ⟨κ, hκ, G, hG, hl, hr, hcont, hsupp', hint⟩ :=
      exists_partner_of_negative_form hV hR hRL hsupp hdw hw hwa hwb hwneg
    have hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2 := fun x hx => by
      rcases le_abs'.mp hx with h | h
      · rw [hl x h]
        ring
      · rw [hr x h]
    have hmκ : m < κ := by
      by_contra hle
      push Not at hle
      have h := form_gap_of_le hκ hV hsupp hG hGt hle hu
      linarith
    have hm3 : m ^ 3 < κ ^ 3 := pow_lt_pow_left₀ hmκ hm.le (by norm_num)
    have hcast : ((n + 1 : ℕ) : ℝ) * m ^ 3 = (n : ℝ) * m ^ 3 + m ^ 3 := by
      push_cast
      ring
    have hmeas : 3 / 16 * (∫ x, (V x - 2 * (V x - κ ^ 2 + G x ^ 2)) ^ 2) < (n : ℝ) * m ^ 3 := by
      linarith
    obtain ⟨S', φ, hS', hgap'⟩ := ih _ R m hcont hR hsupp' hm hmeas
    have hκS : κ ∉ S' := fun hκS =>
      ne_of_isBoundState_partner hκ hR.le hV hsupp hG hr hl (hS' κ hκS).2 rfl
    have hne : ∀ μ ∈ S', μ ≠ κ := fun μ hμ e => hκS (e ▸ hμ)
    refine ⟨insert κ S', fun μ => if μ = κ then groundProfile G else
      fun x => -deriv (φ μ) x + G x * φ μ x, fun μ hμ => ?_, fun u du hu horth => ?_⟩
    · rcases Finset.mem_insert.mp hμ with h | h
      · rw [h]
        dsimp only
        rw [if_pos rfl]
        exact ⟨hmκ, isBoundState_groundProfile hκ hG hr hl⟩
      · dsimp only
        rw [if_neg (hne μ h)]
        exact ⟨(hS' μ h).1, isBoundState_adjoint_partner hG hr hl hκ (hne μ h) (hS' μ h).2⟩
    have h0 : ∫ x, groundProfile G x * u x = 0 := by
      have h := horth κ (Finset.mem_insert_self κ S')
      dsimp only at h
      rwa [if_pos rfl] at h
    have hS : ∀ ψ ∈ (fun μ => φ μ) '' (S' : Set ℝ),
        ∃ ν, IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + G x ^ 2)) R ν ψ := by
      rintro _ ⟨μ, hμ, rfl⟩
      exact ⟨μ, (hS' μ hμ).2⟩
    have hgap : ∀ z dz, IsDecaying z dz → (∀ ψ ∈ (fun μ => φ μ) '' (S' : Set ℝ),
        ∫ x, ψ x * z x = 0) → -(m ^ 2 * ∫ x, z x ^ 2) ≤
          ∫ x, (dz x ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2)) * z x ^ 2) :=
      fun z dz hz hzS => hgap' z dz hz fun μ hμ => hzS (φ μ) ⟨μ, hμ, rfl⟩
    have horth' : ∀ ψ ∈ (fun μ => φ μ) '' (S' : Set ℝ),
        ∫ x, (-deriv ψ x + G x * ψ x) * u x = 0 := by
      rintro _ ⟨μ, hμ, rfl⟩
      have h := horth μ (Finset.mem_insert_of_mem hμ)
      dsimp only at h
      rwa [if_neg (hne μ hμ)] at h
    exact form_gap_descent hκ hR.le hV hsupp hG hr hl hm.le hmκ.le _ hS hgap hu h0 horth'

/-- The gap of the form outside finitely many levels: for `V` continuous and vanishing on
`|x| ≥ R` and `m > 0` there are finitely many distinct levels `μ > m` with bound states `ψ_μ`
such that every decaying `u` with `∫ ψ_μ u = 0` has `∫ (u'² - V u²) ≥ -m² ∫ u²`. -/
theorem exists_levels_form_gap {V : ℝ → ℝ} {R m : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (hm : 0 < m) :
    ∃ (S : Finset ℝ) (ψ : ℝ → ℝ → ℝ), (∀ μ ∈ S, m < μ ∧ IsBoundState V R μ (ψ μ)) ∧
      ∀ u du, IsDecaying u du → (∀ μ ∈ S, ∫ x, ψ μ x * u x = 0) →
        -(m ^ 2 * ∫ x, u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
  have hm3 : 0 < m ^ 3 := by positivity
  apply exists_levels_form_gap_aux (⌊3 / 16 * (∫ x, V x ^ 2) / m ^ 3⌋₊ + 1) V R m hV hR hsupp hm
  have h := Nat.lt_floor_add_one (3 / 16 * (∫ x, V x ^ 2) / m ^ 3)
  rw [div_lt_iff₀ hm3] at h
  push_cast
  exact h

end LiebThirringSum
