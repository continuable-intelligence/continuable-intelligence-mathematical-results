import NuclearBiasDimension.FirstPhaseEst

set_option autoImplicit false

/-!
# The first phase: a trajectory on the whole line that leaves the origin has rank one

The minors of order two grow at most like `exp ((μ₁ + μ₂) s)`, but the trace decays backwards like
`exp (2 μ₁ s)`.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix
open scoped Matrix.Norms.Frobenius

variable {n m : ℕ} {A : Fin m → Mat n} {y : Fin m → ℝ} {e : Fin n → ℝ} {μ₁ μ₂ : ℝ}

/-- A trajectory on the whole line that leaves the origin in the direction `e`. -/
structure Leaves (A : Fin m → Mat n) (y : Fin m → ℝ) (e : Fin n → ℝ) (μ₁ : ℝ) (V : ℝ → Mat n)
    (K δ : ℝ) : Prop where
  ode : ∀ s, HasDerivAt V (rootField A y (V s)) s
  K_pos : 0 < K
  δ_pos : 0 < δ
  norm_zero : ‖V 0‖ ^ 2 = δ
  ratio : ∀ s ≤ 0, vp e (V s) ≤ K * up e (V s)
  decay : ∀ s ≤ 0, up e (V s) ≤ δ * Real.exp (μ₁ * s)

theorem Leaves.normSq_le {V : ℝ → Mat n} {K δ : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) {s : ℝ} (hs : s ≤ 0) :
    ‖V s‖ ^ 2 ≤ (1 + K) * δ * Real.exp (μ₁ * s) := by
  have h1 := hV.ratio s hs
  have h2 := hV.decay s hs
  have h3 := hV.K_pos
  rw [← up_add_vp h.unit]
  nlinarith

theorem ip_smul_right (c : ℝ) (B D : Mat n) : ip B (c • D) = c * ip B D := by
  simp [ip]

theorem proj_mul_compl (he : e ⬝ᵥ e = 1) (Z : Mat n) : proj e * ((1 - proj e) * Z) = 0 := by
  rw [← mul_assoc, mul_sub, mul_one, proj_mul_proj he, sub_self, zero_mul]

theorem proj_add_compl (e : Fin n → ℝ) (Z : Mat n) : proj e * Z + (1 - proj e) * Z = Z := by
  rw [← add_mul, add_sub_cancel, one_mul]

theorem ip_proj_compl (he : e ⬝ᵥ e = 1) (Z W : Mat n) :
    ip (proj e * Z) ((1 - proj e) * W) = 0 := by
  rw [ip_comm, ip_mul_right, proj_transpose, proj_mul_compl he]
  simp [ip]

/-- The quadratic form of the force at zero. -/
theorem TopEig.ip_zero_le (h : TopEig A y e μ₁ μ₂) (Z : Mat n) :
    ip Z (force A y 0 * Z) ≤ μ₁ * up e Z + μ₂ * vp e Z := by
  have h1 : force A y 0 * Z = μ₁ • (proj e * Z) + force A y 0 * ((1 - proj e) * Z) := by
    conv_lhs => rw [← proj_add_compl e Z]
    rw [mul_add, ← mul_assoc, h.mul_proj, smul_mul]
  have h2 : ip Z (μ₁ • (proj e * Z)) = μ₁ * up e Z := by
    rw [ip_smul_right, up, ← ip_self, ip_mul_right (proj e * Z), proj_transpose, ← mul_assoc,
      proj_mul_proj h.unit, ip_comm]
  have h3 : ip Z (force A y 0 * ((1 - proj e) * Z)) =
      ip ((1 - proj e) * Z) (force A y 0 * ((1 - proj e) * Z)) := by
    rw [ip_mul_right, force_transpose h.symm, h1, ip_comm, ip_add_right, ip_smul_right,
      ip_comm _ (proj e * Z), ip_proj_compl h.unit, mul_zero, zero_add]
  rw [h1, ip_add_right, h2, h3]
  have h4 := h.ip_perp_le (proj_mul_compl h.unit Z)
  rw [vp]
  linarith

/-- For antisymmetric matrices the part along `e` is at most half. -/
theorem up_le_vp_of_antisymm (he : e ⬝ᵥ e = 1) {Z : Mat n} (hZ : Zᵀ = -Z) : up e Z ≤ vp e Z := by
  have h0 : e ⬝ᵥ (Z *ᵥ e) = 0 := by
    have h1 : e ⬝ᵥ (Z *ᵥ e) = e ⬝ᵥ (Zᵀ *ᵥ e) := by
      rw [mulVec_transpose, dotProduct_comm (e) (e ᵥ* Z), dotProduct_mulVec]
    rw [hZ, neg_mulVec, dotProduct_neg] at h1
    linarith
  have h1 : proj e * Z * proj e = 0 := by
    rw [proj, mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, h0]
    simp
  have h2 : (1 - proj e) * Z * proj e = Z * proj e := by
    rw [sub_mul, sub_mul, one_mul, h1, sub_zero]
  have h3 : up e Z = ‖(1 - proj e) * Z * proj e‖ ^ 2 := by
    rw [h2, up, ← frobenius_norm_transpose, transpose_mul, hZ, proj_transpose, neg_mul, norm_neg]
  have h4 : up e (((1 - proj e) * Z)ᵀ) = ‖(1 - proj e) * Z * proj e‖ ^ 2 := by
    rw [up, ← frobenius_norm_transpose, transpose_mul, transpose_transpose, proj_transpose]
  have h5 := up_add_vp he (((1 - proj e) * Z)ᵀ)
  rw [frobenius_norm_transpose] at h5
  have h6 := vp_nonneg e (((1 - proj e) * Z)ᵀ)
  rw [h3, ← h4, vp]
  linarith

/-- The derivative of the norm of a minor. -/
theorem TopEig.minor_deriv_le (h : TopEig A y e μ₁ μ₂) {Z V : Mat n} (hZ : Zᵀ = -Z) :
    2 * ip Z (force A y (V * Vᵀ) * Z + Z * force A y (V * Vᵀ)) ≤
      (2 * (μ₁ + μ₂) + 4 * forceC A * ‖V‖ ^ 2) * ‖Z‖ ^ 2 := by
  set D := force A y (V * Vᵀ) - force A y 0
  have hD : force A y (V * Vᵀ) = force A y 0 + D := by simp [D]
  have h1 : ip Z (Z * force A y (V * Vᵀ)) = ip Z (force A y (V * Vᵀ) * Z) := by
    simp only [ip, hZ, neg_mul, trace_neg]
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc (force A y (V * Vᵀ)) Z Z, trace_mul_comm]
  have h2 : ip Z (force A y (V * Vᵀ) * Z) = ip Z (force A y 0 * Z) + ip Z (D * Z) := by
    rw [hD, add_mul, ip_add_right]
  have h3 : ip Z (D * Z) ≤ ‖Z‖ * (forceC A * ‖V‖ ^ 2 * ‖Z‖) :=
    (le_abs_self _).trans <| (abs_ip_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (force_gram_sub_zero A y V)
        (norm_nonneg _))) (norm_nonneg _))
  have h4 := h.ip_zero_le Z
  have h5 := up_le_vp_of_antisymm h.unit hZ
  have h6 := up_add_vp h.unit Z
  have h7 := mul_nonneg (sub_nonneg.2 h.lt.le) (sub_nonneg.2 h5)
  have h8 : (2 * (μ₁ + μ₂) + 4 * forceC A * ‖V‖ ^ 2) * ‖Z‖ ^ 2 =
      2 * (μ₁ + μ₂) * (up e Z + vp e Z) + 4 * (‖Z‖ * (forceC A * ‖V‖ ^ 2 * ‖Z‖)) := by
    rw [h6]
    ring
  rw [ip_add_right, h1, h2, h8]
  linarith

theorem hasDerivAt_exp_lin (c d s : ℝ) :
    HasDerivAt (fun r => c * r + d * Real.exp (μ₁ * r))
      (c + d * (Real.exp (μ₁ * s) * μ₁)) s := by
  have h1 : HasDerivAt (fun r => c * r) c s := by simpa using (hasDerivAt_id s).const_mul c
  have h2 : HasDerivAt (fun r => Real.exp (μ₁ * r)) (Real.exp (μ₁ * s) * μ₁) s := by
    simpa using ((hasDerivAt_id s).const_mul μ₁).exp
  exact h1.add (h2.const_mul d)

/-- The sharp backward decay of the trace. -/
theorem Leaves.sharp {V : ℝ → Mat n} {K δ : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) : ∃ c, 0 < c ∧ ∀ s ≤ 0, ‖V s‖ ^ 2 ≤ c * Real.exp (2 * μ₁ * s) := by
  have hK := hV.K_pos
  have hδ := hV.δ_pos
  have hμ := h.pos
  have hC := forceC_nonneg A
  set κ := 2 * forceC A * (1 + K) * ((1 + K) * δ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨(1 + K) * (δ * Real.exp (κ / μ₁)), by positivity, fun s hs => ?_⟩
  have h1 := exp_growth (f := fun r => up e (V r)) (a := s) (b := 0)
    (g := fun r => 2 * μ₁ * r + -(κ / μ₁) * Real.exp (μ₁ * r))
    (fun r _ => hasDeriv_normSq_mul _ (hV.ode r).hasDerivWithinAt)
    (fun r => hasDerivAt_exp_lin (2 * μ₁) (-(κ / μ₁)) r) (fun r hr => ?_)
    (s := s) (t := 0) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  · have h2 : up e (V 0) ≤ δ := by
      have := up_add_vp h.unit (V 0)
      rw [hV.norm_zero] at this
      linarith [vp_nonneg e (V 0)]
    have h3 : Real.exp (2 * μ₁ * s + -(κ / μ₁) * Real.exp (μ₁ * s) -
        (2 * μ₁ * 0 + -(κ / μ₁) * Real.exp (μ₁ * 0))) ≤
          Real.exp (κ / μ₁) * Real.exp (2 * μ₁ * s) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      simp only [mul_zero, Real.exp_zero]
      have : 0 ≤ κ / μ₁ * Real.exp (μ₁ * s) := by positivity
      linarith
    have h4 : up e (V s) ≤ δ * (Real.exp (κ / μ₁) * Real.exp (2 * μ₁ * s)) :=
      h1.trans (mul_le_mul h2 h3 (Real.exp_pos _).le hδ.le)
    have h5 := hV.ratio s hs
    rw [← up_add_vp h.unit]
    nlinarith
  · refine le_trans ?_ (h.up_deriv_ge' hK.le (hV.ratio r hr.2))
    refine mul_le_mul_of_nonneg_right ?_ (up_nonneg _ _)
    have h2 := hV.normSq_le h hr.2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * forceC A * (1 + K) by positivity)
    have h4 : -(κ / μ₁) * (Real.exp (μ₁ * r) * μ₁) = -(κ * Real.exp (μ₁ * r)) := by
      field_simp
    rw [h4, hκ]
    linarith

/-- The minors of order two vanish. -/
theorem Leaves.minor_zero {V : ℝ → Mat n} {K δ : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) {S : Mat n} (hS : Sᵀ = -S) : V 0 * S * (V 0)ᵀ = 0 := by
  have hK := hV.K_pos
  have hδ := hV.δ_pos
  have hμ := h.pos
  have hγ : 0 < μ₁ - μ₂ := sub_pos.2 h.lt
  have hC := forceC_nonneg A
  obtain ⟨c, hc, hsharp⟩ := hV.sharp h
  set Z : ℝ → Mat n := fun s => V s * S * (V s)ᵀ with hZ
  have hanti : ∀ s, (Z s)ᵀ = -Z s := fun s => by
    simp only [hZ, transpose_mul, transpose_transpose, hS]
    simp [mul_assoc]
  have hd : ∀ s, HasDerivAt Z (force A y (V s * (V s)ᵀ) * Z s + Z s * force A y (V s * (V s)ᵀ)) s :=
    fun s => by
      have h1 := ((hV.ode s).mul_const S).mul
        (hasDerivWithinAt_univ.1 (hasDeriv_transpose (hV.ode s).hasDerivWithinAt))
      refine h1.congr_deriv ?_
      simp only [rootField, transpose_mul, force_transpose h.symm, hZ, mul_assoc]
  have hdn : ∀ s, HasDerivAt (fun r => -‖Z r‖ ^ 2)
      (-(2 * ip (Z s) (force A y (V s * (V s)ᵀ) * Z s + Z s * force A y (V s * (V s)ᵀ)))) s :=
    fun s => by
      have h1 := hasDeriv_normSq_mul 1 (hd s).hasDerivWithinAt (s := univ)
      simp only [one_mul, hasDerivWithinAt_univ] at h1
      exact h1.neg
  set κ := 4 * forceC A * ((1 + K) * δ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have key : ∀ s ≤ 0, ‖Z 0‖ ^ 2 ≤ Real.exp (κ / μ₁) * (‖S‖ ^ 2 * c ^ 2) *
      Real.exp (2 * (μ₁ - μ₂) * s) := fun s hs => by
    have h1 := exp_growth (f := fun r => -‖Z r‖ ^ 2) (a := s) (b := 0)
      (g := fun r => 2 * (μ₁ + μ₂) * r + κ / μ₁ * Real.exp (μ₁ * r))
      (fun r _ => (hdn r).hasDerivWithinAt)
      (fun r => hasDerivAt_exp_lin (2 * (μ₁ + μ₂)) (κ / μ₁) r) (fun r hr => ?_)
      (s := s) (t := 0) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    · simp only [mul_zero, Real.exp_zero, mul_one, zero_add, neg_mul, neg_le_neg_iff] at h1
      have h2 : ‖Z s‖ ≤ ‖S‖ * ‖V s‖ ^ 2 := by
        refine (norm_mul_le _ _).trans ?_
        rw [frobenius_norm_transpose]
        have := norm_mul_le (V s) S
        nlinarith [norm_nonneg (V s)]
      have h3 : ‖Z s‖ ^ 2 ≤ ‖S‖ ^ 2 * c ^ 2 * Real.exp (4 * μ₁ * s) := by
        have h4 : ‖S‖ * ‖V s‖ ^ 2 ≤ ‖S‖ * (c * Real.exp (2 * μ₁ * s)) :=
          mul_le_mul_of_nonneg_left (hsharp s hs) (norm_nonneg _)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans h4) 2
        refine h5.trans (le_of_eq ?_)
        have h6 : Real.exp (2 * μ₁ * s) ^ 2 = Real.exp (4 * μ₁ * s) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [mul_pow, mul_pow, h6]
        ring
      have h6 : ‖Z 0‖ ^ 2 = ‖Z 0‖ ^ 2 * Real.exp (2 * (μ₁ + μ₂) * s +
          κ / μ₁ * Real.exp (μ₁ * s) - κ / μ₁) * Real.exp (-(2 * (μ₁ + μ₂) * s +
          κ / μ₁ * Real.exp (μ₁ * s) - κ / μ₁)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have h7 : Real.exp (-(2 * (μ₁ + μ₂) * s + κ / μ₁ * Real.exp (μ₁ * s) - κ / μ₁)) ≤
          Real.exp (κ / μ₁) * Real.exp (-(2 * (μ₁ + μ₂) * s)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have : 0 ≤ κ / μ₁ * Real.exp (μ₁ * s) := by positivity
        linarith
      have h8 : Real.exp (2 * (μ₁ - μ₂) * s) =
          Real.exp (4 * μ₁ * s) * Real.exp (-(2 * (μ₁ + μ₂) * s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h6, h8]
      calc _ ≤ ‖S‖ ^ 2 * c ^ 2 * Real.exp (4 * μ₁ * s) *
            (Real.exp (κ / μ₁) * Real.exp (-(2 * (μ₁ + μ₂) * s))) :=
            mul_le_mul (h1.trans h3) h7 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · simp only [mul_neg]
      refine neg_le_neg ((h.minor_deriv_le (V := V r) (hanti r)).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (hV.normSq_le h hr.2)
        (show 0 ≤ 4 * forceC A by positivity)
      have h4 : κ / μ₁ * (Real.exp (μ₁ * r) * μ₁) = κ * Real.exp (μ₁ * r) := by
        field_simp
      rw [h4, hκ]
      linarith
  have hlim : Tendsto (fun s : ℝ => Real.exp (κ / μ₁) * (‖S‖ ^ 2 * c ^ 2) *
      Real.exp (2 * (μ₁ - μ₂) * s)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (2 * (μ₁ - μ₂) * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by positivity)).2 tendsto_id)
    simpa using h1.const_mul (Real.exp (κ / μ₁) * (‖S‖ ^ 2 * c ^ 2))
  have h0 : ‖Z 0‖ ^ 2 ≤ 0 := ge_of_tendsto hlim <| by
    filter_upwards [eventually_le_atBot 0] with s hs
    exact key s hs
  have h1 : ‖Z 0‖ = 0 := by nlinarith [norm_nonneg (Z 0)]
  exact norm_eq_zero.1 h1

/-- A matrix all of whose minors of order two vanish has rank at most one. -/
theorem rank_one_of_minor {V : Mat n} (hV : V ≠ 0)
    (hm : ∀ S : Mat n, Sᵀ = -S → V * S * Vᵀ = 0) :
    ∃ l : Fin n → ℝ, l ⬝ᵥ l = 1 ∧ V = vecMulVec (V *ᵥ l) l := by
  have hcol : ∀ i j c d, V i c * V j d = V i d * V j c := fun i j c d => by
    have h1 := hm (vecMulVec (Pi.single c 1) (Pi.single d 1) -
      vecMulVec (Pi.single d 1) (Pi.single c 1)) (by
        rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub])
    rw [mul_sub, sub_mul, mul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mul,
      vecMul_transpose, vecMul_transpose] at h1
    have h2 := congrFun (congrFun (sub_eq_zero.1 h1) i) j
    simpa [vecMulVec_apply] using h2
  obtain ⟨i₀, hi⟩ : ∃ i, V i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hV (funext hcon)
  have hr : 0 < V i₀ ⬝ᵥ V i₀ := lt_of_le_of_ne (Finset.sum_nonneg fun j _ =>
    mul_self_nonneg _) fun h => hi (dotProduct_self_eq_zero.1 h.symm)
  set r := V i₀ ⬝ᵥ V i₀ with hrdef
  have hsq : √r * √r = r := Real.mul_self_sqrt hr.le
  have hsr : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨(√r)⁻¹ • V i₀, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, ← hrdef, smul_eq_mul, smul_eq_mul]
    field_simp
    rw [pow_two, hsq]
  · ext j d
    rw [mulVec_smul, vecMulVec_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (V *ᵥ V i₀) j * V i₀ d = V j d * r := by
      rw [mulVec, dotProduct, Finset.sum_mul, hrdef, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := hcol i₀ j c d
      linear_combination (-V i₀ c) * this
    have h2 : (√r)⁻¹ * (V *ᵥ V i₀) j * ((√r)⁻¹ * V i₀ d) =
        (√r * √r)⁻¹ * ((V *ᵥ V i₀) j * V i₀ d) := by
      rw [mul_inv]
      ring
    rw [h2, h1, hsq]
    field_simp

/-- The trajectory has rank one, with a constant right factor. -/
theorem Leaves.rank_one {V : ℝ → Mat n} {K δ : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) :
    ∃ l : Fin n → ℝ, l ⬝ᵥ l = 1 ∧ ∀ s, V s = vecMulVec (V s *ᵥ l) l := by
  have h0 : V 0 ≠ 0 := fun h0 => by
    have h1 := hV.norm_zero
    rw [h0, _root_.norm_zero] at h1
    linarith [hV.δ_pos, zero_pow (M₀ := ℝ) two_ne_zero]
  obtain ⟨l, hl, hl0⟩ := rank_one_of_minor h0 fun S hS => hV.minor_zero h hS
  refine ⟨l, hl, fun s => ?_⟩
  have hc : Continuous V := continuous_iff_continuousAt.2 fun s => (hV.ode s).continuousAt
  have h1 := zero_line (z := fun s => V s * (1 - vecMulVec l l))
    (z' := fun s => rootField A y (V s) * (1 - vecMulVec l l))
    (K := fun s => ‖force A y (V s * (V s)ᵀ)‖) (fun s => (hV.ode s).mul_const _)
    ((continuous_force_gram A y).comp hc).norm (fun s => by
      rw [rootField, mul_assoc]
      exact norm_mul_le _ _) (t₀ := 0) (by
      rw [mul_sub, mul_one, mul_vecMulVec, ← hl0, sub_self]) s
  rw [mul_sub, mul_one, mul_vecMulVec, sub_eq_zero] at h1
  exact h1

end NuclearBiasDimension
