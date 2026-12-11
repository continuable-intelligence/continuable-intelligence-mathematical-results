import IsoholonomicMixed.Statement

/-! # Curves on the unit sphere and one horizontal column

A unit vector curve has angular displacement at most its length. A horizontal curve `f` with
`f T = e^{-2πiq} f 0`, multiplied by `e^{πi(2q-1)τ}`, joins two antipodal points of the sphere;
this gives the isoholonomic inequality of one column and the two-mode form in the equality case. -/

namespace IsoholonomicMixed

open Set Filter Topology InnerProductGeometry

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem angle_le_of_norm {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    angle u v ≤ ‖u - v‖ + ‖u - v‖ ^ 3 := by
  set θ := angle u v with hθ
  have h0 : 0 ≤ θ := angle_nonneg u v
  have hπ : θ ≤ Real.pi := angle_le_pi u v
  have hcos : Real.cos θ = inner ℝ u v := by rw [hθ, cos_angle, hu, hv]; simp
  have hsq : ‖u - v‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hu, hv, ← hcos]
    have h := Real.cos_sq (θ / 2)
    have h' := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    nlinarith
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hρ : ‖u - v‖ = 2 * Real.sin (θ / 2) :=
    (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 hsq
  have hle : θ ≤ 2 * ‖u - v‖ := by
    have h := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have h4 : θ ≤ Real.pi * Real.sin (θ / 2) := by
      have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
      have e : Real.pi * (2 / Real.pi * (θ / 2)) = θ := by
        field_simp [Real.pi_ne_zero]
      linarith
    have := mul_le_mul_of_nonneg_right Real.pi_le_four hs0
    linarith
  rcases h0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have h3 := Real.sin_gt_sub_cube (x := θ / 2) (by linarith)
    have h5 : θ ^ 3 ≤ (2 * ‖u - v‖) ^ 3 := pow_le_pow_left₀ h0 hle 3
    nlinarith [pow_nonneg (norm_nonneg (u - v)) 3]

theorem angle_le_sub {Y Y' : ℝ → V} {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (Y' t) (Icc a b) t)
    (hn : ∀ t ∈ Icc a b, ‖Y t‖ = 1)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hle : ∀ t ∈ Icc a b, ‖Y' t‖ ≤ g' t) : angle (Y a) (Y b) ≤ g b - g a := by
  have hYc : ContinuousOn Y (Icc a b) := fun t ht => (hY t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousWithinAt
  have hne : ∀ t ∈ Icc a b, Y t ≠ 0 := fun t ht h => by
    have := hn t ht
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => angle (Y a) (Y t))
    (B := fun t => g t - g a) (B' := g') (a := a) (b := b) ?_ ?_ ?_ ?_ ?_ (right_mem_Icc.2 hab)
  · intro t ht
    have hc : ContinuousAt (fun y : V × V => angle y.1 y.2) (Y a, Y t) :=
      continuousAt_angle (hne a ha) (hne t ht)
    exact hc.comp_continuousWithinAt (f := fun s => (Y a, Y s))
      (continuousWithinAt_const.prodMk (hYc t ht))
  · simp [angle_self (hne a ha)]
  · exact hgc.sub continuousOn_const
  · intro x hx
    exact ((hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)).sub_const _
  · intro x hx r hr
    have hxI := Ico_subset_Icc_self hx
    obtain ⟨r', hr1, hr2⟩ := exists_between (lt_of_le_of_lt (hle x hxI) hr)
    have hd : HasDerivWithinAt Y (Y' x) (Ioi x) x :=
      ((hY x hxI).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)).mono Ioi_subset_Ici_self
    have h1 := hd.limsup_norm_slope_le hr1
    have hr0 : 0 < r' := lt_of_le_of_lt (norm_nonneg _) hr1
    have hρ : Tendsto (fun z => r' * (1 + ‖Y x - Y z‖ ^ 2)) (𝓝[>] x) (𝓝 (r' * (1 + 0 ^ 2))) := by
      refine Tendsto.const_mul _ (Tendsto.const_add _ (Tendsto.pow ?_ 2))
      have := (tendsto_const_nhds (x := Y x)).sub hd.continuousWithinAt.tendsto
      simpa using this.norm
    have h2 : ∀ᶠ z in 𝓝[>] x, r' * (1 + ‖Y x - Y z‖ ^ 2) < r :=
      hρ.eventually_lt_const (by simpa using hr2)
    have h3 : ∀ᶠ z in 𝓝[>] x, z ∈ Icc a b :=
      (Icc_mem_nhdsGE_of_mem hx) |> fun h => nhdsWithin_mono _ Ioi_subset_Ici_self h
    refine Eventually.frequently ?_
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with z hz1 hz2 hz3 hz4
    have hz : 0 < z - x := sub_pos.2 hz4
    rw [Real.norm_of_nonneg hz.le, norm_sub_rev] at hz1
    have htri : angle (Y a) (Y z) - angle (Y a) (Y x) ≤ ‖Y x - Y z‖ + ‖Y x - Y z‖ ^ 3 := by
      have h := angle_le_angle_add_angle (Y a) (Y x) (Y z)
      have h' := angle_le_of_norm (hn x hxI) (hn z hz3)
      linarith
    rw [slope_def_field, div_eq_inv_mul]
    calc (z - x)⁻¹ * (angle (Y a) (Y z) - angle (Y a) (Y x))
        ≤ (z - x)⁻¹ * (‖Y x - Y z‖ + ‖Y x - Y z‖ ^ 3) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hz.le)
      _ = ((z - x)⁻¹ * ‖Y x - Y z‖) * (1 + ‖Y x - Y z‖ ^ 2) := by ring
      _ ≤ r' * (1 + ‖Y x - Y z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hz1.le (by positivity)
      _ < r := hz2

/-- A curve with `‖Y'‖ = π τ'` joining antipodal points is a great semicircle. -/
theorem semicircle {Y Y' : ℝ → V} {τ τ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (Y' t) (Icc 0 T) t)
    (hn : ∀ t ∈ Icc 0 T, ‖Y t‖ = 1)
    (hτ : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t)
    (h0 : τ 0 = 0) (h1 : τ T = 1) (hle : ∀ t ∈ Icc 0 T, ‖Y' t‖ ≤ Real.pi * τ' t)
    (hend : Y T = -Y 0) :
    ∃ E : V, ∀ t ∈ Icc 0 T,
      Y t = Real.cos (Real.pi * τ t) • Y 0 + Real.sin (Real.pi * τ t) • E := by
  have hsub : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      angle (Y s) (Y t) ≤ Real.pi * τ t - Real.pi * τ s := by
    intro s hs t ht hst
    have hI : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
    exact angle_le_sub (g := fun u => Real.pi * τ u) hst
      (fun u hu => (hY u (hI hu)).mono hI) (fun u hu => hn u (hI hu))
      (fun u hu => ((hτ u (hI hu)).mono hI).const_mul Real.pi) (fun u hu => hle u (hI hu))
  have m0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have mT : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have hY0 : Y 0 ≠ 0 := fun h => by
    have := hn 0 m0
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hang : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      angle (Y s) (Y t) = Real.pi * τ t - Real.pi * τ s := by
    intro s hs t ht hst
    refine le_antisymm (hsub s hs t ht hst) ?_
    have hπ : angle (Y 0) (Y T) = Real.pi := by rw [hend]; exact angle_self_neg_of_nonzero hY0
    have e1 := angle_le_angle_add_angle (Y 0) (Y s) (Y T)
    have e2 := angle_le_angle_add_angle (Y s) (Y t) (Y T)
    have e3 := hsub 0 m0 s hs hs.1
    have e4 := hsub t ht T mT ht.2
    rw [h0] at e3
    rw [h1] at e4
    linarith
  have hin : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      inner ℝ (Y s) (Y t) = Real.cos (Real.pi * τ t - Real.pi * τ s) := by
    have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        inner ℝ (Y s) (Y t) = Real.cos (Real.pi * τ t - Real.pi * τ s) := by
      intro s hs t ht hst
      rw [← hang s hs t ht hst, cos_angle, hn s hs, hn t ht]
      simp
    intro s hs t ht
    rcases le_total s t with h | h
    · exact key s hs t ht h
    · rw [real_inner_comm, key t ht s hs h, ← Real.cos_neg]
      congr 1; ring
  have hτc : ContinuousOn τ (Icc 0 T) := fun t ht => (hτ t ht).continuousWithinAt
  obtain ⟨u, hu, huτ⟩ : (1 / 2 : ℝ) ∈ τ '' Icc 0 T :=
    intermediate_value_Icc hT hτc ⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩
  refine ⟨Y u, fun t ht => ?_⟩
  set c := Real.cos (Real.pi * τ t)
  set s := Real.sin (Real.pi * τ t)
  have i1 : inner ℝ (Y t) (Y 0) = c := by
    rw [real_inner_comm, hin 0 m0 t ht, h0]; simp [c]
  have i2 : inner ℝ (Y t) (Y u) = s := by
    rw [real_inner_comm, hin u hu t ht, huτ,
      show Real.pi * τ t - Real.pi * (1 / 2) = Real.pi * τ t - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  have i3 : inner ℝ (Y 0) (Y u) = 0 := by
    rw [hin 0 m0 u hu, huτ, h0,
      show Real.pi * (1 / 2) - Real.pi * 0 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hz : ‖Y t - (c • Y 0 + s • Y u)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, i1, i2, i3,
      norm_smul, norm_smul, hn t ht, hn 0 m0, hn u hu]
    simp only [mul_one, Real.norm_eq_abs, sq_abs]
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz))

end Real

section Column

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The rotated column, its derivative and its speed. -/
theorem rotated {f f' : ℝ → G} {τ τ' : ℝ → ℝ} {T L q : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hn : ∀ t ∈ Icc 0 T, ‖f t‖ = 1)
    (hh : ∀ t ∈ Icc 0 T, inner ℂ (f t) (f' t) = 0)
    (hτ : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t)
    (hτ0 : ∀ t ∈ Icc 0 T, 0 ≤ τ' t)
    (hs : ∀ t ∈ Icc 0 T, ‖f' t‖ = L * τ' t) :
    ∃ Y' : ℝ → G,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt
        (fun t => Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ t : ℝ) : ℂ)) • f t)
        (Y' t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,
        ‖Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ t : ℝ) : ℂ)) • f t‖ = 1) ∧
      ∀ t ∈ Icc 0 T, ‖Y' t‖ = √(L ^ 2 + Real.pi ^ 2 * (1 - 2 * q) ^ 2) * τ' t := by
  have hexp : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  refine ⟨fun t => Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ t : ℝ) : ℂ)) •
      ((Complex.I * ((Real.pi * (2 * q - 1) * τ' t : ℝ) : ℂ)) • f t + f' t), ?_, ?_, ?_⟩
  · intro t ht
    have h1 : HasDerivWithinAt (fun t => Complex.I * ((Real.pi * (2 * q - 1) * τ t : ℝ) : ℂ))
        (Complex.I * ((Real.pi * (2 * q - 1) * τ' t : ℝ) : ℂ)) (Icc 0 T) t :=
      (((hτ t ht).const_mul (Real.pi * (2 * q - 1))).ofReal_comp).const_mul _
    have h2 := h1.cexp.smul (hf t ht)
    refine h2.congr_deriv ?_
    simp only [smul_add, smul_smul]
    rw [add_comm]
  · intro t ht
    rw [norm_smul, hexp, hn t ht, one_mul]
  · intro t ht
    rw [norm_smul, hexp, one_mul]
    set z : ℂ := Complex.I * ((Real.pi * (2 * q - 1) * τ' t : ℝ) : ℂ)
    have hz : ‖z‖ ^ 2 = Real.pi ^ 2 * (1 - 2 * q) ^ 2 * τ' t ^ 2 := by
      simp only [z]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hort : inner ℂ (z • f t) (f' t) = 0 := by rw [inner_smul_left, hh t ht, mul_zero]
    have hsq : ‖z • f t + f' t‖ ^ 2 =
        (√(L ^ 2 + Real.pi ^ 2 * (1 - 2 * q) ^ 2) * τ' t) ^ 2 := by
      have hp := norm_add_sq (𝕜 := ℂ) (z • f t) (f' t)
      rw [hort] at hp
      rw [hp, norm_smul, hn t ht, hs t ht, mul_one, hz, mul_pow (√_), Real.sq_sqrt (by positivity)]
      simp
      ring
    exact (pow_left_inj₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (hτ0 t ht)) two_ne_zero).1 hsq

theorem rotated_end {f : ℝ → G} {τ : ℝ → ℝ} {T q : ℝ} (h0 : τ 0 = 0) (h1 : τ T = 1)
    (hend : f T = Complex.exp (-(2 * Real.pi * Complex.I) * q) • f 0) :
    Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ T : ℝ) : ℂ)) • f T =
      -(Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ 0 : ℝ) : ℂ)) • f 0) := by
  rw [h0, h1, hend, smul_smul, ← Complex.exp_add]
  have e : Complex.I * ((Real.pi * (2 * q - 1) * 1 : ℝ) : ℂ) +
      -(2 * Real.pi * Complex.I) * q = -(Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- The isoholonomic inequality of one column. -/
theorem column_bound {f f' : ℝ → G} {τ τ' : ℝ → ℝ} {T L q : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hn : ∀ t ∈ Icc 0 T, ‖f t‖ = 1)
    (hh : ∀ t ∈ Icc 0 T, inner ℂ (f t) (f' t) = 0)
    (hend : f T = Complex.exp (-(2 * Real.pi * Complex.I) * q) • f 0)
    (hτ : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t)
    (hτ0 : ∀ t ∈ Icc 0 T, 0 ≤ τ' t) (h0 : τ 0 = 0) (h1 : τ T = 1)
    (hs : ∀ t ∈ Icc 0 T, ‖f' t‖ = L * τ' t) :
    4 * Real.pi ^ 2 * (q - q ^ 2) ≤ L ^ 2 := by
  obtain ⟨Y', hY, hYn, hYs⟩ := rotated (q := q) hf hn hh hτ hτ0 hs
  have he := rotated_end (f := f) (q := q) h0 h1 hend
  set Y : ℝ → G := fun t =>
    Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ t : ℝ) : ℂ)) • f t with hYdef
  have hY0 : Y 0 ≠ 0 := fun h => by
    have := hYn 0 (left_mem_Icc.2 hT)
    change ‖Y 0‖ = 1 at this
    rw [h, norm_zero] at this
    exact zero_ne_one this
  let _ : InnerProductSpace ℝ G := InnerProductSpace.rclikeToReal ℂ G
  have ha := angle_le_sub (Y := Y) (Y' := Y')
    (g := fun t => √(L ^ 2 + Real.pi ^ 2 * (1 - 2 * q) ^ 2) * τ t) hT hY hYn
    (fun t ht => (hτ t ht).const_mul _) (fun t ht => (hYs t ht).le)
  have he' : Y T = -Y 0 := he
  rw [he', angle_self_neg_of_nonzero hY0, h0, h1, mul_one, mul_zero, sub_zero] at ha
  have hsq := pow_le_pow_left₀ Real.pi_pos.le ha 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  nlinarith

/-- The equality case of one column: two modes. -/
theorem column_equality {f f' : ℝ → G} {τ τ' : ℝ → ℝ} {T L q : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hn : ∀ t ∈ Icc 0 T, ‖f t‖ = 1)
    (hh : ∀ t ∈ Icc 0 T, inner ℂ (f t) (f' t) = 0)
    (hend : f T = Complex.exp (-(2 * Real.pi * Complex.I) * q) • f 0)
    (hτ : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (τ' t) (Icc 0 T) t)
    (hτ0 : ∀ t ∈ Icc 0 T, 0 ≤ τ' t) (h0 : τ 0 = 0) (h1 : τ T = 1)
    (hs : ∀ t ∈ Icc 0 T, ‖f' t‖ = L * τ' t)
    (hL : L ^ 2 = 4 * Real.pi ^ 2 * (q - q ^ 2)) :
    ∃ A B : G, ∀ t ∈ Icc 0 T,
      Complex.exp (2 * Real.pi * Complex.I * (q * τ t : ℝ)) • f t =
        A + Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) • B := by
  obtain ⟨Y', hY, hYn, hYs⟩ := rotated (q := q) hf hn hh hτ hτ0 hs
  have he := rotated_end (f := f) (q := q) h0 h1 hend
  have hc : √(L ^ 2 + Real.pi ^ 2 * (1 - 2 * q) ^ 2) = Real.pi := by
    rw [hL, show 4 * Real.pi ^ 2 * (q - q ^ 2) + Real.pi ^ 2 * (1 - 2 * q) ^ 2 = Real.pi ^ 2 by
      ring, Real.sqrt_sq Real.pi_pos.le]
  rw [hc] at hYs
  set Y : ℝ → G := fun t =>
    Complex.exp (Complex.I * ((Real.pi * (2 * q - 1) * τ t : ℝ) : ℂ)) • f t with hYdef
  let _ : InnerProductSpace ℝ G := InnerProductSpace.rclikeToReal ℂ G
  obtain ⟨E, hE⟩ := semicircle (Y := Y) (Y' := Y') hT hY hYn hτ h0 h1
    (fun t ht => (hYs t ht).le) he
  refine ⟨(1 / 2 : ℂ) • (Y 0 + Complex.I • E), (1 / 2 : ℂ) • (Y 0 - Complex.I • E),
    fun t ht => ?_⟩
  have hfY : Complex.exp (2 * Real.pi * Complex.I * (q * τ t : ℝ)) • f t =
      Complex.exp (Real.pi * τ t * Complex.I) • Y t := by
    simp only [hYdef]
    rw [smul_smul, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hsplit : Complex.exp (2 * Real.pi * Complex.I * (τ t : ℝ)) =
      Complex.exp (Real.pi * τ t * Complex.I) * Complex.exp (Real.pi * τ t * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hE' := hE t ht
  rw [hfY, hE', hsplit, ← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_cos,
    Complex.ofReal_sin, Complex.ofReal_mul]
  set x : ℂ := (Real.pi : ℂ) * (τ t : ℂ)
  have hcI : Complex.exp (x * Complex.I) = Complex.cos x + Complex.sin x * Complex.I :=
    Complex.exp_mul_I x
  have hcs : Complex.sin x ^ 2 + Complex.cos x ^ 2 = 1 := Complex.sin_sq_add_cos_sq x
  rw [hcI]
  simp only [smul_add, smul_sub, smul_smul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have a1 : (Complex.cos x + Complex.sin x * Complex.I) * Complex.cos x =
      1 / 2 + (Complex.cos x + Complex.sin x * Complex.I) *
        (Complex.cos x + Complex.sin x * Complex.I) * (1 / 2) := by
    linear_combination (1 / 2 : ℂ) * hcs - Complex.sin x ^ 2 / 2 * hI2 
  have a2 : (Complex.cos x + Complex.sin x * Complex.I) * Complex.sin x =
      1 / 2 * Complex.I - (Complex.cos x + Complex.sin x * Complex.I) *
        (Complex.cos x + Complex.sin x * Complex.I) * (1 / 2 * Complex.I) := by
    linear_combination (Complex.I / 2) * hcs + 
      (Complex.cos x * Complex.sin x + Complex.sin x ^ 2 * Complex.I / 2) * hI2
  rw [a1, a2]
  module

end Column

end IsoholonomicMixed
