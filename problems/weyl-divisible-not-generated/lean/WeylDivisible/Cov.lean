import WeylDivisible.Sanity
import WeylDivisible.Cone

/-! # Eigenvalues of the Weyl-generated superoperators -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-! ### Spectral projections of a unitary of order three -/

/-- The projection `(1 + W + W*) / 3`. -/
noncomputable def proj (W : M3) : M3 := (1 / 3 : ℂ) • (1 + W + Wᴴ)

theorem proj_mul {W : M3} (h1 : W * Wᴴ = 1) (h2 : W * W = Wᴴ) : proj W * W = proj W := by
  have h3 : Wᴴ * W = 1 := mul_eq_one_comm.mp h1
  rw [proj, smul_mul_assoc, add_mul, add_mul, one_mul, h2, h3]
  module

theorem proj_mul' {W : M3} (h1 : W * Wᴴ = 1) (h2 : W * W = Wᴴ) : proj W * Wᴴ = proj W := by
  rw [← h2, ← mul_assoc, proj_mul h1 h2, proj_mul h1 h2]

theorem proj_conjTranspose (W : M3) : (proj W)ᴴ = proj W := by
  have : star (1 / 3 : ℂ) = 1 / 3 := by simp
  rw [proj, Matrix.conjTranspose_smul, this, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  module

theorem proj_idem {W : M3} (h1 : W * Wᴴ = 1) (h2 : W * W = Wᴴ) :
    (proj W)ᴴ * proj W = proj W := by
  rw [proj_conjTranspose]
  conv_lhs => enter [2]; rw [proj]
  rw [mul_smul_comm, mul_add, mul_add, mul_one, proj_mul h1 h2, proj_mul' h1 h2]
  module

theorem smul_conjTranspose {c : ℂ} (hc : star c = c ^ 2) (W : M3) :
    (c • W)ᴴ = c ^ 2 • Wᴴ := by rw [Matrix.conjTranspose_smul, hc]

theorem proj_orthogonal {W : M3} (h1 : W * Wᴴ = 1) (h2 : W * W = Wᴴ) {c : ℂ}
    (hc : star c = c ^ 2) (hs : 1 + c + c ^ 2 = 0) : proj W * proj (c • W) = 0 := by
  conv_lhs => enter [2]; rw [proj]
  rw [smul_conjTranspose hc, mul_smul_comm, mul_add, mul_add, mul_one, mul_smul_comm,
    mul_smul_comm, proj_mul h1 h2, proj_mul' h1 h2]
  have : proj W + c • proj W + c ^ 2 • proj W = (1 + c + c ^ 2) • proj W := by module
  rw [this, hs, zero_smul, smul_zero]

/-- If a GKSL generator has `L 1 = 0` and a traceless unitary eigenvector of order three, then the
eigenvalue lies in the cone. -/
theorem IsGKSL.mem_cone {L : Superop} (hL : IsGKSL L) (h0 : L 1 = 0) {W : M3} {z : ℂ}
    (h1 : W * Wᴴ = 1) (h2 : W * W = Wᴴ) (ht : W.trace = 0) (hW : L W = z • W) : z ∈ cone := by
  have h1' : Wᴴ * W = 1 := mul_eq_one_comm.mp h1
  have h3 : Wᴴ * Wᴴ = W := by
    calc Wᴴ * Wᴴ = W * W * Wᴴ := by rw [h2]
      _ = W := by rw [mul_assoc, h1, mul_one]
  have ht' : Wᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, ht, star_zero]
  have hW' : L Wᴴ = star z • Wᴴ := by rw [hL.conjTranspose, hW, Matrix.conjTranspose_smul]
  have key : ∀ c : ℂ, star c = c ^ 2 → 1 + c + c ^ 2 = 0 → 0 ≤ (c ^ 2 * z).re := by
    intro c hc hs
    have hc3 : c ^ 3 = 1 := by linear_combination (c - 1) * hs
    have g1 : (c • W) * (c • W)ᴴ = 1 := by
      rw [smul_conjTranspose hc, smul_mul_smul_comm, h1, ← pow_succ', hc3, one_smul]
    have g2 : (c • W) * (c • W) = (c • W)ᴴ := by
      rw [smul_conjTranspose hc, smul_mul_smul_comm, h2, pow_two]
    have hr := hL.rate_nonneg (proj_idem h1 h2) (proj_idem g1 g2) (proj_orthogonal h1 h2 hc hs)
    have hLP : L (proj W) = (1 / 3 : ℂ) • (z • W + star z • Wᴴ) := by
      rw [proj, map_smul, map_add, map_add, h0, hW, hW', zero_add]
    have e : (proj (c • W) * L (proj W)).trace = (1 / 3 : ℂ) * (c * star z + c ^ 2 * z) := by
      rw [hLP, proj, smul_conjTranspose hc]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, h1, h1', h2, h3,
        Matrix.trace_smul, Matrix.trace_add, ht, ht', Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      push_cast
      ring
    have e2 : c * star z = star (c ^ 2 * z) := by
      rw [star_mul, star_pow, hc]
      linear_combination (-c * star z) * hc3
    rw [e, e2, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hr
    norm_num at hr
    rw [Complex.mul_re]
    linarith
  refine ⟨?_, key ω star_ω ω_sum⟩
  have h := key (ω ^ 2) (by rw [star_pow, star_ω]) (by linear_combination ω_sum + ω * ω_cube)
  rwa [← pow_mul, show 2 * 2 = 4 from rfl, ω_pow_four] at h

/-! ### Weyl matrices have order three -/

theorem Zpow_mul_Xpow (l k : ℕ) : Z ^ l * X ^ k = (ω ^ l) ^ k • (X ^ k * Z ^ l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ X, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, Zpow_mul_X, mul_smul_comm,
      smul_smul, mul_assoc, pow_succ (ω ^ l)]

theorem weyl_sq (k l : Fin 3) : weyl k l * weyl k l = (weyl k l)ᴴ := by
  have h3 : weyl k l * weyl k l * weyl k l = 1 := by
    have a3 : X ^ (k : ℕ) * X ^ (k : ℕ) * X ^ (k : ℕ) = 1 := by
      rw [← pow_two, ← pow_succ, ← pow_mul, mul_comm, pow_mul, X_cube, one_pow]
    have b3 : Z ^ (l : ℕ) * Z ^ (l : ℕ) * Z ^ (l : ℕ) = 1 := by
      rw [← pow_two, ← pow_succ, ← pow_mul, mul_comm, pow_mul, Z_cube, one_pow]
    have c3 : ((ω ^ (l : ℕ)) ^ (k : ℕ)) ^ 3 = 1 := by
      rw [← pow_mul (ω ^ (l : ℕ)), ← pow_mul,
        show (l : ℕ) * (k * 3) = 3 * (l * k) by ring, pow_mul, ω_cube, one_pow]
    have ba := Zpow_mul_Xpow l k
    rw [weyl]
    generalize X ^ (k : ℕ) = a at *
    generalize Z ^ (l : ℕ) = b at *
    generalize (ω ^ (l : ℕ)) ^ (k : ℕ) = q at *
    calc a * b * (a * b) * (a * b) = a * (b * a) * (b * a) * b := by simp only [mul_assoc]
      _ = q ^ 2 • (a * a * (b * a) * b * b) := by
        rw [ba]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
        rw [← mul_assoc b a, ba]
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, pow_two]
      _ = q ^ 3 • ((a * a * a) * (b * b * b)) := by
        rw [ba]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, pow_succ]
      _ = 1 := by rw [c3, a3, b3, one_smul, one_mul]
  calc weyl k l * weyl k l = weyl k l * weyl k l * (weyl k l * (weyl k l)ᴴ) := by
        rw [weyl_unitary, mul_one]
    _ = _ := by rw [← mul_assoc, h3, one_mul]

theorem weyl_zero : weyl 0 0 = 1 := by simp [weyl]

theorem trace_weyl {k l : Fin 3} (h : ¬(k = 0 ∧ l = 0)) : (weyl k l).trace = 0 := by
  have := inner_weyl 0 0 k l
  rwa [weyl_zero, Matrix.conjTranspose_one, one_mul, if_neg] at this
  rintro ⟨rfl, rfl⟩
  exact h ⟨rfl, rfl⟩

/-- A trace-annihilating covariant superoperator annihilates the identity. -/
theorem IsGKSL.apply_one {L : Superop} (hL : IsGKSL L) (hc : IsWeylCovariant L) : L 1 = 0 := by
  obtain ⟨c, h⟩ := hc.eigen 0 0
  rw [weyl_zero] at h
  have ht := hL.trace_eq_zero 1
  rw [h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have : c = 0 := by simpa using ht
  rw [h, this, zero_smul]

/-- On a nontrivial Weyl matrix a Weyl-covariant GKSL generator acts by a number of the cone. -/
theorem eigen_mem_cone {L : Superop} (hL : IsGKSL L) (hc : IsWeylCovariant L) {k l : Fin 3}
    (h : ¬(k = 0 ∧ l = 0)) : ∃ z ∈ cone, L (weyl k l) = z • weyl k l := by
  obtain ⟨z, hz⟩ := hc.eigen k l
  exact ⟨z, hL.mem_cone (hL.apply_one hc) (weyl_unitary k l) (weyl_sq k l) (trace_weyl h) hz, hz⟩

theorem expProducts_eigen {T : Superop} (hT : T ∈ expProducts {L | IsGKSL L ∧ IsWeylCovariant L})
    {k l : Fin 3} (h : ¬(k = 0 ∧ l = 0)) :
    ∃ z ∈ cone, T (weyl k l) = Complex.exp z • weyl k l := by
  obtain ⟨s, hs, rfl⟩ := hT
  induction s with
  | nil => exact ⟨0, zero_mem_cone, by simp⟩
  | cons L s ih =>
    obtain ⟨z, hz, e⟩ := ih fun L' h' => hs L' (List.mem_cons_of_mem _ h')
    obtain ⟨w, hw, f⟩ := eigen_mem_cone (hs L List.mem_cons_self).1 (hs L List.mem_cons_self).2 h
    refine ⟨z + w, cone_add hz hw, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_app, e, map_smul, exp_apply_eigen f, smul_smul,
      Complex.exp_add]

/-- Every Weyl-generated superoperator is diagonal in the Weyl basis and its eigenvalues satisfy
the quadratic inequalities. -/
theorem weylGenerated_eigen {T : Superop} (hT : T ∈ weylGenerated) {k l : Fin 3}
    (h : ¬(k = 0 ∧ l = 0)) : ∃ c, T (weyl k l) = c • weyl k l ∧ Good c := by
  let f : Superop → ℂ := fun T => ((weyl k l)ᴴ * T (weyl k l)).trace / 3
  have hev : Continuous fun T : Superop => T (weyl k l) :=
    (ContinuousLinearMap.apply ℂ M3 (weyl k l)).continuous
  have hf : Continuous f := by
    refine Continuous.div_const ?_ 3
    exact (continuous_const.matrix_mul hev).matrix_trace
  have hclosed : IsClosed {T : Superop | T (weyl k l) = f T • weyl k l ∧ Good (f T)} :=
    (isClosed_eq hev (hf.smul continuous_const)).inter (isClosed_good.preimage hf)
  have hsub : expProducts {L | IsGKSL L ∧ IsWeylCovariant L} ⊆
      {T : Superop | T (weyl k l) = f T • weyl k l ∧ Good (f T)} := by
    intro T hT
    obtain ⟨z, hz, e⟩ := expProducts_eigen hT h
    have hfT : f T = Complex.exp z := by
      change ((weyl k l)ᴴ * T (weyl k l)).trace / 3 = _
      rw [e, mul_smul_comm, Matrix.trace_smul, weyl_unitary', Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      push_cast
      ring
    exact ⟨by rw [hfT, e], by rw [hfT]; exact entry_exp hz⟩
  have := closure_minimal hsub hclosed hT
  exact ⟨f T, this.1, this.2⟩

end WeylDivisible
