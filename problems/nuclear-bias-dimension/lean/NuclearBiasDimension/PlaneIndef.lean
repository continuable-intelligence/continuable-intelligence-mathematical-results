import NuclearBiasDimension.PlaneSemiLimit
import NuclearBiasDimension.PlanarLimit

set_option autoImplicit false

/-!
# Size two, one-dimensional kernel: the indefinite case
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {m : ℕ}

theorem qf_lin {B : Mat 2} (hB : B.IsSymm) (a b : ℝ) (u v : Fin 2 → ℝ) :
    qf B (a • u + b • v) = a ^ 2 * qf B u + 2 * (a * b) * bf B u v + b ^ 2 * qf B v := by
  simp only [qf_eq, bf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, symm_entry hB]
  ring

/-- A symmetric matrix with vanishing quadratic form in an orthonormal basis is zero. -/
theorem eq_zero_of_coord {f : Fin 2 → ℝ} (hf : f 0 ^ 2 + f 1 ^ 2 = 1) {D : Mat 2} (hD : D.IsSymm)
    (h1 : qf D f = 0) (h2 : bf D f (perp f) = 0) (h3 : qf D (perp f) = 0) : D = 0 := by
  have h : ∀ z, qf D z = 0 := fun z => by rw [qf_coord hf hD, h1, h2, h3]; ring
  have e0 : D 0 0 = 0 := by simpa [qf_eq] using h ![1, 0]
  have e1 : D 1 1 = 0 := by simpa [qf_eq] using h ![0, 1]
  have e2 : D 0 0 + (D 0 1 + D 1 0) + D 1 1 = 0 := by simpa [qf_eq] using h ![1, 1]
  rw [e0, e1, symm_entry hD] at e2
  have e3 : D 0 1 = 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact e0
  · exact e3
  · simpa [symm_entry hD] using e3
  · exact e1

/-- A vector of the plane from its products with two vectors. -/
theorem vec_of_dots {u v : Fin 2 → ℝ} (hδ : u ⬝ᵥ perp v ≠ 0) (z : Fin 2 → ℝ) :
    z = ((z ⬝ᵥ u) / (u ⬝ᵥ perp v)) • perp v + (-((z ⬝ᵥ v) / (u ⬝ᵥ perp v))) • perp u := by
  have h : ∀ i, (u ⬝ᵥ perp v) * z i = (z ⬝ᵥ u) * perp v i - (z ⬝ᵥ v) * perp u i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [dot_eq, perp_zero, perp_one] <;> ring
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := h i
  field_simp
  linarith

/-- The sign of the coordinates of the top eigenvector. -/
theorem top_sign {s₀ t₀ ε lam p q P Q : ℝ} (hε0 : 0 < ε) (hlam : 0 < lam)
    (hP : 0 < P) (hQ : 0 < Q) (hsum : 0 < s₀ * P + t₀ * Q)
    (e1 : lam * p = s₀ * p + ε * t₀ * q) (e2 : lam * q = t₀ * q + ε * s₀ * p)
    (r1 : s₀ + ε ^ 2 * t₀ ≤ lam) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < p * q := by
  have k1 : p * q * (lam - s₀) = ε * t₀ * q ^ 2 := by linear_combination q * e1
  have k2 : p * q * (lam - t₀) = ε * s₀ * p ^ 2 := by linear_combination p * e2
  have hε2 : 0 < ε ^ 2 := by positivity
  by_cases ht : 0 < t₀
  · -- `lam > s₀`
    have h1 : 0 < lam - s₀ := by
      rcases le_or_gt s₀ 0 with hs | hs
      · linarith
      · have := mul_pos hε2 ht
        linarith
    have hq : q ≠ 0 := fun hq => by
      rw [hq, mul_zero, add_zero] at e1
      have : p * (lam - s₀) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rcases hne with hn | hn
        · exact hn h
        · exact hn hq
      · exact h1.ne' h
    have h2 : 0 < p * q * (lam - s₀) := by rw [k1]; positivity
    exact (mul_pos_iff_of_pos_right h1).1 h2
  · push Not at ht
    have hs : 0 < s₀ := by
      by_contra hcon
      push Not at hcon
      have h1 := mul_nonpos_of_nonpos_of_nonneg hcon hP.le
      have h2 := mul_nonpos_of_nonpos_of_nonneg ht hQ.le
      linarith
    have h1 : 0 < lam - t₀ := by linarith
    have hp : p ≠ 0 := fun hp => by
      rw [hp, mul_zero, add_zero] at e2
      have : q * (lam - t₀) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rcases hne with hn | hn
        · exact hn hp
        · exact hn h
      · exact h1.ne' h
    have h2 : 0 < p * q * (lam - t₀) := by rw [k2]; positivity
    exact (mul_pos_iff_of_pos_right h1).1 h2

/-- The measurements in the isotropic coordinates of an indefinite kernel. `u`, `v` are isotropic
vectors of equal length `√L` and product `L ε`; `A_i = a_i u uᵀ + b_i v vᵀ`. -/
structure Isotropic (A : Fin m → Mat 2) (N : Mat 2) (u v : Fin 2 → ℝ) (a b : Fin m → ℝ)
    (L ε : ℝ) : Prop where
  L_pos : 0 < L
  eps_pos : 0 < ε
  eps_lt : ε < 1
  uu : u ⬝ᵥ u = L
  vv : v ⬝ᵥ v = L
  uv : u ⬝ᵥ v = L * ε
  δ_ne : u ⬝ᵥ perp v ≠ 0
  Nu : qf N u = 0
  Nv : qf N v = 0
  Nuv : bf N u v < 0
  A_eq : ∀ i, A i = a i • vecMulVec u u + b i • vecMulVec v v

theorem PlaneData.exists_isotropic {A : Fin m → Mat 2} {y : Fin m → ℝ} {N Xh : Mat 2}
    (h : PlaneData A y N Xh) (htr : 0 < N.trace) (hN : ¬ N.PosSemidef) :
    ∃ u v a b L ε, Isotropic A N u v a b L ε := by
  obtain ⟨f, μ₁, μ₂, hf1, hle, hNe⟩ := exists_eig h.Nsymm
  have hf : f 0 ^ 2 + f 1 ^ 2 = 1 := by rw [dot_eq] at hf1; linarith
  set g := perp f with hg
  have hgg : g ⬝ᵥ g = 1 := by rw [dot_eq, hg, perp_zero, perp_one]; linarith
  have hfg : f ⬝ᵥ g = 0 := dot_perp f
  have hgf : g ⬝ᵥ f = 0 := by rw [dotProduct_comm]; exact hfg
  have Nf : qf N f = μ₁ := by
    rw [hNe, qf_add_smul, qf_smul, qf_vecMulVec, qf_vecMulVec, hf1, hgf]; ring
  have Ng : qf N g = μ₂ := by
    rw [hNe, qf_add_smul, qf_smul, qf_vecMulVec, qf_vecMulVec, hgg, hfg]; ring
  have Nfg : bf N f g = 0 := by
    have : bf N f g = μ₁ * ((f ⬝ᵥ f) * (f ⬝ᵥ g)) + μ₂ * ((f ⬝ᵥ g) * (g ⬝ᵥ g)) := by
      rw [hNe]
      simp only [bf_eq, dot_eq, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    rw [this, hfg]; ring
  have htr' : N.trace = μ₁ + μ₂ := by
    rw [hNe, trace_add, trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec, hf1, hgg]
    simp
  rw [htr'] at htr
  have hμ1 : 0 < μ₁ := by linarith
  have hμ2 : μ₂ < 0 := by
    by_contra hcon
    push Not at hcon
    refine hN (posSemidef_of_qf h.Nsymm fun w => ?_)
    rw [hNe, qf_add_smul, qf_smul, qf_vecMulVec, qf_vecMulVec]
    positivity
  set h₁ := √(-μ₂) with hh1
  set h₂ := √μ₁ with hh2
  have h1p : 0 < h₁ := Real.sqrt_pos.2 (by linarith)
  have h2p : 0 < h₂ := Real.sqrt_pos.2 hμ1
  have h1s : h₁ ^ 2 = -μ₂ := Real.sq_sqrt (by linarith)
  have h2s : h₂ ^ 2 = μ₁ := Real.sq_sqrt hμ1.le
  set u := h₁ • f + h₂ • g with hu
  set v := (-h₁) • f + h₂ • g with hv
  have hdots : ∀ a b c d : ℝ, (a • f + b • g) ⬝ᵥ (c • f + d • g) = a * c + b * d := by
    intro a b c d
    have : (a • f + b • g) ⬝ᵥ (c • f + d • g) = a * c * (f ⬝ᵥ f) + (a * d + b * c) * (f ⬝ᵥ g) +
        b * d * (g ⬝ᵥ g) := by
      simp only [dot_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hf1, hfg, hgg]; ring
  have huf : u ⬝ᵥ f = h₁ := by
    have := hdots h₁ h₂ 1 0
    simpa [hu] using this
  have hug : u ⬝ᵥ g = h₂ := by
    have := hdots h₁ h₂ 0 1
    simpa [hu] using this
  have hvf : v ⬝ᵥ f = -h₁ := by
    have := hdots (-h₁) h₂ 1 0
    simpa [hv] using this
  have hvg : v ⬝ᵥ g = h₂ := by
    have := hdots (-h₁) h₂ 0 1
    simpa [hv] using this
  set κ : Fin m → ℝ := fun i => qf (A i) g / μ₁ with hκ
  set ζ : Fin m → ℝ := fun i => bf (A i) f g / (h₁ * h₂) with hζ
  have hAN : ∀ i, μ₁ * qf (A i) f + μ₂ * qf (A i) g = 0 := fun i => by
    have h1 := congrFun h.ker i
    rw [observe, trace_coord hf (h.symm i) h.Nsymm, ← hg, Nf, Nfg, Ng, Pi.zero_apply] at h1
    linarith
  refine ⟨u, v, fun i => (κ i + ζ i) / 2, fun i => (κ i - ζ i) / 2, μ₁ - μ₂,
    (μ₁ + μ₂) / (μ₁ - μ₂), ?_⟩
  have hL : 0 < μ₁ - μ₂ := by linarith
  refine ⟨hL, div_pos htr hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · rw [div_lt_one hL]; linarith
  · rw [hu, hdots]; linarith
  · rw [hv, hdots]; linarith
  · rw [hu, hv, hdots, mul_div_cancel₀ _ hL.ne']; linarith
  · have : u ⬝ᵥ perp v = -(2 * (h₁ * h₂)) * (f ⬝ᵥ f) := by
      rw [hu, hv, hg]
      simp only [dot_eq, perp_zero, perp_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, hf1, mul_one]
    have := mul_pos h1p h2p
    exact ne_of_lt (by linarith)
  · rw [hu, qf_lin h.Nsymm, Nf, Nfg, Ng, h1s, h2s]; ring
  · rw [hv, qf_lin h.Nsymm, Nf, Nfg, Ng, neg_sq, h1s, h2s]; ring
  · have : bf N u v = -h₁ ^ 2 * qf N f + h₂ ^ 2 * qf N g := by
      rw [hu, hv]
      have e : bf N (h₁ • f + h₂ • g) ((-h₁) • f + h₂ • g) =
          -h₁ ^ 2 * qf N f + h₂ ^ 2 * qf N g + (h₁ * h₂ - h₁ * h₂) * bf N f g := by
        simp only [qf_eq, bf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, symm_entry h.Nsymm]
        ring
      rw [e]; ring
    rw [this, Nf, Ng, h1s, h2s]
    have := mul_neg_of_pos_of_neg hμ1 hμ2
    linarith
  · rw [← sub_eq_zero]
    set D := A i - (((κ i + ζ i) / 2) • vecMulVec u u + ((κ i - ζ i) / 2) • vecMulVec v v) with hD
    have hDs : D.IsSymm := (h.symm i).sub
      (((isSymm_vecMulVec u).smul _).add ((isSymm_vecMulVec v).smul _))
    have hq : ∀ w, qf D w = qf (A i) w - ((κ i + ζ i) / 2 * (u ⬝ᵥ w) ^ 2 +
        (κ i - ζ i) / 2 * (v ⬝ᵥ w) ^ 2) := fun w => by
      rw [hD, ← qf_vecMulVec, ← qf_vecMulVec]
      simp only [qf_eq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hκi : μ₁ * κ i = qf (A i) g := by rw [hκ]; field_simp
    have hζi : h₁ * h₂ * ζ i = bf (A i) f g := by rw [hζ]; field_simp
    refine eq_zero_of_coord hf hDs ?_ ?_ ?_
    · rw [hq, huf, hvf, neg_sq, h1s]
      have h3 := hAN i
      rw [← hκi] at h3
      have h4 : μ₁ * (qf (A i) f + μ₂ * κ i) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h4).resolve_left hμ1.ne'
      linarith
    · have : bf D f g = bf (A i) f g - ((κ i + ζ i) / 2 * ((u ⬝ᵥ f) * (u ⬝ᵥ g)) +
          (κ i - ζ i) / 2 * ((v ⬝ᵥ f) * (v ⬝ᵥ g))) := by
        rw [hD]
        simp only [bf_eq, dot_eq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          vecMulVec_apply, smul_eq_mul]
        ring
      rw [this, huf, hug, hvf, hvg, ← hζi]; ring
    · rw [hq, ← hg, hug, hvg, h2s, ← hκi]; ring

end NuclearBiasDimension
