import NuclearBiasDimension.PlaneSemi

set_option autoImplicit false

/-!
# Size two, semidefinite kernel: boundedness and the limit
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {m : ℕ}

/-- The bilinear form. -/
def bf (B : Mat 2) (z w : Fin 2 → ℝ) : ℝ := z ⬝ᵥ (B *ᵥ w)

theorem bf_eq (B : Mat 2) (z w : Fin 2 → ℝ) : bf B z w =
    z 0 * (B 0 0 * w 0 + B 0 1 * w 1) + z 1 * (B 1 0 * w 0 + B 1 1 * w 1) := by
  simp [bf, dotProduct, mulVec, Fin.sum_univ_two]

theorem trace_mul_eq (B D : Mat 2) : (B * D).trace =
    B 0 0 * D 0 0 + B 0 1 * D 1 0 + (B 1 0 * D 0 1 + B 1 1 * D 1 1) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

section Coord

variable {f : Fin 2 → ℝ} (hf : f 0 ^ 2 + f 1 ^ 2 = 1)

include hf

theorem trace_coord {B D : Mat 2} (hB : B.IsSymm) (hD : D.IsSymm) : (B * D).trace =
    qf B f * qf D f + 2 * (bf B f (perp f) * bf D f (perp f)) + qf B (perp f) * qf D (perp f) := by
  have h : qf B f * qf D f + 2 * (bf B f (perp f) * bf D f (perp f)) +
      qf B (perp f) * qf D (perp f) = (f 0 ^ 2 + f 1 ^ 2) ^ 2 * (B * D).trace := by
    simp only [qf_eq, bf_eq, trace_mul_eq, perp_zero, perp_one, symm_entry hB, symm_entry hD]
    ring
  rw [h, hf]; ring

theorem qf_coord {B : Mat 2} (hB : B.IsSymm) (z : Fin 2 → ℝ) : qf B z =
    (z ⬝ᵥ f) ^ 2 * qf B f + 2 * ((z ⬝ᵥ f) * (z ⬝ᵥ perp f) * bf B f (perp f)) +
      (z ⬝ᵥ perp f) ^ 2 * qf B (perp f) := by
  have h : (z ⬝ᵥ f) ^ 2 * qf B f + 2 * ((z ⬝ᵥ f) * (z ⬝ᵥ perp f) * bf B f (perp f)) +
      (z ⬝ᵥ perp f) ^ 2 * qf B (perp f) = (f 0 ^ 2 + f 1 ^ 2) ^ 2 * qf B z := by
    simp only [qf_eq, bf_eq, dot_eq, perp_zero, perp_one, symm_entry hB]
    ring
  rw [h, hf]; ring

theorem mulVec_dot {B : Mat 2} (hB : B.IsSymm) (z : Fin 2 → ℝ) : (B *ᵥ z) ⬝ᵥ f =
    (z ⬝ᵥ f) * qf B f + (z ⬝ᵥ perp f) * bf B f (perp f) := by
  have h : (z ⬝ᵥ f) * qf B f + (z ⬝ᵥ perp f) * bf B f (perp f) =
      (f 0 ^ 2 + f 1 ^ 2) * ((B *ᵥ z) ⬝ᵥ f) := by
    simp only [qf_eq, bf_eq, perp_zero, perp_one, symm_entry hB, mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [h, hf]; ring

theorem mulVec_dot_perp {B : Mat 2} (hB : B.IsSymm) (z : Fin 2 → ℝ) : (B *ᵥ z) ⬝ᵥ perp f =
    (z ⬝ᵥ f) * bf B f (perp f) + (z ⬝ᵥ perp f) * qf B (perp f) := by
  have h : (z ⬝ᵥ f) * bf B f (perp f) + (z ⬝ᵥ perp f) * qf B (perp f) =
      (f 0 ^ 2 + f 1 ^ 2) * ((B *ᵥ z) ⬝ᵥ perp f) := by
    simp only [qf_eq, bf_eq, perp_zero, perp_one, symm_entry hB, mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [h, hf]; ring

theorem dot_self_coord (z : Fin 2 → ℝ) : z ⬝ᵥ z = (z ⬝ᵥ f) ^ 2 + (z ⬝ᵥ perp f) ^ 2 := by
  have h : (z ⬝ᵥ f) ^ 2 + (z ⬝ᵥ perp f) ^ 2 = (f 0 ^ 2 + f 1 ^ 2) * (z ⬝ᵥ z) := by
    simp only [dot_eq, perp_zero, perp_one]; ring
  rw [h, hf, one_mul]

end Coord

theorem norm_le_of_dot {z : Fin 2 → ℝ} {c : ℝ} (h : z ⬝ᵥ z ≤ c) : ‖z‖ ≤ √c := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt (le_trans ?_ h)
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

namespace PlaneData

variable {A : Fin m → Mat 2} {y : Fin m → ℝ} {N Xh : Mat 2}

/-- The measurements see every symmetric matrix that is not a multiple of `f fᵀ`. -/
theorem form_pos (h : PlaneData A y N Xh) {f : Fin 2 → ℝ} (hf : f 0 ^ 2 + f 1 ^ 2 = 1)
    (hinv : observe A (vecMulVec f f) = 0) {ζ ξ : ℝ} (hne : ζ ≠ 0 ∨ ξ ≠ 0) :
    0 < ∑ i, (2 * bf (A i) f (perp f) * ζ + qf (A i) (perp f) * ξ) ^ 2 := by
  set g := perp f with hg
  have haf : ∀ i, qf (A i) f = 0 := fun i => by
    have := congrFun hinv i
    rwa [observe_vecMulVec] at this
  have hfg : f ⬝ᵥ g = 0 := dot_perp f
  have hff : f ⬝ᵥ f = 1 := by rw [dot_eq]; linarith
  have hgg : g ⬝ᵥ g = 1 := by rw [dot_eq, hg, perp_zero, perp_one]; linarith
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
  -- the matrix with these coordinates
  set Z : Mat 2 := ζ • (vecMulVec f g + vecMulVec g f) + ξ • vecMulVec g g with hZ
  have hZs : Z.IsSymm := by
    rw [IsSymm, hZ, transpose_add, transpose_smul, transpose_smul, transpose_add,
      transpose_vecMulVec, transpose_vecMulVec, transpose_vecMulVec, add_comm (vecMulVec g f)]
  have q1 : qf Z f = 0 := by
    have : qf Z f = 2 * ζ * ((f ⬝ᵥ f) * (f ⬝ᵥ g)) + ξ * (f ⬝ᵥ g) ^ 2 := by
      rw [hZ]
      simp only [qf_eq, dot_eq, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    rw [this, hfg]; ring
  have q2 : qf Z g = ξ := by
    have : qf Z g = 2 * ζ * ((f ⬝ᵥ g) * (g ⬝ᵥ g)) + ξ * (g ⬝ᵥ g) ^ 2 := by
      rw [hZ]
      simp only [qf_eq, dot_eq, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    rw [this, hfg, hgg]; ring
  have q3 : bf Z f g = ζ := by
    have : bf Z f g = ζ * ((f ⬝ᵥ f) * (g ⬝ᵥ g) + (f ⬝ᵥ g) ^ 2) + ξ * ((f ⬝ᵥ g) * (g ⬝ᵥ g)) := by
      rw [hZ]
      simp only [bf_eq, dot_eq, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    rw [this, hfg, hff, hgg]; ring
  have hZ0 : observe A Z = 0 := by
    ext i
    rw [observe, trace_coord hf (h.symm i) hZs, haf, ← hg, q2, q3, Pi.zero_apply]
    have := pow_eq_zero_iff two_ne_zero |>.1 (h1 i (Finset.mem_univ i))
    linarith
  obtain ⟨τ, hτ⟩ := h.ker' Z hZs hZ0
  obtain ⟨τ', hτ'⟩ := h.ker' _ (isSymm_vecMulVec f) hinv
  have hq0 : τ' * qf N f = 1 := by
    rw [← qf_smul, ← hτ', qf_vecMulVec, hff, one_pow]
  have hq1 : τ * qf N f = 0 := by rw [← qf_smul, ← hτ, q1]
  have hτ0 : τ = 0 := by
    refine (mul_eq_zero.1 hq1).resolve_right fun h2 => ?_
    rw [h2, mul_zero] at hq0
    exact zero_ne_one hq0
  rw [hτ0, zero_smul] at hτ
  rcases hne with hne | hne
  · apply hne
    rw [← q3, hτ]
    simp [bf_eq]
  · apply hne
    rw [← q2, hτ]
    simp [qf_eq]

/-- Bounds from a positive definite form. -/
theorem form_bounds {α β γ K R p : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hΔ : 0 < α * γ - 2 * β ^ 2)
    (h : 2 * α * R ^ 2 + 4 * β * (R * p) + γ * p ^ 2 ≤ K) :
    p ≤ √(α * K / (α * γ - 2 * β ^ 2)) ∧ |R| ≤ √(γ * K / (2 * (α * γ - 2 * β ^ 2))) := by
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hΔ]
    have h2 := mul_le_mul_of_nonneg_left h hα.le
    have h4 := sq_nonneg (α * R + β * p)
    linarith
  · refine Real.abs_le_sqrt ?_
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left h hγ.le
    have h4 := sq_nonneg (γ * p + 2 * β * R)
    linarith

/-- `semi_bound` with the coefficients of the form. -/
theorem semi_bound_form {s v g : ℝ → ℝ} {α β γ R₀ P₀ K : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hΔ : 0 < α * γ - 2 * β ^ 2) (hP₀ : 0 < P₀)
    (ds : ∀ r, HasDerivAt s ((α * (R₀ - s r * v r) + β * (P₀ - v r ^ 2)) * v r) r)
    (dv : ∀ r, HasDerivAt v ((α * (R₀ - s r * v r) + β * (P₀ - v r ^ 2)) * s r +
      (2 * β * (R₀ - s r * v r) + γ * (P₀ - v r ^ 2)) * v r) r)
    (hform : ∀ r, 2 * α * (s r * v r) ^ 2 + 4 * β * (s r * v r * v r ^ 2) +
      γ * (v r ^ 2) ^ 2 ≤ K) (hg : ∀ r, 0 ≤ g r)
    (dg : ∀ r, HasDerivAt g (-(2 * (((α * (R₀ - s r * v r) + β * (P₀ - v r ^ 2)) * v r) ^ 2 +
      ((α * (R₀ - s r * v r) + β * (P₀ - v r ^ 2)) * s r +
        (2 * β * (R₀ - s r * v r) + γ * (P₀ - v r ^ 2)) * v r) ^ 2))) r)
    (hl : Tendsto s atBot (𝓝 0)) : ∃ S, ∀ r, 0 ≤ r → s r ^ 2 + v r ^ 2 ≤ S := by
  set C₁ := √(α * K / (α * γ - 2 * β ^ 2)) + √(γ * K / (2 * (α * γ - 2 * β ^ 2))) with hC1
  have hfb := fun r => form_bounds (R := s r * v r) (p := v r ^ 2) hα hγ hΔ (hform r)
  have hPb : ∀ r, v r ^ 2 ≤ C₁ := fun r =>
    (hfb r).1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hRb : ∀ r, |s r * v r| ≤ C₁ := fun r =>
    (hfb r).2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hC1' : 0 ≤ C₁ := (abs_nonneg _).trans (hRb 0)
  set E := 2 * |β| * (|R₀| + C₁) + γ * (|P₀| + C₁) with hE
  have hE0 : 0 ≤ E := by positivity
  have hcb : ∀ r, |2 * β * (R₀ - s r * v r) + γ * (P₀ - v r ^ 2)| ≤ C₁ + E + 1 := fun r => by
    have h1 : |R₀ - s r * v r| ≤ |R₀| + C₁ := (abs_sub _ _).trans (by linarith [hRb r])
    have h2 : |P₀ - v r ^ 2| ≤ |P₀| + C₁ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg (v r))]
      linarith [hPb r]
    have h3 : |2 * β * (R₀ - s r * v r) + γ * (P₀ - v r ^ 2)| ≤ E := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hγ, hE]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 hγ.le)
    linarith
  obtain ⟨S, hS⟩ := semi_bound (k₁ := (α * γ - 2 * β ^ 2) / α) (k₂ := 2 * β / α) (P := P₀)
    (C := C₁ + E + 1) (div_pos hΔ hα) hP₀ (by linarith) ds dv
    (fun r => by field_simp; ring) (fun r => (hRb r).trans (by linarith)) hcb hg dg hl
  exact ⟨S + C₁, fun r hr => add_le_add (hS r hr) (hPb r)⟩

/-- Boundedness when `f fᵀ` is invisible. -/
theorem bounded_of_invisible (h : PlaneData A y N Xh) {f : Fin 2 → ℝ}
    (hf : f 0 ^ 2 + f 1 ^ 2 = 1) (hinv : observe A (vecMulVec f f) = 0)
    {x : ℝ → Fin 2 → ℝ} (hx : IsVec A y x) (hx0 : Tendsto x atBot (𝓝 0)) {c₀ : ℝ}
    (hloss : ∀ s, vloss A y (x s) ≤ c₀) : ∃ R, ∀ s, 0 ≤ s → ‖x s‖ ≤ R := by
  set g := perp f with hg
  set a : Fin m → ℝ := fun i => bf (A i) f g with ha
  set b : Fin m → ℝ := fun i => qf (A i) g with hb
  have haf : ∀ i, qf (A i) f = 0 := fun i => by
    have := congrFun hinv i
    rwa [observe_vecMulVec] at this
  set R₀ := bf Xh f g with hR0
  set P₀ := qf Xh g with hP0
  have hXs := posSemidef_symm h.Xpos
  have hy : ∀ i, y i = 2 * a i * R₀ + b i * P₀ := fun i => by
    rw [← h.feas, observe, trace_coord hf (h.symm i) hXs, haf]
    ring
  -- the numbers `α, β, γ`
  set α := 2 * ∑ i, a i ^ 2 with hα
  set β := ∑ i, a i * b i with hβ
  set γ := ∑ i, b i ^ 2 with hγ
  have hsum : ∀ ζ ξ : ℝ, ∑ i, (2 * a i * ζ + b i * ξ) ^ 2 =
      2 * α * ζ ^ 2 + 4 * β * (ζ * ξ) + γ * ξ ^ 2 := fun ζ ξ => by
    rw [hα, hβ, hγ]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hposdef : ∀ ζ ξ : ℝ, (ζ ≠ 0 ∨ ξ ≠ 0) →
      0 < 2 * α * ζ ^ 2 + 4 * β * (ζ * ξ) + γ * ξ ^ 2 := fun ζ ξ hne => by
    rw [← hsum]
    exact h.form_pos hf hinv hne
  have hα0 : 0 < α := by
    have := hposdef 1 0 (Or.inl one_ne_zero)
    linarith
  have hγ0 : 0 < γ := by
    have := hposdef 0 1 (Or.inr one_ne_zero)
    linarith
  have hdet : 0 < α * γ - 2 * β ^ 2 := by
    have h1 := hposdef (-β) α (Or.inr hα0.ne')
    have h2 : 2 * α * (-β) ^ 2 + 4 * β * (-β * α) + γ * α ^ 2 = α * (α * γ - 2 * β ^ 2) := by ring
    rw [h2] at h1
    exact (mul_pos_iff_of_pos_left hα0).1 h1
  have hP0pos : 0 < P₀ := by
    refine lt_of_le_of_ne (posSemidef_qf h.Xpos _) fun h0 => h.y_ne ?_
    obtain ⟨ν, hν⟩ := eq_smul_perp hXs hf0 (posSemidef_kernel h.Xpos h0.symm)
    rw [← h.feas, hν, observe_smul, hinv, smul_zero]
  -- the coordinates of the trajectory
  set s : ℝ → ℝ := fun r => x r ⬝ᵥ f with hs
  set v : ℝ → ℝ := fun r => x r ⬝ᵥ g with hv
  have hqx : ∀ r i, x r ⬝ᵥ (A i *ᵥ x r) = 2 * a i * (s r * v r) + b i * v r ^ 2 := fun r i => by
    have := qf_coord hf (h.symm i) (x r)
    rw [qf, haf] at this
    rw [this]; ring
  set bb : ℝ → ℝ := fun r => α * (R₀ - s r * v r) + β * (P₀ - v r ^ 2) with hbb
  set cc : ℝ → ℝ := fun r => 2 * β * (R₀ - s r * v r) + γ * (P₀ - v r ^ 2) with hcc
  have hr : ∀ r i, y i - x r ⬝ᵥ (A i *ᵥ x r) =
      2 * a i * (R₀ - s r * v r) + b i * (P₀ - v r ^ 2) := fun r i => by
    rw [hqx, hy]; ring
  have hbs : ∀ r, ∑ i, (y i - x r ⬝ᵥ (A i *ᵥ x r)) * a i = bb r := fun r => by
    simp only [hr, hbb, hα, hβ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : ∀ r, ∑ i, (y i - x r ⬝ᵥ (A i *ᵥ x r)) * b i = cc r := fun r => by
    simp only [hr, hcc, hβ, hγ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvf : ∀ r, vfield A y (x r) ⬝ᵥ f = bb r * v r := fun r => by
    rw [vfield_eq, sum_dotProduct, ← hbs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, mulVec_dot hf (h.symm i), haf, smul_eq_mul]
    ring
  have hvg : ∀ r, vfield A y (x r) ⬝ᵥ g = bb r * s r + cc r * v r := fun r => by
    rw [vfield_eq, sum_dotProduct, ← hbs, ← hcs, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, mulVec_dot_perp hf (h.symm i), smul_eq_mul]
    ring
  have hdot : ∀ (w : Fin 2 → ℝ) (r : ℝ), HasDerivAt (fun r => x r ⬝ᵥ w) (vfield A y (x r) ⬝ᵥ w) r :=
    fun w r => by simpa using hasDerivAt_dot (hx r) (hasDerivAt_const r w)
  have ds : ∀ r, HasDerivAt s (bb r * v r) r := fun r => (hdot f r).congr_deriv (hvf r)
  have dv : ∀ r, HasDerivAt v (bb r * s r + cc r * v r) r := fun r =>
    (hdot g r).congr_deriv (hvg r)
  -- bounds of the products
  set K := 4 * c₀ + 2 * ∑ i, y i ^ 2 with hK
  have hform : ∀ r, 2 * α * (s r * v r) ^ 2 + 4 * β * (s r * v r * v r ^ 2) + γ * (v r ^ 2) ^ 2 ≤
      K := fun r => by
    rw [← hsum]
    have h1 := hloss r
    rw [vloss_eq] at h1
    have h2 : ∑ i, (2 * a i * (s r * v r) + b i * v r ^ 2) ^ 2 ≤
        ∑ i, (2 * (y i - x r ⬝ᵥ (A i *ᵥ x r)) ^ 2 + 2 * y i ^ 2) :=
      Finset.sum_le_sum fun i _ => by
        rw [← hqx]
        nlinarith [sq_nonneg (2 * y i - x r ⬝ᵥ (A i *ᵥ x r))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  have hg' : ∀ r, HasDerivAt (fun r => vloss A y (x r))
      (-(2 * ((bb r * v r) ^ 2 + (bb r * s r + cc r * v r) ^ 2))) r := fun r => by
    refine (hx.dloss h.symm r).congr_deriv ?_
    rw [dot_self_coord hf, hvf, ← hg, hvg]
  have hlim : Tendsto s atBot (𝓝 0) := by
    have hc : Continuous fun z : Fin 2 → ℝ => z ⬝ᵥ f := by fun_prop
    have := (hc.tendsto 0).comp hx0
    rwa [zero_dotProduct] at this
  obtain ⟨S, hS⟩ := semi_bound_form hα0 hγ0 hdet hP0pos ds dv hform
    (fun r => vloss_nonneg A y (x r)) hg' hlim
  refine ⟨√S, fun r hr0 => norm_le_of_dot ?_⟩
  rw [dot_self_coord hf]
  exact hS r hr0

/-- The end of the rank one trajectory for `N ≥ 0`. -/
theorem semi_limit (h : PlaneData A y N Xh) (hN : N.PosSemidef) {x : ℝ → Fin 2 → ℝ}
    (hx : IsVec A y x) (hx0 : Tendsto x atBot (𝓝 0)) (hlt : ∀ s, vloss A y (x s) < loss A y 0) :
    ∃ z : Fin 2 → ℝ, observe A (vecMulVec z z) = y ∧
      Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 (vecMulVec z z)) := by
  have hb : ∃ R, ∀ s, 0 ≤ s → ‖x s‖ ≤ R := by
    by_cases hv : ∀ z : Fin 2 → ℝ, z ≠ 0 → observe A (vecMulVec z z) ≠ 0
    · obtain ⟨R, hR⟩ := exists_bound_of_visible y hv (loss A y 0)
      exact ⟨R, fun s _ => hR _ (hlt s).le⟩
    · push Not at hv
      obtain ⟨z, hz, hz0⟩ := hv
      have hz2 := dot_self_pos hz
      set ℓ := √(z 0 ^ 2 + z 1 ^ 2) with hℓ
      have hℓ2 : ℓ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := Real.sq_sqrt hz2.le
      have hℓ0 : 0 < ℓ := Real.sqrt_pos.2 hz2
      refine h.bounded_of_invisible (f := ℓ⁻¹ • z) ?_ ?_ hx hx0 fun s => (hlt s).le
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [← mul_add, ← hℓ2]
        field_simp
      · rw [smul_vecMulVec, vecMulVec_smul, smul_smul, observe_smul, hz0, smul_zero]
  obtain ⟨R, hR⟩ := hb
  have hl := hx.loss_tendsto h.symm isClosed_univ (fun s => mem_univ _) hR (hlt 0)
    fun z _ hz hzl => h.critical hN hz hzl
  -- a limit point
  have hK : IsCompact (Metric.closedBall (0 : Fin 2 → ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨z, -, φ, hφ, hz⟩ := hK.tendsto_subseq (x := fun k : ℕ => x k) fun k => by
    rw [mem_closedBall_zero_iff]
    exact hR _ (by positivity)
  have hzl : vloss A y z = 0 := tendsto_nhds_unique (((continuous_vloss A y).tendsto z).comp hz)
    (hl.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hzy := vloss_eq_zero_iff.1 hzl
  exact ⟨z, hzy, IsVec.gram_tendsto isClosed_univ (fun s => mem_univ _) hR hl
    fun w _ hw => h.unique hN (vloss_eq_zero_iff.1 hw) hzy⟩

end PlaneData

end NuclearBiasDimension
