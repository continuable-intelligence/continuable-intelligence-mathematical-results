import NuclearBiasDimension.PlaneIndef
import NuclearBiasDimension.FirstPhaseMain

set_option autoImplicit false

/-!
# Size two, indefinite kernel: the limit of the rank one trajectory
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {m : ℕ} {A : Fin m → Mat 2} {y : Fin m → ℝ} {N Xh : Mat 2} {u v : Fin 2 → ℝ}
  {a b : Fin m → ℝ} {L ε : ℝ}

theorem dot_perp_comm (u v : Fin 2 → ℝ) : v ⬝ᵥ perp u = -(u ⬝ᵥ perp v) := by
  simp only [dot_eq, perp_zero, perp_one]; ring

namespace Isotropic

variable (hI : Isotropic A N u v a b L ε)

include hI

theorem observe_eq {X : Mat 2} (hX : X.IsSymm) (i : Fin m) :
    observe A X i = a i * qf X u + b i * qf X v := by
  rw [observe, hI.A_eq, trace_mul_eq]
  simp only [qf_eq, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    symm_entry hX]
  ring

theorem mulVec_dot (z w : Fin 2 → ℝ) (i : Fin m) : (A i *ᵥ z) ⬝ᵥ w =
    a i * ((z ⬝ᵥ u) * (u ⬝ᵥ w)) + b i * ((z ⬝ᵥ v) * (v ⬝ᵥ w)) := by
  rw [hI.A_eq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

theorem quad (z : Fin 2 → ℝ) (i : Fin m) :
    z ⬝ᵥ (A i *ᵥ z) = a i * (z ⬝ᵥ u) ^ 2 + b i * (z ⬝ᵥ v) ^ 2 := by
  rw [dotProduct_comm, hI.mulVec_dot, dotProduct_comm u z, dotProduct_comm v z]; ring

theorem vu : v ⬝ᵥ u = L * ε := by rw [dotProduct_comm, hI.uv]

theorem u_ne : u ≠ 0 := fun h0 => by
  have := hI.uu
  rw [h0, zero_dotProduct] at this
  exact hI.L_pos.ne this

theorem v_ne : v ≠ 0 := fun h0 => by
  have := hI.vv
  rw [h0, zero_dotProduct] at this
  exact hI.L_pos.ne this

/-- The coefficients of the measurements are linearly independent. -/
theorem form_pos (h : PlaneData A y N Xh) {ζ ξ : ℝ} (hne : ζ ≠ 0 ∨ ξ ≠ 0) :
    0 < ∑ i, (a i * ζ + b i * ξ) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
  set δ := u ⬝ᵥ perp v with hδ
  have hδ0 : δ ≠ 0 := hI.δ_ne
  set Z : Mat 2 := (ζ / δ ^ 2) • vecMulVec (perp v) (perp v) +
    (ξ / δ ^ 2) • vecMulVec (perp u) (perp u) with hZ
  have hZs : Z.IsSymm :=
    ((isSymm_vecMulVec _).smul _).add ((isSymm_vecMulVec _).smul _)
  have q1 : qf Z u = ζ := by
    rw [hZ, qf_add_smul, qf_smul, qf_vecMulVec, qf_vecMulVec, dotProduct_comm (perp v) u,
      dotProduct_comm (perp u) u, dot_perp, ← hδ]
    field_simp
    ring
  have q2 : qf Z v = ξ := by
    rw [hZ, qf_add_smul, qf_smul, qf_vecMulVec, qf_vecMulVec, dotProduct_comm (perp v) v,
      dotProduct_comm (perp u) v, dot_perp, dot_perp_comm, ← hδ]
    field_simp
    ring
  have hZ0 : observe A Z = 0 := by
    ext i
    rw [hI.observe_eq hZs, q1, q2]
    exact pow_eq_zero_iff two_ne_zero |>.1 (h1 i (Finset.mem_univ i))
  obtain ⟨τ, hτ⟩ := h.ker' Z hZs hZ0
  rcases hne with hn | hn
  · apply hn
    rw [← q1, hτ, qf_smul, hI.Nu, mul_zero]
  · apply hn
    rw [← q2, hτ, qf_smul, hI.Nv, mul_zero]

end Isotropic

/-- On isotropic directions feasible matrices are positive, if there are two of them. -/
theorem PlaneData.qf_pos_of_isotropic (h : PlaneData A y N Xh) (htr : 0 < N.trace)
    (hN : ¬ N.PosSemidef) {Z₀ : Mat 2} (hZ : Z₀.PosSemidef) (hZy : observe A Z₀ = y)
    (hne : Z₀ ≠ Xh) {w : Fin 2 → ℝ} (hw : w ≠ 0) (hq : qf N w = 0) : 0 < qf Xh w := by
  refine lt_of_le_of_ne (posSemidef_qf h.Xpos w) fun h0 => ?_
  obtain ⟨τ, hτ⟩ := h.exists_smul (posSemidef_symm h.Xpos) (posSemidef_symm hZ) h.feas hZy
  have hZw : qf Z₀ w = 0 := by rw [hτ, qf_add_smul, hq, ← h0]; ring
  obtain ⟨ν, hν⟩ := eq_smul_of_mulVec (posSemidef_symm h.Xpos) hw
    (posSemidef_kernel h.Xpos h0.symm)
  obtain ⟨ν', hν'⟩ := eq_smul_of_mulVec (posSemidef_symm hZ) hw (posSemidef_kernel hZ hZw)
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    apply hne
    rw [hτ, zero_smul, add_zero]
  have hNe : N = ((ν' - ν) / τ) • vecMulVec (perp w) (perp w) := by
    have h1 : τ • N = (ν' - ν) • vecMulVec (perp w) (perp w) := by
      rw [sub_smul, ← hν, ← hν', hτ]; abel
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hτ0, one_smul]
  set κ := (ν' - ν) / τ
  have hκ : 0 ≤ κ := by
    by_contra hcon
    push Not at hcon
    rw [hNe, trace_smul, trace_vecMulVec, smul_eq_mul] at htr
    have := mul_nonpos_of_nonpos_of_nonneg hcon.le (dot_self_nonneg (perp w))
    linarith
  refine hN (posSemidef_of_qf h.Nsymm fun z => ?_)
  rw [hNe, qf_smul, qf_vecMulVec]
  positivity

/-- The end of the rank one trajectory for an indefinite kernel. -/
theorem Isotropic.limit (hI : Isotropic A N u v a b L ε) (h : PlaneData A y N Xh)
    (hP : 0 < qf Xh u) (hQ : 0 < qf Xh v) {e : Fin 2 → ℝ} {μ₁ μ₂ : ℝ} (ht : TopEig A y e μ₁ μ₂)
    (hray : ∀ w, qf (force A y 0) w ≤ μ₁ * (w ⬝ᵥ w)) {x : ℝ → Fin 2 → ℝ}
    (hx : VecTraj A y e x) :
    (Tendsto (fun r => (x r ⬝ᵥ u)) atTop (𝓝 √(qf Xh u)) ∧
      Tendsto (fun r => (x r ⬝ᵥ v)) atTop (𝓝 √(qf Xh v))) ∨
    (Tendsto (fun r => (x r ⬝ᵥ u)) atTop (𝓝 (-√(qf Xh u))) ∧
      Tendsto (fun r => (x r ⬝ᵥ v)) atTop (𝓝 (-√(qf Xh v)))) := by
  set P := qf Xh u with hPd
  set Q := qf Xh v with hQd
  set g11 := ∑ i, a i ^ 2 with hg11
  set g12 := ∑ i, a i * b i with hg12
  set g22 := ∑ i, b i ^ 2 with hg22
  have hL := hI.L_pos
  have hy : ∀ i, y i = a i * P + b i * Q := fun i => by
    rw [← h.feas, hI.observe_eq (posSemidef_symm h.Xpos)]
  have hsum : ∀ ζ ξ : ℝ, ∑ i, (a i * ζ + b i * ξ) ^ 2 =
      g11 * ζ ^ 2 + 2 * g12 * (ζ * ξ) + g22 * ξ ^ 2 := fun ζ ξ => by
    rw [hg11, hg12, hg22]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h11 : 0 < g11 := by
    have := hI.form_pos h (ζ := 1) (ξ := 0) (Or.inl one_ne_zero)
    rw [hsum] at this; linarith
  have h22 : 0 < g22 := by
    have := hI.form_pos h (ζ := 0) (ξ := 1) (Or.inr one_ne_zero)
    rw [hsum] at this; linarith
  have hdet : 0 < g11 * g22 - g12 ^ 2 := by
    have h1 := hI.form_pos h (ζ := -g12) (ξ := g11) (Or.inr h11.ne')
    rw [hsum] at h1
    have h2 : g11 * (-g12) ^ 2 + 2 * g12 * (-g12 * g11) + g22 * g11 ^ 2 =
        g11 * (g11 * g22 - g12 ^ 2) := by ring
    rw [h2] at h1
    exact (mul_pos_iff_of_pos_left h11).1 h1
  -- velocities in the isotropic coordinates
  set S : ℝ → ℝ := fun r => g11 * (P - (x r ⬝ᵥ u) ^ 2) + g12 * (Q - (x r ⬝ᵥ v) ^ 2) with hS
  set T : ℝ → ℝ := fun r => g12 * (P - (x r ⬝ᵥ u) ^ 2) + g22 * (Q - (x r ⬝ᵥ v) ^ 2) with hT
  have hres : ∀ r i, y i - x r ⬝ᵥ (A i *ᵥ x r) =
      a i * (P - (x r ⬝ᵥ u) ^ 2) + b i * (Q - (x r ⬝ᵥ v) ^ 2) := fun r i => by
    rw [hI.quad, hy]; ring
  have hSs : ∀ r, ∑ i, (y i - x r ⬝ᵥ (A i *ᵥ x r)) * a i = S r := fun r => by
    simp only [hres, hS, hg11, hg12, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hTs : ∀ r, ∑ i, (y i - x r ⬝ᵥ (A i *ᵥ x r)) * b i = T r := fun r => by
    simp only [hres, hT, hg12, hg22, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvel : ∀ r w, vfield A y (x r) ⬝ᵥ w =
      S r * ((x r ⬝ᵥ u) * (u ⬝ᵥ w)) + T r * ((x r ⬝ᵥ v) * (v ⬝ᵥ w)) := fun r w => by
    rw [vfield_eq, sum_dotProduct, ← hSs, ← hTs, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, hI.mulVec_dot, smul_eq_mul]; ring
  have hode : IsVec A y x := hx.ode
  have hd : ∀ r w, HasDerivAt (fun r => x r ⬝ᵥ w) (vfield A y (x r) ⬝ᵥ w) r := fun r w => by
    have h1 := hasDerivAt_dot (hode r) (hasDerivAt_const r w)
    rwa [dotProduct_zero, add_zero] at h1
  have hlim0 : ∀ w, Tendsto (fun r => x r ⬝ᵥ w) atBot (𝓝 0) := fun w => by
    have hc : Continuous fun z : Fin 2 → ℝ => z ⬝ᵥ w := by fun_prop
    have := (hc.tendsto 0).comp hx.zero
    rwa [zero_dotProduct] at this
  -- the planar flow, for both signs
  have hflow : ∀ σ : ℝ, σ ^ 2 = 1 → PlanarFlow ε P Q g11 g12 g22
      (fun r => σ * (x (r / L) ⬝ᵥ u)) (fun r => σ * (x (r / L) ⬝ᵥ v))
      (fun r => S (r / L)) (fun r => T (r / L)) := by
    intro σ hσ
    have hdiv : ∀ r, HasDerivAt (fun r : ℝ => r / L) (1 / L) r := fun r =>
      (hasDerivAt_id r).div_const L
    have hatBot : Tendsto (fun r : ℝ => r / L) atBot atBot :=
      tendsto_id.atBot_div_const hL
    refine ⟨hI.eps_pos, hI.eps_lt, hP, hQ, h11, h22, hdet, fun r => ?_, fun r => ?_,
      fun r => ?_, fun r => ?_, ?_, ?_⟩
    · simp only [hS, mul_pow, hσ, one_mul]
    · simp only [hT, mul_pow, hσ, one_mul]
    · have h1 := ((hd (r / L) u).comp r (hdiv r)).const_mul σ
      refine h1.congr_deriv ?_
      rw [hvel, hI.uu, hI.vu]
      field_simp
    · have h1 := ((hd (r / L) v).comp r (hdiv r)).const_mul σ
      refine h1.congr_deriv ?_
      rw [hvel, hI.uv, hI.vv]
      field_simp
      ring
    · simpa using ((hlim0 u).comp hatBot).const_mul σ
    · simpa using ((hlim0 v).comp hatBot).const_mul σ
  -- the top eigenvector
  have hM : ∀ z w, (force A y 0 *ᵥ z) ⬝ᵥ w = (∑ i, y i * a i) * ((z ⬝ᵥ u) * (u ⬝ᵥ w)) +
      (∑ i, y i * b i) * ((z ⬝ᵥ v) * (v ⬝ᵥ w)) := fun z w => by
    rw [force_zero, sum_mulVec, sum_dotProduct, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, smul_dotProduct, hI.mulVec_dot, smul_eq_mul]; ring
  set s₀ := ∑ i, y i * a i with hs0
  set t₀ := ∑ i, y i * b i with ht0
  have hsumpos : 0 < s₀ * P + t₀ * Q := by
    have h1 : s₀ * P + t₀ * Q = ∑ i, y i ^ 2 := by
      rw [hs0, ht0, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [pow_two, hy i]
      conv_lhs => rw [hy i]
      ring
    rw [h1]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => h.y_ne ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
    ext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h2 i (Finset.mem_univ i))
  have e1 : μ₁ / L * (e ⬝ᵥ u) = s₀ * (e ⬝ᵥ u) + ε * t₀ * (e ⬝ᵥ v) := by
    have h1 := hM e u
    rw [ht.eig, smul_dotProduct, smul_eq_mul, hI.uu, hI.vu] at h1
    rw [div_mul_eq_mul_div, div_eq_iff hL.ne', h1]; ring
  have e2 : μ₁ / L * (e ⬝ᵥ v) = t₀ * (e ⬝ᵥ v) + ε * s₀ * (e ⬝ᵥ u) := by
    have h1 := hM e v
    rw [ht.eig, smul_dotProduct, smul_eq_mul, hI.uv, hI.vv] at h1
    rw [div_mul_eq_mul_div, div_eq_iff hL.ne', h1]; ring
  have r1 : s₀ + ε ^ 2 * t₀ ≤ μ₁ / L := by
    have h1 := hray u
    rw [qf, dotProduct_comm, hM, hI.uu, hI.uv, hI.vu] at h1
    rw [le_div_iff₀ hL]
    have h2 : L * ((s₀ + ε ^ 2 * t₀) * L) ≤ L * μ₁ := by linarith
    exact le_of_mul_le_mul_left h2 hL
  have hne : e ⬝ᵥ u ≠ 0 ∨ e ⬝ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := vec_of_dots hI.δ_ne e
    rw [hcon.1, hcon.2] at h1
    have h2 := ht.unit
    rw [h1] at h2
    simp at h2
  have hsign := top_sign hI.eps_pos (div_pos ht.pos hL) hP hQ hsumpos e1 e2 r1 hne
  -- the sign near minus infinity
  have hdir : ∀ w, Tendsto (fun r => (x r ⬝ᵥ e)⁻¹ * (x r ⬝ᵥ w)) atBot (𝓝 (e ⬝ᵥ w)) := fun w => by
    have hc : Continuous fun z : Fin 2 → ℝ => z ⬝ᵥ w := by fun_prop
    refine ((hc.tendsto e).comp hx.dir).congr fun r => ?_
    change ((x r ⬝ᵥ e)⁻¹ • x r) ⬝ᵥ w = _
    rw [smul_dotProduct, smul_eq_mul]
  have hnear : ∀ σ : ℝ, 0 < σ * (e ⬝ᵥ u) → 0 < σ * (e ⬝ᵥ v) →
      ∃ r₀, ∀ r ≤ r₀, 0 < σ * (x (r / L) ⬝ᵥ u) ∧ 0 < σ * (x (r / L) ⬝ᵥ v) := by
    intro σ hu hv
    have k1 := ((hdir u).const_mul σ).eventually_const_lt hu
    have k2 := ((hdir v).const_mul σ).eventually_const_lt hv
    obtain ⟨r₁, hr₁⟩ := eventually_atBot.1 ((k1.and k2).and (eventually_le_atBot 0))
    refine ⟨L * r₁, fun r hr => ?_⟩
    have hr' : r / L ≤ r₁ := by rw [div_le_iff₀ hL]; linarith
    obtain ⟨⟨c1, c2⟩, c3⟩ := hr₁ (r / L) hr'
    have hpos := hx.pos (r / L) c3
    have hinv : 0 < (x (r / L) ⬝ᵥ e)⁻¹ := inv_pos.2 hpos
    constructor
    · refine (mul_pos_iff_of_pos_left hinv).1 ?_
      calc 0 < σ * ((x (r / L) ⬝ᵥ e)⁻¹ * (x (r / L) ⬝ᵥ u)) := c1
        _ = _ := by ring
    · refine (mul_pos_iff_of_pos_left hinv).1 ?_
      calc 0 < σ * ((x (r / L) ⬝ᵥ e)⁻¹ * (x (r / L) ⬝ᵥ v)) := c2
        _ = _ := by ring
  have hscale : ∀ (f : ℝ → ℝ) (c : ℝ), Tendsto (fun r => f (r / L)) atTop (𝓝 c) →
      Tendsto f atTop (𝓝 c) := fun f c hf => by
    have h1 : Tendsto (fun r : ℝ => L * r) atTop atTop := tendsto_id.const_mul_atTop hL
    refine (hf.comp h1).congr fun r => ?_
    simp only [Function.comp]
    rw [mul_div_cancel_left₀ _ hL.ne']
  have hu0 : e ⬝ᵥ u ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hsign
    exact lt_irrefl _ hsign
  rcases lt_or_gt_of_ne hu0 with hneg | hposu
  · right
    have hnv : e ⬝ᵥ v < 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le hcon
      linarith
    obtain ⟨r₀, hr₀⟩ := hnear (-1) (by linarith) (by linarith)
    obtain ⟨-, l1, l2⟩ := (hflow (-1) (by norm_num)).converges hr₀
    constructor
    · refine hscale _ _ ((l1.neg).congr fun r => by ring)
    · refine hscale _ _ ((l2.neg).congr fun r => by ring)
  · left
    have hpv : 0 < e ⬝ᵥ v := (mul_pos_iff_of_pos_left hposu).1 hsign
    obtain ⟨r₀, hr₀⟩ := hnear 1 (by linarith) (by linarith)
    obtain ⟨-, l1, l2⟩ := (hflow 1 (by norm_num)).converges hr₀
    constructor
    · refine hscale _ _ (l1.congr fun r => by ring)
    · refine hscale _ _ (l2.congr fun r => by ring)

/-- The limit point of the trajectory: feasible, non-degenerate and of least trace. -/
theorem Isotropic.exists_end (hI : Isotropic A N u v a b L ε) (h : PlaneData A y N Xh)
    (htr : 0 ≤ N.trace) (hP : 0 < qf Xh u) (hQ : 0 < qf Xh v) {x : ℝ → Fin 2 → ℝ}
    (hx : (Tendsto (fun r => (x r ⬝ᵥ u)) atTop (𝓝 √(qf Xh u)) ∧
      Tendsto (fun r => (x r ⬝ᵥ v)) atTop (𝓝 √(qf Xh v))) ∨
    (Tendsto (fun r => (x r ⬝ᵥ u)) atTop (𝓝 (-√(qf Xh u))) ∧
      Tendsto (fun r => (x r ⬝ᵥ v)) atTop (𝓝 (-√(qf Xh v))))) :
    ∃ z : Fin 2 → ℝ, observe A (vecMulVec z z) = y ∧
      Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 (vecMulVec z z)) ∧
      qf N (perp z) ≠ 0 ∧
      ∀ Z : Mat 2, Z.PosSemidef → observe A Z = y → (vecMulVec z z).trace ≤ Z.trace := by
  obtain ⟨σ, hσ, l1, l2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      Tendsto (fun r => (x r ⬝ᵥ u)) atTop (𝓝 (σ * √(qf Xh u))) ∧
      Tendsto (fun r => (x r ⬝ᵥ v)) atTop (𝓝 (σ * √(qf Xh v))) := by
    rcases hx with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · exact ⟨1, by norm_num, by simpa using l1, by simpa using l2⟩
    · exact ⟨-1, by norm_num, by simpa using l1, by simpa using l2⟩
  set p := √(qf Xh u) with hp
  set q := √(qf Xh v) with hq
  have hp0 : 0 < p := Real.sqrt_pos.2 hP
  have hq0 : 0 < q := Real.sqrt_pos.2 hQ
  have hp2 : p ^ 2 = qf Xh u := Real.sq_sqrt hP.le
  have hq2 : q ^ 2 = qf Xh v := Real.sq_sqrt hQ.le
  set δ := u ⬝ᵥ perp v with hδ
  have hδ0 : δ ≠ 0 := hI.δ_ne
  set z := ((σ * p) / δ) • perp v + (-((σ * q) / δ)) • perp u with hz
  have hzu : z ⬝ᵥ u = σ * p := by
    rw [hz, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (perp v) u,
      dotProduct_comm (perp u) u, dot_perp, ← hδ, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hzv : z ⬝ᵥ v = σ * q := by
    rw [hz, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (perp v) v,
      dotProduct_comm (perp u) v, dot_perp, dot_perp_comm, ← hδ, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hqu : qf (vecMulVec z z) u = p ^ 2 := by rw [qf_vecMulVec, hzu, mul_pow, hσ, one_mul]
  have hqv : qf (vecMulVec z z) v = q ^ 2 := by rw [qf_vecMulVec, hzv, mul_pow, hσ, one_mul]
  have hfeas : observe A (vecMulVec z z) = y := by
    ext i
    rw [hI.observe_eq (isSymm_vecMulVec z), hqu, hqv, hp2, hq2, ← h.feas,
      hI.observe_eq (posSemidef_symm h.Xpos)]
  refine ⟨z, hfeas, ?_, ?_, fun Z hZ hZy => ?_⟩
  · have hxz : Tendsto x atTop (𝓝 z) := by
      have h1 : Tendsto (fun r => ((x r ⬝ᵥ u) / δ) • perp v + (-((x r ⬝ᵥ v) / δ)) • perp u) atTop
          (𝓝 z) := ((l1.div_const δ).smul_const _).add (((l2.div_const δ).neg).smul_const _)
      exact h1.congr fun r => (vec_of_dots hδ0 (x r)).symm
    have hcont : Continuous fun z : Fin 2 → ℝ => vecMulVec z z :=
      continuous_id.matrix_vecMulVec continuous_id
    exact (hcont.tendsto z).comp hxz
  · have e : perp z = ((σ * q) / δ) • u + (-((σ * p) / δ)) • v := by
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [perp_zero, hz]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perp_one]
        ring
      · rw [perp_one, hz]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perp_zero]
        ring
    rw [e, qf_lin h.Nsymm, hI.Nu, hI.Nv]
    have e2 : ((σ * q) / δ) ^ 2 * 0 + 2 * ((σ * q) / δ * -((σ * p) / δ)) * bf N u v +
        (-((σ * p) / δ)) ^ 2 * 0 = -(2 * σ ^ 2 * (p * q) / δ ^ 2) * bf N u v := by
      field_simp
      ring
    rw [e2, hσ]
    have h1 : 0 < 2 * 1 * (p * q) / δ ^ 2 := by positivity
    exact mul_ne_zero (neg_ne_zero.2 h1.ne') hI.Nuv.ne
  · obtain ⟨τ, hτ⟩ := h.exists_smul (isSymm_vecMulVec z) (posSemidef_symm hZ) hfeas hZy
    have hZu : qf Z u = p ^ 2 := by rw [hτ, qf_add_smul, hqu, hI.Nu]; ring
    have hZv : qf Z v = q ^ 2 := by rw [hτ, qf_add_smul, hqv, hI.Nv]; ring
    have hZuv : bf Z u v = p * q + τ * bf N u v := by
      have e1 : bf Z u v = bf (vecMulVec z z) u v + τ * bf N u v := by
        rw [hτ]
        simp only [bf_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have e2 : bf (vecMulVec z z) u v = (z ⬝ᵥ u) * (z ⬝ᵥ v) := by
        simp only [bf_eq, dot_eq, vecMulVec_apply]; ring
      rw [e1, e2, hzu, hzv]
      have : σ * p * (σ * q) = σ ^ 2 * (p * q) := by ring
      rw [this, hσ, one_mul]
    have h1 := posSemidef_qf hZ (q • u + (-p) • v)
    rw [qf_lin (posSemidef_symm hZ), hZu, hZv, hZuv] at h1
    have hτ0 : 0 ≤ τ := by
      by_contra hcon
      push Not at hcon
      have h2 : 0 < τ * bf N u v := mul_pos_of_neg_of_neg hcon hI.Nuv
      have h3 : q ^ 2 * p ^ 2 + 2 * (q * -p) * (p * q + τ * bf N u v) + (-p) ^ 2 * q ^ 2 =
          -(2 * (p * q) * (τ * bf N u v)) := by ring
      rw [h3] at h1
      have := mul_pos (mul_pos hp0 hq0) h2
      linarith
    rw [hτ, trace_add, trace_smul, smul_eq_mul]
    have := mul_nonneg hτ0 htr
    linarith

end NuclearBiasDimension
