import NuclearBiasDimension.PlaneIndefLimit
import NuclearBiasDimension.TrivialLine

set_option autoImplicit false

/-!
# The conjecture holds for matrices of size two
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ} {A : Fin m → Mat 2} {y : Fin m → ℝ} {N Xh : Mat 2}

theorem trace_coord' {f : Fin 2 → ℝ} (hf : f 0 ^ 2 + f 1 ^ 2 = 1) (B : Mat 2) :
    B.trace = qf B f + qf B (perp f) := by
  have h : qf B f + qf B (perp f) = (f 0 ^ 2 + f 1 ^ 2) * B.trace := by
    simp only [qf_eq, perp_zero, perp_one, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  rw [h, hf, one_mul]

/-- `force A y 0` has a simple positive top eigenvalue. -/
theorem PlaneData.exists_topEig (h : PlaneData A y N Xh) (htr : N.trace ≠ 0) :
    ∃ e μ₁ μ₂, TopEig A y e μ₁ μ₂ ∧ ∀ w, qf (force A y 0) w ≤ μ₁ * (w ⬝ᵥ w) := by
  have hMs : (force A y 0).IsSymm := force_transpose h.symm y 0
  obtain ⟨e, μ₁, μ₂, he, hle, hM⟩ := exists_eig hMs
  set M := force A y 0 with hMd
  have hf : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [dot_eq] at he; linarith
  set g := perp e with hg
  have hgg : g ⬝ᵥ g = 1 := by rw [dot_eq, hg, perp_zero, perp_one]; linarith
  have heg : e ⬝ᵥ g = 0 := dot_perp e
  have hge : g ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact heg
  have hq : ∀ w, qf M w = μ₁ * (w ⬝ᵥ e) ^ 2 + μ₂ * (w ⬝ᵥ g) ^ 2 := fun w => by
    rw [hM, qf_add_smul, qf_smul, qf_vecMulVec, qf_vecMulVec, dotProduct_comm e, dotProduct_comm g]
  have hb : bf M e g = 0 := by
    have : bf M e g = μ₁ * ((e ⬝ᵥ e) * (e ⬝ᵥ g)) + μ₂ * ((e ⬝ᵥ g) * (g ⬝ᵥ g)) := by
      rw [hM]
      simp only [bf_eq, dot_eq, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    rw [this, heg]; ring
  have hqe : qf M e = μ₁ := by rw [hq, he, heg]; ring
  have hqg : qf M g = μ₂ := by rw [hq, hge, hgg]; ring
  have htrM : ∀ X : Mat 2, X.IsSymm → (M * X).trace = μ₁ * qf X e + μ₂ * qf X g := fun X hX => by
    rw [trace_coord hf hMs hX, ← hg, hqe, hb, hqg]; ring
  have hXpos : 0 < (M * Xh).trace := by
    rw [hMd, trace_force_mul, h.feas, observe_zero]
    simp only [Pi.zero_apply, sub_zero, ← pow_two]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => h.y_ne ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
    ext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h2 i (Finset.mem_univ i))
  have hlt : μ₂ < μ₁ := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 := h.trace_force_N 0
    rw [htrM N h.Nsymm, heq, ← mul_add, ← trace_coord' hf] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right htr
    rw [htrM Xh (posSemidef_symm h.Xpos), heq, h2] at hXpos
    simp at hXpos
  have hpos : 0 < μ₁ := by
    by_contra hcon
    push Not at hcon
    rw [htrM Xh (posSemidef_symm h.Xpos)] at hXpos
    have h1 := mul_nonpos_of_nonpos_of_nonneg hcon (posSemidef_qf h.Xpos e)
    have h2 := mul_nonpos_of_nonpos_of_nonneg (hlt.le.trans hcon) (posSemidef_qf h.Xpos g)
    linarith
  refine ⟨e, μ₁, μ₂, ⟨h.symm, he, ?_, fun w hw => ?_, hlt, hpos⟩, fun w => ?_⟩
  · have h1 : ∀ w, (M *ᵥ e) ⬝ᵥ w = μ₁ * (e ⬝ᵥ w) := fun w => by
      have : (M *ᵥ e) ⬝ᵥ w = μ₁ * ((e ⬝ᵥ e) * (e ⬝ᵥ w)) + μ₂ * ((e ⬝ᵥ g) * (g ⬝ᵥ w)) := by
        rw [hM]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          vecMulVec_apply, smul_eq_mul]
        ring
      rw [this, he, heg]; ring
    have h2 := h1 ![1, 0]
    have h3 := h1 ![0, 1]
    rw [dot_eq, dot_eq] at h2 h3
    simp only [cons_val_zero, cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h2 h3
    ext i
    fin_cases i
    · exact h2
    · exact h3
  · have h1 := hq w
    rw [qf, hw] at h1
    rw [h1, dot_self_coord hf w, hw, ← hg]
    linarith
  · rw [hq, dot_self_coord hf w, ← hg]
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg (w ⬝ᵥ g))
    linarith

/-- The end of the rank one trajectories, in all cases. -/
theorem PlaneData.exists_end (h : PlaneData A y N Xh) (htr : 0 < N.trace) {Z₀ : Mat 2}
    (hZ : Z₀.PosSemidef) (hZy : observe A Z₀ = y) (hne : Z₀ ≠ Xh) {e : Fin 2 → ℝ} {μ₁ μ₂ : ℝ}
    (ht : TopEig A y e μ₁ μ₂) (hray : ∀ w, qf (force A y 0) w ≤ μ₁ * (w ⬝ᵥ w))
    {x : ℝ → Fin 2 → ℝ} (hx : VecTraj A y e x) :
    ∃ z : Fin 2 → ℝ, observe A (vecMulVec z z) = y ∧
      Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 (vecMulVec z z)) ∧
      qf N (perp z) ≠ 0 ∧
      ∀ Z : Mat 2, Z.PosSemidef → observe A Z = y → (vecMulVec z z).trace ≤ Z.trace := by
  by_cases hN : N.PosSemidef
  · obtain ⟨z, hz, hl⟩ := h.semi_limit hN (x := x) hx.ode hx.zero hx.loss_lt
    exact ⟨z, hz, hl, (h.qf_perp_pos hN hz).ne', fun Z hZ hZy => h.trace_le hN hz hZ hZy⟩
  · obtain ⟨u, v, a, b, L, ε, hI⟩ := h.exists_isotropic htr hN
    have hP := h.qf_pos_of_isotropic htr hN hZ hZy hne hI.u_ne hI.Nu
    have hQ := h.qf_pos_of_isotropic htr hN hZ hZy hne hI.v_ne hI.Nv
    exact hI.exists_end h htr.le hP hQ (hI.limit h hP hQ ht hray hx)

/-- A rank one feasible matrix with `N` positive or negative on the orthogonal vector is stable. -/
theorem PlaneData.stable (h : PlaneData A y N Xh) {z : Fin 2 → ℝ}
    (hz : observe A (vecMulVec z z) = y) (hq : qf N (perp z) ≠ 0) :
    StableAt A y (vecMulVec z z) := by
  refine stable_rank_one h.symm hz fun r hr => ?_
  set B := ∑ i, r i • A i with hB
  have hBs : B.IsSymm := by
    rw [IsSymm, hB, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [transpose_smul, (h.symm i).eq]
  obtain ⟨ν, hν⟩ := eq_smul_of_mulVec hBs (h.observe_ne_zero hz) hr
  have h1 : (B * N).trace = 0 := by
    rw [hB, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun h.ker i
    rw [observe, Pi.zero_apply] at this
    rw [smul_mul, trace_smul, this, smul_zero]
  rw [hν, smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, smul_eq_mul] at h1
  have e : perp z ⬝ᵥ (perp z ᵥ* N) = qf N (perp z) := by
    rw [qf, ← mulVec_transpose, h.Nsymm.eq]
  rw [e] at h1
  rw [hν, (mul_eq_zero.1 h1).resolve_right hq, zero_smul]

/-- If the flows come near a stable point along an ultrafilter, the limit is this point. -/
theorem BiasData.eq_of_stable_ultrafilter {A : Fin m → Mat n} {y : Fin m → ℝ} {Xinit : Mat n}
    {X : ℝ → ℝ → Mat n} {Xinf : ℝ → Mat n} {Xhat Z : Mat n} (h : BiasData A y Xinit X Xinf Xhat)
    (hZ : StableAt A y Z) (F : Ultrafilter ℝ) (hF : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (hr : ∀ N ∈ 𝓝 Z, ∀ᶠ α in (F : Filter ℝ), ∃ t, 0 ≤ t ∧ X α t ∈ N) : Xhat = Z := by
  by_contra hne
  obtain ⟨N, ⟨hN, hNc⟩, hNsub⟩ := (closed_nhds_basis Z).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (show Z ∈ ({Xhat}ᶜ : Set (Mat n)) from fun h1 => hne h1.symm))
  obtain ⟨N', hN', hst⟩ := hZ N hN
  have h1 : ∀ᶠ α in (F : Filter ℝ), Xinf α ∈ N := by
    filter_upwards [hr N' hN', hF h.lim, hF self_mem_nhdsWithin] with α ⟨t, ht, htN⟩ hlim hα
    refine hNc.mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with r hrt
    have h2 := hst _ htN (h.psd hα ht) _ ((h.flow α hα).shift ht) (r - t) (by linarith)
    simpa using h2
  exact hNsub (hNc.mem_of_tendsto (h.limHat.mono_left hF) h1) rfl

/-- The main case: a one-dimensional kernel with nonzero trace and two feasible matrices. -/
theorem BiasData.of_plane {Xinit : Mat 2} {X : ℝ → ℝ → Mat 2} {Xinf : ℝ → Mat 2} {Xhat : Mat 2}
    (h : BiasData A y Xinit X Xinf Xhat) (hp : PlaneData A y N Xhat) (htr : 0 < N.trace)
    {Z₀ : Mat 2} (hZ : Z₀.PosSemidef) (hZy : observe A Z₀ = y) (hne : Z₀ ≠ Xhat) :
    Xhat.trace ≤ Z₀.trace := by
  obtain ⟨e, μ₁, μ₂, ht, hray⟩ := hp.exists_topEig htr.ne'
  set F := Ultrafilter.of (𝓝[>] (0 : ℝ)) with hFd
  have hF : (F : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨T, x, hT, hlim, hx⟩ := first_phase ht h.init h.flow F hF
  obtain ⟨z, hz, hxz, hq, hle⟩ := hp.exists_end htr hZ hZy hne ht hray hx
  have hst := hp.stable hz hq
  have heq : Xhat = vecMulVec z z := by
    refine h.eq_of_stable_ultrafilter hst F hF fun N' hN' => ?_
    obtain ⟨s, hs⟩ := (hxz.eventually (eventually_mem_nhds_iff.2 hN')).exists
    filter_upwards [(hlim s).eventually hs, hT.eventually_ge_atTop (-s)] with α h1 h2
    exact ⟨T α + s, by linarith, h1⟩
  rw [heq]
  exact hle Z₀ hZ hZy

/-- Symmetric matrices orthogonal to two independent symmetric matrices are multiples of one. -/
theorem exists_common (hA : ∀ i, (A i).IsSymm) (hN : N.IsSymm) (hN0 : N ≠ 0) {W : Mat 2}
    (hW : W.IsSymm) (kN : observe A N = 0) (kW : observe A W = 0) (hne : ¬ ∃ τ : ℝ, W = τ • N) :
    ∃ (B : Mat 2) (c : Fin m → ℝ), B.IsSymm ∧ ∀ i, A i = c i • B := by
  set n₀ := N 0 0 with hn0
  set n₁ := N 0 1 with hn1
  set n₂ := N 1 1 with hn2
  set w₀ := W 0 0 with hw0
  set w₁ := W 0 1 with hw1
  set w₂ := W 1 1 with hw2
  set k₀ := n₁ * w₂ - n₂ * w₁ with hk0
  set k₁ := n₂ * w₀ - n₀ * w₂ with hk1
  set k₂ := n₀ * w₁ - n₁ * w₀ with hk2
  have hk : 0 < k₀ ^ 2 + k₁ ^ 2 + k₂ ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => hne ?_
    have a0 : k₀ = 0 := by nlinarith [sq_nonneg k₀, sq_nonneg k₁, sq_nonneg k₂]
    have a1 : k₁ = 0 := by nlinarith [sq_nonneg k₀, sq_nonneg k₁, sq_nonneg k₂]
    have a2 : k₂ = 0 := by nlinarith [sq_nonneg k₀, sq_nonneg k₁, sq_nonneg k₂]
    have hn : n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 ≠ 0 := fun h1 => by
      have b0 : n₀ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg n₂]
      have b1 : n₁ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg n₂]
      have b2 : n₂ = 0 := by nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_nonneg n₂]
      apply hN0
      ext i j
      fin_cases i <;> fin_cases j
      · exact b0
      · exact b1
      · exact (symm_entry hN).trans b1
      · exact b2
    set q := n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 with hq
    set t := w₀ * n₀ + w₁ * n₁ + w₂ * n₂ with ht
    have f0 : q * w₀ = t * n₀ := by rw [hq, ht]; linear_combination n₂ * a1 - n₁ * a2
    have f1 : q * w₁ = t * n₁ := by rw [hq, ht]; linear_combination n₀ * a2 - n₂ * a0
    have f2 : q * w₂ = t * n₂ := by rw [hq, ht]; linear_combination n₁ * a0 - n₀ * a1
    refine ⟨t / q, ?_⟩
    have g0 : w₀ = t / q * n₀ := by field_simp; linarith
    have g1 : w₁ = t / q * n₁ := by field_simp; linarith
    have g2 : w₂ = t / q * n₂ := by field_simp; linarith
    ext i j
    fin_cases i <;> fin_cases j
    · exact g0
    · exact g1
    · change W 1 0 = t / q * N 1 0
      rw [symm_entry hW, symm_entry hN]
      exact g1
    · exact g2
  set κ := k₀ ^ 2 + k₁ ^ 2 + k₂ ^ 2 with hκ
  refine ⟨!![k₀, k₁ / 2; k₁ / 2, k₂],
    fun i => (A i 0 0 * k₀ + 2 * A i 0 1 * k₁ + A i 1 1 * k₂) / κ, ?_, fun i => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have e1 := congrFun kN i
    have e2 := congrFun kW i
    rw [observe, trace_mul_eq, Pi.zero_apply, symm_entry hN, symm_entry (hA i)] at e1
    rw [observe, trace_mul_eq, Pi.zero_apply, symm_entry hW, symm_entry (hA i)] at e2
    rw [← hn0, ← hn1, ← hn2] at e1
    rw [← hw0, ← hw1, ← hw2] at e2
    set a₀ := A i 0 0 with ha0
    set a₁ := A i 0 1 with ha1
    set a₂ := A i 1 1 with ha2
    have e1' : a₀ * n₀ + 2 * a₁ * n₁ + a₂ * n₂ = 0 := by linarith
    have e2' : a₀ * w₀ + 2 * a₁ * w₁ + a₂ * w₂ = 0 := by linarith
    -- the product of `a` and `k` vanishes
    have c0 : 2 * a₁ * k₂ - a₂ * k₁ = 0 := by
      rw [hk1, hk2]; linear_combination n₀ * e2' - w₀ * e1'
    have c1 : a₂ * k₀ - a₀ * k₂ = 0 := by
      rw [hk0, hk2]; linear_combination n₁ * e2' - w₁ * e1'
    have c2 : a₀ * k₁ - 2 * a₁ * k₀ = 0 := by
      rw [hk0, hk1]; linear_combination n₂ * e2' - w₂ * e1'
    have d0 : κ * a₀ = (a₀ * k₀ + 2 * a₁ * k₁ + a₂ * k₂) * k₀ := by
      rw [hκ]; linear_combination k₁ * c2 - k₂ * c1
    have d1 : κ * a₁ = (a₀ * k₀ + 2 * a₁ * k₁ + a₂ * k₂) * (k₁ / 2) := by
      rw [hκ]; linear_combination (k₂ * c0 - k₀ * c2) / 2
    have d2 : κ * a₂ = (a₀ * k₀ + 2 * a₁ * k₁ + a₂ * k₂) * k₂ := by
      rw [hκ]; linear_combination k₀ * c1 - k₁ * c0
    have g0 : a₀ = (a₀ * k₀ + 2 * a₁ * k₁ + a₂ * k₂) / κ * k₀ := by
      rw [div_mul_eq_mul_div, eq_div_iff hk.ne']; linarith
    have g1 : a₁ = (a₀ * k₀ + 2 * a₁ * k₁ + a₂ * k₂) / κ * (k₁ / 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hk.ne']; linarith
    have g2 : a₂ = (a₀ * k₀ + 2 * a₁ * k₁ + a₂ * k₂) / κ * k₂ := by
      rw [div_mul_eq_mul_div, eq_div_iff hk.ne']; linarith
    ext j l
    fin_cases j <;> fin_cases l
    · exact g0
    · exact g1
    · exact (symm_entry (hA i)).trans g1
    · exact g2

/-- **The conjecture holds for matrices of size two.** -/
theorem conjecture_two : NuclearConjecture 2 := by
  refine nuclearConjecture_of fun m A y Xinit X Xinf Xhat h => ?_
  by_cases hy : y = 0
  · exact h.of_zero hy
  by_cases hline : ∃ (B : Mat 2) (c : Fin m → ℝ), B.IsSymm ∧ ∀ i, A i = c i • B
  · obtain ⟨B, c, hB, hA⟩ := hline
    exact h.of_line hB hA
  refine h.of_trace fun Z hZ hZy => ?_
  by_contra hcon
  push Not at hcon
  have hXs := posSemidef_symm h.psd_hat
  have hZs := posSemidef_symm hZ
  have hNs : (Xhat - Z).IsSymm := hXs.sub hZs
  have htr : 0 < (Xhat - Z).trace := by rw [trace_sub]; linarith
  have hN0 : Xhat - Z ≠ 0 := fun h0 => by
    rw [h0, trace_zero] at htr
    exact lt_irrefl _ htr
  have hker : observe A (Xhat - Z) = 0 := by rw [observe_diff, h.fit, hZy, sub_self]
  have hp : PlaneData A y (Xhat - Z) Xhat :=
    { symm := h.symm
      Nsymm := hNs
      N_ne := hN0
      ker := hker
      ker' := fun W hW hWk => by
        by_contra hne
        exact hline (exists_common h.symm hNs hN0 hW hker hWk hne)
      Xpos := h.psd_hat
      feas := h.fit
      y_ne := hy }
  have := h.of_plane hp htr hZ hZy fun h0 => by
    rw [h0, sub_self] at hN0
    exact hN0 rfl
  linarith

end NuclearBiasDimension
