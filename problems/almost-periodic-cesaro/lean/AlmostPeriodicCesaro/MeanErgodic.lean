import AlmostPeriodicCesaro.Statement

set_option autoImplicit false

/-!
# Mean ergodic theorem for power bounded operators on reflexive spaces
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology Finset

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The Cesàro means of the powers of an operator. -/
noncomputable def powerMean (M : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  (n : 𝕜)⁻¹ • ∑ j ∈ range n, M ^ j

theorem powerMean_apply (M : X →L[𝕜] X) (n : ℕ) (x : X) :
    powerMean M n x = (n : 𝕜)⁻¹ • ∑ j ∈ range n, (M ^ j) x := by
  simp [powerMean]

theorem norm_powerMean_le {M : X →L[𝕜] X} {K : ℝ} (hK : ∀ n : ℕ, ‖M ^ n‖ ≤ K) (n : ℕ) :
    ‖powerMean M n‖ ≤ K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [powerMean, norm_smul, norm_inv, RCLike.norm_natCast]
  have h : ‖∑ j ∈ range n, M ^ j‖ ≤ n * K := by
    refine (norm_sum_le_of_le _ fun j _ => hK j).trans ?_
    simp
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simpa using hK0
  · have hn : (0 : ℝ) < n := by exact_mod_cast h0
    rw [inv_mul_le_iff₀ hn]
    exact h

theorem powerMean_fixed {M : X →L[𝕜] X} {z : X} (hz : M z = z) {n : ℕ} (hn : 0 < n) :
    powerMean M n z = z := by
  have h : ∀ j : ℕ, (M ^ j) z = z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_apply_eq_comp, hz, ih]
  have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast hn.ne'
  rw [powerMean_apply, sum_congr rfl fun j _ => h j, sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hn', one_smul]

theorem powerMean_sub (M : X →L[𝕜] X) (n : ℕ) (y : X) :
    powerMean M n (M y - y) = (n : 𝕜)⁻¹ • ((M ^ n) y - y) := by
  rw [powerMean_apply]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, map_sub, ← mul_apply_eq_comp, ← pow_succ]
    abel

theorem tendsto_powerMean_sub {M : X →L[𝕜] X} {K : ℝ} (hK : ∀ n : ℕ, ‖M ^ n‖ ≤ K) (y : X) :
    Tendsto (fun n : ℕ => powerMean M n (M y - y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (K * ‖y‖ + ‖y‖)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (K * ‖y‖ + ‖y‖)
  refine squeeze_zero_norm (fun n => ?_) h1
  rw [powerMean_sub, norm_smul, norm_inv, RCLike.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_sub_le _ _).trans (add_le_add ((M ^ n).le_of_opNorm_le (hK n) y) le_rfl)

theorem tendsto_powerMean_of_mem_closure {M : X →L[𝕜] X} {K : ℝ} (hK : ∀ n : ℕ, ‖M ^ n‖ ≤ K)
    {v : X} (hv : v ∈ closure (Set.range fun y => M y - y)) :
    Tendsto (fun n : ℕ => powerMean M n v) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hv (ε / (2 * (K + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_powerMean_sub hK y) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 : ‖powerMean M n (v - (M y - y))‖ ≤ K * ‖v - (M y - y)‖ :=
    (powerMean M n).le_of_opNorm_le (norm_powerMean_le hK n) _
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hy
  have e : powerMean M n v = powerMean M n (v - (M y - y)) + powerMean M n (M y - y) := by
    rw [← map_add, sub_add_cancel]
  rw [e]
  have h3 := norm_add_le (powerMean M n (v - (M y - y))) (powerMean M n (M y - y))
  nlinarith [norm_nonneg (v - (M y - y))]

/-- A vector outside the closure of `range (M - 1)` is detected by an invariant functional. -/
theorem mem_closure_of_forall {M : X →L[𝕜] X} {v : X}
    (h : ∀ f : StrongDual 𝕜 X, (∀ y, f (M y) = f y) → f v = 0) :
    v ∈ closure (Set.range fun y => M y - y) := by
  set S : Submodule 𝕜 X := (LinearMap.range ((M - 1 : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure
    with hS
  have hSc : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure _
  have hcoe : (S : Set X) = closure (Set.range fun y => M y - y) := by
    rw [hS, Submodule.topologicalClosure_coe]
    rfl
  rw [← hcoe, SetLike.mem_coe]
  by_contra hv
  have hne : S.mkQ v ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hv
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  refine hg (h (g.comp S.mkQL) fun y => ?_)
  have hy : M y - y ∈ S := by
    rw [← SetLike.mem_coe, hcoe]
    exact subset_closure ⟨y, rfl⟩
  have h1 : S.mkQ (M y - y) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  have h2 : g (S.mkQ (M y - y)) = 0 := by rw [h1, map_zero]
  rw [map_sub, map_sub, sub_eq_zero] at h2
  exact h2

/-- Mean ergodic theorem (Lorch, Yosida): on a reflexive space every vector is the sum of a fixed
point of the power bounded operator `M` and a vector of the closure of `range (M - 1)`. -/
theorem exists_fixed {M : X →L[𝕜] X} {K : ℝ} (hX : IsReflexive 𝕜 X) (hK : ∀ n : ℕ, ‖M ^ n‖ ≤ K)
    (x : X) : ∃ z : X, M z = z ∧ x - z ∈ closure (Set.range fun y => M y - y) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFle : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hbd : ∀ (f : StrongDual 𝕜 X) (n : ℕ),
      f (powerMean M n x) ∈ Metric.closedBall (0 : 𝕜) (‖f‖ * (K * ‖x‖)) := by
    intro f n
    rw [mem_closedBall_zero_iff]
    refine (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (powerMean M n).le_of_opNorm_le (norm_powerMean_le hK n) x
  have hlim : ∀ f : StrongDual 𝕜 X, ∃ l ∈ Metric.closedBall (0 : 𝕜) (‖f‖ * (K * ‖x‖)),
      Tendsto (fun n => f (powerMean M n x)) F (𝓝 l) := by
    intro f
    exact (isCompact_closedBall (0 : 𝕜) _).ultrafilter_le_nhds'
      (F.map fun n => f (powerMean M n x)) (mem_map.2 (Filter.Eventually.of_forall (hbd f)))
  choose φ hφ1 hφ using hlim
  let Φ : StrongDual 𝕜 X →L[𝕜] 𝕜 := LinearMap.mkContinuous
    { toFun := φ
      map_add' := fun f g => tendsto_nhds_unique (hφ (f + g)) ((hφ f).add (hφ g))
      map_smul' := fun c f => tendsto_nhds_unique (hφ (c • f)) ((hφ f).const_smul c) }
    (K * ‖x‖) fun f => by
      have := hφ1 f
      rw [mem_closedBall_zero_iff] at this
      rw [mul_comm]
      exact this
  obtain ⟨z, hz⟩ := hX Φ
  have hzf : ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (powerMean M n x)) F (𝓝 (f z)) := by
    intro f
    have : f z = φ f := by
      rw [← NormedSpace.dual_def 𝕜 X z f, hz]
      rfl
    rw [this]
    exact hφ f
  have hcomm : ∀ n, powerMean M n (M x - x) = M (powerMean M n x) - powerMean M n x := by
    intro n
    rw [map_sub]
    congr 1
    rw [powerMean_apply, powerMean_apply, map_smul, map_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
  have hsub := (tendsto_powerMean_sub hK x).mono_left hFle
  refine ⟨z, ?_, mem_closure_of_forall fun f hf => ?_⟩
  · rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
    apply hf
    have h1 := ((hzf (f.comp M)).sub (hzf f))
    have h2 : Tendsto (fun n => f (powerMean M n (M x - x))) F (𝓝 0) := by
      have := (f.continuous.tendsto 0).comp hsub
      rwa [map_zero] at this
    have h3 := tendsto_nhds_unique h1 (h2.congr fun n => by rw [hcomm, map_sub]; rfl)
    rw [map_sub]
    exact h3
  · have hpow : ∀ (j : ℕ) (y : X), f ((M ^ j) y) = f y := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => intro y; rw [pow_succ', mul_apply_eq_comp, hf, ih]
    have h1 : Tendsto (fun n => f (powerMean M n x)) F (𝓝 (f x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hFle (eventually_gt_atTop 0)] with n hn
      have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hn)
      rw [powerMean_apply, map_smul, map_sum, sum_congr rfl fun j _ => hpow j x, sum_const,
        card_range, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hn']
    rw [map_sub, tendsto_nhds_unique h1 (hzf f), sub_self]

theorem tendsto_powerMean {M : X →L[𝕜] X} {K : ℝ} (hK : ∀ n : ℕ, ‖M ^ n‖ ≤ K) {x z : X}
    (hz : M z = z) (hx : x - z ∈ closure (Set.range fun y => M y - y)) :
    Tendsto (fun n : ℕ => powerMean M n x) atTop (𝓝 z) := by
  have h1 := (tendsto_powerMean_of_mem_closure hK hx).add_const z
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [map_sub, powerMean_fixed hz hn, sub_add_cancel]

end AlmostPeriodicCesaro
