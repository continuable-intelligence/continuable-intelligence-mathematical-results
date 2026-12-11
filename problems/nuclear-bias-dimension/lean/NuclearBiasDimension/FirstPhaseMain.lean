import NuclearBiasDimension.FirstPhase
import NuclearBiasDimension.StabilityRank
import NuclearBiasDimension.TrivialCases

set_option autoImplicit false

/-!
# The first phase: the statement used by the two dimensions

The flows from small multiples of a positive definite matrix come near every set that contains a
point of every trajectory `x xᵀ` that leaves the origin in the direction `e`.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ} {A : Fin m → Mat n} {y : Fin m → ℝ} {e : Fin n → ℝ} {μ₁ μ₂ : ℝ}

/-- A vector trajectory on the whole line that leaves the origin in the direction `e`. -/
structure VecTraj (A : Fin m → Mat n) (y : Fin m → ℝ) (e : Fin n → ℝ) (x : ℝ → Fin n → ℝ) :
    Prop where
  ode : ∀ s, HasDerivAt x (force A y (vecMulVec (x s) (x s)) *ᵥ x s) s
  pos : ∀ s ≤ 0, 0 < x s ⬝ᵥ e
  zero : Tendsto x atBot (𝓝 0)
  dir : Tendsto (fun s => (x s ⬝ᵥ e)⁻¹ • x s) atBot (𝓝 e)
  loss_lt : ∀ s, loss A y (vecMulVec (x s) (x s)) < loss A y 0

/-- **The first phase.** Along every ultrafilter `α → 0+` the shifted flows converge to `x xᵀ`,
where `x` is a trajectory that leaves the origin in the direction `e`. -/
theorem first_phase (h : TopEig A y e μ₁ μ₂) {Xinit : Mat n} (hX0 : Xinit.PosDef)
    {X : ℝ → ℝ → Mat n} (hX : ∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)) (F : Ultrafilter ℝ)
    (hF : (F : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ (T : ℝ → ℝ) (x : ℝ → Fin n → ℝ), Tendsto T F atTop ∧
      (∀ s, Tendsto (fun α => X α (T α + s)) F (𝓝 (vecMulVec (x s) (x s)))) ∧
      VecTraj A y e x := by
  obtain ⟨T, V, K, δ, D, hT, hlim, hV, hD⟩ := h.exists_leaves hX0 hX F hF
  obtain ⟨x, hx, h1, h2, h3, h4, h5⟩ := hV.exists_vec h hD
  refine ⟨T, x, hT, fun s => ?_, ⟨h1, h2, h3, h4, h5⟩⟩
  rw [← hx]
  exact hlim s

/-- The flows from small multiples of `Xinit` reach every set that is a neighbourhood of a point of
every trajectory that leaves the origin. `P` is a closed set that contains the flows. -/
theorem first_phase_reaches (h : TopEig A y e μ₁ μ₂) {Xinit : Mat n} (hX0 : Xinit.PosDef)
    {X : ℝ → ℝ → Mat n} (hX : ∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)) {P : Set (Mat n)}
    (hP : IsClosed P) (hXP : ∀ α : ℝ, 0 < α → ∀ t, 0 ≤ t → X α t ∈ P) {N : Set (Mat n)}
    (hN : ∀ x, VecTraj A y e x → (∀ s, vecMulVec (x s) (x s) ∈ P) →
      ∃ s, N ∈ 𝓝 (vecMulVec (x s) (x s))) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ t, 0 ≤ t ∧ X α t ∈ N := by
  by_contra hcon
  have hne : NeBot (𝓝[>] (0 : ℝ) ⊓ 𝓟 {α | ¬ ∃ t, 0 ≤ t ∧ X α t ∈ N}) :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hcon)
  set F := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ 𝓟 {α | ¬ ∃ t, 0 ≤ t ∧ X α t ∈ N})
  have hF : (F : Filter ℝ) ≤ 𝓝[>] 0 ⊓ 𝓟 {α | ¬ ∃ t, 0 ≤ t ∧ X α t ∈ N} := Ultrafilter.of_le _
  have hF1 : (F : Filter ℝ) ≤ 𝓝[>] 0 := hF.trans inf_le_left
  have hF2 : ∀ᶠ α in (F : Filter ℝ), ¬ ∃ t, 0 ≤ t ∧ X α t ∈ N :=
    le_principal_iff.1 (hF.trans inf_le_right)
  obtain ⟨T, x, hT, hlim, hx⟩ := first_phase h hX0 hX F hF1
  have hpos : ∀ s, ∀ᶠ α in (F : Filter ℝ), 0 ≤ T α + s := fun s => by
    filter_upwards [hT.eventually_ge_atTop (-s)] with α hα
    linarith
  have hαpos : ∀ᶠ α in (F : Filter ℝ), 0 < α := hF1 self_mem_nhdsWithin
  obtain ⟨s, hs⟩ := hN x hx fun s => hP.mem_of_tendsto (hlim s) <| by
    filter_upwards [hpos s, hαpos] with α h1 h2
    exact hXP α h2 _ h1
  obtain ⟨α, h1, h2, h3⟩ := (hF2.and ((hpos s).and ((hlim s).eventually hs))).exists
  exact h1 ⟨_, h2, h3⟩

/-- The Gram matrix of a vector trajectory is a flow. -/
theorem VecTraj.isFlow (hA : ∀ i, (A i).IsSymm) {x : ℝ → Fin n → ℝ} (hx : VecTraj A y e x)
    (s : ℝ) : IsFlow A y (vecMulVec (x s) (x s))
      fun t => vecMulVec (x (s + t)) (x (s + t)) := by
  refine ⟨by simp, fun t _ i j => ?_⟩
  have h1 := hasDerivAt_pi.1 ((hx.ode (s + t)).comp_const_add s t)
  refine ((h1 i).mul (h1 j)).hasDerivWithinAt.congr_deriv ?_
  simp only [Matrix.add_apply, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply,
    ← mulVec_transpose, force_transpose hA]

/-- If the flows come near a stable point, the limit is this point. -/
theorem BiasData.eq_of_stable {Xinit : Mat n} {X : ℝ → ℝ → Mat n} {Xinf : ℝ → Mat n}
    {Xhat Z : Mat n} (h : BiasData A y Xinit X Xinf Xhat) (hZ : StableAt A y Z)
    (hr : ∀ N ∈ 𝓝 Z, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ t, 0 ≤ t ∧ X α t ∈ N) : Xhat = Z := by
  by_contra hne
  obtain ⟨N, ⟨hN, hNc⟩, hNsub⟩ := (closed_nhds_basis Z).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (show Z ∈ ({Xhat}ᶜ : Set (Mat n)) from fun h1 => hne h1.symm))
  obtain ⟨N', hN', hst⟩ := hZ N hN
  have h1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), Xinf α ∈ N := by
    filter_upwards [hr N' hN', h.lim, self_mem_nhdsWithin] with α ⟨t, ht, htN⟩ hlim hα
    refine hNc.mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with r hrt
    have h2 := hst _ htN (h.psd hα ht) _ ((h.flow α hα).shift ht) (r - t) (by linarith)
    simpa using h2
  exact hNsub (hNc.mem_of_tendsto h.limHat h1) rfl

end NuclearBiasDimension
