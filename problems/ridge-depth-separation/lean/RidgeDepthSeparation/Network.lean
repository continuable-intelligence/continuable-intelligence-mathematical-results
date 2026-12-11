import RidgeDepthSeparation.Statement

set_option autoImplicit false

/-!
# ReLU networks of depth two and three in coordinates
-/

namespace RidgeDepthSeparation

open MeasureTheory

/-- An affine functional on `ℝ^d` is `x ↦ ⟨w, x⟩ + b`. -/
theorem affine_functional {d : ℕ} (L : Space d →ᵃ[ℝ] ℝ) :
    ∃ (w : Space d) (b : ℝ), ∀ x, L x = inner ℝ w x + b := by
  refine ⟨(InnerProductSpace.toDual ℝ (Space d)).symm L.linear.toContinuousLinearMap, L 0, ?_⟩
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  have h := congrFun (AffineMap.decomp L) x
  simpa using h

/-- The affine functional `x ↦ ⟨w, x⟩ + b`. -/
noncomputable def functional {d : ℕ} (w : Space d) (b : ℝ) : Space d →ᵃ[ℝ] ℝ :=
  (innerSL ℝ w).toLinearMap.toAffineMap + AffineMap.const ℝ (Space d) b

@[simp] theorem functional_apply {d : ℕ} (w : Space d) (b : ℝ) (x : Space d) :
    functional w b x = inner ℝ w x + b := by
  simp [functional]

/-- The affine map with the given coordinate functionals. -/
def affinePi {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (L : Fin n → E →ᵃ[ℝ] ℝ) :
    E →ᵃ[ℝ] (Fin n → ℝ) :=
  AffineMap.pi L

@[simp] theorem affinePi_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (L : Fin n → E →ᵃ[ℝ] ℝ) (x : E) (i : Fin n) : affinePi L x i = L i x := rfl

/-- The affine functional `z ↦ ∑ v_j z_j + c` on `ℝ^n`. -/
def weighted {n : ℕ} (v : Fin n → ℝ) (c : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (Fintype.linearCombination ℝ v).toAffineMap + AffineMap.const ℝ (Fin n → ℝ) c

@[simp] theorem weighted_apply {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) :
    weighted v c z = ∑ j, v j * z j + c := by
  simp [weighted, Fintype.linearCombination_apply, mul_comm]

/-- An affine functional on `ℝ^n` is `z ↦ ∑ v_j z_j + c`. -/
theorem weighted_surjective {n : ℕ} (L : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ (v : Fin n → ℝ) (c : ℝ), ∀ z, L z = ∑ j, v j * z j + c := by
  refine ⟨fun j => L.linear (Pi.single j 1), L 0, fun z => ?_⟩
  have h := congrFun (AffineMap.decomp L) z
  have h' : L z = L.linear z + L 0 := by simpa using h
  rw [h', LinearMap.pi_apply_eq_sum_univ L.linear z]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  ext i
  simp [Pi.single_apply, eq_comm]

/-- A network of depth two and width at most `n` is a sum of at most `n` ReLU neurons and a
constant, and conversely. -/
theorem isDepthTwo_iff {d n : ℕ} (N : Space d → ℝ) :
    IsDepthTwo n N ↔ ∃ n₁ ≤ n, ∃ (w : Fin n₁ → Space d) (b v : Fin n₁ → ℝ) (c : ℝ),
      ∀ x, N x = ∑ j, v j * max 0 (inner ℝ (w j) x + b j) + c := by
  constructor
  · rintro ⟨n₁, hn, A₁, A₂, h⟩
    choose w b hwb using fun j => affine_functional ((AffineMap.proj j).comp A₁)
    obtain ⟨v, c, hvc⟩ := weighted_surjective A₂
    refine ⟨n₁, hn, w, b, v, c, fun x => ?_⟩
    rw [h, hvc]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hwb]
    rfl
  · rintro ⟨n₁, hn, w, b, v, c, h⟩
    refine ⟨n₁, hn, affinePi fun j => functional (w j) (b j), weighted v c, fun x => ?_⟩
    simp [h, relu]

/-- A network of depth three in coordinates. -/
theorem isDepthThree_iff {d n : ℕ} (N : Space d → ℝ) :
    IsDepthThree n N ↔ ∃ n₁ ≤ n, ∃ n₂ ≤ n, ∃ (w : Fin n₁ → Space d) (b : Fin n₁ → ℝ)
      (W : Fin n₂ → Fin n₁ → ℝ) (a v : Fin n₂ → ℝ) (c : ℝ),
      ∀ x, N x = ∑ k, v k *
        max 0 (∑ j, W k j * max 0 (inner ℝ (w j) x + b j) + a k) + c := by
  constructor
  · rintro ⟨n₁, hn, n₂, hn', A₁, A₂, A₃, h⟩
    choose w b hwb using fun j => affine_functional ((AffineMap.proj j).comp A₁)
    choose W a hWa using fun k => weighted_surjective ((AffineMap.proj k).comp A₂)
    obtain ⟨v, c, hvc⟩ := weighted_surjective A₃
    refine ⟨n₁, hn, n₂, hn', w, b, W, a, v, c, fun x => ?_⟩
    rw [h, hvc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ j, max 0 (inner ℝ (w j) x + b j) = relu (A₁ x) j := fun j => by
      rw [← hwb]; rfl
    simp only [h1]
    rw [← hWa]
    rfl
  · rintro ⟨n₁, hn, n₂, hn', w, b, W, a, v, c, h⟩
    refine ⟨n₁, hn, n₂, hn', affinePi fun j => functional (w j) (b j),
      affinePi fun k => weighted (W k) (a k), weighted v c, fun x => ?_⟩
    simp [h, relu]

theorem IsDepthTwo.mono {d n n' : ℕ} {N : Space d → ℝ} (h : IsDepthTwo n N) (hn : n ≤ n') :
    IsDepthTwo n' N := by
  obtain ⟨n₁, h₁, rest⟩ := h
  exact ⟨n₁, h₁.trans hn, rest⟩

theorem IsDepthThree.mono {d n n' : ℕ} {N : Space d → ℝ} (h : IsDepthThree n N)
    (hn : n ≤ n') : IsDepthThree n' N := by
  obtain ⟨n₁, h₁, n₂, h₂, rest⟩ := h
  exact ⟨n₁, h₁.trans hn, n₂, h₂.trans hn, rest⟩

/-- Rescaling the input keeps depth and width. -/
theorem IsDepthThree.comp_smul {d n : ℕ} {N : Space d → ℝ} (h : IsDepthThree n N) (s : ℝ) :
    IsDepthThree n fun x => N (s • x) := by
  rw [isDepthThree_iff] at h ⊢
  obtain ⟨n₁, h₁, n₂, h₂, w, b, W, a, v, c, h⟩ := h
  refine ⟨n₁, h₁, n₂, h₂, fun j => s • w j, b, W, a, v, c, fun x => ?_⟩
  simp [h, real_inner_smul_left, real_inner_smul_right]

theorem IsDepthTwo.continuous {d n : ℕ} {N : Space d → ℝ} (h : IsDepthTwo n N) :
    Continuous N := by
  rw [isDepthTwo_iff] at h
  obtain ⟨n₁, -, w, b, v, c, h⟩ := h
  rw [funext h]
  fun_prop

theorem IsDepthThree.continuous {d n : ℕ} {N : Space d → ℝ} (h : IsDepthThree n N) :
    Continuous N := by
  rw [isDepthThree_iff] at h
  obtain ⟨n₁, -, n₂, -, w, b, W, a, v, c, h⟩ := h
  rw [funext h]
  fun_prop

/-- A network of depth two and positive width is a sum of ridge functions with continuous
profiles, as many as the width: the constant of the output layer is absorbed. -/
theorem IsDepthTwo.exists_ridge {d n : ℕ} {N : Space d → ℝ} (h : IsDepthTwo n N)
    (hn : 1 ≤ n) : ∃ r ≤ n, ∃ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, Continuous (g j)) ∧ ∀ x, N x = ∑ j, g j (inner ℝ (w j) x) := by
  rw [isDepthTwo_iff] at h
  obtain ⟨n₁, h₁, w, b, v, c, h⟩ := h
  rcases Nat.eq_zero_or_pos n₁ with rfl | hpos
  · exact ⟨1, hn, 0, fun _ _ => c, fun _ => continuous_const, fun x => by simp [h]⟩
  · refine ⟨n₁, h₁, w, fun j t => v j * max 0 (t + b j) + c / n₁, fun j => by fun_prop,
      fun x => ?_⟩
    have : (n₁ : ℝ) ≠ 0 := by positivity
    rw [h, Finset.sum_add_distrib]
    simp
    field_simp

/-- Every ReLU neuron profile comes from a network: a single neuron has depth two, width one. -/
theorem isDepthTwo_neuron {d : ℕ} (w : Space d) (b : ℝ) :
    IsDepthTwo 1 fun x : Space d => max 0 (inner ℝ w x + b) := by
  rw [isDepthTwo_iff]
  exact ⟨1, le_rfl, fun _ => w, fun _ => b, fun _ => 1, 0, fun x => by simp⟩

end RidgeDepthSeparation
