import CrossRank.Axes

/-! # Vector polynomials of one variable -/

set_option autoImplicit false

namespace CrossRank

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ}

/-- The coefficient of the monomial `1` of a vector polynomial of degree less than `k`. -/
noncomputable def head (f : Fin k × Fin q → ℂ) (p : Fin q) : ℂ :=
  ∑ j : Fin k, if j.1 = 0 then f (j, p) else 0

theorem sum_head {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Fin k × Fin q → ℂ) (g : Fin q → V) :
    ∑ j : Fin k, ∑ p, f (j, p) • (if j.1 = 0 then g p else 0) = ∑ p, head f p • g p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [head, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The linear map `f ↦ ∑ f(0, p) g_p`. -/
noncomputable def headMap {V : Type*} [AddCommGroup V] [Module ℂ V] (g : Fin q → V) :
    (Fin k × Fin q → ℂ) →ₗ[ℂ] V where
  toFun f := ∑ p, head f p • g p
  map_add' f f' := by
    simp only [← sum_head, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [← sum_head, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem headMap_coe {R : Submodule ℂ E} (F : R →ₗ[ℂ] R) (ρ : Fin q → R) (f : Fin k × Fin q → ℂ) :
    ∑ p, head f p • (F (ρ p) : E) = (F (headMap ρ f) : E) := by
  change _ = ((F (∑ p, head f p • ρ p) : R) : E)
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, Submodule.coe_smul]

/-- The columns of `1, x, …, x^k`. -/
def lineCol (c : Fin q → E) (X : Fin k → Fin q → E) : ℕ → Fin q → E
  | 0, p => c p
  | i + 1, p => if hi : i < k then X ⟨i, hi⟩ p else 0

omit [InnerProductSpace ℂ E] in
theorem lineCol_succ (c : Fin q → E) (X : Fin k → Fin q → E) {i : ℕ} (hi : i < k) (p : Fin q) :
    lineCol c X (i + 1) p = X ⟨i, hi⟩ p := dif_pos hi

/-- The combination of the columns of `1, x, …, x^(k-1)`. -/
def lineSum (c : Fin q → E) (X : Fin k → Fin q → E) (f : Fin k × Fin q → ℂ) : E :=
  ∑ j : Fin k, ∑ p, f (j, p) • lineCol c X j.1 p

/-- The combination of the columns of `x, …, x^k`. -/
noncomputable def high (X : Fin k → Fin q → E) : (Fin k × Fin q → ℂ) →ₗ[ℂ] E :=
  Fintype.linearCombination ℂ fun s : Fin k × Fin q => X s.1 s.2

theorem high_apply (X : Fin k → Fin q → E) (f : Fin k × Fin q → ℂ) :
    high X f = ∑ j : Fin k, ∑ p, f (j, p) • X j p := by
  rw [high, Fintype.linearCombination_apply, Fintype.sum_prod_type]

theorem range_high (X : Fin k → Fin q → E) : LinearMap.range (high X) = axis X :=
  Fintype.range_linearCombination ℂ _

theorem lineSum_add (u v : Fin q → E) (X : Fin k → Fin q → E) (f : Fin k × Fin q → ℂ) :
    lineSum (fun p => u p + v p) X f = lineSum u X f + ∑ p, head f p • v p := by
  rw [← sum_head, lineSum, lineSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← smul_add]
  congr 1
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => rfl
  | succ j =>
    rw [if_neg (by simp), add_zero]
    rfl

theorem inner_lineSum {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {u : Fin q → E}
    {X : Fin k → Fin q → E} (hu : ∀ j p r, inner ℂ (X j p) (u r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (f : Fin k × Fin q → ℂ) (i : Fin k) (r : Fin q) :
    inner ℂ (X i r) (lineSum u X f) = (shifted k a *ᵥ f) (i, r) := by
  rw [lineSum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  have h : inner ℂ (X i r) (lineCol u X j.1 p) = a (i.1 + j.1 + 1) r p := by
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => exact hu i r p
    | succ j =>
      rw [lineCol_succ u X (by omega), hX]
      exact congrArg (fun n => a n r p) (show i.1 + 1 + (j + 1) = i.1 + (j + 1) + 1 by omega)
  rw [h, mul_comm]
  rfl

theorem inner_high {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {X : Fin k → Fin q → E}
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (f : Fin k × Fin q → ℂ) (i : Fin k) (r : Fin q) :
    inner ℂ (X i r) (high X f) = (core k a *ᵥ f) (i, r) := by
  rw [high, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct]
  simp only [inner_sum, inner_smul_right, hX]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem eq_zero_of_mem_axis {X : Fin k → Fin q → E} {x : E} (hx : x ∈ axis X)
    (h : ∀ i r, inner ℂ (X i r) x = 0) : x = 0 := by
  have h1 : axis X ≤ (Submodule.span ℂ {x})ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨i, r⟩, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h i r)
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hx))

theorem core_mulVec_eq_zero {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {X : Fin k → Fin q → E}
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (f : Fin k × Fin q → ℂ) : core k a *ᵥ f = 0 ↔ high X f = 0 := by
  constructor
  · intro h
    refine eq_zero_of_mem_axis (X := X) (by rw [← range_high]; exact ⟨f, rfl⟩) fun i r => ?_
    rw [inner_high hX, h]
    rfl
  · intro h
    funext ⟨i, r⟩
    rw [← inner_high hX, h, inner_zero_right]
    rfl

theorem rank_core {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {X : Fin k → Fin q → E}
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r) :
    (core k a).rank = finrank ℂ (axis X) := by
  have h1 := (core k a).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (high X).finrank_range_add_finrank_ker
  have h3 : LinearMap.ker (core k a).mulVecLin = LinearMap.ker (high X) := by
    ext f
    exact core_mulVec_eq_zero hX f
  rw [range_high] at h2
  rw [h3] at h1
  change (core k a).rank + _ = _ at h1
  omega

variable [FiniteDimensional ℂ E]

theorem lineSum_along_mem (c : Fin q → E) (X : Fin k → Fin q → E) (f : Fin k × Fin q → ℂ) :
    lineSum (along c X) X f ∈ axis X := by
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => exact along_mem c X p
  | succ j =>
    rw [lineCol_succ _ _ (by omega)]
    exact mem_axis X _ p

theorem inner_along_right {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {c : Fin q → E}
    {X : Fin k → Fin q → E} (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (j : Fin k) (p r : Fin q) : inner ℂ (X j p) (along c X r) = a (j.1 + 1) p r := by
  have := inner_along c X r (mem_axis X j p)
  rw [inner_sub_right, sub_eq_zero] at this
  rw [← this, hc']

theorem lineSum_along {a : ℕ → Matrix (Fin q) (Fin q) ℂ} {c : Fin q → E}
    {X : Fin k → Fin q → E} (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    {f : Fin k × Fin q → ℂ} (hf : shifted k a *ᵥ f = 0) : lineSum (along c X) X f = 0 := by
  refine eq_zero_of_mem_axis (lineSum_along_mem c X f) fun i r => ?_
  rw [inner_lineSum (inner_along_right hc') hX, hf]
  rfl

/-- **One axis, with ranks.** -/
theorem exists_axis_rank (c : Fin q → E) (X : Fin k → Fin q → E) (R : Submodule ℂ E)
    (hRX : ∀ x ∈ axis X, ∀ y ∈ R, inner ℂ x y = 0) (ρ : Fin q → R)
    (a : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hc : ∀ j p r, inner ℂ (c p) (X j r) = a (j.1 + 1) p r)
    (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (S : R →ₗ[ℂ] R)
    (hS : ∀ f : Fin k × Fin q → ℂ, shifted k a *ᵥ f = 0 → S (headMap ρ f) = 0 → high X f = 0) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ l, (A l).PosSemidef) ∧
        (∑ l, (A l).rank ≤ finrank ℂ (axis X) + finrank ℂ (LinearMap.range S)) ∧
        (∀ p r, (∑ l, A l) p r = inner ℂ (along c X p) (along c X r) +
          inner ℂ (S (ρ p)) (S (ρ r))) ∧
        ∀ j, 1 ≤ j → j ≤ 2 * k → ∑ l, ((t l : ℂ) ^ j) • A l = a j := by
  classical
  let U : Submodule ℂ E := axis X ⊔ (LinearMap.range S).map R.subtype
  have hSU : ∀ p, (S (ρ p) : E) ∈ U := fun p =>
    Submodule.mem_sup_right ⟨S (ρ p), ⟨ρ p, rfl⟩, rfl⟩
  have hXU : ∀ x ∈ axis X, x ∈ U := fun x hx => Submodule.mem_sup_left hx
  let c' : Fin q → E := fun p => along c X p + S (ρ p)
  let Y : ℕ → Fin q → E := lineCol c' X
  have hYU : ∀ i p, Y i p ∈ U := by
    intro i p
    cases i with
    | zero => exact Submodule.add_mem _ (hXU _ (along_mem c X p)) (hSU p)
    | succ i =>
      change (if hi : i < k then X ⟨i, hi⟩ p else 0) ∈ U
      split_ifs
      · exact hXU _ (mem_axis X _ p)
      · exact U.zero_mem
  have hYX : ∀ (i : ℕ) (hi : i < k) p, Y (i + 1) p = X ⟨i, hi⟩ p := fun i hi p => dif_pos hi
  have hRX' : ∀ x ∈ axis X, ∀ y ∈ R, inner ℂ y x = 0 := fun x hx y hy => by
    rw [← inner_conj_symm, hRX x hx y hy, map_zero]
  let A₀ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun p r => inner ℂ (Y 0 p) (Y 0 r)
  have hA₀ : ∀ p r, A₀ p r = inner ℂ (along c X p) (along c X r) +
      inner ℂ (S (ρ p)) (S (ρ r)) := by
    intro p r
    change inner ℂ (along c X p + (S (ρ p) : E)) (along c X r + (S (ρ r) : E)) = _
    rw [inner_add_left, inner_add_right, inner_add_right,
      hRX _ (along_mem c X p) _ (S (ρ r)).2, hRX' _ (along_mem c X r) _ (S (ρ p)).2,
      Submodule.coe_inner]
    ring
  let H : ℕ → Matrix (Fin q) (Fin q) ℂ := fun j => if j = 0 then A₀ else a j
  have hzero : ∀ j p r, inner ℂ (X j p) (c' r) = a (j.1 + 1) p r := by
    intro j p r
    change inner ℂ (X j p) (along c X r + (S (ρ r) : E)) = _
    rw [inner_add_right, hRX _ (mem_axis X j p) _ (S (ρ r)).2, add_zero, inner_along_right hc']
  have hzero' : ∀ j p r, inner ℂ (c' p) (X j r) = a (j.1 + 1) p r := by
    intro j p r
    rw [← inner_conj_symm, hzero, ← hc', inner_conj_symm, hc]
  have hH : ∀ i j, i ≤ k → j ≤ k → ∀ p r, inner ℂ (Y i p) (Y j r) = H (i + j) p r := by
    intro i j hi hj p r
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [hYX j (by omega), zero_add]
        exact hzero' _ _ _
    | succ i =>
      cases j with
      | zero =>
        rw [hYX i (by omega)]
        exact hzero _ _ _
      | succ j =>
        rw [hYX i (by omega), hYX j (by omega), hX]
        rfl
  have hker : ∀ f : Fin k × Fin q → ℂ, lineSum c' X f = 0 → high X f = 0 := by
    intro f hf
    have h1 : shifted k a *ᵥ f = 0 := by
      funext ⟨i, r⟩
      rw [← inner_lineSum hzero hX, hf, inner_zero_right]
      rfl
    refine hS f h1 ?_
    have h2 := lineSum_add (along c X) (fun p => (S (ρ p) : E)) X f
    rw [lineSum_along hc' hX h1, zero_add, headMap_coe] at h2
    exact Subtype.ext (h2.symm.trans hf)
  obtain ⟨t, A, hA, hr, hm⟩ := exists_atoms_rank (E := U) (k := k)
    (fun i p => ⟨Y i p, hYU i p⟩) H (fun i j hi hj p r => hH i j hi hj p r) (by
      intro d hd
      have h1 : ∑ j : Fin k, ∑ p, d j p • Y j.1 p = 0 := by
        have := congrArg Subtype.val hd
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using this
      have h2 := hker (fun s => d s.1 s.2) h1
      rw [high_apply] at h2
      refine Subtype.ext ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by
        rw [hYX i.1 i.2])
  refine ⟨_, t, A, hA, ?_, fun p r => ?_, fun j hj1 hj2 => ?_⟩
  · have h1 : ∑ l, (A l).rank ≤ finrank ℂ U := by
      refine (Finset.sum_le_sum fun l _ => hr l).trans ?_
      simp
    have h2 : finrank ℂ U ≤ finrank ℂ (axis X) +
        finrank ℂ ((LinearMap.range S).map R.subtype) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h4 := Submodule.finrank_map_le R.subtype (LinearMap.range S)
    omega
  · rw [← hA₀]
    have h1 := hm 0 (Nat.zero_le _)
    simp only [pow_zero, one_smul] at h1
    rw [h1]
    rfl
  · rw [hm j hj2]
    exact if_neg (by omega)

end CrossRank
