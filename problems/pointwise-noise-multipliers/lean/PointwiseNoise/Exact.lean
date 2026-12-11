import PointwiseNoise.Form

set_option autoImplicit false

/-!
# Exactness of the multipliers for independent columns
-/

namespace PointwiseNoise

open Matrix

variable {m T : ℕ}

/-- The multipliers imply informativity. -/
theorem informative_of_hasMultipliers {D : Data m T} {ε : ℝ} (h : HasMultipliers D ε) :
    Informative D ε := by
  obtain ⟨P, K, α, β, hP, hα, hβ, hq⟩ := (hasMultipliers_iff D ε).1 h
  refine ⟨P, K, hP, fun A B hAB => ?_⟩
  obtain ⟨w, hw, hx⟩ := hAB
  have h1 := hq 1 A B
  have h2 : ∀ t, residual D t 1 A B = w t := fun t => by
    rw [residual, hx t, dotProduct_comm (D.u t) B]; ring
  have h3 : 0 ≤ ∑ t, α t * (ε * 1 ^ 2 - residual D t 1 A B ^ 2) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hα t) (by rw [h2]; linarith [hw t])
  rw [dotProduct_comm K B] at h1
  nlinarith

/-- The vector `(b, c)`. -/
def pair (b : ℝ) (c : Fin m → ℝ) : Fin 1 ⊕ Fin m → ℝ := Sum.elim (fun _ => b) c

theorem exists_pair (z : Fin 1 ⊕ Fin m → ℝ) : ∃ b c, z = pair b c :=
  ⟨z (Sum.inl 0), fun j => z (Sum.inr j), by
    funext i
    rcases i with i | i
    · rw [Subsingleton.elim i 0]; rfl
    · rfl⟩

theorem pair_dotProduct (b b' : ℝ) (c c' : Fin m → ℝ) :
    pair b c ⬝ᵥ pair b' c' = b * b' + c ⬝ᵥ c' := by
  simp [pair, dotProduct, Fintype.sum_sum_type]

theorem regressor_eq (D : Data m T) (t : Fin T) :
    regressor D t = pair (D.x t.castSucc) (D.u t) := rfl

/-- Linearly independent vectors of a coordinate space take arbitrary values under the dot product
with a common vector. -/
theorem exists_dotProduct_eq {ι : Type*} [Fintype ι] {v : Fin T → ι → ℝ}
    (hv : LinearIndependent ℝ v) (r : Fin T → ℝ) : ∃ z : ι → ℝ, ∀ t, v t ⬝ᵥ z = r t := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ t, f (v t) = r t := by
    let e := hv.repr
    obtain ⟨g, hg⟩ := LinearMap.exists_extend
      ((Finsupp.linearCombination ℝ r) ∘ₗ (hv.repr : Submodule.span ℝ (Set.range v) →ₗ[ℝ] _))
    refine ⟨g, fun t => ?_⟩
    have ht : v t ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨t, rfl⟩
    have h1 := LinearMap.congr_fun hg ⟨v t, ht⟩
    have h2 : hv.repr ⟨v t, ht⟩ = Finsupp.single t 1 := hv.repr_eq_single t ⟨v t, ht⟩ rfl
    simpa [h2] using h1
  refine ⟨fun i => f (Pi.single i 1), fun t => ?_⟩
  rw [← hf t, LinearMap.pi_apply_eq_sum_univ f (v t), dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- Separation: a vector outside the span of a family is not orthogonal to some vector that is
orthogonal to the family. -/
theorem exists_orthogonal {ι : Type*} [Fintype ι] (v : Fin T → ι → ℝ) {k : ι → ℝ}
    (hk : k ∉ Submodule.span ℝ (Set.range v)) :
    ∃ z : ι → ℝ, (∀ t, v t ⬝ᵥ z = 0) ∧ k ⬝ᵥ z ≠ 0 := by
  classical
  obtain ⟨f, hfk, hf⟩ := Submodule.exists_le_ker_of_notMem hk
  have hrep : ∀ y : ι → ℝ, f y = y ⬝ᵥ fun i => f (Pi.single i 1) := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun i => f (Pi.single i 1), fun t => ?_, ?_⟩
  · rw [← hrep]
    exact hf (Submodule.subset_span ⟨t, rfl⟩)
  · rw [← hrep]
    exact hfk

/-- For independent columns informativity bounds the coefficients of the gain. -/
theorem exists_coefficients {D : Data m T} {ε : ℝ} (hε : 0 ≤ ε)
    (hD : LinearIndependent ℝ (regressor D)) (h : Informative D ε) :
    ∃ (K : Fin m → ℝ) (a : Fin T → ℝ), pair 1 K = ∑ t, a t • regressor D t ∧
      |∑ t, a t * D.x t.succ| + √ε * ∑ t, |a t| < 1 := by
  obtain ⟨P, K, hP, hK⟩ := h
  have hlt : ∀ A B, Compatible D ε A B → |A + B ⬝ᵥ K| < 1 := by
    intro A B hAB
    have h1 := hK A B hAB
    have h2 : (A + B ⬝ᵥ K) ^ 2 < 1 := by
      have : 0 < P * (1 - (A + B ⬝ᵥ K) ^ 2) := by linarith
      linarith [pos_of_mul_pos_right this hP.le]
    exact (sq_lt_one_iff_abs_lt_one _).1 h2
  -- every noise sequence is realized
  have hreal : ∀ w : Fin T → ℝ, (∀ t, w t ^ 2 ≤ ε) → ∃ A B, Compatible D ε A B ∧
      ∀ t, pair (D.x t.castSucc) (D.u t) ⬝ᵥ pair A B = D.x t.succ - w t := by
    intro w hw
    obtain ⟨z, hz⟩ := exists_dotProduct_eq hD fun t => D.x t.succ - w t
    obtain ⟨A, B, rfl⟩ := exists_pair z
    refine ⟨A, B, ⟨w, hw, fun t => ?_⟩, hz⟩
    have := hz t
    rw [regressor_eq, pair_dotProduct] at this
    rw [dotProduct_comm B]
    linarith
  have hspan : pair 1 K ∈ Submodule.span ℝ (Set.range (regressor D)) := by
    by_contra hk
    obtain ⟨z, hz, hkz⟩ := exists_orthogonal (regressor D) hk
    obtain ⟨A₁, B₁, rfl⟩ := exists_pair z
    obtain ⟨A₀, B₀, ⟨w, hw, hx⟩, -⟩ := hreal 0 fun t => by simpa using hε
    set q := pair 1 K ⬝ᵥ pair A₁ B₁ with hq
    set s : ℝ := (1 - (A₀ + B₀ ⬝ᵥ K)) / q with hs
    have hcomp : Compatible D ε (A₀ + s * A₁) (B₀ + s • B₁) := by
      refine ⟨w, hw, fun t => ?_⟩
      have h0 := hz t
      rw [regressor_eq, pair_dotProduct] at h0
      rw [hx t, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm B₁]
      linear_combination (-s) * h0
    have h1 := hlt _ _ hcomp
    have h2 : A₀ + s * A₁ + (B₀ + s • B₁) ⬝ᵥ K = 1 := by
      have h3 : s * q = 1 - (A₀ + B₀ ⬝ᵥ K) := div_mul_cancel₀ _ hkz
      rw [hq, pair_dotProduct] at h3
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm B₁]
      linarith
    rw [h2, abs_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  refine ⟨K, a, ha.symm, ?_⟩
  -- the worst noise
  set y : ℝ := ∑ t, a t * D.x t.succ with hy
  set σ : ℝ := if 0 ≤ y then 1 else -1 with hσ
  have hσy : σ * y = |y| := by
    rw [hσ]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h0)]
  have hσ2 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσabs : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
  set w : Fin T → ℝ := fun t => -σ * (√ε * if 0 ≤ a t then 1 else -1) with hw
  have hwt : ∀ t, w t = -σ * (√ε * if 0 ≤ a t then 1 else -1) := fun _ => rfl
  have hw2 : ∀ t, w t ^ 2 ≤ ε := by
    intro t
    have : w t ^ 2 = σ ^ 2 * √ε ^ 2 := by
      rw [hwt]; split_ifs <;> ring
    rw [this, hσ2, Real.sq_sqrt hε, one_mul]
  obtain ⟨A, B, hAB, hz⟩ := hreal w hw2
  have h1 := hlt A B hAB
  have h2 : A + B ⬝ᵥ K = σ * (|y| + √ε * ∑ t, |a t|) := by
    have h3 : A + B ⬝ᵥ K = pair 1 K ⬝ᵥ pair A B := by
      rw [pair_dotProduct, one_mul, dotProduct_comm]
    rw [h3, ← ha, sum_dotProduct]
    have h4 : ∀ t, (a t • regressor D t) ⬝ᵥ pair A B =
        a t * D.x t.succ + σ * (√ε * |a t|) := by
      intro t
      rw [smul_dotProduct, regressor_eq, hz t, smul_eq_mul, hwt]
      rcases le_total 0 (a t) with h0 | h0
      · rw [if_pos h0, abs_of_nonneg h0]; ring
      · rcases h0.eq_or_lt with h0' | h0'
        · rw [h0']; simp
        · rw [if_neg (not_le.2 h0'), abs_of_neg h0']; ring
    rw [Finset.sum_congr rfl fun t _ => h4 t, Finset.sum_add_distrib, ← hy, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have : y = σ * |y| := by rw [← hσy, ← mul_assoc, ← sq, hσ2, one_mul]
    rw [mul_add]
    linarith
  rw [h2, abs_mul, hσabs, one_mul] at h1
  exact (le_abs_self _).trans_lt h1

/-- For independent columns informativity implies the multipliers. -/
theorem hasMultipliers_of_informative {D : Data m T} {ε : ℝ} (hε : 0 ≤ ε)
    (hD : LinearIndependent ℝ (regressor D)) (h : Informative D ε) : HasMultipliers D ε := by
  obtain ⟨K, a, ha, hlt⟩ := exists_coefficients hε hD h
  set y : ℝ := ∑ t, a t * D.x t.succ with hy
  set N : ℝ := ∑ t, |a t| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun t _ => abs_nonneg _
  -- a slightly larger radius
  set η : ℝ := (1 - (|y| + √ε * N)) / (2 * (N + 1)) with hη
  have hηp : 0 < η := by
    rw [hη]
    have : 0 < 1 - (|y| + √ε * N) := by linarith
    positivity
  set ρ : ℝ := √ε + η with hρ
  have hρp : 0 < ρ := by
    have := Real.sqrt_nonneg ε
    linarith
  set S : ℝ := |y| + ρ * N with hS
  have hS0 : 0 ≤ S := by
    have := abs_nonneg y
    positivity
  have hηN : η * N < 1 - (|y| + √ε * N) := by
    have h1 : η * (2 * (N + 1)) = 1 - (|y| + √ε * N) := by
      rw [hη]; field_simp
    nlinarith
  have hS1 : S < 1 := by rw [hS, hρ, add_mul]; linarith
  have hερ : ε ≤ ρ ^ 2 := by
    have h1 := Real.sq_sqrt hε
    have h2 := Real.sqrt_nonneg ε
    rw [hρ]; nlinarith
  refine (hasMultipliers_iff D ε).2
    ⟨1, K, fun t => S * |a t| / ρ, 1 - S ^ 2, one_pos, fun t => by positivity, by nlinarith,
      fun p b c => ?_⟩
  -- the gain in terms of the residuals
  have hb : b + K ⬝ᵥ c = y * p - ∑ t, a t * residual D t p b c := by
    have h1 : b + K ⬝ᵥ c = pair 1 K ⬝ᵥ pair b c := by rw [pair_dotProduct, one_mul]
    rw [h1, ha, sum_dotProduct, hy, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_dotProduct, regressor_eq, pair_dotProduct, residual, smul_eq_mul]
    ring
  -- weighted Cauchy inequality
  have hcs : (b + K ⬝ᵥ c) ^ 2 ≤ S * (|y| * p ^ 2 + ∑ t, |a t| / ρ * residual D t p b c ^ 2) := by
    have h2 : |b + K ⬝ᵥ c| ≤ |y| * |p| + ∑ t, |a t| * |residual D t p b c| := by
      rw [hb]
      refine (abs_sub _ _).trans (add_le_add (abs_mul y p).le ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => (abs_mul _ _).le)
    have h3 : (|y| * |p| + ∑ t, |a t| * |residual D t p b c|) ^ 2 ≤
        S * (|y| * p ^ 2 + ∑ t, |a t| / ρ * residual D t p b c ^ 2) := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option (Fin T)))
        (fun o => o.elim (√|y|) fun t => √(ρ * |a t|))
        (fun o => o.elim (√|y| * |p|) fun t => √(|a t| / ρ) * |residual D t p b c|)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hcs0
      have e1 : √|y| * (√|y| * |p|) = |y| * |p| := by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ t, √(ρ * |a t|) * (√(|a t| / ρ) * |residual D t p b c|) =
          |a t| * |residual D t p b c| := by
        intro t
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
        have : ρ * |a t| * (|a t| / ρ) = |a t| ^ 2 := by field_simp
        rw [this, Real.sqrt_sq (abs_nonneg _)]
      have e3 : ∀ t, √(ρ * |a t|) ^ 2 = ρ * |a t| := fun t => Real.sq_sqrt (by positivity)
      have e4 : ∀ t, (√(|a t| / ρ) * |residual D t p b c|) ^ 2 =
          |a t| / ρ * residual D t p b c ^ 2 := fun t => by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      have e5 : (√|y| * |p|) ^ 2 = |y| * p ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [e1, Finset.sum_congr rfl fun t _ => e2 t, Real.sq_sqrt (abs_nonneg _),
        Finset.sum_congr rfl fun t _ => e3 t, e5, Finset.sum_congr rfl fun t _ => e4 t,
        ← Finset.mul_sum] at hcs0
      exact hcs0
    calc (b + K ⬝ᵥ c) ^ 2 = |b + K ⬝ᵥ c| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ ≤ _ := h3
  -- collect
  have hsum : ∑ t, S * |a t| / ρ * (ε * p ^ 2 - residual D t p b c ^ 2) =
      S * (ε / ρ * N) * p ^ 2 - S * ∑ t, |a t| / ρ * residual D t p b c ^ 2 := by
    rw [hN, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hsum]
  have hdiv : ε / ρ ≤ ρ := by rw [div_le_iff₀ hρp]; linarith [sq ρ]
  have h5 : S * (ε / ρ * N) * p ^ 2 ≤ S * (ρ * N) * p ^ 2 := by
    gcongr
  have h6 : S * (ρ * N) = S * (S - |y|) := by rw [hS]; ring
  rw [h6] at h5
  nlinarith [sq_nonneg p]

end PointwiseNoise
