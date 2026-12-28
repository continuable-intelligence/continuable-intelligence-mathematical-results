import LiebThirringSum.CubeFamily

/-!
# Product potentials

The potential `V(x) = W a(x₁) a(x₂) a(x₃)` on `ℝ³` and the Lieb–Thirring inequality with the
semiclassical constant restricted to such potentials. The statement implies it (Fubini over the
coordinates gives `∫ V^{5/2} = W^{5/2} (∫ a^{5/2})³`), so a product potential violating it
violates the statement. The matched potential `W ρ^{2/3}` of a product density
`ρ(x) = ∏_k r(x_k)` is the product potential of `a = r^{2/3}`, with `(r^{2/3})^{5/2} = r^{5/3}`;
the cut cube states have product densities, so their matched potentials are product potentials.
-/

open MeasureTheory Finset Set

namespace LiebThirringSum

/-- The product potential `W a(x₁) a(x₂) a(x₃)`. -/
noncomputable def prodPot (W : ℝ) (a : ℝ → ℝ) (x : E3) : ℝ :=
  W * ∏ k, a (x k)

/-- A product potential with `W ≥ 0` and `a ≥ 0` is nonnegative. -/
theorem prodPot_nonneg {W : ℝ} {a : ℝ → ℝ} (hW : 0 ≤ W) (ha : ∀ t, 0 ≤ a t) (x : E3) :
    0 ≤ prodPot W a x :=
  mul_nonneg hW (prod_nonneg fun _ _ ↦ ha _)

/-- A power of a product potential is the product potential of the powers. -/
theorem prodPot_rpow {W : ℝ} {a : ℝ → ℝ} (hW : 0 ≤ W) (ha : ∀ t, 0 ≤ a t) (p : ℝ) (x : E3) :
    prodPot W a x ^ p = W ^ p * ∏ k, a (x k) ^ p := by
  rw [prodPot, Real.mul_rpow hW (prod_nonneg fun _ _ ↦ ha _),
    Real.finsetProd_rpow _ _ (fun _ _ ↦ ha _)]

/-- The exponent `5/2` read in `ℝ`. -/
theorem toReal_five_halves : ((5 / 2 : ENNReal)).toReal = 5 / 2 := by
  rw [ENNReal.toReal_div]
  norm_num

/-- For `0 ≤ a ∈ L^{5/2}(ℝ)` the function `a^{5/2}` is integrable. -/
theorem integrable_rpow_of_memLp {a : ℝ → ℝ} (ha : ∀ t, 0 ≤ a t) (hA : MemLp a (5 / 2)) :
    Integrable fun t ↦ a t ^ ((5 : ℝ) / 2) := by
  have h := hA.integrable_norm_rpow (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [toReal_five_halves] at h
  exact h.congr (Filter.Eventually.of_forall fun t ↦ by simp only [Real.norm_of_nonneg (ha t)])

/-- A product potential of a nonnegative `a ∈ L^{5/2}(ℝ)` lies in `L^{5/2}(ℝ³)`. -/
theorem memLp_prodPot {W : ℝ} {a : ℝ → ℝ} (hW : 0 ≤ W) (ha : ∀ t, 0 ≤ a t)
    (hA : MemLp a (5 / 2)) : MemLp (prodPot W a) (5 / 2) := by
  have hi : Integrable fun x : E3 ↦ ∏ k, a (x k) ^ ((5 : ℝ) / 2) :=
    integrable_coordProd (𝕜 := ℝ) (h := fun _ t ↦ a t ^ ((5 : ℝ) / 2))
      fun _ ↦ integrable_rpow_of_memLp ha hA
  have he : prodPot W a =
      fun x ↦ W * (∏ k, a (x k) ^ ((5 : ℝ) / 2)) ^ ((5 / 2 : ℝ))⁻¹ := by
    funext x
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ ha _),
      Real.rpow_rpow_inv (prod_nonneg fun _ _ ↦ ha _) (by norm_num), prodPot]
  have hm : AEStronglyMeasurable (prodPot W a) volume := by
    rw [he]
    exact ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
      hi.aestronglyMeasurable).const_mul W
  refine (integrable_norm_rpow_iff hm (by norm_num)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))).1 ?_
  rw [toReal_five_halves]
  refine (hi.const_mul (W ^ ((5 : ℝ) / 2))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_of_nonneg (prodPot_nonneg hW ha x), prodPot_rpow hW ha]

/-- Fubini over the coordinates: `∫ (W ∏_k a(x_k))^{5/2} = W^{5/2} (∫ a^{5/2})³`. -/
theorem lintegral_prodPot_rpow {W : ℝ} {a : ℝ → ℝ} (hW : 0 ≤ W) (ha : ∀ t, 0 ≤ a t)
    (hA : MemLp a (5 / 2)) :
    ∫⁻ x, ENNReal.ofReal (prodPot W a x ^ ((5 : ℝ) / 2)) =
      ENNReal.ofReal (W ^ ((5 : ℝ) / 2)) * (∫⁻ t, ENNReal.ofReal (a t ^ ((5 : ℝ) / 2))) ^ 3 := by
  have h1 := integrable_rpow_of_memLp ha hA
  have hi : Integrable fun x : E3 ↦ ∏ k, a (x k) ^ ((5 : ℝ) / 2) :=
    integrable_coordProd (𝕜 := ℝ) (h := fun _ t ↦ a t ^ ((5 : ℝ) / 2)) fun _ ↦ h1
  have hF : ∫ x : E3, ∏ k, a (x k) ^ ((5 : ℝ) / 2) = ∏ _k : Fin 3, ∫ t, a t ^ ((5 : ℝ) / 2) :=
    integral_coordProd (𝕜 := ℝ) (fun _ t ↦ a t ^ ((5 : ℝ) / 2))
  have hn3 : 0 ≤ᵐ[volume] fun x : E3 ↦ W ^ ((5 : ℝ) / 2) * ∏ k, a (x k) ^ ((5 : ℝ) / 2) :=
    Filter.Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg hW _) (prod_nonneg fun _ _ ↦ Real.rpow_nonneg (ha _) _)
  have hn1 : 0 ≤ᵐ[volume] fun t ↦ a t ^ ((5 : ℝ) / 2) :=
    Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (ha t) _
  simp_rw [prodPot_rpow hW ha]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hn3,
    ← ofReal_integral_eq_lintegral_ofReal h1 hn1, integral_const_mul, hF, prod_const,
    card_univ, Fintype.card_fin, ENNReal.ofReal_mul (Real.rpow_nonneg hW _),
    ENNReal.ofReal_pow (integral_nonneg fun t ↦ Real.rpow_nonneg (ha t) _)]

/-- The product-potential inequality on `ℝ³`: the Lieb–Thirring inequality with the semiclassical
constant for every product potential, `Σ|λ_j| ≤ L^cl_{1,3} W^{5/2} (∫ a^{5/2})³` for
`V = W a(x₁) a(x₂) a(x₃)`. -/
def ProdLT : Prop :=
  ∀ (W : ℝ) (a : ℝ → ℝ), 0 ≤ W → (∀ t, 0 ≤ a t) → MemLp a (5 / 2) →
    negEigenvalueSum (prodPot W a) ≤ ENNReal.ofReal Lcl13 *
      (ENNReal.ofReal (W ^ ((5 : ℝ) / 2)) * (∫⁻ t, ENNReal.ofReal (a t ^ ((5 : ℝ) / 2))) ^ 3)

/-- The statement implies the product-potential inequality. -/
theorem prodLT_of_statement (h : Statement) : ProdLT := by
  intro W a hW ha hA
  rw [← lintegral_prodPot_rpow hW ha hA]
  exact h _ (prodPot_nonneg hW ha) (memLp_prodPot hW ha hA)

/-- A product potential violating the product-potential inequality violates the statement. -/
theorem not_statement_of_not_prodLT (h : ¬ ProdLT) : ¬ Statement :=
  fun hs ↦ h (prodLT_of_statement hs)

/-- The matched potential `W ρ^{2/3}` of a product density `ρ(x) = ∏_k r(x_k)` is the product
potential of `r^{2/3}`. -/
theorem matched_prodPot {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t) (W : ℝ) (x : E3) :
    W * (∏ k, r (x k)) ^ ((2 : ℝ) / 3) = prodPot W (fun t ↦ r t ^ ((2 : ℝ) / 3)) x := by
  rw [prodPot, Real.finsetProd_rpow _ _ (fun _ _ ↦ hr _)]

/-- `(t^{2/3})^{5/2} = t^{5/3}`. -/
theorem rpow_matched {t : ℝ} (ht : 0 ≤ t) :
    (t ^ ((2 : ℝ) / 3)) ^ ((5 : ℝ) / 2) = t ^ ((5 : ℝ) / 3) := by
  rw [← Real.rpow_mul ht]
  norm_num

/-- The matched potential of a cut cube state is a product potential. -/
theorem cubeState_matched (n ℓ W : ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ) {ν : Fin m → ℝ}
    (hν : ∀ j, 0 ≤ ν j) (x : E3) :
    W * (∑ σ, ‖cubeState n ℓ u ν σ x‖ ^ 2) ^ ((2 : ℝ) / 3) =
      prodPot W (fun t ↦ (cubeCut n ℓ t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2) ^ ((2 : ℝ) / 3)) x := by
  rw [sum_norm_sq_cubeState n ℓ u hν x]
  exact matched_prodPot (r := fun t ↦ cubeCut n ℓ t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2)
    (fun t ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ mul_nonneg (hν a) (sq_nonneg _))) W x

/-- The factor `r^{2/3}` of the matched potential of a cut cube state lies in every `L^p`. -/
theorem memLp_cubeDensity_rpow {n ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ} {u : Fin m → ℝ → ℂ}
    (hu : ∀ j, Continuous (u j)) (ν : Fin m → ℝ) (p : ENNReal) :
    MemLp (fun t ↦ (cubeCut n ℓ t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2) ^ ((2 : ℝ) / 3)) p := by
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · exact (Real.continuous_rpow_const (by norm_num)).comp
      (((continuous_cubeCut n ℓ).pow 2).mul
        (continuous_finsetSum _ fun a _ ↦ continuous_const.mul ((hu a).norm.pow 2)))
  · refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := n)) fun t ht ↦ ?_
    rw [cubeCut_eq_zero hℓ (fun h ↦ ht (Ioo_subset_Icc_self h))]
    norm_num

/-- The product-potential inequality at the matched potential of a product density `∏_k r(x_k)`:
`Σ|λ_j| ≤ L^cl_{1,3} W^{5/2} (∫ r^{5/3})³`. -/
theorem prodLT_matched (h : ProdLT) {W : ℝ} (hW : 0 ≤ W) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hA : MemLp (fun t ↦ r t ^ ((2 : ℝ) / 3)) (5 / 2)) :
    negEigenvalueSum (fun x ↦ W * (∏ k, r (x k)) ^ ((2 : ℝ) / 3)) ≤ ENNReal.ofReal Lcl13 *
      (ENNReal.ofReal (W ^ ((5 : ℝ) / 2)) * (∫⁻ t, ENNReal.ofReal (r t ^ ((5 : ℝ) / 3))) ^ 3) := by
  have e : (fun x : E3 ↦ W * (∏ k, r (x k)) ^ ((2 : ℝ) / 3)) =
      prodPot W (fun t ↦ r t ^ ((2 : ℝ) / 3)) :=
    funext (matched_prodPot hr W)
  have e2 : ∀ t, (r t ^ ((2 : ℝ) / 3)) ^ ((5 : ℝ) / 2) = r t ^ ((5 : ℝ) / 3) :=
    fun t ↦ rpow_matched (hr t)
  have h' := h W _ hW (fun t ↦ Real.rpow_nonneg (hr t) _) hA
  simp only [e2] at h'
  rw [e]
  exact h'

/-- The product-potential inequality at the matched potential of a cut cube state, the witness of
the bridge from the line: `Σ|λ_j| ≤ L^cl_{1,3} W^{5/2} (∫ r^{5/3})³` with `r = θ² ∑_a ν_a |u_a|²`.
-/
theorem prodLT_cubeState (h : ProdLT) {W : ℝ} (hW : 0 ≤ W) {n ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ}
    {u : Fin m → ℝ → ℂ} (hu : ∀ j, Continuous (u j)) {ν : Fin m → ℝ} (hν : ∀ j, 0 ≤ ν j) :
    negEigenvalueSum (fun x ↦ W * (∑ σ, ‖cubeState n ℓ u ν σ x‖ ^ 2) ^ ((2 : ℝ) / 3)) ≤
      ENNReal.ofReal Lcl13 * (ENNReal.ofReal (W ^ ((5 : ℝ) / 2)) *
        (∫⁻ t, ENNReal.ofReal
          ((cubeCut n ℓ t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2) ^ ((5 : ℝ) / 3))) ^ 3) := by
  have hr : ∀ t, 0 ≤ cubeCut n ℓ t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 :=
    fun t ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ mul_nonneg (hν a) (sq_nonneg _))
  have e : (fun x : E3 ↦ W * (∑ σ, ‖cubeState n ℓ u ν σ x‖ ^ 2) ^ ((2 : ℝ) / 3)) =
      fun x ↦ W * (∏ k, (cubeCut n ℓ (x k) ^ 2 * ∑ a, ν a * ‖u a (x k)‖ ^ 2)) ^ ((2 : ℝ) / 3) :=
    funext fun x ↦ by rw [sum_norm_sq_cubeState n ℓ u hν x]
  rw [e]
  exact prodLT_matched (r := fun t ↦ cubeCut n ℓ t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2) h hW hr
    (memLp_cubeDensity_rpow hℓ hu ν _)

end LiebThirringSum
