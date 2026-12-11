import BipyramidFuglede.Haagerup
import BipyramidFuglede.Certificate
import BipyramidFuglede.Statement
import FivePointFuglede.Border

set_option autoImplicit false

/-!
# The upper bound `(1 + √33) / 4` for the bipyramid

A normal matrix `A` with eigenvalues among `a i` is `∑ a i • P i` with its spectral projections.
Then `P i (A X - X A) P j = (a i - a j) P i X P j` and
`A* X - X A* = ∑ i j, M i j • P i (A X - X A) P j` for every `M` with
`M i j (a i - a j) = conj (a i - a j)`. With `M i j = ∑ k, d k * u i k * v j k` from the
certificate, the block bound through the Haagerup tensor norm (`norm_block_sum_le`) gives
`‖A* X - X A*‖ ≤ t ‖A X - X A‖`.
-/

namespace BipyramidFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-! ## The certificate, all entries at once -/

theorem mult_eq (i j : Fin 5) :
    (∑ k, (dR k : ℂ) * uC i k * vC j k) * (pts i - pts j) = cpts i - cpts j := by
  fin_cases i <;> fin_cases j
  exacts [mult_0_0, mult_0_1, mult_0_2, mult_0_3, mult_0_4, mult_1_0, mult_1_1, mult_1_2,
    mult_1_3, mult_1_4, mult_2_0, mult_2_1, mult_2_2, mult_2_3, mult_2_4, mult_3_0, mult_3_1,
    mult_3_2, mult_3_3, mult_3_4, mult_4_0, mult_4_1, mult_4_2, mult_4_3, mult_4_4]

theorem weighted_norm_sq (w : Fin 5 → ℂ) :
    ((∑ k, dR k * ‖w k‖ ^ 2 : ℝ) : ℂ) = ∑ k, (dR k : ℂ) * (w k * conj (w k)) := by
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem unorm (i : Fin 5) : ∑ k, dR k * ‖uC i k‖ ^ 2 ≤ t ^ 2 := by
  refine le_of_eq (Complex.ofReal_injective ?_)
  rw [weighted_norm_sq]
  push_cast
  fin_cases i
  exacts [unorm_0, unorm_1, unorm_2, unorm_3, unorm_4]

theorem vnorm (j : Fin 5) : ∑ k, dR k * ‖vC j k‖ ^ 2 ≤ 1 ^ 2 := by
  rw [one_pow]
  refine le_of_eq (Complex.ofReal_injective ?_)
  rw [weighted_norm_sq]
  push_cast
  fin_cases j
  exacts [vnorm_0, vnorm_1, vnorm_2, vnorm_3, vnorm_4]

theorem conj_pts (i : Fin 5) : conj (pts i) = cpts i := by
  fin_cases i <;> simp [pts, cpts, conj_ω, map_ofNat] <;> ring

/-! ## Spectral projections -/

section CStar

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The spectral projections of a normal element with finite spectrum. -/
theorem exists_projections {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℂ}
    (ha : Function.Injective a) (x : 𝔄) [IsStarNormal x] (hx : spectrum ℂ x ⊆ Set.range a) :
    ∃ P : ι → 𝔄, (∀ i j, P i * P j = if i = j then P i else 0) ∧ (∑ i, P i = 1) ∧
      (∀ i, star (P i) = P i) ∧ x = ∑ i, a i • P i := by
  have hfin : (spectrum ℂ x).Finite := (Set.finite_range a).subset hx
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ x) := fun f => hfin.continuousOn f
  let e : ι → ℂ → ℂ := fun i z => if z = a i then 1 else 0
  refine ⟨fun i => cfc (e i) x, fun i j => ?_, ?_, fun i => ?_, ?_⟩
  · rw [← cfc_mul (e i) (e j) x (hcont _) (hcont _)]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      congr 1
      funext z
      by_cases hz : z = a i <;> simp [e, hz]
    · rw [if_neg hij, ← cfc_zero ℂ x]
      congr 1
      funext z
      by_cases hz : z = a i <;> simp [e, hz, ha.ne hij]
  · rw [← cfc_sum_univ e x fun i => hcont _, ← cfc_one ℂ x]
    refine cfc_congr fun z hz => ?_
    obtain ⟨i, rfl⟩ := hx hz
    simp [e, ha.eq_iff]
  · rw [← cfc_star]
    congr 1
    funext z
    by_cases hz : z = a i <;> simp [e, hz]
  · have h : x = cfc (fun z => ∑ i, (fun z => a i • e i z) z) x := by
      conv_lhs => rw [← cfc_id ℂ x]
      refine cfc_congr fun z hz => ?_
      obtain ⟨i, rfl⟩ := hx hz
      simp [e, ha.eq_iff]
    conv_lhs => rw [h]
    rw [← Finset.sum_fn, cfc_sum_univ _ x fun i => hcont _]
    exact Finset.sum_congr rfl fun i _ => cfc_smul _ _ _ (hcont _)

end CStar

/-! ## The commutator identity -/

section Ring

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A* X - X A* = ∑ i j, M i j • P i (A X - X A) P j` when `M i j (a i - a j)` is
`conj (a i) - conj (a j)`. -/
theorem star_commutator_eq {P : ι → R} (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (hP₁ : ∑ i, P i = 1) (hPs : ∀ i, star (P i) = P i) {a : ι → ℂ} {M : ι → ι → ℂ}
    (hM : ∀ i j, M i j * (a i - a j) = conj (a i) - conj (a j)) {A : R}
    (hA : A = ∑ i, a i • P i) (X : R) :
    star A * X - X * star A = ∑ i, ∑ j, M i j • (P i * (A * X - X * A) * P j) := by
  have hsA : star A = ∑ i, conj (a i) • P i := by
    rw [hA, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, hPs]
    rfl
  have hl : ∀ (v : ι → ℂ) i, P i * ∑ j, v j • P j = v i • P i := by
    intro v i
    simp [Finset.mul_sum, hP]
  have hr : ∀ (v : ι → ℂ) j, (∑ i, v i • P i) * P j = v j • P j := by
    intro v j
    simp [Finset.sum_mul, hP]
  have key : ∀ y z : R, (∀ i j, P i * y * P j = P i * z * P j) → y = z := by
    intro y z hyz
    have : ∀ y : R, y = ∑ i, ∑ j, P i * y * P j := by
      intro y
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hP₁, one_mul, mul_one]
    rw [this y, this z]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hyz i j
  have hc : ∀ (v : ι → ℂ) i j,
      P i * ((∑ i, v i • P i) * X - X * ∑ i, v i • P i) * P j = (v i - v j) • (P i * X * P j) := by
    intro v i j
    rw [mul_sub, sub_mul, ← mul_assoc, hl, ← mul_assoc (P i) X, mul_assoc (P i * X), hr,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← sub_smul]
  have hPP : ∀ i j (w : R), P i * (∑ k, ∑ l, M k l • (P k * w * P l)) * P j =
      M i j • (P i * w * P j) := by
    intro i j w
    have e : ∀ k l, P i * (M k l • (P k * w * P l)) * P j =
        M k l • ((P i * P k) * w * (P l * P j)) := by
      intro k l
      rw [mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    simp only [Finset.mul_sum, Finset.sum_mul, e, hP, ite_mul, mul_ite, zero_mul, mul_zero,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine key _ _ fun i j => ?_
  rw [hPP, hsA, hA, hc, hc, smul_smul, hM]

end Ring

/-! ## The upper bound -/

theorem pts_injective : Function.Injective pts := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have e : pts = ![0, 1, -1, (√3 : ℂ) * Complex.I, -((√3 : ℂ) * Complex.I)] := by
    funext i
    fin_cases i <;> simp [pts, sqrt3_I]
  rw [e]
  intro i j hij
  have h₁ := congrArg Complex.re hij
  have h₂ := congrArg Complex.im hij
  fin_cases i <;> fin_cases j <;> simp at h₁ h₂ ⊢ <;> linarith

theorem range_pts : Set.range pts = bipyramidSet := by
  ext z
  simp only [Set.mem_range, bipyramidSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.exists_fin_succ, Fin.exists_fin_zero]
  simp [pts, sqrt3_I, eq_comm]

theorem t_mem (n : ℕ) : t ∈ spectrumConstants bipyramidSet n := by
  intro A X hA hAS
  rw [← range_pts] at hAS
  obtain ⟨P, hP, hP₁, hPs, hAP⟩ := exists_projections pts_injective A hAS
  have key := star_commutator_eq hP hP₁ hPs
    (M := fun i j => ∑ k, (dR k : ℂ) * uC i k * vC j k)
    (fun i j => by rw [mult_eq, conj_pts, conj_pts]) hAP X
  rw [key]
  let Φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have h := norm_block_sum_le (fun i => Φ (P i))
    (fun i j => by rw [← map_mul, hP]; split_ifs <;> simp)
    (fun i => by rw [← map_star, hPs]) (by rw [← map_sum, hP₁, map_one]) dR dR_nonneg uC vC
    (le_trans zero_le_one one_le_t) zero_le_one unorm vnorm (Φ (A * X - X * A))
  rw [mul_one] at h
  have e : Φ (∑ i, ∑ j, (∑ k, (dR k : ℂ) * uC i k * vC j k) • (P i * (A * X - X * A) * P j)) =
      ∑ i, ∑ j, (∑ k, (dR k : ℂ) * uC i k * vC j k) •
        (Φ (P i) * Φ (A * X - X * A) * Φ (P j)) := by
    simp only [map_sum, map_smul, map_mul]
  rw [← e] at h
  exact h

end BipyramidFuglede
