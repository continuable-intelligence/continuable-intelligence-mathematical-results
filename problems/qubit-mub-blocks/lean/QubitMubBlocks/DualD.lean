import QubitMub.Main

/-!
# The upper bound for the pair qMUB in every dimension `d ≥ 2`

The dual point of the case `d = 3` (`le_of_jointlyMeasurable`) in `ℂ^(n+2)`: with the projection
`P` on the plane of the first two vectors, `X_0 = (λ/2) P - A_0`, `X_1 = (λ/2) P - A_1` and
`X_k = (1 - λ/2) P` for `k ≥ 2`, `λ = 1 + 1/√2`; the same for `b`.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate QubitMub
open scoped ComplexOrder InnerProductSpace

namespace QubitMubBlocks

theorem sum_fin_two_add {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ i, f i = f 0 + f 1 + ∑ k : Fin n, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, add_assoc]

/-- The upper bound for the robustness of a pair qMUB of `ℂ^(n+2)`, the overlaps given entry by
entry. -/
theorem le_of_jointlyMeasurable_qMUB {n : ℕ} {a b : Bases (n + 2)}
    (h00 : overlap a b 0 0 = ((1 / √2 : ℝ) : ℂ)) (h01 : overlap a b 0 1 = ((1 / √2 : ℝ) : ℂ))
    (h10 : overlap a b 1 0 = ((1 / √2 : ℝ) : ℂ)) (h11 : overlap a b 1 1 = -((1 / √2 : ℝ) : ℂ))
    (hk0 : ∀ k : Fin n, overlap a b k.succ.succ 0 = 0)
    (hk1 : ∀ k : Fin n, overlap a b k.succ.succ 1 = 0)
    (h0k : ∀ k : Fin n, overlap a b 0 k.succ.succ = 0)
    (h1k : ∀ k : Fin n, overlap a b 1 k.succ.succ = 0)
    (hkk : ∀ k k' : Fin n, overlap a b k.succ.succ k'.succ.succ = if k = k' then 1 else 0)
    {η : ℝ}
    (h : JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b))) :
    η ≤ qMUBValue (n + 2) := by
  -- the common vectors
  have hbk : ∀ k : Fin n, measurement b k.succ.succ = measurement a k.succ.succ := by
    intro k
    have e := sum_coord a (b k.succ.succ).ofLp
    simp only [coord_basis] at e
    rw [sum_fin_two_add, h0k, h1k] at e
    simp only [hkk, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, zero_add] at e
    rw [measurement, measurement, ← e]
  have hA := sum_measurement a
  have hB := sum_measurement b
  rw [sum_fin_two_add] at hA hB
  simp only [hbk] at hB
  have hP : measurement a 0 + measurement a 1 = measurement b 0 + measurement b 1 :=
    add_right_cancel (hA.trans hB.symm)
  set P := measurement a 0 + measurement a 1 with hPdef
  set l : ℝ := 1 + 1 / √2 with hl
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hl2 : l ≤ 2 := by
    have : 1 / √2 ≤ 1 := by rw [div_le_one h0]; exact h1
    linarith
  set X : Fin (n + 2) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := fun i =>
    if i = 0 then ((l / 2 : ℝ) : ℂ) • P - measurement a 0
    else if i = 1 then ((l / 2 : ℝ) : ℂ) • P - measurement a 1
    else ((1 - l / 2 : ℝ) : ℂ) • P with hX
  set Y : Fin (n + 2) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := fun i =>
    if i = 0 then ((l / 2 : ℝ) : ℂ) • P - measurement b 0
    else if i = 1 then ((l / 2 : ℝ) : ℂ) • P - measurement b 1
    else ((1 - l / 2 : ℝ) : ℂ) • P with hY
  have hPpos : P.PosSemidef := (posSemidef_measurement a 0).add (posSemidef_measurement a 1)
  have hβ0 : ∀ x, coord b x 0 = ((1 / √2 : ℝ) : ℂ) * (coord a x 0 + (1 : ℝ) * coord a x 1) :=
    fun x => by
      rw [coord_change a b, sum_fin_two_add, h00, h10]
      simp only [hk0, map_zero, zero_mul, Finset.sum_const_zero, add_zero, conj_ofReal]
      push_cast
      ring
  have hβ1 : ∀ x, coord b x 1 = ((1 / √2 : ℝ) : ℂ) * (coord a x 0 + (-1 : ℝ) * coord a x 1) :=
    fun x => by
      rw [coord_change a b, sum_fin_two_add, h01, h11]
      simp only [hk1, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_neg, conj_ofReal]
      push_cast
      ring
  have plane : ∀ i j, (∀ x, 0 ≤ l * (normSq (coord a x 0) + normSq (coord a x 1)) -
      normSq (coord a x i) - normSq (coord b x j)) →
      (((l / 2 : ℝ) : ℂ) • P - measurement a i +
        (((l / 2 : ℝ) : ℂ) • P - measurement b j)).PosSemidef := fun i j hx => by
    have e : ((l / 2 : ℝ) : ℂ) • P - measurement a i + (((l / 2 : ℝ) : ℂ) • P - measurement b j) =
        (l : ℂ) • P - measurement a i - measurement b j := by
      push_cast
      module
    rw [e]
    have hH : ((l : ℂ) • P - measurement a i - measurement b j).IsHermitian := by
      have k1 := isHermitian_measurement a i
      have k2 := isHermitian_measurement b j
      have k3 := hPpos.isHermitian
      rw [IsHermitian, conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, k1.eq, k2.eq,
        k3.eq, star_def, conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
    rw [sub_mulVec, sub_mulVec, smul_mulVec, hPdef, add_mulVec, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_add, sub_re, sub_re, smul_eq_mul, re_ofReal_mul, add_re,
      form_measurement, form_measurement, form_measurement, form_measurement]
    exact hx x
  have hc : (0 : ℂ) ≤ ((1 - l / 2 : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ 1 - l / 2 := by linarith
    exact_mod_cast this
  have hX0 : X 0 = ((l / 2 : ℝ) : ℂ) • P - measurement a 0 := by simp [hX]
  have hX1 : X 1 = ((l / 2 : ℝ) : ℂ) • P - measurement a 1 := by simp [hX]
  have hXk : ∀ k : Fin n, X k.succ.succ = ((1 - l / 2 : ℝ) : ℂ) • P := fun k => by
    simp [hX, Fin.succ_succ_ne_one]
  have hY0 : Y 0 = ((l / 2 : ℝ) : ℂ) • P - measurement b 0 := by simp [hY]
  have hY1 : Y 1 = ((l / 2 : ℝ) : ℂ) • P - measurement b 1 := by simp [hY]
  have hYk : ∀ k : Fin n, Y k.succ.succ = ((1 - l / 2 : ℝ) : ℂ) • P := fun k => by
    simp [hY, Fin.succ_succ_ne_one]
  have hXY : ∀ i j, (X i + Y j).PosSemidef := by
    have cases : ∀ i : Fin (n + 2), i = 0 ∨ i = 1 ∨ ∃ k : Fin n, i = k.succ.succ := fun i => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact Or.inl rfl
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨k, rfl⟩
      · exact Or.inr (Or.inl Fin.succ_zero_eq_one)
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
    intro i j
    rcases cases i with rfl | rfl | ⟨k, rfl⟩ <;> rcases cases j with rfl | rfl | ⟨k', rfl⟩
    · rw [hX0, hY0]
      refine plane 0 0 fun x => ?_
      rw [hβ0]
      exact plane_form _ _ 1 (by norm_num)
    · rw [hX0, hY1]
      refine plane 0 1 fun x => ?_
      rw [hβ1]
      exact plane_form _ _ (-1) (by norm_num)
    · rw [hX0, hYk]
      have e : ((l / 2 : ℝ) : ℂ) • P - measurement a 0 + ((1 - l / 2 : ℝ) : ℂ) • P =
          measurement a 1 := by
        rw [hPdef]; push_cast; module
      rw [e]
      exact posSemidef_measurement a 1
    · rw [hX1, hY0]
      refine plane 1 0 fun x => ?_
      have k := plane_form (coord a x 1) (coord a x 0) 1 (by norm_num)
      rw [hβ0, add_comm (coord a x 0)]
      simp only [ofReal_one, one_mul] at k ⊢
      linarith
    · rw [hX1, hY1]
      refine plane 1 1 fun x => ?_
      have k := plane_form (coord a x 1) (coord a x 0) (-1) (by norm_num)
      have e : ((1 / √2 : ℝ) : ℂ) * (coord a x 0 + (-1 : ℝ) * coord a x 1) =
          -(((1 / √2 : ℝ) : ℂ) * (coord a x 1 + (-1 : ℝ) * coord a x 0)) := by
        push_cast; ring
      rw [hβ1, e, normSq_neg]
      linarith
    · rw [hX1, hYk]
      have e : ((l / 2 : ℝ) : ℂ) • P - measurement a 1 + ((1 - l / 2 : ℝ) : ℂ) • P =
          measurement a 0 := by
        rw [hPdef]; push_cast; module
      rw [e]
      exact posSemidef_measurement a 0
    · rw [hXk, hY0]
      have e : ((1 - l / 2 : ℝ) : ℂ) • P + (((l / 2 : ℝ) : ℂ) • P - measurement b 0) =
          measurement b 1 := by
        rw [hP]; push_cast; module
      rw [e]
      exact posSemidef_measurement b 1
    · rw [hXk, hY1]
      have e : ((1 - l / 2 : ℝ) : ℂ) • P + (((l / 2 : ℝ) : ℂ) • P - measurement b 1) =
          measurement b 0 := by
        rw [hP]; push_cast; module
      rw [e]
      exact posSemidef_measurement b 0
    · rw [hXk, hYk]
      exact (hPpos.smul hc).add (hPpos.smul hc)
  -- the value of the dual point
  have value : ∀ (c : Bases (n + 2)), P = measurement c 0 + measurement c 1 →
      ∀ Z : Fin (n + 2) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ,
      Z 0 = ((l / 2 : ℝ) : ℂ) • P - measurement c 0 →
      Z 1 = ((l / 2 : ℝ) : ℂ) • P - measurement c 1 →
      (∀ k : Fin n, Z k.succ.succ = ((1 - l / 2 : ℝ) : ℂ) • P) →
      ∑ i, (depolarise η (measurement c) i * Z i).trace =
        ((η * (l - 2) + (1 - η) / (n + 2 : ℕ) * (2 * (l - 1) + n * (2 - l)) : ℝ) : ℂ) := by
    intro c hc Z hZ0 hZ1 hZk
    have e : ∀ i, (depolarise η (measurement c) i * Z i).trace =
        (η : ℂ) * (measurement c i * Z i).trace +
          (((1 - η) / (n + 2 : ℕ) : ℝ) : ℂ) * (Z i).trace :=
      fun i => by
        rw [depolarise_measurement, add_mul, trace_add, smul_mul_assoc, smul_mul_assoc, one_mul,
          trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    simp_rw [e]
    rw [sum_fin_two_add, hZ0, hZ1]
    simp only [hZk, hc, mul_sub, mul_smul_comm, mul_add, trace_sub, trace_smul, trace_add,
      trace_measurement_mul, trace_measurement, Fin.succ_ne_zero, Fin.succ_succ_ne_one,
      if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
    ring
  have hw := weak_duality h X Y hXY
  rw [value a hPdef X hX0 hX1 hXk, value b hP Y hY0 hY1 hYk, ← ofReal_add, ofReal_re] at hw
  have h3 : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff h0.ne' (by norm_num)]; nlinarith
  rw [hl, h3] at hw
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  rw [qMUBValue]
  push_cast at hw ⊢
  have hT : 0 ≤ η * (1 + √2 / 2 - 2) + (1 - η) / (n + 2) * (2 * (1 + √2 / 2 - 1) +
      n * (2 - (1 + √2 / 2))) := by linarith
  have hD' : (0 : ℝ) < n + 2 := by positivity
  have hw' : 0 ≤ η * (√2 / 2 - 1) * (n + 2) + (1 - η) * (√2 + n * (1 - √2 / 2)) := by
    have e : η * (1 + √2 / 2 - 2) + (1 - η) / (n + 2) * (2 * (1 + √2 / 2 - 1) +
        n * (2 - (1 + √2 / 2))) = (η * (√2 / 2 - 1) * (n + 2) +
          (1 - η) * (√2 + n * (1 - √2 / 2))) / (n + 2) := by
      field_simp
      ring
    have k := mul_nonneg hT hD'.le
    rwa [e, div_mul_cancel₀ _ hD'.ne'] at k
  have hv : 1 / 2 * (1 + √2 / ((n : ℝ) + 2 + √2)) = (n + 2 + 2 * √2) / (2 * (n + 2 + √2)) := by
    field_simp
    ring
  have hK : 0 < n * (2 - √2) + 2 := by
    have : √2 ≤ 2 := by nlinarith
    nlinarith
  have hineq : η * (n * (2 - √2) + 2) ≤ (2 * √2 + n * (2 - √2)) / 2 := by linarith
  rw [hv]
  calc η ≤ (2 * √2 + n * (2 - √2)) / 2 / (n * (2 - √2) + 2) := (le_div_iff₀ hK).2 hineq
    _ = (n + 2 + 2 * √2) / (2 * (n + 2 + √2)) := by
      rw [div_eq_div_iff hK.ne' (by positivity)]
      linear_combination (2 + (n : ℝ)) * h2

end QubitMubBlocks
