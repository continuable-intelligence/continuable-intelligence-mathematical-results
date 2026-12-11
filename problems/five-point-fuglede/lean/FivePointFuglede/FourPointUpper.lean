import FivePointFuglede.FourPointScalar

set_option autoImplicit false

/-!
# The upper bound

`conj (a i - a j) = (a i - a j) ∑ c_k u_k(i) u_k(j)` with three unimodular vectors `u_k`, and the
corresponding formula `A*X - XB* = ∑ c_k U_k (AX - XB) V_k` in a C*-algebra.
-/

namespace FivePointFuglede.FourPoint

open ComplexConjugate Complex

theorem exists_multiplier {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ∃ (c : Fin 3 → ℂ) (u : Fin 3 → Fin 4 → ℂ), (∀ k i, ‖u k i‖ = 1) ∧
      ∑ k, ‖c k‖ = ptolemyConstant a ∧
      ∀ i j, conj (a i - a j) = (a i - a j) * ∑ k, c k * (u k i * u k j) := by
  obtain ⟨d, α, β, γ, hd, hα, hβ, hγ, h₁, h₂, h₃, hP, hg⟩ := exists_gauge ha
  let s : Fin 3 → Fin 4 → ℂ := ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
  refine ⟨![-(β ^ 2 + γ ^ 2) / 2, -(γ ^ 2 + α ^ 2) / 2, -(α ^ 2 + β ^ 2) / 2],
    fun k i => s k i * d i, ?_, ?_, ?_⟩
  · intro k i
    rw [norm_mul, hd, mul_one]
    fin_cases k <;> fin_cases i <;> simp [s]
  · have hh : ∀ {z w : ℂ}, ‖z‖ = 1 → ‖w‖ = 1 → (z * conj w).re ≤ 0 →
        ‖-(z ^ 2 + w ^ 2) / 2‖ = -(z * conj w).re := by
      intro z w hz hw h
      rw [norm_div, norm_neg, sq_add_sq_eq hz hw, norm_mul, norm_mul, hz, hw, norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith), Complex.norm_ofNat]
      ring
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hh hβ hγ h₂, hh hγ hα h₃, hh hα hβ h₁, hP, halfSum]
    ring
  · intro i j
    by_cases hij : i = j
    · simp [hij]
    rw [hg i j]
    congr 1
    have e : kleinMatrix 0 (α ^ 2) (β ^ 2) (γ ^ 2) i j =
        ∑ k, (![-(β ^ 2 + γ ^ 2) / 2, -(γ ^ 2 + α ^ 2) / 2, -(α ^ 2 + β ^ 2) / 2] : Fin 3 → ℂ) k *
          (s k i * s k j) := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [kleinMatrix, s]; ring)
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Orthogonal decompositions -/

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Two complete families of orthogonal idempotents turn the scalar identity into the operator
identity. -/
theorem multiplier_identity {P Q : Fin 4 → R} (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (hQ : ∀ i j, Q i * Q j = if i = j then Q i else 0) (hP₁ : ∑ i, P i = 1) (hQ₁ : ∑ i, Q i = 1)
    {a a' : Fin 4 → ℂ} {c : Fin 3 → ℂ} {u : Fin 3 → Fin 4 → ℂ}
    (h : ∀ i j, a' i - a' j = (a i - a j) * ∑ k, c k * (u k i * u k j)) (x : R) :
    (∑ i, a' i • P i) * x - x * ∑ i, a' i • Q i =
      ∑ k, c k • ((∑ i, u k i • P i) * ((∑ i, a i • P i) * x - x * ∑ i, a i • Q i) *
        ∑ i, u k i • Q i) := by
  have hl : ∀ (v : Fin 4 → ℂ) i, P i * ∑ j, v j • P j = v i • P i := by
    intro v i
    simp [Finset.mul_sum, hP]
  have hr : ∀ (v : Fin 4 → ℂ) j, (∑ i, v i • Q i) * Q j = v j • Q j := by
    intro v j
    simp [Finset.sum_mul, hQ]
  have key : ∀ y z : R, (∀ i j, P i * y * Q j = P i * z * Q j) → y = z := by
    intro y z hyz
    have : ∀ y : R, y = ∑ i, ∑ j, P i * y * Q j := by
      intro y
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hP₁, hQ₁, one_mul, mul_one]
    rw [this y, this z]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hyz i j
  have hc : ∀ (v : Fin 4 → ℂ) i j,
      P i * ((∑ i, v i • P i) * x - x * ∑ i, v i • Q i) * Q j = (v i - v j) • (P i * x * Q j) := by
    intro v i j
    rw [mul_sub, sub_mul, ← mul_assoc, hl, ← mul_assoc (P i) x, mul_assoc (P i * x), hr,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← sub_smul]
  refine key _ _ fun i j => ?_
  rw [hc, h, Finset.mul_sum, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ∀ w, P i * ((∑ i, u k i • P i) * w * ∑ i, u k i • Q i) * Q j =
      (u k i * u k j) • (P i * w * Q j) := by
    intro w
    rw [← mul_assoc, ← mul_assoc, hl, mul_assoc _ _ (Q j), hr, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul]
  rw [mul_smul_comm, smul_mul_assoc, hk, hc, smul_smul, smul_smul]
  congr 1
  ring

end Ring

/-! ## C*-algebras -/

section CStar

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The spectral projections of a normal element with finite spectrum. -/
theorem exists_projections {a : Fin 4 → ℂ} (ha : Function.Injective a) (x : 𝔄) [IsStarNormal x]
    (hx : spectrum ℂ x ⊆ Set.range a) :
    ∃ P : Fin 4 → 𝔄, (∀ i j, P i * P j = if i = j then P i else 0) ∧ (∑ i, P i = 1) ∧
      (∀ i, star (P i) = P i) ∧ x = ∑ i, a i • P i := by
  have hfin : (spectrum ℂ x).Finite := (Set.finite_range a).subset hx
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ x) := fun f => hfin.continuousOn f
  let e : Fin 4 → ℂ → ℂ := fun i z => if z = a i then 1 else 0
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

theorem mem_unitary_sum {P : Fin 4 → 𝔄} (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (hP₁ : ∑ i, P i = 1) (hPs : ∀ i, star (P i) = P i) {u : Fin 4 → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    ∑ i, u i • P i ∈ unitary 𝔄 := by
  have h : ∀ v w : Fin 4 → ℂ, (∀ i, v i * w i = 1) →
      (∑ i, v i • P i) * ∑ i, w i • P i = 1 := by
    intro v w hvw
    rw [← hP₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.mul_sum, hP, smul_smul, mul_comm (w i), hvw]
  have hs : star (∑ i, u i • P i) = ∑ i, conj (u i) • P i := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_smul, hPs]; rfl
  rw [Unitary.mem_iff, hs]
  exact ⟨h _ _ fun i => by rw [mul_comm, mul_conj_one (hu i)],
    h _ _ fun i => mul_conj_one (hu i)⟩

/-- For normal elements with spectra among four points, `A*X - XB*` is a combination of three
unitary transforms of `AX - XB`, and the sum of the moduli of the coefficients is the
half-angle sum of the Ptolemy triangle. -/
theorem exists_unitary_sum {a : Fin 4 → ℂ} (ha : Function.Injective a) {A B : 𝔄}
    (hA : IsStarNormal A) (hB : IsStarNormal B) (hAs : spectrum ℂ A ⊆ Set.range a)
    (hBs : spectrum ℂ B ⊆ Set.range a) :
    ∃ (c : Fin 3 → ℂ) (U V : Fin 3 → 𝔄), (∀ k, U k ∈ unitary 𝔄) ∧ (∀ k, V k ∈ unitary 𝔄) ∧
      ∑ k, ‖c k‖ = ptolemyConstant a ∧
      ∀ X, star A * X - X * star B = ∑ k, c k • (U k * (A * X - X * B) * V k) := by
  obtain ⟨c, u, hu, hc, hm⟩ := exists_multiplier ha
  obtain ⟨P, hP, hP₁, hPs, hPa⟩ := exists_projections ha A hAs
  obtain ⟨Q, hQ, hQ₁, hQs, hQa⟩ := exists_projections ha B hBs
  refine ⟨c, fun k => ∑ i, u k i • P i, fun k => ∑ i, u k i • Q i,
    fun k => mem_unitary_sum hP hP₁ hPs (hu k), fun k => mem_unitary_sum hQ hQ₁ hQs (hu k), hc,
    fun X => ?_⟩
  have hsA : star A = ∑ i, conj (a i) • P i := by
    rw [hPa, star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_smul, hPs]; rfl
  have hsB : star B = ∑ i, conj (a i) • Q i := by
    rw [hQa, star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_smul, hQs]; rfl
  rw [hsA, hsB]
  have := multiplier_identity hP hQ hP₁ hQ₁ (a := a) (a' := fun i => conj (a i))
    (fun i j => by rw [← map_sub]; exact hm i j) X
  rw [← hPa, ← hQa] at this
  exact this

theorem ptolemyConstant_le {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ptolemyConstant a ≤ 3 / 2 := by
  obtain ⟨d, α, β, γ, hd, hα, hβ, hγ, -, -, -, hP, -⟩ := exists_gauge ha
  rw [hP]
  exact halfSum_le hα hβ hγ

theorem one_le_ptolemyConstant {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    1 ≤ ptolemyConstant a := by
  obtain ⟨d, α, β, γ, hd, hα, hβ, hγ, h₁, h₂, h₃, hP, -⟩ := exists_gauge ha
  rw [hP]
  exact one_le_halfSum hα hβ hγ h₁ h₂ h₃

/-- The bound in every unitarily invariant seminorm. -/
theorem seminorm_le {a : Fin 4 → ℂ} (ha : Function.Injective a) (N : Seminorm ℂ 𝔄)
    (hN : ∀ U ∈ unitary 𝔄, ∀ X, N (U * X) = N X ∧ N (X * U) = N X) {A B : 𝔄}
    (hA : IsStarNormal A) (hB : IsStarNormal B) (hAs : spectrum ℂ A ⊆ Set.range a)
    (hBs : spectrum ℂ B ⊆ Set.range a) (X : 𝔄) :
    N (star A * X - X * star B) ≤ ptolemyConstant a * N (A * X - X * B) := by
  obtain ⟨c, U, V, hU, hV, hc, h⟩ := exists_unitary_sum ha hA hB hAs hBs
  rw [h, ← hc, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul_eq_mul, (hN _ (hV k) _).2, (hN _ (hU k) _).1]

theorem norm_unitary_mul {U : 𝔄} (hU : U ∈ unitary 𝔄) (X : 𝔄) :
    ‖U * X‖ = ‖X‖ ∧ ‖X * U‖ = ‖X‖ :=
  ⟨CStarRing.norm_mem_unitary_mul X hU, CStarRing.norm_mul_mem_unitary X hU⟩

/-- The bound in the norm of a C*-algebra, with the constant of the four points. -/
theorem norm_le {a : Fin 4 → ℂ} (ha : Function.Injective a) {A B : 𝔄}
    (hA : IsStarNormal A) (hB : IsStarNormal B) (hAs : spectrum ℂ A ⊆ Set.range a)
    (hBs : spectrum ℂ B ⊆ Set.range a) (X : 𝔄) :
    ‖star A * X - X * star B‖ ≤ ptolemyConstant a * ‖A * X - X * B‖ :=
  seminorm_le ha (normSeminorm ℂ 𝔄) (fun _ hU X => norm_unitary_mul hU X) hA hB hAs hBs X

/-! ## At most four points -/

theorem exists_injective {S : Set ℂ} (hS : S.encard ≤ 4) :
    ∃ a : Fin 4 → ℂ, Function.Injective a ∧ S ⊆ Set.range a := by
  have hfin : S.Finite := Set.finite_of_encard_le_coe (k := 4) hS
  have hcard : hfin.toFinset.card ≤ 4 := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  obtain ⟨t, hSt, ht⟩ := Infinite.exists_superset_card_eq hfin.toFinset 4 hcard
  refine ⟨fun i => (t.equivFinOfCardEq ht).symm i, fun i j h => ?_, fun z hz => ?_⟩
  · exact (t.equivFinOfCardEq ht).symm.injective (Subtype.ext h)
  · exact ⟨t.equivFinOfCardEq ht ⟨z, hSt (hfin.mem_toFinset.2 hz)⟩, by simp⟩

/-- The bound `3 / 2` in the norm of a C*-algebra. -/
theorem norm_le_three_halves {A B : 𝔄} (hA : IsStarNormal A) (hB : IsStarNormal B)
    (h : (spectrum ℂ A ∪ spectrum ℂ B).encard ≤ 4) (X : 𝔄) :
    ‖star A * X - X * star B‖ ≤ 3 / 2 * ‖A * X - X * B‖ := by
  obtain ⟨a, ha, hS⟩ := exists_injective h
  exact (norm_le ha hA hB (Set.subset_union_left.trans hS)
    (Set.subset_union_right.trans hS) X).trans
    (mul_le_mul_of_nonneg_right (ptolemyConstant_le ha) (norm_nonneg _))

/-- The bound `3 / 2` in a unitarily invariant seminorm. -/
theorem seminorm_le_three_halves (N : Seminorm ℂ 𝔄)
    (hN : ∀ U ∈ unitary 𝔄, ∀ X, N (U * X) = N X ∧ N (X * U) = N X) {A B : 𝔄}
    (hA : IsStarNormal A) (hB : IsStarNormal B)
    (h : (spectrum ℂ A ∪ spectrum ℂ B).encard ≤ 4) (X : 𝔄) :
    N (star A * X - X * star B) ≤ 3 / 2 * N (A * X - X * B) := by
  obtain ⟨a, ha, hS⟩ := exists_injective h
  exact (seminorm_le ha N hN hA hB (Set.subset_union_left.trans hS)
    (Set.subset_union_right.trans hS) X).trans
    (mul_le_mul_of_nonneg_right (ptolemyConstant_le ha) (apply_nonneg _ _))

end CStar

end FivePointFuglede.FourPoint
