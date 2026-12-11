import FoguelHankel.VonNeumann

set_option autoImplicit false

/-!
# Matrices with the canonical anticommutation relations
-/

namespace FoguelHankel

open Finset ComplexConjugate Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {K : Finset ℕ} {c : ℕ → Matrix D D ℂ}

theorem IsCAR.star_eq (hc : IsCAR K c) (k l : ℕ) :
    c k * (c l)ᴴ + (c l)ᴴ * c k = if k = l ∧ k ∈ K then 1 else 0 := by
  by_cases hk : k ∈ K
  · by_cases hl : l ∈ K
    · rw [hc.star k hk l hl]
      simp [hk]
    · have hkl : ¬ (k = l ∧ k ∈ K) := fun h => hl (h.1 ▸ h.2)
      rw [hc.zero l hl, if_neg hkl]
      simp
  · have hkl : ¬ (k = l ∧ k ∈ K) := fun h => hk h.2
    rw [hc.zero k hk, if_neg hkl]
    simp

/-- A CAR family is `ℓ²`-contractive. -/
theorem IsCAR.isRow (hc : IsCAR K c) : IsRow (ops c) := by
  intro s b
  set T := ∑ k ∈ s, b k • c k with hT
  have h0 : ∑ k ∈ s, b k • ops c k = toEuclideanCLM (𝕜 := ℂ) T := by
    rw [hT, map_sum]
    exact sum_congr rfl fun k _ => (map_smul _ _ _).symm
  set σ : ℝ := ∑ k ∈ s, if k ∈ K then ‖b k‖ ^ 2 else 0 with hσ
  have hσ0 : 0 ≤ σ := sum_nonneg fun k _ => by split_ifs <;> positivity
  have hσ1 : σ ≤ ∑ k ∈ s, ‖b k‖ ^ 2 := sum_le_sum fun k _ => by
    split_ifs
    · exact le_rfl
    · positivity
  have h1 : T * Tᴴ + Tᴴ * T = (σ : ℂ) • (1 : Matrix D D ℂ) := by
    have h2 : Tᴴ = ∑ l ∈ s, conj (b l) • (c l)ᴴ := by
      rw [hT, conjTranspose_sum]
      exact sum_congr rfl fun l _ => by rw [conjTranspose_smul]; rfl
    have h3 : T * Tᴴ + Tᴴ * T = ∑ k ∈ s, ∑ l ∈ s, (b k * conj (b l)) •
        (c k * (c l)ᴴ + (c l)ᴴ * c k) := by
      rw [h2, hT, sum_mul_sum, sum_mul_sum, sum_comm (s := s) (t := s)
        (f := fun l k => (conj (b l) • (c l)ᴴ) * (b k • c k)), ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_add, mul_comm (conj (b l))]
    rw [h3, hσ, Complex.ofReal_sum, sum_smul]
    refine sum_congr rfl fun k hk => ?_
    simp_rw [hc.star_eq]
    rw [sum_eq_single k]
    · by_cases h : k ∈ K
      · simp only [h, and_self, if_true]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [h]
    · intro l _ hl
      rw [if_neg (fun h => hl h.1.symm), smul_zero]
    · exact fun h => absurd hk h
  rw [h0]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
    (Real.sqrt_nonneg σ) fun x => ?_) 2).trans ((Real.sq_sqrt hσ0).le.trans hσ1)
  set t := toEuclideanCLM (𝕜 := ℂ) T with ht
  have hadj : ContinuousLinearMap.adjoint t = toEuclideanCLM (𝕜 := ℂ) Tᴴ := by
    rw [ht]
    exact (map_star (toEuclideanCLM (𝕜 := ℂ) (n := D)) T).symm
  have h4 : t * ContinuousLinearMap.adjoint t + ContinuousLinearMap.adjoint t * t =
      (σ : ℂ) • 1 := by
    rw [hadj, ht, ← map_mul, ← map_mul, ← map_add, h1, map_smul, map_one]
  have h5 : inner ℂ x ((t * ContinuousLinearMap.adjoint t +
      ContinuousLinearMap.adjoint t * t) x) =
      ((‖t x‖ ^ 2 + ‖ContinuousLinearMap.adjoint t x‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ x (t (ContinuousLinearMap.adjoint t x) + ContinuousLinearMap.adjoint t (t x)) = _
    rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left t _ x,
      ContinuousLinearMap.adjoint_inner_right t x, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    push_cast
    exact add_comm _ _
  rw [h4, _root_.smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K] at h5
  have h6 : σ * ‖x‖ ^ 2 = ‖t x‖ ^ 2 + ‖ContinuousLinearMap.adjoint t x‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [← h5]
    push_cast
    rfl
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hσ0]
  nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint t x‖]

/-- The complex conjugate matrices satisfy the relations as well. -/
theorem IsCAR.conj (hc : IsCAR K c) : IsCAR K fun k => (c k).map (starRingEnd ℂ) := by
  have hstar : ∀ l, ((c l).map (starRingEnd ℂ))ᴴ = ((c l)ᴴ).map (starRingEnd ℂ) := fun l => by
    ext i j
    simp
  refine ⟨fun k hk l hl => ?_, fun k hk l hl => ?_, fun k hk => ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hc.anti k hk l hl]
    simp
  · rw [hstar, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      hc.star k hk l hl]
    split_ifs <;> simp
  · rw [hc.zero k hk]
    simp

/-- The Hilbert-Schmidt norm: `∑ |c_{rs}|² = d / 2`. -/
theorem IsCAR.sum_sq (hc : IsCAR K c) {k : ℕ} (hk : k ∈ K) :
    ∑ r, ∑ s, conj (c k r s) * c k r s = (Fintype.card D : ℂ) / 2 := by
  have h1 := congrArg Matrix.trace (hc.star k hk k hk)
  rw [if_pos rfl, trace_add, trace_mul_comm (c k)ᴴ, trace_one] at h1
  have h2 : Matrix.trace (c k * (c k)ᴴ) = ∑ r, ∑ s, conj (c k r s) * c k r s := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [mul_comm]; rfl
  rw [← h2]
  linear_combination h1 / 2

/-- One more generator, with the index `a`. -/
def extend (a : ℕ) (c : ℕ → Matrix D D ℂ) (k : ℕ) : Matrix (D ⊕ D) (D ⊕ D) ℂ :=
  if k = a then fromBlocks 0 1 0 0 else fromBlocks (c k) 0 0 (-c k)

theorem IsCAR.extend (hc : IsCAR K c) {a : ℕ} (ha : a ∉ K) : IsCAR (insert a K) (extend a c) := by
  have e1 : ∀ k ∈ K, FoguelHankel.extend a c k = fromBlocks (c k) 0 0 (-c k) :=
    fun k hk => if_neg fun (h : k = a) => ha (h ▸ hk)
  have e2 : FoguelHankel.extend a c a = fromBlocks 0 1 0 0 := if_pos rfl
  have e3 : ∀ k ∈ K, k ≠ a := fun k hk h => ha (h ▸ hk)
  refine ⟨fun k hk l hl => ?_, fun k hk l hl => ?_, fun k hk => ?_⟩
  · rcases mem_insert.1 hk with rfl | hk' <;> rcases mem_insert.1 hl with rfl | hl'
    · rw [e2, fromBlocks_multiply, fromBlocks_add]
      simp
    · rw [e1 l hl', e2, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
      simp
    · rw [e1 k hk', e2, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
      simp
    · have := hc.anti k hk' l hl'
      rw [e1 k hk', e1 l hl', fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
      simp [this]
  · rcases mem_insert.1 hk with rfl | hk' <;> rcases mem_insert.1 hl with rfl | hl'
    · rw [e2, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_add, if_pos rfl]
      simp
    · rw [e1 l hl', e2, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_add, if_neg (e3 l hl').symm]
      simp
    · rw [e1 k hk', e2, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_add, if_neg (e3 k hk')]
      simp
    · have := hc.star k hk' l hl'
      rw [e1 k hk', e1 l hl', fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_add]
      simp only [conjTranspose_zero, conjTranspose_neg, mul_zero, zero_mul, add_zero, zero_add,
        neg_mul, mul_neg, neg_neg, this]
      split_ifs <;> simp
  · rw [mem_insert, not_or] at hk
    rw [FoguelHankel.extend, if_neg hk.1, hc.zero k hk.2]
    simp

theorem IsCAR.reindex {D' : Type} [Fintype D'] [DecidableEq D'] (hc : IsCAR K c) (e : D' ≃ D) :
    IsCAR K fun k => (c k).submatrix e e := by
  refine ⟨fun k hk l hl => ?_, fun k hk l hl => ?_, fun k hk => ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv]
    change (c k * c l + c l * c k).submatrix e e = 0
    rw [hc.anti k hk l hl]
    rfl
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    change (c k * (c l)ᴴ + (c l)ᴴ * c k).submatrix e e = _
    rw [hc.star k hk l hl]
    split_ifs
    · exact submatrix_one_equiv e
    · rfl
  · rw [hc.zero k hk]; rfl

theorem exists_car_type (K : Finset ℕ) : ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D),
    Fintype.card D = 2 ^ K.card ∧ ∃ c : ℕ → Matrix D D ℂ, IsCAR K c := by
  induction K using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, rfl, 0,
      fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), fun _ _ => rfl⟩
  | insert a K ha ih =>
    obtain ⟨D, _, _, hD, c, hc⟩ := ih
    exact ⟨D ⊕ D, inferInstance, inferInstance, by
      rw [Fintype.card_sum, hD, card_insert_of_notMem ha, pow_succ]; ring, _, hc.extend ha⟩

theorem exists_car (K : Finset ℕ) :
    ∃ c : ℕ → Matrix (Fin (2 ^ K.card)) (Fin (2 ^ K.card)) ℂ, IsCAR K c := by
  obtain ⟨D, _, _, hD, c, hc⟩ := exists_car_type K
  exact ⟨_, hc.reindex (Fintype.equivFinOfCardEq hD).symm⟩

end FoguelHankel
