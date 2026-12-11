import TernaryCones.Statement

set_option autoImplicit false

/-!
# Elimination of the free coordinates

A form in `cone M` is a sum of squares plus a nonnegative form with a Gram matrix supported on `M`.
-/

namespace TernaryCones

open MvPolynomial

variable {d : ℕ}

/-- The quadratic form of `A`. -/
def quad (A : Matrix (Exponent d) (Exponent d) ℝ) (z : Exponent d → ℝ) : ℝ := z ⬝ᵥ A.mulVec z

theorem quad_eq (A : Matrix (Exponent d) (Exponent d) ℝ) (z : Exponent d → ℝ) :
    quad A z = ∑ α, ∑ β, A α β * z α * z β := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem value_add {R : Type*} [CommSemiring R] (x : Fin 3 → R) (α β : Fin 3 →₀ ℕ) :
    value x (α + β) = value x α * value x β := by
  simp [value, pow_add, Finset.prod_mul_distrib]

theorem eval_monomial_value (x : Fin 3 → ℝ) (α : Fin 3 →₀ ℕ) (a : ℝ) :
    eval x (monomial α a) = a * value x α := by
  rw [eval_monomial, value, Finsupp.prod_fintype _ _ fun i => pow_zero _]

theorem eval_gram (A : Matrix (Exponent d) (Exponent d) ℝ) (x : Fin 3 → ℝ) :
    eval x (gram A) = quad A fun α => value x α.1 := by
  rw [quad_eq, gram, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial_value, value_add, mul_assoc]

theorem gram_add (A B : Matrix (Exponent d) (Exponent d) ℝ) :
    gram (A + B) = gram A + gram B := by
  simp only [gram, Matrix.add_apply, map_add, Finset.sum_add_distrib]

/-- The form of degree `d` with the coefficients `c`. -/
noncomputable def polyOf (c : Exponent d → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ α, monomial α.1 (c α)

theorem degree_exponent (α : Exponent d) : α.1.degree = d := by
  have h := (Finset.mem_finsuppAntidiag.1 α.2).1
  rw [Finsupp.degree_eq_sum]
  exact h

theorem polyOf_isHomogeneous (c : Exponent d → ℝ) : (polyOf c).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (degree_exponent α)

theorem eval_polyOf (c : Exponent d → ℝ) (x : Fin 3 → ℝ) :
    eval x (polyOf c) = ∑ α, c α * value x α.1 := by
  rw [polyOf, map_sum]
  exact Finset.sum_congr rfl fun α _ => eval_monomial_value x α.1 (c α)

theorem exists_exponent {γ : Fin 3 →₀ ℕ} (h : γ.degree = d) : ∃ α : Exponent d, α.1 = γ := by
  refine ⟨⟨γ, Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, rfl⟩
  rw [← h, Finsupp.degree_eq_sum]

theorem eq_polyOf {h : MvPolynomial (Fin 3) ℝ} (hh : h.IsHomogeneous d) :
    h = polyOf fun α : Exponent d => h.coeff α.1 := by
  classical
  ext γ
  rw [polyOf, coeff_sum]
  simp only [coeff_monomial]
  by_cases hγ : γ.degree = d
  · obtain ⟨α, rfl⟩ := exists_exponent hγ
    rw [Finset.sum_eq_single α, if_pos rfl]
    · intro β _ hβ
      exact if_neg fun e => hβ (Subtype.ext e)
    · exact fun e => absurd (Finset.mem_univ _) e
  · rw [hh.coeff_eq_zero hγ, Finset.sum_eq_zero]
    intro α _
    refine if_neg fun e => hγ ?_
    rw [← e]
    exact degree_exponent α

theorem polyOf_sq (c : Exponent d → ℝ) : polyOf c ^ 2 = gram (Matrix.vecMulVec c c) := by
  rw [sq, polyOf, gram, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
    rw [monomial_mul, Matrix.vecMulVec_apply]

theorem quad_vecMulVec (c z : Exponent d → ℝ) : quad (Matrix.vecMulVec c c) z = (c ⬝ᵥ z) ^ 2 := by
  rw [quad_eq, sq, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
    rw [Matrix.vecMulVec_apply]
    ring

theorem quad_add (A B : Matrix (Exponent d) (Exponent d) ℝ) (z : Exponent d → ℝ) :
    quad (A + B) z = quad A z + quad B z := by
  simp [quad, Matrix.add_mulVec, dotProduct_add]

/-- Sums of squares lie in all cones. -/
theorem sumsOfSquares_subset (M : Set (Exponent d)) : sumsOfSquares d ⊆ cone M := by
  rintro f ⟨s, h, hh, rfl⟩
  have key : ∀ S : Finset (Fin s), ∃ A : Matrix (Exponent d) (Exponent d) ℝ, A.IsSymm ∧
      ∑ k ∈ S, h k ^ 2 = gram A ∧ ∀ z, 0 ≤ quad A z := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, Matrix.transpose_zero, by simp [gram], fun z => by simp [quad]⟩
    | insert k S hk ih =>
      obtain ⟨A, hA, hs, hq⟩ := ih
      refine ⟨Matrix.vecMulVec (fun α => (h k).coeff α.1) (fun α => (h k).coeff α.1) + A,
        ?_, ?_, ?_⟩
      · refine Matrix.IsSymm.add ?_ hA
        ext α β
        simp [Matrix.vecMulVec_apply, mul_comm]
      · rw [Finset.sum_insert hk, hs, gram_add, ← polyOf_sq, ← eq_polyOf (hh k)]
      · intro z
        rw [quad_add, quad_vecMulVec]
        have := hq z
        positivity
  obtain ⟨A, hA, hs, hq⟩ := key Finset.univ
  exact ⟨A, hA, hs, fun z _ => hq z⟩

/-- The real points parametrized by real points. -/
def realParam (M : Set (Exponent d)) : Set (Exponent d → ℝ) :=
  {z | ∃ x : Fin 3 → ℝ, ∀ α ∈ M, z α = value x α.1}

theorem value_ofReal (x : Fin 3 → ℝ) (α : Fin 3 →₀ ℕ) :
    ((value x α : ℝ) : ℂ) = value (fun i => (x i : ℂ)) α := by
  simp [value]

theorem realParam_subset (M : Set (Exponent d)) : realParam M ⊆ realPoints M := by
  rintro z ⟨x, hx⟩ k F - hF
  refine hF _ ⟨fun i => (x i : ℂ), fun α hα => ?_⟩
  change ((z α : ℝ) : ℂ) = _
  rw [hx α hα, value_ofReal]

theorem realPoints_anti {M M' : Set (Exponent d)} (h : M ⊆ M') : realPoints M' ⊆ realPoints M := by
  intro z hz k F hk hF
  exact hz k F hk fun w ⟨x, hx⟩ => hF w ⟨x, fun α hα => hx α (h hα)⟩

theorem cone_mono {M M' : Set (Exponent d)} (h : M ⊆ M') : cone M ⊆ cone M' := by
  rintro f ⟨A, hA, hf, hq⟩
  exact ⟨A, hA, hf, fun z hz => hq z (realPoints_anti h hz)⟩

theorem add_single_mem {M : Set (Exponent d)} {z : Exponent d → ℝ} (hz : z ∈ realParam M)
    {ν : Exponent d} (hν : ν ∉ M) (t : ℝ) : z + Pi.single ν t ∈ realParam M := by
  classical
  obtain ⟨x, hx⟩ := hz
  refine ⟨x, fun α hα => ?_⟩
  have : α ≠ ν := fun e => hν (e ▸ hα)
  rw [Pi.add_apply, Pi.single_eq_of_ne this, add_zero, hx α hα]

theorem quad_add_single {A : Matrix (Exponent d) (Exponent d) ℝ} (hA : A.IsSymm)
    (z : Exponent d → ℝ) (ν : Exponent d) (t : ℝ) :
    quad A (z + Pi.single ν t) = quad A z + 2 * t * (A.mulVec z) ν + t ^ 2 * A ν ν := by
  classical
  have e1 : A.mulVec (Pi.single ν t) = fun α => A α ν * t := by
    funext α
    simp [Matrix.mulVec, dotProduct_single]
  have e2 : z ⬝ᵥ (fun α => A α ν * t) = t * (A.mulVec z) ν := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hA.apply α ν]
    ring
  have e3 : Pi.single ν t ⬝ᵥ A.mulVec z = t * (A.mulVec z) ν := single_dotProduct _ _ _
  have e4 : Pi.single ν t ⬝ᵥ (fun α => A α ν * t) = t ^ 2 * A ν ν := by
    rw [single_dotProduct]
    ring
  rw [quad, quad, Matrix.mulVec_add, e1, dotProduct_add, add_dotProduct, add_dotProduct, e2, e3, e4]
  ring

theorem eliminate (M : Set (Exponent d)) (N : Finset (Exponent d)) :
    ∀ A : Matrix (Exponent d) (Exponent d) ℝ, A.IsSymm → (∀ α ∈ N, α ∉ M) →
      (∀ α, α ∉ M → α ∉ N → ∀ β, A α β = 0) → (∀ z ∈ realParam M, 0 ≤ quad A z) →
      ∃ (s : ℕ) (l : Fin s → Exponent d → ℝ) (A' : Matrix (Exponent d) (Exponent d) ℝ),
        (∀ α, α ∉ M → ∀ β, A' α β = 0) ∧ A'.IsSymm ∧ (∀ z ∈ realParam M, 0 ≤ quad A' z) ∧
          ∀ z ∈ realParam M, quad A z = ∑ k, (l k ⬝ᵥ z) ^ 2 + quad A' z := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    intro A hA _ h0 hq
    exact ⟨0, Fin.elim0, A, fun α hα => h0 α hα (Finset.notMem_empty _), hA, hq, fun z _ => by simp⟩
  | insert ν N hν ih =>
    intro A hA hN h0 hq
    have hνM : ν ∉ M := hN ν (Finset.mem_insert_self _ _)
    have hN' : ∀ α ∈ N, α ∉ M := fun α hα => hN α (Finset.mem_insert_of_mem hα)
    have hquad : ∀ z ∈ realParam M, ∀ t : ℝ,
        0 ≤ quad A z + 2 * t * (A.mulVec z) ν + t ^ 2 * A ν ν := fun z hz t => by
      rw [← quad_add_single hA]
      exact hq _ (add_single_mem hz hνM t)
    by_cases hδ : A ν ν = 0
    · have hL : ∀ z ∈ realParam M, (A.mulVec z) ν = 0 := by
        intro z hz
        by_contra hne
        have := hquad z hz (-(quad A z + 1) / (2 * (A.mulVec z) ν))
        rw [hδ, mul_zero, add_zero] at this
        have e : 2 * (-(quad A z + 1) / (2 * (A.mulVec z) ν)) * (A.mulVec z) ν =
            -(quad A z + 1) := by
          field_simp
        rw [e] at this
        linarith
      let A₁ : Matrix (Exponent d) (Exponent d) ℝ := fun α β => if α = ν ∨ β = ν then 0 else A α β
      have hA₁ : A₁.IsSymm := by
        ext α β
        change (if β = ν ∨ α = ν then 0 else A β α) = if α = ν ∨ β = ν then 0 else A α β
        rw [hA.apply α β]
        simp only [or_comm]
      have hA₁q : ∀ z ∈ realParam M, quad A₁ z = quad A z := by
        intro z hz
        have e1 : quad A₁ z = quad A (z + Pi.single ν (-(z ν))) := by
          rw [quad_eq, quad_eq]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          change (if α = ν ∨ β = ν then 0 else A α β) * z α * z β = _
          by_cases h1 : α = ν
          · subst h1
            simp
          · by_cases h2 : β = ν
            · subst h2
              simp
            · rw [if_neg (by tauto), Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne h1,
                Pi.single_eq_of_ne h2, add_zero, add_zero]
        rw [e1, quad_add_single hA, hL z hz, hδ]
        ring
      obtain ⟨s, l, A', h1, h2, h3, h4⟩ := ih A₁ hA₁ hN' (fun α hα hαN β => by
        change (if α = ν ∨ β = ν then 0 else A α β) = 0
        split_ifs with hor
        · rfl
        · refine h0 α hα (fun hmem => ?_) β
          rcases Finset.mem_insert.1 hmem with e | e
          · exact hor (Or.inl e)
          · exact hαN e) fun z hz => by
        rw [hA₁q z hz]
        exact hq z hz
      exact ⟨s, l, A', h1, h2, h3, fun z hz => by rw [← hA₁q z hz, h4 z hz]⟩
    · have hδ0 : 0 < A ν ν := by
        refine lt_of_le_of_ne ?_ (Ne.symm hδ)
        by_contra hneg
        push Not at hneg
        have hz : (fun α : Exponent d => value (0 : Fin 3 → ℝ) α.1) ∈ realParam M :=
          ⟨0, fun _ _ => rfl⟩
        set z := fun α : Exponent d => value (0 : Fin 3 → ℝ) α.1
        have hall := hquad z hz
        have h1 := discrim_le_zero (a := A ν ν) (b := 2 * (A.mulVec z) ν) (c := quad A z)
          fun t => by
            have := hall t
            nlinarith
        unfold discrim at h1
        have h2 := hq z hz
        have h3 := hall 1
        have h4 : quad A z = 0 := by
          by_contra hne
          have : 0 < quad A z := lt_of_le_of_ne h2 (Ne.symm hne)
          nlinarith [mul_neg_of_neg_of_pos hneg this, sq_nonneg (2 * (A.mulVec z) ν)]
        have h5 : (A.mulVec z) ν = 0 := by
          rw [h4] at h1
          nlinarith [sq_nonneg ((A.mulVec z) ν)]
        rw [h4, h5] at h3
        linarith
      let A₁ : Matrix (Exponent d) (Exponent d) ℝ :=
        fun α β => A α β - A ν α * A ν β / A ν ν
      have hA₁ : A₁.IsSymm := by
        ext α β
        change A β α - A ν β * A ν α / A ν ν = A α β - A ν α * A ν β / A ν ν
        rw [hA.apply α β, mul_comm]
      have hA₁q : ∀ z, quad A₁ z = quad A z - ((A.mulVec z) ν) ^ 2 / A ν ν := by
        intro z
        have e : ((A.mulVec z) ν) ^ 2 / A ν ν =
            ∑ α, ∑ β, A ν α * A ν β / A ν ν * z α * z β := by
          rw [sq, Matrix.mulVec, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun β _ => by ring
        rw [e, quad_eq, quad_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        change (A α β - A ν α * A ν β / A ν ν) * z α * z β = _
        ring
      have hA₁n : ∀ z ∈ realParam M, 0 ≤ quad A₁ z := by
        intro z hz
        have := hquad z hz (-((A.mulVec z) ν) / A ν ν)
        rw [hA₁q]
        have e : 2 * (-((A.mulVec z) ν) / A ν ν) * (A.mulVec z) ν +
            (-((A.mulVec z) ν) / A ν ν) ^ 2 * A ν ν = -(((A.mulVec z) ν) ^ 2 / A ν ν) := by
          field_simp
          ring
        linarith
      obtain ⟨s, l, A', h1, h2, h3, h4⟩ := ih A₁ hA₁ hN' (fun α hα hαN β => by
        change A α β - A ν α * A ν β / A ν ν = 0
        by_cases hαν : α = ν
        · subst hαν
          field_simp
          ring
        · have hα0 : ∀ β, A α β = 0 := h0 α hα fun hmem => by
            rcases Finset.mem_insert.1 hmem with e | e
            · exact hαν e
            · exact hαN e
          rw [hα0 β, ← hA.apply ν α, hα0 ν]
          simp) hA₁n
      refine ⟨s + 1, Fin.cons (fun α => A ν α / Real.sqrt (A ν ν)) l, A', h1, h2, h3,
        fun z hz => ?_⟩
      have e : ((fun α => A ν α / Real.sqrt (A ν ν)) ⬝ᵥ z) ^ 2 =
          ((A.mulVec z) ν) ^ 2 / A ν ν := by
        have : (fun α => A ν α / Real.sqrt (A ν ν)) ⬝ᵥ z = (A.mulVec z) ν / Real.sqrt (A ν ν) := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
          exact Finset.sum_congr rfl fun α _ => by ring
        rw [this, div_pow, Real.sq_sqrt hδ0.le]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e, add_assoc, ← h4 z hz, hA₁q]
      ring

theorem exists_eliminated {M : Set (Exponent d)} {A : Matrix (Exponent d) (Exponent d) ℝ}
    (hA : A.IsSymm) (hq : ∀ z ∈ realPoints M, 0 ≤ quad A z) :
    ∃ (s : ℕ) (l : Fin s → Exponent d → ℝ) (A' : Matrix (Exponent d) (Exponent d) ℝ),
      (∀ α, α ∉ M → ∀ β, A' α β = 0) ∧ A'.IsSymm ∧ (∀ z ∈ realParam M, 0 ≤ quad A' z) ∧
        ∀ z ∈ realParam M, quad A z = ∑ k, (l k ⬝ᵥ z) ^ 2 + quad A' z := by
  classical
  refine eliminate M (Finset.univ.filter fun α => α ∉ M) A hA ?_ ?_ ?_
  · intro α hα
    exact (Finset.mem_filter.1 hα).2
  · intro α hα hαN
    exact (hαN (Finset.mem_filter.2 ⟨Finset.mem_univ α, hα⟩)).elim
  · intro z hz
    exact hq z (realParam_subset M hz)

theorem value_mem_realParam (M : Set (Exponent d)) (x : Fin 3 → ℝ) :
    (fun α : Exponent d => value x α.1) ∈ realParam M := ⟨x, fun _ _ => rfl⟩

theorem gram_eq_of_quad {A A' : Matrix (Exponent d) (Exponent d) ℝ} {s : ℕ}
    {l : Fin s → Exponent d → ℝ} (h : ∀ x : Fin 3 → ℝ, quad A (fun α => value x α.1) =
      ∑ k, (l k ⬝ᵥ fun α => value x α.1) ^ 2 + quad A' fun α => value x α.1) :
    gram A = ∑ k, polyOf (l k) ^ 2 + gram A' := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_gram, map_add, eval_gram, map_sum, h x]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_pow, eval_polyOf]
  simp only [dotProduct]

/-- A form in `cone M` is a sum of squares and a nonnegative form with a Gram matrix on `M`. -/
theorem exists_decomposition {M : Set (Exponent d)} {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ cone M) :
    ∃ (s : ℕ) (h : Fin s → MvPolynomial (Fin 3) ℝ) (A : Matrix (Exponent d) (Exponent d) ℝ),
      (∀ k, (h k).IsHomogeneous d) ∧ (∀ α β, A α β ≠ 0 → α ∈ M ∧ β ∈ M) ∧
        (∀ x, 0 ≤ eval x (gram A)) ∧ f = ∑ k, h k ^ 2 + gram A := by
  obtain ⟨A, hA, hfA, hq⟩ := hf
  obtain ⟨s, l, A', h1, h2, h3, h4⟩ := exists_eliminated hA hq
  refine ⟨s, fun k => polyOf (l k), A', fun k => polyOf_isHomogeneous _, ?_, ?_, ?_⟩
  · intro α β hne
    constructor
    · by_contra hα
      exact hne (h1 α hα β)
    · by_contra hβ
      exact hne (by rw [← h2.apply α β]; exact h1 β hβ α)
  · intro x
    rw [eval_gram]
    exact h3 _ (value_mem_realParam M x)
  · rw [hfA]
    exact gram_eq_of_quad fun x => h4 _ (value_mem_realParam M x)

theorem coeff_gram_eq_zero {M : Set (Exponent d)} {A : Matrix (Exponent d) (Exponent d) ℝ}
    (hA : ∀ α β, A α β ≠ 0 → α ∈ M ∧ β ∈ M) {γ : Fin 3 →₀ ℕ}
    (hγ : ∀ α ∈ M, ∀ β ∈ M, α.1 + β.1 ≠ γ) : (gram A).coeff γ = 0 := by
  classical
  rw [gram, coeff_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [coeff_monomial]
  split_ifs with e
  · by_contra hne
    exact hγ α (hA α β hne).1 β (hA α β hne).2 e
  · rfl

/-- The criterion used for all strict inclusions. -/
theorem notMem_cone {M : Set (Exponent d)} {f : MvPolynomial (Fin 3) ℝ} {γ : Fin 3 →₀ ℕ}
    (hγ : ∀ α ∈ M, ∀ β ∈ M, α.1 + β.1 ≠ γ) (hf : f.coeff γ ≠ 0)
    (hN : ∀ h : MvPolynomial (Fin 3) ℝ, h.IsHomogeneous d →
      (∀ x, eval x h ^ 2 ≤ eval x f) → (h ^ 2).coeff γ = 0) : f ∉ cone M := by
  intro hmem
  obtain ⟨s, h, A, hh, hA, hpos, rfl⟩ := exists_decomposition hmem
  apply hf
  rw [coeff_add, coeff_gram_eq_zero hA hγ, add_zero, coeff_sum]
  refine Finset.sum_eq_zero fun k _ => hN (h k) (hh k) fun x => ?_
  rw [map_add, map_sum]
  simp only [map_pow]
  have h1 := Finset.single_le_sum (f := fun k => eval x (h k) ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ k)
  have h2 := hpos x
  exact h1.trans (le_add_of_nonneg_right h2)

end TernaryCones
