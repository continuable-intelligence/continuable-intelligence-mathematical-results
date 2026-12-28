import DepolarizingThreshold.ThreeUsesDecomposable

/-! The decomposable class of certificates at `p = 47/200` for every number of uses, and the law
of its refutation by a moment.

In the commutant coordinates of `ThreeUsesDecomposable` (site basis `B₀₀, B₀₁, B₁₀, B₁₁, 9 Π`), the
Schwarz form of `m` uses of `D_{47/200}` is the coefficient function `coefWPow m` on basis strings
`f : Fin m → Fin 5` (up to the positive factor `9^m 300^(2m)`). A coefficient function `X` is
placed at the label pair `(pairOne ∘ f, pairTwo ∘ f)` of the label matrix `labelMatrix X` on the
label strings `Fin m → Fin 3`; its positivity is the positivity of the commutant element. The
class `Decomposable m` is `W_m = P + Γ^{⊗m} Q` with both label matrices positive semidefinite
(the class of the certificate of `schwarzTest_three_midpoint`, which lies in it:
`decomposable_three`).

The law `pairing_nonneg_of_decomposable`: a moment `λ` that is a weighted sum of label squares,
whose swap image is again a weighted sum of label squares, pairs nonnegatively with `W_m` when the
class holds. Hence a moment of this form with a negative pairing refutes the class
(`not_decomposable_of_moment`). The positivity of a weighted sum of label squares is
`posSemidef_labelMatrix_of_squares`: its label matrix is the entrywise product of the Gram matrix
with the pattern matrix `∏ᵢ (s(ιᵢ) s(ι'ᵢ) + t(ιᵢ) t(ι'ᵢ))` (`label_pair_count`), a sum of squares.

Tactic marks: `decide` 1 use (`site_pair_count`, one fixed table of nine entries).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The coefficient of `⊗ C_f` in `9^m 300^(2m) W_m` at `p = 47/200`, `m` uses. -/
def coefWPow (m : ℕ) (f : Fin m → Fin 5) : ℤ :=
  300 ^ m * ∏ i, coefOne (f i) + 300 ^ m * ∏ i, coefTwo (f i) - 2 * 9 ^ m * ∏ i, coefThree (f i)

/-- The label matrix of a coefficient function: the coefficient of `⊗ C_f` at the label pair
`(pairOne ∘ f, pairTwo ∘ f)`, zero at the other pairs. -/
noncomputable def labelMatrix {m : ℕ} (X : (Fin m → Fin 5) → ℝ) :
    Matrix (Fin m → Fin 3) (Fin m → Fin 3) ℝ :=
  of fun ι ι' => ∑ f, if (fun i => pairOne (f i)) = ι ∧ (fun i => pairTwo (f i)) = ι' then X f
    else 0

/-- The coefficients of `Γ^{⊗m} Q` on the side `x ⊗ conj L` (at the scale `9^m`). -/
noncomputable def swapImage {m : ℕ} (Q : (Fin m → Fin 5) → ℝ) (f : Fin m → Fin 5) : ℝ :=
  ∑ g, Q g * ∏ i, (gammaNine (g i) (f i) : ℝ)

/-- The decomposable class at `m` uses: `W_m = P + Γ^{⊗m} Q` with positive label matrices. -/
def Decomposable (m : ℕ) : Prop :=
  ∃ P Q : (Fin m → Fin 5) → ℝ, (labelMatrix P).PosSemidef ∧ (labelMatrix Q).PosSemidef ∧
    ∀ f, (coefWPow m f : ℝ) = P f + swapImage Q f

/-- The quadratic form of a label matrix is the pairing of the coefficients with a label square. -/
theorem label_square_pairing {m : ℕ} (v : (Fin m → Fin 3) → ℝ) (X : (Fin m → Fin 5) → ℝ) :
    star v ⬝ᵥ (labelMatrix X *ᵥ v) =
      ∑ f, v (fun i => pairOne (f i)) * v (fun i => pairTwo (f i)) * X f := by
  simp only [dotProduct, mulVec, labelMatrix, of_apply, star_trivial, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ι _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [ite_and, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (fun i => pairOne (f i))]
  · rw [Finset.sum_eq_single (fun i => pairTwo (f i))]
    · simp only [if_true]
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The site count of label pairs: one basis element for a pair of labels below `2` or the pair
`(2, 2)`, none otherwise (fixed table of nine entries). -/
theorem site_pair_count : ∀ a b : Fin 3,
    (∑ c : Fin 5, if pairOne c = a ∧ pairTwo c = b then (1 : ℤ) else 0) =
      (if a = 2 then 0 else 1) * (if b = 2 then 0 else 1) +
        (if a = 2 then 1 else 0) * (if b = 2 then 1 else 0) := by
  decide

/-- The two site patterns: `s` (labels below `2`) and `t` (the label `2`). -/
def sitePattern (β : Fin 2) (a : Fin 3) : ℝ :=
  if β = 0 then (if a = 2 then 0 else 1) else (if a = 2 then 1 else 0)

/-- The number of basis strings with a given label pair is `∏ᵢ (s s' + t t')`, written as a sum of
products over the pattern strings `β : Fin m → Fin 2`. -/
theorem label_pair_count {m : ℕ} (ι ι' : Fin m → Fin 3) :
    (∑ f : Fin m → Fin 5,
        if (fun i => pairOne (f i)) = ι ∧ (fun i => pairTwo (f i)) = ι' then (1 : ℝ) else 0) =
      ∑ β : Fin m → Fin 2, (∏ i, sitePattern (β i) (ι i)) * ∏ i, sitePattern (β i) (ι' i) := by
  have h1 : ∀ f : Fin m → Fin 5,
      (if (fun i => pairOne (f i)) = ι ∧ (fun i => pairTwo (f i)) = ι' then (1 : ℝ) else 0) =
        ∏ i, if pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i then (1 : ℝ) else 0 := by
    intro f
    by_cases h : (fun i => pairOne (f i)) = ι ∧ (fun i => pairTwo (f i)) = ι'
    · rw [if_pos h]
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      rw [if_pos ⟨congrFun h.1 i, congrFun h.2 i⟩]
    · rw [if_neg h]
      have : ∃ i, ¬ (pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i) := by
        by_contra hc
        have hc' : ∀ i, pairOne (f i) = ι i ∧ pairTwo (f i) = ι' i :=
          fun i => not_not.mp (not_exists.mp hc i)
        exact h ⟨funext fun i => (hc' i).1, funext fun i => (hc' i).2⟩
      obtain ⟨i, hi⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  have h2 : ∀ a b : Fin 3,
      (∑ c : Fin 5, if pairOne c = a ∧ pairTwo c = b then (1 : ℝ) else 0) =
        ∑ β : Fin 2, sitePattern β a * sitePattern β b := by
    intro a b
    have := site_pair_count a b
    rw [Fin.sum_univ_two]
    simp only [sitePattern, Fin.isValue, if_true, one_ne_zero, if_false]
    exact_mod_cast this
  rw [Finset.sum_congr rfl fun f _ => h1 f,
    ← Fintype.prod_sum (fun i (c : Fin 5) =>
      if pairOne c = ι i ∧ pairTwo c = ι' i then (1 : ℝ) else 0)]
  rw [Finset.prod_congr rfl fun i _ => h2 (ι i) (ι' i),
    Fintype.prod_sum (fun i (β : Fin 2) => sitePattern β (ι i) * sitePattern β (ι' i))]
  exact Finset.sum_congr rfl fun β _ => Finset.prod_mul_distrib

/-- A weighted sum of label squares with nonnegative weights has a positive semidefinite label
matrix. -/
theorem posSemidef_labelMatrix_of_squares {m : ℕ} {K : Type*} [Fintype K] (w : K → ℝ)
    (v : K → (Fin m → Fin 3) → ℝ) (hw : ∀ k, 0 ≤ w k) :
    (labelMatrix fun f =>
      ∑ k, w k * v k (fun i => pairOne (f i)) * v k (fun i => pairTwo (f i))).PosSemidef := by
  have hentry : ∀ ι ι' : Fin m → Fin 3,
      labelMatrix (fun f => ∑ k, w k * v k (fun i => pairOne (f i)) *
          v k (fun i => pairTwo (f i))) ι ι' =
        (∑ k, w k * v k ι * v k ι') *
          ∑ β : Fin m → Fin 2, (∏ i, sitePattern (β i) (ι i)) * ∏ i, sitePattern (β i) (ι' i) := by
    intro ι ι'
    rw [← label_pair_count, Finset.mul_sum]
    simp only [labelMatrix, of_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : (fun i => pairOne (f i)) = ι ∧ (fun i => pairTwo (f i)) = ι'
    · rw [if_pos h, if_pos h, mul_one, h.1, h.2]
    · rw [if_neg h, if_neg h, mul_zero]
  have hM : (labelMatrix fun f => ∑ k, w k * v k (fun i => pairOne (f i)) *
      v k (fun i => pairTwo (f i))) = ∑ k, ∑ β : Fin m → Fin 2, w k •
        vecMulVec (fun ι => v k ι * ∏ i, sitePattern (β i) (ι i))
          (fun ι => v k ι * ∏ i, sitePattern (β i) (ι i)) := by
    ext ι ι'
    rw [hentry, Finset.sum_mul_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hM]
  refine posSemidef_sum _ fun k _ => posSemidef_sum _ fun β _ => PosSemidef.smul ?_ (hw k)
  have := posSemidef_vecMulVec_self_star (fun ι => v k ι * ∏ i, sitePattern (β i) (ι i))
  simpa only [star_trivial] using this

/-- The law of the class: a moment that is a weighted sum of label squares, with a swap image that
is again a weighted sum of label squares, pairs nonnegatively with `W_m` when the class holds. -/
theorem pairing_nonneg_of_decomposable {m : ℕ} (h : Decomposable m) {K L : Type*} [Fintype K]
    [Fintype L] (d : K → ℝ) (v : K → (Fin m → Fin 3) → ℝ) (e : L → ℝ)
    (u : L → (Fin m → Fin 3) → ℝ) (hd : ∀ k, 0 ≤ d k) (he : ∀ l, 0 ≤ e l)
    (lam : (Fin m → Fin 5) → ℝ)
    (hlam : ∀ f, lam f = ∑ k, d k * v k (fun i => pairOne (f i)) * v k (fun i => pairTwo (f i)))
    (hswap : ∀ g : Fin m → Fin 5, ∑ f, lam f * ∏ i, (gammaNine (g i) (f i) : ℝ) =
      ∑ l, e l * u l (fun i => pairOne (g i)) * u l (fun i => pairTwo (g i))) :
    0 ≤ ∑ f, lam f * (coefWPow m f : ℝ) := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  have hsplit : ∑ f, lam f * (coefWPow m f : ℝ) =
      ∑ k, d k * (star (v k) ⬝ᵥ (labelMatrix P *ᵥ v k)) +
        ∑ l, e l * (star (u l) ⬝ᵥ (labelMatrix Q *ᵥ u l)) := by
    simp only [label_square_pairing, hW, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [hlam, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => by ring
    · simp only [swapImage, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ g, ∑ f, lam f * (Q g * ∏ i, (gammaNine (g i) (f i) : ℝ)) =
          Q g * ∑ l, e l * u l (fun i => pairOne (g i)) * u l (fun i => pairTwo (g i)) := by
        intro g
        rw [← hswap g, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [Finset.sum_congr rfl fun g _ => this g]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => by ring
  rw [hsplit]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (hP.dotProduct_mulVec_nonneg (v k)))
    (Finset.sum_nonneg fun l _ => mul_nonneg (he l) (hQ.dotProduct_mulVec_nonneg (u l)))

/-- A moment of the form of `pairing_nonneg_of_decomposable` with a negative pairing refutes the
class. -/
theorem not_decomposable_of_moment {m : ℕ} {K L : Type*} [Fintype K] [Fintype L] (d : K → ℝ)
    (v : K → (Fin m → Fin 3) → ℝ) (e : L → ℝ) (u : L → (Fin m → Fin 3) → ℝ)
    (hd : ∀ k, 0 ≤ d k) (he : ∀ l, 0 ≤ e l) (lam : (Fin m → Fin 5) → ℝ)
    (hlam : ∀ f, lam f = ∑ k, d k * v k (fun i => pairOne (f i)) * v k (fun i => pairTwo (f i)))
    (hswap : ∀ g : Fin m → Fin 5, ∑ f, lam f * ∏ i, (gammaNine (g i) (f i) : ℝ) =
      ∑ l, e l * u l (fun i => pairOne (g i)) * u l (fun i => pairTwo (g i)))
    (hneg : ∑ f, lam f * (coefWPow m f : ℝ) < 0) : ¬ Decomposable m := fun h =>
  absurd (pairing_nonneg_of_decomposable h d v e u hd he lam hlam hswap) (not_le.mpr hneg)

/-- `coefWPow 3` is the coefficient table of the three-use certificate. -/
theorem coefWPow_three (f : Fin 3 → Fin 5) : coefWPow 3 f = coefW f := by
  simp only [coefWPow, coefW]
  ring

/-- The class holds at three uses: the kernel certificate of `schwarzTest_three_midpoint`. -/
theorem decomposable_three : Decomposable 3 := by
  refine ⟨fun f => ∑ k, (pWeight k : ℝ) * (pVecAt k (fun i => pairOne (f i)) : ℝ) *
      (pVecAt k (fun i => pairTwo (f i)) : ℝ),
    fun e => ∑ k, (qWeight k : ℝ) * (qVecAt k (fun i => pairOne (e i)) : ℝ) *
      (qVecAt k (fun i => pairTwo (e i)) : ℝ), ?_, ?_, fun f => ?_⟩
  · exact posSemidef_labelMatrix_of_squares (fun k => (pWeight k : ℝ))
      (fun k ι => (pVecAt k ι : ℝ)) fun k => by exact_mod_cast (weights_nonneg k).1
  · exact posSemidef_labelMatrix_of_squares (fun k => (qWeight k : ℝ))
      (fun k ι => (qVecAt k ι : ℝ)) fun k => by exact_mod_cast (weights_nonneg k).2
  · have hc := coefW_split f
    have hq : ∀ e : Fin 3 → Fin 5, (qTabAt e : ℝ) = ∑ k, (qWeight k : ℝ) *
        (qVecAt k (fun i => pairOne (e i)) : ℝ) * (qVecAt k (fun i => pairTwo (e i)) : ℝ) := by
      intro e
      rw [qTab_gram e]
      push_cast
      rfl
    rw [coefWPow_three, swapImage]
    have hc' : (coefW f : ℝ) = ((coefW f : ℚ) : ℝ) := by push_cast; rfl
    rw [hc', hc]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [hq e]

end DepolarizingThreshold
