import DepolarizingThreshold.DecomposableSix

/-! The decomposable class is a down-set in the number of uses.

The swap substitution `l_c(x) = Σ_a gammaNine a c x_a` acts on the three block invariants by
laws that do not depend on the number of sites: on the node form
`N_{t,u}(y) = y₀ + u y₁ + t y₂ + t u y₃` by
`N_{t,u}(l x) = 9 N_{u,t}(x) + 3 (2 - t) (2 - u) E(x)` with `E = 6 x₄ - x₀`
(`swapVec_nodeForm`), on the singlet invariant by `det (l x) = 81 det x + 27 E(x) N_{2,2}(x)`
(`swapVec_det`) and on the projector coordinate by `l₄ = x₀ + 3 x₄` (`swapVec_proj`). The node
`t = u = 2` is fixed: the site square of `(1, 2, 0)` is an eigenvector of `gammaNine` with
eigenvalue `9` (`gammaNine_nodeSquare`).

Contracting the first site of a decomposition with this square keeps both label matrices positive
(`labelMatrix_contract`, a congruence by the embeddings `ι ↦ κ ⬝ ι`) and carries the swap image to a
swap image (`swapImage_contract`). For every triple of site coefficient vectors on which the square
takes one positive value, the class with that triple is a down-set in the number of sites
(`decomposableWith_of_succ`). The class `Decomposable` is the triple
`(300 coefOne, 300 coefTwo, 9 coefThree)`, on which the square takes the value `810000`
(`decomposable_iff_with`); hence `Decomposable (m + 1) → Decomposable m`, the refutation at six
sites refutes every `m ≥ 6` (`not_decomposable_of_six_le`) and the class holds for every `m ≤ 3`.

Tactic marks: `decide` on one fixed table of twenty-five label pairs (`pair_ext`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The swap substitution `l_c(x) = Σ_a gammaNine a c x_a`. -/
noncomputable def swapVec (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun c => ∑ a, (gammaNine a c : ℝ) * x a

/-- The node form law of the swap. -/
theorem swapVec_nodeForm (x : Fin 5 → ℝ) (t u : ℝ) :
    swapVec x 0 + u * swapVec x 1 + t * swapVec x 2 + t * u * swapVec x 3 =
      9 * (x 0 + t * x 1 + u * x 2 + u * t * x 3) +
        3 * (2 - t) * (2 - u) * (6 * x 4 - x 0) := by
  simp only [swapVec, Fin.sum_univ_five, gammaNine, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  ring

/-- The singlet law of the swap. -/
theorem swapVec_det (x : Fin 5 → ℝ) :
    swapVec x 0 * swapVec x 3 - swapVec x 1 * swapVec x 2 =
      81 * (x 0 * x 3 - x 1 * x 2) +
        27 * (6 * x 4 - x 0) * (x 0 + 2 * x 1 + 2 * x 2 + 4 * x 3) := by
  simp only [swapVec, Fin.sum_univ_five, gammaNine, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  ring

/-- The projector law of the swap. -/
theorem swapVec_proj (x : Fin 5 → ℝ) : swapVec x 4 = x 0 + 3 * x 4 := by
  simp only [swapVec, Fin.sum_univ_five, gammaNine, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  ring

/-- The site square of the node vector `(1, 2, 0)` on the five site labels, `(1, 2, 2, 4, 0)`. -/
noncomputable def nodeSquare (c : Fin 5) : ℝ := nodeVec 2 (pairOne c) * nodeVec 2 (pairTwo c)

/-- The fixed node of the swap: the square of `(1, 2, 0)` is an eigenvector of `gammaNine`. -/
theorem gammaNine_nodeSquare (d : Fin 5) :
    ∑ c, (gammaNine d c : ℝ) * nodeSquare c = 9 * nodeSquare d := by
  fin_cases d <;>
    simp [nodeSquare, nodeVec, pairOne, pairTwo, gammaNine, Fin.sum_univ_five] <;> norm_num

/-- A site label is determined by its label pair (fixed table of twenty-five pairs). -/
theorem pair_ext : ∀ c c' : Fin 5, pairOne c = pairOne c' → pairTwo c = pairTwo c' → c = c' := by
  decide

theorem pairOne_cons {m : ℕ} (c : Fin 5) (f : Fin m → Fin 5) :
    (fun i => pairOne ((Fin.cons c f : Fin (m + 1) → Fin 5) i)) =
      (Fin.cons (pairOne c) (fun i => pairOne (f i)) : Fin (m + 1) → Fin 3) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem pairTwo_cons {m : ℕ} (c : Fin 5) (f : Fin m → Fin 5) :
    (fun i => pairTwo ((Fin.cons c f : Fin (m + 1) → Fin 5) i)) =
      (Fin.cons (pairTwo c) (fun i => pairTwo (f i)) : Fin (m + 1) → Fin 3) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Fixing the first site of a coefficient function at `c` restricts its label matrix to the
label strings with the label pair of `c` on the first site. -/
theorem labelMatrix_cons {m : ℕ} (X : (Fin (m + 1) → Fin 5) → ℝ) (c : Fin 5) :
    labelMatrix (fun f : Fin m → Fin 5 => X (Fin.cons c f)) =
      (labelMatrix X).submatrix (Fin.cons (pairOne c)) (Fin.cons (pairTwo c)) := by
  ext ι ι'
  simp only [labelMatrix, of_apply, submatrix_apply]
  rw [← (Fin.consEquiv fun _ => Fin 5).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, pairOne_cons, pairTwo_cons, Fin.cons_inj]
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun f _ => ?_
    simp only [true_and]
    rfl
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg]
    rintro ⟨⟨h1, -⟩, h2, -⟩
    exact hc' (pair_ext c' c h1 h2)
  · simp

/-- The label matrix is linear in the coefficient function. -/
theorem labelMatrix_combo {m : ℕ} {K : Type*} [Fintype K] (w : K → ℝ)
    (X : K → (Fin m → Fin 5) → ℝ) :
    labelMatrix (fun f => ∑ k, w k * X k f) = ∑ k, w k • labelMatrix (X k) := by
  ext ι ι'
  simp only [labelMatrix, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

/-- The embedding of label strings `ι ↦ κ ⬝ ι` (the label `κ` on the first site). -/
noncomputable def consEmbed (m : ℕ) (κ : Fin 3) :
    Matrix (Fin (m + 1) → Fin 3) (Fin m → Fin 3) ℝ :=
  of fun ι'' ι => if ι'' = Fin.cons κ ι then 1 else 0

theorem consEmbed_conj {m : ℕ} (M : Matrix (Fin (m + 1) → Fin 3) (Fin (m + 1) → Fin 3) ℝ)
    (κ κ' : Fin 3) :
    (consEmbed m κ)ᴴ * M * consEmbed m κ' = M.submatrix (Fin.cons κ) (Fin.cons κ') := by
  ext ι ι'
  simp only [consEmbed, mul_apply, conjTranspose_apply, of_apply, submatrix_apply, star_trivial,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- The contraction matrix `Σ_κ ζ_κ E_κ` of the node vector `ζ = (1, 2, 0)`. -/
noncomputable def contractMat (m : ℕ) : Matrix (Fin (m + 1) → Fin 3) (Fin m → Fin 3) ℝ :=
  ∑ κ, nodeVec 2 κ • consEmbed m κ

/-- The contraction of the first site with the node square is a congruence of label matrices. -/
theorem labelMatrix_contract {m : ℕ} (r : ℝ) (X : (Fin (m + 1) → Fin 5) → ℝ) :
    labelMatrix (fun f : Fin m → Fin 5 => ∑ c, r * nodeSquare c * X (Fin.cons c f)) =
      r • ((contractMat m)ᴴ * labelMatrix X * contractMat m) := by
  rw [labelMatrix_combo (fun c => r * nodeSquare c) (fun c f => X (Fin.cons c f))]
  simp only [labelMatrix_cons, contractMat, conjTranspose_sum, conjTranspose_smul, star_trivial,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, consEmbed_conj]
  ext ι ι'
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply,
    Fin.sum_univ_five, Fin.sum_univ_three, nodeSquare, nodeVec, pairOne, pairTwo,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The contraction of a product coefficient by the node square. -/
theorem prod_cons_contract {m : ℕ} (a : Fin 5 → ℝ) (f : Fin m → Fin 5) :
    ∑ c, nodeSquare c * ∏ i, a ((Fin.cons c f : Fin (m + 1) → Fin 5) i) =
      (∑ c, nodeSquare c * a c) * ∏ i, a (f i) := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The swap image with the first site fixed. -/
theorem swapImage_cons {m : ℕ} (Q : (Fin (m + 1) → Fin 5) → ℝ) (c : Fin 5) (f : Fin m → Fin 5) :
    swapImage Q (Fin.cons c f) = ∑ d, ∑ g, Q (Fin.cons d g) *
      ((gammaNine d c : ℝ) * ∏ i, (gammaNine (g i) (f i) : ℝ)) := by
  unfold swapImage
  rw [← (Fin.consEquiv fun _ => Fin 5).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- The contraction of the swap image by the node square is the swap image of the contraction. -/
theorem swapImage_contract {m : ℕ} (Q : (Fin (m + 1) → Fin 5) → ℝ) (f : Fin m → Fin 5) :
    ∑ c, nodeSquare c * swapImage Q (Fin.cons c f) =
      swapImage (fun g => ∑ d, 9 * nodeSquare d * Q (Fin.cons d g)) f := by
  calc ∑ c, nodeSquare c * swapImage Q (Fin.cons c f)
      = ∑ c, ∑ d, ∑ g, nodeSquare c * Q (Fin.cons d g) * (gammaNine d c : ℝ) *
          ∏ i, (gammaNine (g i) (f i) : ℝ) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [swapImage_cons, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring
    _ = ∑ d, ∑ g, ∑ c, nodeSquare c * Q (Fin.cons d g) * (gammaNine d c : ℝ) *
          ∏ i, (gammaNine (g i) (f i) : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ g, ∑ d, ∑ c, nodeSquare c * Q (Fin.cons d g) * (gammaNine d c : ℝ) *
          ∏ i, (gammaNine (g i) (f i) : ℝ) := Finset.sum_comm
    _ = swapImage (fun g => ∑ d, 9 * nodeSquare d * Q (Fin.cons d g)) f := by
        unfold swapImage
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← gammaNine_nodeSquare d]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring

/-- The swap image is linear in a scalar factor. -/
theorem swapImage_mul {m : ℕ} (r : ℝ) (Q : (Fin m → Fin 5) → ℝ) (f : Fin m → Fin 5) :
    swapImage (fun g => r * Q g) f = r * swapImage Q f := by
  unfold swapImage
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-- The decomposable class for a triple of site coefficient vectors:
`∏ a + ∏ b - 2 ∏ c = P + Γ^{⊗m} Q` with positive label matrices. -/
def DecomposableWith (a b c : Fin 5 → ℝ) (m : ℕ) : Prop :=
  ∃ P Q : (Fin m → Fin 5) → ℝ, (labelMatrix P).PosSemidef ∧ (labelMatrix Q).PosSemidef ∧
    ∀ f, (∏ i, a (f i)) + (∏ i, b (f i)) - 2 * ∏ i, c (f i) = P f + swapImage Q f

/-- The contraction law: for a triple on which the node square takes one positive value, a
decomposition on `m + 1` sites gives one on `m` sites. -/
theorem decomposableWith_of_succ {a b c : Fin 5 → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (ha : ∑ g, nodeSquare g * a g = κ) (hb : ∑ g, nodeSquare g * b g = κ)
    (hc : ∑ g, nodeSquare g * c g = κ) {m : ℕ} (h : DecomposableWith a b c (m + 1)) :
    DecomposableWith a b c m := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  refine ⟨fun f => ∑ g, κ⁻¹ * nodeSquare g * P (Fin.cons g f),
    fun f => ∑ g, (9 * κ⁻¹) * nodeSquare g * Q (Fin.cons g f), ?_, ?_, ?_⟩
  · rw [labelMatrix_contract]
    exact (hP.conjTranspose_mul_mul_same _).smul (inv_nonneg.mpr hκ.le)
  · rw [labelMatrix_contract]
    exact (hQ.conjTranspose_mul_mul_same _).smul (by positivity)
  · intro f
    have hsplit : ∑ g, nodeSquare g * ((∏ i, a ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) +
        (∏ i, b ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) -
          2 * ∏ i, c ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) =
        κ * ((∏ i, a (f i)) + (∏ i, b (f i)) - 2 * ∏ i, c (f i)) := by
      have e : ∀ g, nodeSquare g * ((∏ i, a ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) +
          (∏ i, b ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) -
            2 * ∏ i, c ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) =
          nodeSquare g * ∏ i, a ((Fin.cons g f : Fin (m + 1) → Fin 5) i) +
            nodeSquare g * ∏ i, b ((Fin.cons g f : Fin (m + 1) → Fin 5) i) -
              2 * (nodeSquare g * ∏ i, c ((Fin.cons g f : Fin (m + 1) → Fin 5) i)) := by
        intro g
        ring
      rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, prod_cons_contract, prod_cons_contract, prod_cons_contract, ha, hb, hc]
      ring
    have hP' : ∑ g, κ⁻¹ * nodeSquare g * P (Fin.cons g f) =
        κ⁻¹ * ∑ g, nodeSquare g * P (Fin.cons g f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    have hQ' : (fun g => ∑ d, (9 * κ⁻¹) * nodeSquare d * Q (Fin.cons d g)) =
        fun g => κ⁻¹ * ∑ d, 9 * nodeSquare d * Q (Fin.cons d g) := by
      funext g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    beta_reduce
    rw [hP', hQ', swapImage_mul, ← swapImage_contract, ← mul_add, ← Finset.sum_add_distrib]
    simp only [← mul_add, ← hW]
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]

/-- The class `Decomposable` is the class of the triple
`(300 coefOne, 300 coefTwo, 9 coefThree)`. -/
theorem decomposable_iff_with (m : ℕ) :
    Decomposable m ↔ DecomposableWith (fun g => 300 * (coefOne g : ℝ))
      (fun g => 300 * (coefTwo g : ℝ)) (fun g => 9 * (coefThree g : ℝ)) m := by
  have hc : ∀ f : Fin m → Fin 5, (coefWPow m f : ℝ) =
      (∏ i, (300 * (coefOne (f i) : ℝ))) + (∏ i, (300 * (coefTwo (f i) : ℝ))) -
        2 * ∏ i, (9 * (coefThree (f i) : ℝ)) := by
    intro f
    simp only [coefWPow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    ring
  simp only [Decomposable, DecomposableWith, hc]

/-- Decomposable on `m + 1` uses gives decomposable on `m` uses. -/
theorem decomposable_of_succ {m : ℕ} (h : Decomposable (m + 1)) : Decomposable m := by
  rw [decomposable_iff_with] at h ⊢
  refine decomposableWith_of_succ (κ := 810000) (by norm_num) ?_ ?_ ?_ h <;>
    simp [nodeSquare, nodeVec, pairOne, pairTwo, coefOne, coefTwo, coefThree,
      Fin.sum_univ_five] <;> norm_num

/-- The decomposable class is a down-set in the number of uses. -/
theorem decomposable_of_le {m n : ℕ} (hmn : m ≤ n) (h : Decomposable n) : Decomposable m := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (decomposable_of_succ h)

/-- The decomposable class is empty for every number of uses from six on. -/
theorem not_decomposable_of_six_le {m : ℕ} (hm : 6 ≤ m) : ¬ Decomposable m :=
  fun h => not_decomposable_six (decomposable_of_le hm h)

/-- The decomposable class holds for every number of uses up to three. -/
theorem decomposable_of_le_three {m : ℕ} (hm : m ≤ 3) : Decomposable m :=
  decomposable_of_le hm decomposable_three

end DepolarizingThreshold
