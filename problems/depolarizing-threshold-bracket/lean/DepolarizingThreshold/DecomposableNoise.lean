import DepolarizingThreshold.DecomposableContraction

/-! The decomposable class at every noise level: contraction in the number of uses and
monotonicity in the noise.

At the noise level `p` (`η = 1 - 4p/3`) the three site matrices of the Schwarz form are, in the
site basis `B₀₀, B₀₁, B₁₀, B₁₁, 9 Π` of `ThreeUsesDecomposable`,
`9 w₁ = c₁(η) = η (9, 0, 0, 0, 0) + (1 - η)/2 (6, -3, -3, 6, 1)` (`siteVecOne`),
`9 w₂ = c₂(η) = η (-3, 6, 6, -3, 1) + (1 - η)/2 (6, -3, -3, 6, 1)` (`siteVecTwo`) and
`9 w₃ = c₃(η) = 9 (η², η (1 - η)/2, η (1 - η)/2, (1 - η)²/4, 0)` (`siteVecThree`). The class
`DecomposableAt p m` is `DecomposableWith c₁ c₂ c₃ m`; at `p = 47/200` it is `Decomposable m`
(`decomposable_iff_at`: the triple of `decomposable_iff_with` is `90000` times this one).

Unitality: the node square of `L = 1` pairs with each site vector to `9` for every `η`, so the
contraction law `decomposableWith_of_succ` holds at every noise level (`decomposableAt_of_le`).

Semigroup: for `η = r η'` with `0 ≤ r ≤ 1` the step `S_r = r 1 + (1 - r) T` on the input index
(`T` the completely depolarizing map, table `depTable`) acts site by site on coefficient functions
(`siteAct`). It has a label Kraus form with nonnegative weights (`labelTable_stepTable`), so it
keeps positive label matrices (`posSemidef_labelMatrix_siteAct`); it commutes with the swap
(`stepTable_gamma`, `siteAct_swapImage`); it maps `c₁(η'), c₂(η')` to `c₁(η), c₂(η)` and
`c₃(η')` to `c₃(η)` plus the positive defect `9 (1 - r) η'² ((r + 1/3) v vᵀ ⊕ 1/18)`,
`v = (1, -1/2)` (`stepTable_siteVecThree`), whose tensor powers dominate (`prod_sub_prod_squares`).
Hence the class is an up-set in the noise (`decomposableAt_mono`) and empty for every
`p ≤ 47/200` and every `m ≥ 6` (`not_decomposableAt`).

Tactic marks: `fin_cases` on fixed site tables (`labelTable_stepTable` 45 entries, `stepTable_gamma`
25 entries, the site images 5 entries each, the weights 6 + 3 entries); no `decide`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

section Site

/-- `9 w₁(η)` in the site basis. -/
noncomputable def siteVecOne (η : ℝ) : Fin 5 → ℝ :=
  ![9 * η + 3 * (1 - η), -(3 * (1 - η) / 2), -(3 * (1 - η) / 2), 3 * (1 - η), (1 - η) / 2]

/-- `9 w₂(η)` in the site basis. -/
noncomputable def siteVecTwo (η : ℝ) : Fin 5 → ℝ :=
  ![-3 * η + 3 * (1 - η), 6 * η - 3 * (1 - η) / 2, 6 * η - 3 * (1 - η) / 2, -3 * η + 3 * (1 - η),
    η + (1 - η) / 2]

/-- `9 w₃(η)` in the site basis. -/
noncomputable def siteVecThree (η : ℝ) : Fin 5 → ℝ :=
  ![9 * η ^ 2, 9 * (η * (1 - η) / 2), 9 * (η * (1 - η) / 2), 9 * ((1 - η) ^ 2 / 4), 0]

theorem nodeSquare_siteVecOne (η : ℝ) : ∑ g, nodeSquare g * siteVecOne η g = 9 := by
  simp [nodeSquare, nodeVec, pairOne, pairTwo, siteVecOne, Fin.sum_univ_five]
  ring

theorem nodeSquare_siteVecTwo (η : ℝ) : ∑ g, nodeSquare g * siteVecTwo η g = 9 := by
  simp [nodeSquare, nodeVec, pairOne, pairTwo, siteVecTwo, Fin.sum_univ_five]
  ring

theorem nodeSquare_siteVecThree (η : ℝ) : ∑ g, nodeSquare g * siteVecThree η g = 9 := by
  simp [nodeSquare, nodeVec, pairOne, pairTwo, siteVecThree, Fin.sum_univ_five]
  ring

/-- The decomposable class of `m` uses at the noise level `p`. -/
def DecomposableAt (p : ℝ) (m : ℕ) : Prop :=
  DecomposableWith (siteVecOne (1 - 4 * p / 3)) (siteVecTwo (1 - 4 * p / 3))
    (siteVecThree (1 - 4 * p / 3)) m

/-- The contraction law at every noise level. -/
theorem decomposableAt_of_succ {p : ℝ} {m : ℕ} (h : DecomposableAt p (m + 1)) :
    DecomposableAt p m :=
  decomposableWith_of_succ (by norm_num : (0 : ℝ) < 9) (nodeSquare_siteVecOne _)
    (nodeSquare_siteVecTwo _) (nodeSquare_siteVecThree _) h

/-- The class at every noise level is a down-set in the number of uses. -/
theorem decomposableAt_of_le {p : ℝ} {m n : ℕ} (hmn : m ≤ n) (h : DecomposableAt p n) :
    DecomposableAt p m := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (decomposableAt_of_succ h)

theorem labelMatrix_mul {m : ℕ} (s : ℝ) (X : (Fin m → Fin 5) → ℝ) :
    labelMatrix (fun f => s * X f) = s • labelMatrix X := by
  ext ι ι'
  simp only [labelMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

theorem labelMatrix_add {m : ℕ} (X Y : (Fin m → Fin 5) → ℝ) :
    labelMatrix (fun f => X f + Y f) = labelMatrix X + labelMatrix Y := by
  ext ι ι'
  simp only [labelMatrix, of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

/-- A common nonnegative factor of the triple scales the decomposition. -/
theorem decomposableWith_smul {a b c : Fin 5 → ℝ} {s : ℝ} (hs : 0 ≤ s) {m : ℕ}
    (h : DecomposableWith a b c m) :
    DecomposableWith (fun g => s * a g) (fun g => s * b g) (fun g => s * c g) m := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  refine ⟨fun f => s ^ m * P f, fun g => s ^ m * Q g, ?_, ?_, fun f => ?_⟩
  · rw [labelMatrix_mul]
    exact hP.smul (pow_nonneg hs m)
  · rw [labelMatrix_mul]
    exact hQ.smul (pow_nonneg hs m)
  · have e := hW f
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [swapImage_mul]
    linear_combination s ^ m * e

/-- At `p = 47/200` the class is `Decomposable`. -/
theorem decomposable_iff_at (m : ℕ) : Decomposable m ↔ DecomposableAt (47 / 200) m := by
  have e1 : (fun g => 300 * (coefOne g : ℝ)) =
      fun g => 90000 * siteVecOne (1 - 4 * (47 / 200) / 3) g := by
    funext g
    fin_cases g <;> simp [coefOne, siteVecOne] <;> norm_num
  have e2 : (fun g => 300 * (coefTwo g : ℝ)) =
      fun g => 90000 * siteVecTwo (1 - 4 * (47 / 200) / 3) g := by
    funext g
    fin_cases g <;> simp [coefTwo, siteVecTwo] <;> norm_num
  have e3 : (fun g => 9 * (coefThree g : ℝ)) =
      fun g => 90000 * siteVecThree (1 - 4 * (47 / 200) / 3) g := by
    funext g
    fin_cases g <;> simp [coefThree, siteVecThree] <;> norm_num
  rw [decomposable_iff_with, e1, e2, e3, DecomposableAt]
  constructor
  · intro h
    have h' := decomposableWith_smul (s := 90000⁻¹) (by norm_num) h
    simpa only [← mul_assoc, inv_mul_cancel₀ (show (90000 : ℝ) ≠ 0 by norm_num), one_mul]
      using h'
  · exact decomposableWith_smul (by norm_num)

end Site

section Action

/-- A site table acting on every site of a coefficient function. -/
noncomputable def siteAct {m : ℕ} (s : Fin 5 → Fin 5 → ℝ) (X : (Fin m → Fin 5) → ℝ)
    (f : Fin m → Fin 5) : ℝ :=
  ∑ g, X g * ∏ i, s (f i) (g i)

/-- A site table read on label pairs. -/
noncomputable def labelTable (s : Fin 5 → Fin 5 → ℝ) (a a' : Fin 3) (d : Fin 5) : ℝ :=
  ∑ c, if pairOne c = a ∧ pairTwo c = a' then s c d else 0

theorem siteAct_prod {m : ℕ} (s : Fin 5 → Fin 5 → ℝ) (a : Fin 5 → ℝ) (f : Fin m → Fin 5) :
    siteAct s (fun g => ∏ i, a (g i)) f = ∏ i, ∑ c, s (f i) c * a c := by
  rw [Fintype.prod_sum (fun i c => s (f i) c * a c)]
  unfold siteAct
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

theorem siteAct_comb {m : ℕ} (s : Fin 5 → Fin 5 → ℝ) (X Y Z : (Fin m → Fin 5) → ℝ)
    (f : Fin m → Fin 5) :
    siteAct s (fun g => X g + Y g - 2 * Z g) f =
      siteAct s X f + siteAct s Y f - 2 * siteAct s Z f := by
  simp only [siteAct, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

/-- The entries of the label matrix of a site action. -/
theorem labelMatrix_siteAct {m : ℕ} (s : Fin 5 → Fin 5 → ℝ) (X : (Fin m → Fin 5) → ℝ)
    (ι ι' : Fin m → Fin 3) :
    labelMatrix (siteAct s X) ι ι' = ∑ g, X g * ∏ i, labelTable s (ι i) (ι' i) (g i) := by
  have key : ∀ g : Fin m → Fin 5, ∏ i, labelTable s (ι i) (ι' i) (g i) =
      ∑ f : Fin m → Fin 5, if (fun i => pairOne (f i)) = ι ∧ (fun i => pairTwo (f i)) = ι' then
        ∏ i, s (f i) (g i) else 0 := by
    intro g
    simp only [labelTable]
    rw [Fintype.prod_sum
      (fun i c => if pairOne c = ι i ∧ pairTwo c = ι' i then s c (g i) else 0)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.prod_ite_zero]
    simp only [funext_iff, forall_and]
  simp only [key, Finset.mul_sum, labelMatrix, of_apply, siteAct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

/-- The bilinear form of a label matrix on two label functions. -/
theorem labelMatrix_bilinear {m : ℕ} (X : (Fin m → Fin 5) → ℝ) (A A' : (Fin m → Fin 3) → ℝ) :
    ∑ κ, ∑ κ', A κ * labelMatrix X κ κ' * A' κ' =
      ∑ g, X g * A (fun i => pairOne (g i)) * A' (fun i => pairTwo (g i)) := by
  simp only [labelMatrix, of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm, Finset.sum_comm]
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

/-- The product matrix of a string of label maps. -/
noncomputable def krausString {m : ℕ} {J : Type*} (R : J → Fin 3 → Fin 3 → ℝ) (j : Fin m → J) :
    Matrix (Fin m → Fin 3) (Fin m → Fin 3) ℝ :=
  of fun κ ι => ∏ i, R (j i) (ι i) (κ i)

/-- A site table with a label Kraus form acts on label matrices by a sum of congruences. -/
theorem labelMatrix_siteAct_eq {m : ℕ} {J : Type*} [Fintype J] {s : Fin 5 → Fin 5 → ℝ}
    (w : J → ℝ) (R : J → Fin 3 → Fin 3 → ℝ)
    (hs : ∀ a a' d, labelTable s a a' d = ∑ j, w j * (R j a (pairOne d) * R j a' (pairTwo d)))
    (X : (Fin m → Fin 5) → ℝ) :
    labelMatrix (siteAct s X) =
      ∑ j : Fin m → J, (∏ i, w (j i)) • ((krausString R j)ᴴ * labelMatrix X * krausString R j) := by
  ext ι ι'
  have hR : ∀ j : Fin m → J, ((krausString R j)ᴴ * labelMatrix X * krausString R j) ι ι' =
      ∑ g, X g * (∏ i, R (j i) (ι i) (pairOne (g i))) * ∏ i, R (j i) (ι' i) (pairTwo (g i)) := by
    intro j
    refine Eq.trans ?_ (labelMatrix_bilinear X (fun κ => ∏ i, R (j i) (ι i) (κ i))
      (fun κ => ∏ i, R (j i) (ι' i) (κ i)))
    simp only [Matrix.mul_apply, conjTranspose_apply, krausString, of_apply, star_trivial,
      Finset.sum_mul]
    exact Finset.sum_comm
  rw [labelMatrix_siteAct, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, hR, hs, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → J)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- A site table with a label Kraus form with nonnegative weights keeps positive label
matrices. -/
theorem posSemidef_labelMatrix_siteAct {m : ℕ} {J : Type*} [Fintype J] {s : Fin 5 → Fin 5 → ℝ}
    (w : J → ℝ) (R : J → Fin 3 → Fin 3 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ a a' d, labelTable s a a' d = ∑ j, w j * (R j a (pairOne d) * R j a' (pairTwo d)))
    {X : (Fin m → Fin 5) → ℝ} (hX : (labelMatrix X).PosSemidef) :
    (labelMatrix (siteAct s X)).PosSemidef := by
  rw [labelMatrix_siteAct_eq w R hs X]
  exact posSemidef_sum _ fun j _ =>
    (hX.conjTranspose_mul_mul_same _).smul (Finset.prod_nonneg fun i _ => hw (j i))

/-- A site table commuting with the swap carries swap images to swap images. -/
theorem siteAct_swapImage {m : ℕ} {s : Fin 5 → Fin 5 → ℝ}
    (hs : ∀ c d, ∑ h, (gammaNine d h : ℝ) * s c h = ∑ e, s e d * (gammaNine e c : ℝ))
    (Q : (Fin m → Fin 5) → ℝ) (f : Fin m → Fin 5) :
    siteAct s (swapImage Q) f = swapImage (siteAct s Q) f := by
  have lhs : siteAct s (swapImage Q) f =
      ∑ g, Q g * ∏ i, ∑ h, (gammaNine (g i) h : ℝ) * s (f i) h := by
    unfold siteAct swapImage
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.prod_sum (fun i h => (gammaNine (g i) h : ℝ) * s (f i) h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have rhs : swapImage (siteAct s Q) f =
      ∑ g, Q g * ∏ i, ∑ e, s e (g i) * (gammaNine e (f i) : ℝ) := by
    unfold siteAct swapImage
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.prod_sum (fun i e => s e (g i) * (gammaNine e (f i) : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [lhs, rhs]
  simp only [hs]

theorem siteAct_add_swapImage {m : ℕ} {s : Fin 5 → Fin 5 → ℝ}
    (hs : ∀ c d, ∑ h, (gammaNine d h : ℝ) * s c h = ∑ e, s e d * (gammaNine e c : ℝ))
    (X Q : (Fin m → Fin 5) → ℝ) (f : Fin m → Fin 5) :
    siteAct s (fun g => X g + swapImage Q g) f = siteAct s X f + swapImage (siteAct s Q) f := by
  rw [← siteAct_swapImage hs Q f]
  simp only [siteAct, add_mul, Finset.sum_add_distrib]

end Action

section Step

/-- The completely depolarizing map on the input index in the site basis: the coefficient of
`C_f` in the image of `C_g`. -/
noncomputable def depTable : Fin 5 → Fin 5 → ℝ :=
  ![![1 / 3, 0, 0, 0, 4], ![-1 / 6, 0, 0, 0, -2], ![-1 / 6, 0, 0, 0, -2],
    ![1 / 3, 1 / 2, 1 / 2, 1, 1], ![1 / 18, 0, 0, 0, 2 / 3]]

/-- The depolarizing step `S_r = r 1 + (1 - r) T` in the site basis. -/
noncomputable def stepTable (r : ℝ) (f g : Fin 5) : ℝ :=
  r * (if f = g then 1 else 0) + (1 - r) * depTable f g

/-- The weights of the label Kraus form of the step. -/
noncomputable def stepWeight (r : ℝ) : Fin 6 → ℝ :=
  ![r, (1 - r) / 3, (1 - r) / 18, 4 * (1 - r), 2 * (1 - r) / 3, 1 - r]

/-- The label maps of the step: the identity and five maps of rank one. -/
noncomputable def stepKraus : Fin 6 → Fin 3 → Fin 3 → ℝ :=
  ![fun a b => if a = b then 1 else 0,
    fun a b => ![1, -1 / 2, 0] a * ![1, 0, 0] b,
    fun a b => ![0, 0, 1] a * ![1, 0, 0] b,
    fun a b => ![1, -1 / 2, 0] a * ![0, 0, 1] b,
    fun a b => ![0, 0, 1] a * ![0, 0, 1] b,
    fun a b => ![0, 1, 0] a * ![1 / 2, 1, 0] b]

theorem stepWeight_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (j : Fin 6) : 0 ≤ stepWeight r j := by
  fin_cases j <;> simp [stepWeight] <;> linarith

/-- The label Kraus form of the step (fixed table of forty-five entries). -/
theorem labelTable_stepTable (r : ℝ) (a a' : Fin 3) (d : Fin 5) :
    labelTable (stepTable r) a a' d =
      ∑ j, stepWeight r j * (stepKraus j a (pairOne d) * stepKraus j a' (pairTwo d)) := by
  fin_cases a <;> fin_cases a' <;> fin_cases d <;>
    simp [labelTable, stepTable, depTable, stepWeight, stepKraus, pairOne, pairTwo,
      Fin.sum_univ_five, Fin.sum_univ_six] <;> ring

/-- The step commutes with the swap (fixed table of twenty-five entries). -/
theorem stepTable_gamma (r : ℝ) (c d : Fin 5) :
    ∑ h, (gammaNine d h : ℝ) * stepTable r c h = ∑ e, stepTable r e d * (gammaNine e c : ℝ) := by
  fin_cases c <;> fin_cases d <;>
    simp [stepTable, depTable, gammaNine, Fin.sum_univ_five] <;> ring

theorem stepTable_siteVecOne (r η : ℝ) (d : Fin 5) :
    ∑ g, stepTable r d g * siteVecOne η g = siteVecOne (r * η) d := by
  fin_cases d <;> simp [stepTable, depTable, siteVecOne, Fin.sum_univ_five] <;> ring

theorem stepTable_siteVecTwo (r η : ℝ) (d : Fin 5) :
    ∑ g, stepTable r d g * siteVecTwo η g = siteVecTwo (r * η) d := by
  fin_cases d <;> simp [stepTable, depTable, siteVecTwo, Fin.sum_univ_five] <;> ring

/-- The weights of the image of the third site vector: the square at `η` and the defect. -/
noncomputable def defectWeight (r η : ℝ) : Fin 3 → ℝ :=
  ![9, 9 * ((1 - r) * η ^ 2 * (r + 1 / 3)), (1 - r) * η ^ 2 / 2]

/-- The label vectors of the image of the third site vector. -/
noncomputable def defectVec (x : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![x, (1 - x) / 2, 0], ![1, -1 / 2, 0], ![0, 0, 1]]

theorem defectWeight_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (η : ℝ) (k : Fin 3) :
    0 ≤ defectWeight r η k := by
  have a : 0 ≤ (1 - r) * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg η)
  fin_cases k
  · simp [defectWeight]
  · simp only [defectWeight, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg a (by linarith))
  · simp only [defectWeight, Fin.reduceFinMk, Matrix.cons_val]
    exact div_nonneg a (by norm_num)

/-- The step maps the third site vector to the square at `r η` plus the defect. -/
theorem stepTable_siteVecThree (r η : ℝ) (d : Fin 5) :
    ∑ g, stepTable r d g * siteVecThree η g = ∑ k, defectWeight r η k *
      (defectVec (r * η) k (pairOne d) * defectVec (r * η) k (pairTwo d)) := by
  fin_cases d <;>
    simp [stepTable, depTable, siteVecThree, defectWeight, defectVec, pairOne, pairTwo,
      Fin.sum_univ_five, Fin.sum_univ_three] <;> ring

theorem siteVecThree_eq (x : ℝ) (d : Fin 5) :
    siteVecThree x d = 9 * (defectVec x 0 (pairOne d) * defectVec x 0 (pairTwo d)) := by
  fin_cases d <;> simp [siteVecThree, defectVec, pairOne, pairTwo] <;> ring

/-- The difference of the products of two site vectors given by label squares, the second the
first square of the first, is a sum of label squares over the strings other than the
constant one. -/
theorem prod_sub_prod_squares {m : ℕ} (ω : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ)
    (f : Fin m → Fin 5) :
    2 * ((∏ i, ∑ k, ω k * (V k (pairOne (f i)) * V k (pairTwo (f i)))) -
      ∏ i, ω 0 * (V 0 (pairOne (f i)) * V 0 (pairTwo (f i)))) =
    ∑ κ : Fin m → Fin 3, (2 * if κ = (fun _ => 0) then 0 else ∏ i, ω (κ i)) *
      (∏ i, V (κ i) (pairOne (f i))) * ∏ i, V (κ i) (pairTwo (f i)) := by
  have h0 : ∏ i, ω 0 * (V 0 (pairOne (f i)) * V 0 (pairTwo (f i))) =
      ∑ κ : Fin m → Fin 3, if κ = (fun _ => 0) then
        ∏ i, ω (κ i) * (V (κ i) (pairOne (f i)) * V (κ i) (pairTwo (f i))) else 0 := by
    rw [Finset.sum_ite_eq']
    simp
  rw [Fintype.prod_sum, h0, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs with hκ
  · simp
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring

/-- The semigroup law of the class: from `η` to `r η`, `0 ≤ r ≤ 1`. -/
theorem decomposableWith_step {r η : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {m : ℕ}
    (h : DecomposableWith (siteVecOne η) (siteVecTwo η) (siteVecThree η) m) :
    DecomposableWith (siteVecOne (r * η)) (siteVecTwo (r * η)) (siteVecThree (r * η)) m := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  refine ⟨fun f => siteAct (stepTable r) P f + ∑ κ : Fin m → Fin 3,
      (2 * if κ = (fun _ => 0) then 0 else ∏ i, defectWeight r η (κ i)) *
        (∏ i, defectVec (r * η) (κ i) (pairOne (f i))) *
          ∏ i, defectVec (r * η) (κ i) (pairTwo (f i)),
    siteAct (stepTable r) Q, ?_, ?_, fun f => ?_⟩
  · rw [labelMatrix_add]
    refine (posSemidef_labelMatrix_siteAct (stepWeight r) stepKraus (stepWeight_nonneg h0 h1)
      (labelTable_stepTable r) hP).add ?_
    refine posSemidef_labelMatrix_of_squares
      (fun κ : Fin m → Fin 3 => 2 * if κ = (fun _ => 0) then 0 else ∏ i, defectWeight r η (κ i))
      (fun κ ι => ∏ i, defectVec (r * η) (κ i) (ι i)) fun κ => ?_
    split_ifs
    · simp
    · exact mul_nonneg (by norm_num)
        (Finset.prod_nonneg fun i _ => defectWeight_nonneg h0 h1 η (κ i))
  · exact posSemidef_labelMatrix_siteAct (stepWeight r) stepKraus (stepWeight_nonneg h0 h1)
      (labelTable_stepTable r) hQ
  · have e : siteAct (stepTable r) (fun g => (∏ i, siteVecOne η (g i)) +
        (∏ i, siteVecTwo η (g i)) - 2 * ∏ i, siteVecThree η (g i)) f =
        siteAct (stepTable r) (fun g => P g + swapImage Q g) f := by
      congr 1
      funext g
      exact hW g
    rw [siteAct_comb, siteAct_add_swapImage (stepTable_gamma r), siteAct_prod, siteAct_prod,
      siteAct_prod] at e
    simp only [stepTable_siteVecOne, stepTable_siteVecTwo, stepTable_siteVecThree] at e
    have e5 := prod_sub_prod_squares (defectWeight r η) (defectVec (r * η)) f
    have e4 : ∏ i, siteVecThree (r * η) (f i) = ∏ i, defectWeight r η 0 *
        (defectVec (r * η) 0 (pairOne (f i)) * defectVec (r * η) 0 (pairTwo (f i))) :=
      Finset.prod_congr rfl fun i _ => siteVecThree_eq (r * η) (f i)
    beta_reduce
    rw [e4]
    linarith

/-- The class is an up-set in the noise on `(-∞, 3/4]`. -/
theorem decomposableAt_mono {p p' : ℝ} (hpp' : p' ≤ p) (hp : p ≤ 3 / 4) {m : ℕ}
    (h : DecomposableAt p' m) : DecomposableAt p m := by
  have hη : 0 ≤ 1 - 4 * p / 3 := by linarith
  have hη' : 1 - 4 * p / 3 ≤ 1 - 4 * p' / 3 := by linarith
  rcases eq_or_lt_of_le (hη.trans hη') with h0 | h0
  · have hpp : p = p' := by linarith
    rw [hpp]
    exact h
  · have hr0 : 0 ≤ (1 - 4 * p / 3) / (1 - 4 * p' / 3) := div_nonneg hη h0.le
    have hr1 : (1 - 4 * p / 3) / (1 - 4 * p' / 3) ≤ 1 := (div_le_one h0).mpr hη'
    have hrη : (1 - 4 * p / 3) / (1 - 4 * p' / 3) * (1 - 4 * p' / 3) = 1 - 4 * p / 3 :=
      div_mul_cancel₀ _ h0.ne'
    have H := decomposableWith_step hr0 hr1 h
    rw [hrη] at H
    exact H

/-- The decomposable class is empty for every noise level `p ≤ 47/200` and every `m ≥ 6`. -/
theorem not_decomposableAt {p : ℝ} (hp : p ≤ 47 / 200) {m : ℕ} (hm : 6 ≤ m) :
    ¬ DecomposableAt p m := fun h =>
  not_decomposable_of_six_le hm
    ((decomposable_iff_at m).mpr (decomposableAt_mono hp (by norm_num) h))

/-- The decomposable class holds for every `m ≤ 3` on `[47/200, 3/4]`. -/
theorem decomposableAt_of_le_three {p : ℝ} (hp : 47 / 200 ≤ p) (hp' : p ≤ 3 / 4) {m : ℕ}
    (hm : m ≤ 3) : DecomposableAt p m :=
  decomposableAt_mono hp hp' ((decomposable_iff_at m).mp (decomposable_of_le_three hm))

end Step

end DepolarizingThreshold
