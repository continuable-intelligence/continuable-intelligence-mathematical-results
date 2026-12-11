import QutritSuperactivation.Output

/-! Coherent and private information of labelled channels through Shannon entropies. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QutritSuperactivation

variable {A B E X : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X]

theorem sum_negMulLog_half {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ i, Real.negMulLog (1 / 2 * f i) =
      1 / 2 * ∑ i, Real.negMulLog (f i) + Real.negMulLog (1 / 2) * ∑ i, f i := by
  simp only [Real.negMulLog_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The coherent information of `labelled ⊗ erasure` at the correlated input. -/
theorem coherentInfo_labelled {s : A → B → E} {Q : A → B → ℝ} {q : Fin 4 → ℝ} (xs : Fin 4 → X)
    (as : Fin 4 → A) (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c)
    (hs : ∀ a, Function.Injective (s a)) :
    coherentInfo (tensor (labelled s Q) erasure) (corrInput q xs as) =
      ((∑ x, ∑ e, Real.negMulLog (probXE s Q q xs as x e) +
          ∑ b, Real.negMulLog (∑ x, probXB Q q xs as x b)) -
        (∑ e, Real.negMulLog (∑ x, probXE s Q q xs as x e) +
          ∑ x, ∑ b, Real.negMulLog (probXB Q q xs as x b))) / 2 := by
  rw [coherentInfo, entropy_outBF xs as hQ hq hs, entropy_outXBF xs as hQ hq hs]
  simp only [← Fintype.sum_prod_type', sum_probXB, sum_probXE]
  have h1 := sum_negMulLog_half fun p : X × E => probXE s Q q xs as p.1 p.2
  have h2 := sum_negMulLog_half fun b => probB Q q as b
  have h3 := sum_negMulLog_half fun e => probE s Q q as e
  have h4 := sum_negMulLog_half fun p : X × B => probXB Q q xs as p.1 p.2
  have h5 : ∑ p : X × E, probXE s Q q xs as p.1 p.2 = ∑ e, probE s Q q as e := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sum_probXE]
  have h6 : ∑ p : X × B, probXB Q q xs as p.1 p.2 = ∑ b, probB Q q as b := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sum_probXB]
  rw [h5] at h1
  rw [h6] at h4
  linarith

theorem sandwich_diagonal {R : Type*} (K L : Matrix R A ℂ) (r : A → ℂ) (i j : R) :
    (K * diagonal r * Lᴴ) i j = ∑ a, K i a * r a * star (L j a) := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_diagonal, conjTranspose_apply]

omit [Fintype B] in
theorem krausMap_labelled_diagonal {s : A → B → E} {Q : A → B → ℝ} (hQ : ∀ a b, 0 ≤ Q a b)
    (hs : ∀ a, Function.Injective (s a)) (r : A → ℝ) :
    krausMap (labelled s Q) (diagonal fun a => (r a : ℂ)) =
      diagonal fun b => ((∑ a, r a * Q a b : ℝ) : ℂ) := by
  ext b b'
  simp only [krausMap, Matrix.sum_apply, sandwich_diagonal]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ e, labelled s Q e b a * (r a : ℂ) * star (labelled s Q e b' a) =
      (r a : ℂ) * if b = b' then (Q a b : ℂ) else 0 := by
    intro a
    rw [← labelled_row hQ hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [this, diagonal_apply]
  by_cases h : b = b' <;> simp [h]

omit [DecidableEq B] [Fintype E] in
theorem complement_labelled_diagonal {s : A → B → E} {Q : A → B → ℝ} (hQ : ∀ a b, 0 ≤ Q a b)
    (r : A → ℝ) :
    complement (labelled s Q) (diagonal fun a => (r a : ℂ)) =
      diagonal fun e => ((∑ a, r a * labelProb s Q a e : ℝ) : ℂ) := by
  ext e e'
  simp only [complement, of_apply, trace, diag_apply, sandwich_diagonal]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ b, labelled s Q e b a * (r a : ℂ) * star (labelled s Q e' b a) =
      (r a : ℂ) * if e = e' then (labelProb s Q a e : ℂ) else 0 := by
    intro a
    rw [← labelled_column hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [this, diagonal_apply]
  by_cases h : e = e' <;> simp [h]

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem sum_labelProb (s : A → B → E) (Q : A → B → ℝ) (a : A) :
    ∑ e, labelProb s Q a e = ∑ b, Q a b := by
  simp only [labelProb]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq X] in
/-- The Holevo quantity of diagonal states behind a map that acts on diagonal matrices as a
stochastic matrix. -/
theorem holevo_diagonal {Y : Type*} [Fintype Y] [DecidableEq Y] {T : Matrix A A ℂ → Matrix Y Y ℂ}
    {V : A → Y → ℝ} (hT : ∀ r : A → ℝ, T (diagonal fun a => (r a : ℂ)) =
      diagonal fun y => ((∑ a, r a * V a y : ℝ) : ℂ)) (hV : ∀ a, ∑ y, V a y = 1)
    (p : X → ℝ) (r : X → A → ℝ) (hr : ∀ x, ∑ a, r x a = 1) :
    holevo T p (fun x => diagonal fun a => (r x a : ℂ)) =
      ∑ y, Real.negMulLog (∑ x, p x * ∑ a, r x a * V a y) + ∑ x, Real.negMulLog (p x) -
        ∑ x, ∑ y, Real.negMulLog (p x * ∑ a, r x a * V a y) := by
  have e1 : ∑ x, (p x : ℂ) • (diagonal fun a => (r x a : ℂ)) =
      diagonal fun a => ((∑ x, p x * r x a : ℝ) : ℂ) := by
    ext a a'
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases h : a = a' <;> simp [h]
  rw [holevo, e1]
  simp only [hT, entropy_diagonal]
  have e2 : ∀ y, ∑ a, (∑ x, p x * r x a) * V a y = ∑ x, p x * ∑ a, r x a * V a y := by
    intro y
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have e3 : ∀ x, ∑ y, ∑ a, r x a * V a y = 1 := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hV, mul_one, hr]
  have e4 : ∀ x, ∑ y, Real.negMulLog (p x * ∑ a, r x a * V a y) =
      Real.negMulLog (p x) + p x * ∑ y, Real.negMulLog (∑ a, r x a * V a y) := by
    intro x
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, e3, one_mul, Finset.mul_sum]
  simp only [e2, e4, Finset.sum_add_distrib]
  ring

end QutritSuperactivation
