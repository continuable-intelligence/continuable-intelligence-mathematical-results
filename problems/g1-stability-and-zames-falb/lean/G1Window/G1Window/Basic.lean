import G1Window.Statement
import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

/-!
# Tools for the window test: margins, selections, congruences, normalization

* `exists_margin`: a positive definite real matrix has a margin, `ε |v|² ≤ vᵀ A v` (compactness of
  the unit sphere); `posDef_of_margin` is the converse for a symmetric matrix.
* `selM f`: the selection matrix of a map of indices, `selM f *ᵥ u = u ∘ f`.
* `congr_nonneg`, `split_congr`: a congruence `Gᵀ (P + Nn) G` with `G ≥ 0` entrywise keeps the
  splitting (9): `Gᵀ P G ⪰ 0` and `Gᵀ Nn G ≥ 0`.
* `PreTest M κ Q X`: the window test without the normalization `tr X = 1`; `windowTest_of_pre`
  normalizes (the trace of `X` is positive: `trace_pos`, from the strict LMI, because the plant
  state `s = (6, -11)` has zero output `C s`).
-/

namespace G1Window

open Matrix G1AbsStability

/-! ### Forms -/

theorem star_dot {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ (A *ᵥ v) = vform A v := by
  simp [vform]

theorem dot_self_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, by simpa using hi⟩
  have hle : ∀ j ∈ Finset.univ, 0 ≤ v j * v j := fun j _ => mul_self_nonneg (v j)
  calc (0 : ℝ) < v i * v i := mul_self_pos.mpr hi
    _ ≤ ∑ j, v j * v j := Finset.single_le_sum hle (Finset.mem_univ i)
    _ = v ⬝ᵥ v := rfl

theorem vform_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    vform Aᵀ v = vform A v := by
  simp only [vform, mulVec_transpose, dotProduct_comm v (v ᵥ* A), ← dotProduct_mulVec]

theorem vform_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    vform (A + B) v = vform A v + vform B v := by
  simp [vform, add_mulVec, dotProduct_add]

theorem vform_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    vform (c • A) v = c * vform A v := by
  simp [vform, smul_mulVec, dotProduct_smul]

theorem vform_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    vform (-A) v = -vform A v := by
  simp [vform, neg_mulVec]

theorem vform_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    vform (1 : Matrix ι ι ℝ) v = v ⬝ᵥ v := by
  simp [vform]

/-- **Margin of a positive definite matrix** (compactness of the unit sphere). -/
theorem exists_margin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (h : A.PosDef) :
    ∃ ε > 0, ∀ v : ι → ℝ, ε * (v ⬝ᵥ v) ≤ vform A v := by
  classical
  have hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < vform A v := fun v hv => by
    rw [← star_dot]; exact h.dotProduct_mulVec_pos hv
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, fun v => ?_⟩
    simp [vform, dotProduct]
  obtain ⟨i₀⟩ := hι
  set S : Set (ι → ℝ) := {v | v ⬝ᵥ v = 1} with hS
  have hcont : Continuous fun v : ι → ℝ => v ⬝ᵥ v := by
    simp only [dotProduct]; fun_prop
  have hf : Continuous fun v : ι → ℝ => vform A v := by
    simp only [vform, dotProduct, mulVec]; fun_prop
  have hclosed : IsClosed S := isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hv' : v ⬝ᵥ v = 1 := hv
    have hle : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v i), sq_abs (v i)]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : S.Nonempty := by
    set e : ι → ℝ := Pi.single i₀ 1 with he
    refine ⟨e, ?_⟩
    change ∑ i, e i * e i = 1
    rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [he, hb]) (by simp)]
    simp [he]
  obtain ⟨v₀, hv₀, hmin⟩ := hcpt.exists_isMinOn hne hf.continuousOn
  have hv₀ne : v₀ ≠ 0 := by
    intro h0
    have : v₀ ⬝ᵥ v₀ = 1 := hv₀
    simp [h0] at this
  refine ⟨vform A v₀, hpos v₀ hv₀ne, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [vform]
  have hd := dot_self_pos hv
  set r := Real.sqrt (v ⬝ᵥ v) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hd
  have hrr : r * r = v ⬝ᵥ v := Real.mul_self_sqrt hd.le
  have hu : r⁻¹ • v ∈ S := by
    change (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
    field_simp
  have hm : vform A v₀ ≤ vform A (r⁻¹ • v) := hmin hu
  have e : vform A (r⁻¹ • v) = r⁻¹ * r⁻¹ * vform A v := by
    simp only [vform, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [e] at hm
  rw [← hrr]
  calc vform A v₀ * (r * r) ≤ r⁻¹ * r⁻¹ * vform A v * (r * r) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = vform A v := by field_simp

/-- A symmetric matrix with a margin is positive definite. -/
theorem posDef_of_margin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : Aᵀ = A) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ v : ι → ℝ, ε * (v ⬝ᵥ v) ≤ vform A v) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  · rw [star_dot]
    exact lt_of_lt_of_le (mul_pos hε (dot_self_pos hv)) (h v)

/-- A symmetric matrix with a nonnegative form is positive semidefinite. -/
theorem posSemidef_of_form {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : Aᵀ = A)
    (h : ∀ v : ι → ℝ, 0 ≤ vform A v) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  · rw [star_dot]; exact h v

theorem form_of_posSemidef {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (h : A.PosSemidef)
    (v : ι → ℝ) : 0 ≤ vform A v := by
  rw [← star_dot]; exact h.dotProduct_mulVec_nonneg v

theorem transpose_of_posSemidef {ι : Type*} {A : Matrix ι ι ℝ} (h : A.PosSemidef) : Aᵀ = A := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-! ### Selections and congruences -/

/-- The selection matrix of a map of indices. -/
def selM {α β : Type*} [DecidableEq α] (f : β → α) : Matrix β α ℝ :=
  Matrix.of fun b a => if a = f b then 1 else 0

theorem selM_mulVec {α β : Type*} [Fintype α] [DecidableEq α] (f : β → α) (u : α → ℝ) :
    selM f *ᵥ u = u ∘ f := by
  funext b
  simp [selM, mulVec, dotProduct]

theorem selM_nonneg {α β : Type*} [DecidableEq α] (f : β → α) (b : β) (a : α) :
    0 ≤ selM f b a := by
  simp only [selM, of_apply]
  split_ifs <;> norm_num

theorem mul_selM {α β γ : Type*} [Fintype α] [DecidableEq α] (A : Matrix γ α ℝ) (f : β → α) :
    A * (selM f)ᵀ = Matrix.of fun c b => A c (f b) := by
  ext c b
  simp [selM, Matrix.mul_apply]

/-- A congruence with an entrywise nonnegative matrix keeps entrywise nonnegativity. -/
theorem congr_nonneg {α β : Type*} [Fintype α] (G : Matrix α β ℝ) (Nn : Matrix α α ℝ)
    (hG : ∀ a b, 0 ≤ G a b) (hN : ∀ a b, 0 ≤ Nn a b) (x y : β) : 0 ≤ (Gᵀ * Nn * G) x y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun c _ =>
    mul_nonneg (Finset.sum_nonneg fun d _ => mul_nonneg (hG d x) (hN d c)) (hG c y)

/-- **Congruence keeps the splitting (9).** -/
theorem split_congr {α β : Type*} [Fintype α] [Finite β] (G : Matrix α β ℝ)
    (hG : ∀ a b, 0 ≤ G a b) {A P Nn : Matrix α α ℝ} (hdec : A = P + Nn) (hP : P.PosSemidef)
    (hN : ∀ a b, 0 ≤ Nn a b) :
    ∃ P' Nn' : Matrix β β ℝ, Gᵀ * A * G = P' + Nn' ∧ P'.PosSemidef ∧ ∀ a b, 0 ≤ Nn' a b := by
  refine ⟨Gᵀ * P * G, Gᵀ * Nn * G, ?_, ?_, congr_nonneg G Nn hG hN⟩
  · rw [hdec, Matrix.mul_add, Matrix.add_mul]
  · have := hP.conjTranspose_mul_mul_same G
    rwa [conjTranspose_eq_transpose_of_trivial] at this

/-! ### The test without normalization -/

/-- The window test at window length `M + 1` for given `Q`, `X`, without `tr X = 1`. -/
def PreTest (M : ℕ) (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) : Prop :=
  Q.IsSymm ∧ (-lmi7 M κ Q X).PosDef ∧ X.PosSemidef ∧
    ∀ σ : Equiv.Perm (Fin (M + 1 + 1)),
      ∃ P Nn : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ,
        (Kmat σ)ᵀ * Q * Kmat σ = P + Nn ∧ P.PosSemidef ∧ ∀ a b, 0 ≤ Nn a b

theorem lmi7_smul (M : ℕ) (κ c : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) : lmi7 M κ (c • Q) (c • X) = c • lmi7 M κ Q X := by
  simp only [lmi7, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- The plant state `s = (6, -11)` has zero output, so with `X = 0` the strict LMI fails. -/
theorem trace_pos {M : ℕ} {κ : ℝ}
    {Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ}
    {X : Matrix (SIdx M) (SIdx M) ℝ} (hL : (-lmi7 M κ Q X).PosDef) (hX : X.PosSemidef) :
    0 < X.trace := by
  rcases (hX.trace_nonneg).lt_or_eq with h | h
  · exact h
  exfalso
  have hX0 : X = 0 := (hX.trace_eq_zero_iff).mp h.symm
  set v := vecOf (M := M) ![6, -11] 0 0 0 with hv
  have hvne : v ≠ 0 := by
    intro h0
    have := congrFun h0 (Sum.inl (Sum.inl 0))
    simp [hv, vecOf, stateVec] at this
  have hp := hL.dotProduct_mulVec_pos hvne
  rw [star_dot, vform_neg, hv, ← dForm_zero_eq_vform, hX0] at hp
  have hw : (Sum.elim (Fin.cons (plantOut ![6, -11] - 0 / κ + 0) (0 : Fin M → ℝ))
      (Fin.cons 0 (0 : Fin M → ℝ)) : Fin (M + 1) ⊕ Fin (M + 1) → ℝ) = 0 := by
    have : plantOut ![6, -11] = 0 := by norm_num [plantOut]
    funext i
    rcases i with i | i <;> refine Fin.cases ?_ (fun j => ?_) i <;> simp [this]
  simp only [dForm, hw] at hp
  simp [vform] at hp

/-- **Normalization** `tr X = 1`. -/
theorem windowTest_of_pre {M : ℕ} {κ : ℝ}
    {Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ}
    {X : Matrix (SIdx M) (SIdx M) ℝ} (h : PreTest M κ Q X) : WindowTest (M + 1) κ := by
  obtain ⟨hQ, hL, hX, hcone⟩ := h
  have ht := trace_pos hL hX
  set c : ℝ := (X.trace)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr ht
  refine ⟨M, rfl, c • Q, c • X, hQ.smul c, ?_, hX.smul hc0.le, ?_, fun σ => ?_⟩
  · rw [lmi7_smul, ← smul_neg]
    exact hL.smul hc0
  · rw [Matrix.trace_smul, smul_eq_mul, hc, inv_mul_cancel₀ ht.ne']
  · obtain ⟨P, Nn, hdec, hP, hN⟩ := hcone σ
    refine ⟨c • P, c • Nn, ?_, hP.smul hc0.le, fun a b => ?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, hdec, smul_add]
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hc0.le (hN a b)

end G1Window
