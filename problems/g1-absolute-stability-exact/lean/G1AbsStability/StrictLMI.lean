import G1AbsStability.Dissipation

set_option autoImplicit false

/-!
# Node L2 from the strict LMI (7), with the cone certificates (9), and a witness

* `dissip_of_strict`: the strict first LMI of (7) of arXiv:2607.23599v1 as a form,
  `dForm κ Q X s ξx ξy w 0 ≤ -ε (|η|² + w²)`, gives `dForm ≤ -(ε/2) w² + c d²` for every
  disturbance `d` (the disturbance enters `x_t` linearly; the cross term is absorbed by the margin).
* `robustlyStable_of_cert`: strict LMI (7) + `X ⪰ 0` + `zᵀ Q z ≥ 0` on every cone ⇒
  `RobustlyStable κ`, one gain for the class (L2).
* `robustlyStable_of_cert9`: the cone hypothesis replaced by the certificates (9),
  `K_σᵀ Q K_σ = P_σ + N_σ` with `P_σ ⪰ 0` and `N_σ ≥ 0` entrywise, for a set of permutations meeting
  every sign pair `{σ, σ'}` (L1 `quad_nonneg_of_cert` and T4 `nonneg_of_pairs`).
* `robustlyStable_witness`: the hypotheses are satisfiable: window length `1`,
  `Q = [[0, 1], [1, 0]]` (`zᵀ Q z = 2 x y`, the circle criterion), `X = [[38, 33], [33, 32]]`,
  `ε = 1/1000`, `κ = 1/500`;
  a fixed exact instance (regression guard), consistent with `robustlyStable_zero` and
  `RobustlyStable.mono`.
-/

namespace G1AbsStability

open Matrix

theorem vform_add_smul {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (a b : ι → ℝ) (d : ℝ) :
    vform X (a + d • b) = vform X a + d * (a ⬝ᵥ (X *ᵥ b + Xᵀ *ᵥ b)) + d ^ 2 * vform X b := by
  have h : b ⬝ᵥ X *ᵥ a = a ⬝ᵥ Xᵀ *ᵥ b := by
    rw [mulVec_transpose, dotProduct_comm a, dotProduct_mulVec]
  simp only [vform, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h]
  ring

/-- `d ⟨a, g⟩ ≤ δ |a|² + |g|² d² / (4 δ)`, coordinatewise. -/
theorem mul_dot_le {ι : Type*} [Fintype ι] (a g : ι → ℝ) (d δ : ℝ) (hδ : 0 < δ) :
    d * (a ⬝ᵥ g) ≤ δ * (a ⬝ᵥ a) + (g ⬝ᵥ g) / (4 * δ) * d ^ 2 := by
  have key : ∀ i, d * (a i * g i) ≤ δ * (a i * a i) + g i * g i / (4 * δ) * d ^ 2 := by
    intro i
    have e : δ * (a i * a i) + g i * g i / (4 * δ) * d ^ 2 - d * (a i * g i) =
        (2 * δ * a i - g i * d) ^ 2 / (4 * δ) := by
      field_simp
      ring
    have : 0 ≤ (2 * δ * a i - g i * d) ^ 2 / (4 * δ) := by positivity
    linarith
  calc d * (a ⬝ᵥ g) = ∑ i, d * (a i * g i) := by simp only [dotProduct, Finset.mul_sum]
    _ ≤ ∑ i, (δ * (a i * a i) + g i * g i / (4 * δ) * d ^ 2) :=
        Finset.sum_le_sum fun i _ => key i
    _ = _ := by
        simp only [dotProduct]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]

theorem dot_self_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

theorem dot_stateVec {M : ℕ} (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) :
    stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy = s 0 ^ 2 + s 1 ^ 2 + ξx ⬝ᵥ ξx + ξy ⬝ᵥ ξy := by
  simp only [stateVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_two]
  ring

theorem dot_sumElim {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    Sum.elim f g ⬝ᵥ Sum.elim f g = f ⬝ᵥ f + g ⬝ᵥ g := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem dot_cons {M : ℕ} (x : ℝ) (ξ : Fin M → ℝ) :
    (Fin.cons x ξ : Fin (M + 1) → ℝ) ⬝ᵥ (Fin.cons x ξ : Fin (M + 1) → ℝ) = x ^ 2 + ξ ⬝ᵥ ξ := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem dot_init_le {M : ℕ} (f : Fin (M + 1) → ℝ) :
    (fun i : Fin M => f i.castSucc) ⬝ᵥ (fun i : Fin M => f i.castSucc) ≤ f ⬝ᵥ f := by
  simp only [dotProduct]
  rw [Fin.sum_univ_castSucc (fun i => f i * f i)]
  linarith [mul_self_nonneg (f (Fin.last M))]

/-- The next product state at `d = 0`. -/
noncomputable def nextState {M : ℕ} (κ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    SIdx M → ℝ :=
  stateVec (plantNext s w)
    (fun i => (Fin.cons (plantOut s - w / κ) ξx : Fin (M + 1) → ℝ) i.castSucc)
    (fun i => (Fin.cons w ξy : Fin (M + 1) → ℝ) i.castSucc)

/-- The window at `d = 0`. -/
noncomputable def winVec {M : ℕ} (κ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    Fin (M + 1) ⊕ Fin (M + 1) → ℝ :=
  Sum.elim (Fin.cons (plantOut s - w / κ) ξx : Fin (M + 1) → ℝ) (Fin.cons w ξy : Fin (M + 1) → ℝ)

/-- The direction of the disturbance in the next product state. -/
noncomputable def dirState (M : ℕ) : SIdx M → ℝ :=
  stateVec 0 (fun i => (Fin.cons 1 0 : Fin (M + 1) → ℝ) i.castSucc) 0

/-- The direction of the disturbance in the window. -/
noncomputable def dirWin (M : ℕ) : Fin (M + 1) ⊕ Fin (M + 1) → ℝ :=
  Sum.elim (Fin.cons 1 0 : Fin (M + 1) → ℝ) 0

theorem cons_add {M : ℕ} (x d : ℝ) (ξ : Fin M → ℝ) :
    (Fin.cons (x + d) ξ : Fin (M + 1) → ℝ) =
      (Fin.cons x ξ : Fin (M + 1) → ℝ) + d • (Fin.cons 1 0 : Fin (M + 1) → ℝ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem dForm_zero {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    dForm κ Q X s ξx ξy w 0 =
      vform X (nextState κ s ξx ξy w) - vform X (stateVec s ξx ξy) +
        vform Q (winVec κ s ξx ξy w) := by
  simp only [dForm, nextState, winVec, add_zero]

theorem dForm_eq {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w d : ℝ) :
    dForm κ Q X s ξx ξy w d =
      vform X (nextState κ s ξx ξy w + d • dirState M) - vform X (stateVec s ξx ξy) +
        vform Q (winVec κ s ξx ξy w + d • dirWin M) := by
  have h1 : stateVec (plantNext s w)
      (fun i => (Fin.cons (plantOut s - w / κ + d) ξx : Fin (M + 1) → ℝ) i.castSucc)
      (fun i => (Fin.cons w ξy : Fin (M + 1) → ℝ) i.castSucc) =
        nextState κ s ξx ξy w + d • dirState M := by
    rw [cons_add]
    funext i
    rcases i with i | i | i <;> simp [nextState, dirState, stateVec]
  have h2 : Sum.elim (Fin.cons (plantOut s - w / κ + d) ξx : Fin (M + 1) → ℝ)
      (Fin.cons w ξy : Fin (M + 1) → ℝ) = winVec κ s ξx ξy w + d • dirWin M := by
    rw [cons_add]
    funext i
    rcases i with i | i <;> simp [winVec, dirWin]
  unfold dForm
  rw [h1, h2]

/-- The step map at `d = 0` is bounded: `|η'|² + |z|² ≤ (24 + 4/κ²) (|η|² + w²)`. -/
theorem norm_step_le {M : ℕ} (κ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    nextState κ s ξx ξy w ⬝ᵥ nextState κ s ξx ξy w + winVec κ s ξx ξy w ⬝ᵥ winVec κ s ξx ξy w ≤
      (24 + 4 * κ⁻¹ ^ 2) * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2) := by
  have i1 := dot_init_le (Fin.cons (plantOut s - w / κ) ξx : Fin (M + 1) → ℝ)
  have i2 := dot_init_le (Fin.cons w ξy : Fin (M + 1) → ℝ)
  rw [dot_cons] at i1 i2
  unfold nextState winVec
  rw [dot_stateVec, dot_stateVec, dot_sumElim, dot_cons, dot_cons]
  have hx := dot_self_nonneg ξx
  have hy := dot_self_nonneg ξy
  generalize hx0 : plantOut s - w / κ = x0 at i1 ⊢
  have hP0 : plantNext s w 0 = -(9 / 5) * s 0 - 9 / 10 * s 1 + w := by simp [plantNext]
  have hP1 : plantNext s w 1 = s 0 := by simp [plantNext]
  rw [hP0, hP1]
  have hx0' : x0 = 11 / 10 * s 0 + 3 / 5 * s 1 - w * κ⁻¹ := by
    rw [← hx0, plantOut]
    ring
  subst hx0'
  set r := κ⁻¹
  nlinarith [sq_nonneg (11 / 10 * s 0 + 3 / 5 * s 1 + w * r),
    sq_nonneg (11 / 10 * s 0 - 3 / 5 * s 1),
    sq_nonneg (-(9 / 5) * s 0 - 9 / 10 * s 1 - w), sq_nonneg (9 / 5 * s 0 - 9 / 10 * s 1),
    sq_nonneg (r * s 0), sq_nonneg (r * s 1), sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg w,
    mul_nonneg (sq_nonneg r) hx, mul_nonneg (sq_nonneg r) hy]

/-- The strict LMI (7), as a form, absorbs the disturbance. -/
theorem dissip_of_strict {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ s ξx ξy w,
      dForm κ Q X s ξx ξy w 0 ≤ -ε * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2)) :
    ∃ c : ℝ, ∀ s ξx ξy w d, dForm κ Q X s ξx ξy w d ≤ -(ε / 2) * w ^ 2 + c * d ^ 2 := by
  have hK : 0 < 24 + 4 * κ⁻¹ ^ 2 := by positivity
  set δ : ℝ := ε / (4 * (24 + 4 * κ⁻¹ ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : δ * (24 + 4 * κ⁻¹ ^ 2) = ε / 4 := by
    rw [hδ]
    field_simp
  set g₁ := X *ᵥ dirState M + Xᵀ *ᵥ dirState M
  set g₂ := Q *ᵥ dirWin M + Qᵀ *ᵥ dirWin M
  refine ⟨(g₁ ⬝ᵥ g₁) / (4 * δ) + (g₂ ⬝ᵥ g₂) / (4 * δ) + vform X (dirState M) + vform Q (dirWin M),
    fun s ξx ξy w d => ?_⟩
  rw [dForm_eq, vform_add_smul, vform_add_smul]
  have hS' := hS s ξx ξy w
  rw [dForm_zero] at hS'
  have h1 := mul_dot_le (nextState κ s ξx ξy w) g₁ d δ hδ0
  have h2 := mul_dot_le (winVec κ s ξx ξy w) g₂ d δ hδ0
  have hn := mul_le_mul_of_nonneg_left (norm_step_le κ s ξx ξy w) hδ0.le
  rw [← mul_assoc, hδK] at hn
  have hη := dot_self_nonneg (stateVec s ξx ξy)
  have hc : ((g₁ ⬝ᵥ g₁) / (4 * δ) + (g₂ ⬝ᵥ g₂) / (4 * δ) + vform X (dirState M) +
      vform Q (dirWin M)) * d ^ 2 = (g₁ ⬝ᵥ g₁) / (4 * δ) * d ^ 2 + (g₂ ⬝ᵥ g₂) / (4 * δ) * d ^ 2 +
      d ^ 2 * vform X (dirState M) + d ^ 2 * vform Q (dirWin M) := by ring
  rw [hc]
  nlinarith [mul_nonneg hε.le hη, mul_nonneg hε.le (sq_nonneg w)]

/-- **L2** (`robustlyStable_of_cert`). The strict LMI (7) for the product realization of `Ψ_N` and
`G₁ - 1/κ` (as a form), `X ⪰ 0`, and `zᵀ Q z ≥ 0` on every cone of similarly ordered windows give
`RobustlyStable κ`, generic in `(Q, X)` and in the window length `M + 1`. -/
theorem robustlyStable_of_cert {M : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ s ξx ξy w,
      dForm κ Q X s ξx ξy w 0 ≤ -ε * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2))
    (hX : ∀ v, 0 ≤ vform X v)
    (hQ : ∀ (σ : Equiv.Perm (Fin (M + 1 + 1))) (x y : Fin (M + 1 + 1) → ℝ), InCone σ x y →
      0 ≤ vform Q (window x y)) :
    RobustlyStable κ := by
  obtain ⟨c, hc⟩ := dissip_of_strict κ Q X hε hS
  exact robustlyStable_of_dissip hκ Q X (half_pos hε) hc hX hQ

/-- **Corollary 1 of arXiv:2607.23599v1 with (9)** for `G₁`: the strict LMI (7), `X ⪰ 0`, and the
certificates (9) for a set `S` of permutations meeting every sign pair `{σ, σ'}` give
`RobustlyStable κ`. -/
theorem robustlyStable_of_cert9 {M : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ s ξx ξy w,
      dForm κ Q X s ξx ξy w 0 ≤ -ε * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2))
    (hX : ∀ v, 0 ≤ vform X v)
    (S : Set (Equiv.Perm (Fin (M + 1 + 1)))) (hSpair : ∀ σ, σ ∈ S ∨ partner σ ∈ S)
    (hcert : ∀ σ ∈ S, ∃ P Nn : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ,
      (Kmat σ)ᵀ * Q * Kmat σ = P + Nn ∧ (∀ w, 0 ≤ w ⬝ᵥ P *ᵥ w) ∧ ∀ a b, 0 ≤ Nn a b) :
    RobustlyStable κ := by
  refine robustlyStable_of_cert hκ Q X hε hS hX ?_
  have heven : ∀ x y : Fin (M + 1 + 1) → ℝ,
      vform Q (window (fun i => -x i) (fun i => -y i)) = vform Q (window x y) := by
    intro x y
    have : window (fun i => -x i) (fun i => -y i) = -window x y := by
      funext i
      rcases i with i | i <;> simp [window]
    rw [this]
    simp [vform, mulVec_neg]
  exact nonneg_of_pairs (fun x y => vform Q (window x y)) heven S hSpair
    (fun σ hσ x y hc => by
      obtain ⟨P, Nn, h1, h2, h3⟩ := hcert σ hσ
      exact quad_nonneg_of_cert σ Q P Nn h1 h2 h3 x y hc)

/-! ### Witness of the hypotheses (fixed exact instance, a regression guard) -/

/-- `Q = [[0, 1], [1, 0]]` on the window `(x_t, y_t)`: `zᵀ Q z = 2 x_t y_t`. -/
noncomputable def circleQ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 1 1 0

/-- `X = [[38, 33], [33, 32]]` on the plant state, nothing on the (empty) filter state. -/
noncomputable def witnessX : Matrix (SIdx 0) (SIdx 0) ℝ :=
  Matrix.fromBlocks !![38, 33; 33, 32] 0 0 0

theorem vform_circleQ (f g : Fin 1 → ℝ) : vform circleQ (Sum.elim f g) = 2 * (f 0 * g 0) := by
  simp [vform, circleQ, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  ring

theorem circleQ_cone (σ : Equiv.Perm (Fin (0 + 1 + 1))) (x y : Fin (0 + 1 + 1) → ℝ)
    (hc : InCone σ x y) : 0 ≤ vform circleQ (window x y) := by
  obtain ⟨hx0, hy0, hx, hy⟩ := hc
  rw [window, vform_circleQ]
  set p := σ.symm 0
  set q := σ.symm (Fin.last 1)
  have ep : σ p = 0 := Equiv.apply_symm_apply σ 0
  have eq' : σ q = Fin.last 1 := Equiv.apply_symm_apply σ (Fin.last 1)
  have hx' : x (Fin.castSucc 0) = x (σ p) := by rw [ep]; rfl
  have hy' : y (Fin.castSucc 0) = y (σ p) := by rw [ep]; rfl
  rw [hx', hy']
  rcases le_total p q with h | h
  · have a := hx h
    have b := hy h
    simp only [Function.comp_apply, eq', hx0, hy0] at a b
    nlinarith
  · have a := hx h
    have b := hy h
    simp only [Function.comp_apply, eq', hx0, hy0] at a b
    nlinarith

theorem witnessX_nonneg (v : SIdx 0 → ℝ) : 0 ≤ vform witnessX v := by
  simp [vform, witnessX, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_two]
  nlinarith [sq_nonneg (v (Sum.inl 0) + 33 / 38 * v (Sum.inl 1)), sq_nonneg (v (Sum.inl 1))]

theorem witness_strict (s : Fin 2 → ℝ) (ξx ξy : Fin 0 → ℝ) (w : ℝ) :
    dForm (1 / 500) circleQ witnessX s ξx ξy w 0 ≤
      -(1 / 1000) * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2) := by
  rw [dot_stateVec]
  simp [dForm, vform, witnessX, circleQ, stateVec, plantNext, plantOut, Matrix.fromBlocks_mulVec,
    dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  nlinarith [sq_nonneg (s 0 + 1140 / 1679 * s 1 + 34300 / 1679 * w),
    sq_nonneg (s 1 + 17312400 / 747101 * w), sq_nonneg w]

/-- The hypotheses of `robustlyStable_of_cert` are satisfiable: at `κ = 1/500`. -/
theorem robustlyStable_witness : RobustlyStable (1 / 500) :=
  robustlyStable_of_cert (M := 0) (by norm_num) circleQ witnessX (by norm_num : (0 : ℝ) < 1 / 1000)
    witness_strict witnessX_nonneg circleQ_cone

end G1AbsStability
