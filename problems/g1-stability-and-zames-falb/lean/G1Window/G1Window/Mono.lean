import G1Window.Basic

set_option autoImplicit false

/-!
# Monotonicity of the window hierarchy: a feasible window `N` gives a feasible window `N + 1`

The longer window `z'_t = (x_t, …, x_{t-N}, y_t, …, y_{t-N})` contains the shorter one
`z_t = (x_t, …, x_{t-N+1}, y_t, …, y_{t-N+1})` (drop the oldest lag): `z = cut z'`.

* **Cones** (`cone_succ`). With `Π' = cutᵀ Π cut`, for every permutation `σ'` of the `N + 2`
  labels of the longer window, the induced ordering `σ = subPerm σ'` of the `N + 1` labels of the
  shorter one (the oldest lag removed; `Tuple.sort` of the positions) gives
  `cut K_{σ'} = K_σ Ĝ` with `Ĝ = diag(G, G) ≥ 0` entrywise: the columns of `L_{σ'}` are the
  extreme rays of the cone of `σ'`, their restrictions lie in the cone of `σ`, and `G` holds their
  gaps along `σ` (`mulVec_gap`). Hence `K_{σ'}ᵀ Π' K_{σ'} = Ĝᵀ (K_σᵀ Π K_σ) Ĝ` keeps the
  splitting (9).
* **Strict LMI** (`pre_succ`). With `X' = Xext X τ` (`X` on the shorter state, `τ` on the two new
  state coordinates `x_{t-N}`, `y_{t-N}`), one step of the longer test is the step of the shorter
  one plus `τ (x_{t-N+1}² + y_{t-N+1}²) - τ (x_{t-N}² + y_{t-N}²)` (`dForm_ext`); with the margin
  `ε` of the shorter test and `τ = ε / (2 K)`, `K = 7 + 2/κ²`, the longer test has the margin `τ`.
-/

namespace G1Window

open Matrix G1AbsStability

/-! ### Cones -/

/-- The labels of the shorter window inside the longer one: the window labels `j ≤ N - 1` are
kept, the zero label `N` goes to the zero label `N + 1`. -/
def lab (N : ℕ) : Fin (N + 1) → Fin (N + 1 + 1) :=
  Fin.lastCases (Fin.last (N + 1)) (fun j : Fin N => j.castSucc.castSucc)

theorem lab_last (N : ℕ) : lab N (Fin.last N) = Fin.last (N + 1) := by
  simp [lab]

theorem lab_castSucc {N : ℕ} (j : Fin N) : lab N j.castSucc = j.castSucc.castSucc := by
  simp [lab]

/-- The ordering of the shorter window induced by `σ'`. -/
def subPerm {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) : Equiv.Perm (Fin (N + 1)) :=
  Tuple.sort (fun j => σ'.symm (lab N j))

/-- The column `k` of `L_{σ'}` read on the labels of the shorter window (the zero label carries
`0`). -/
def colU {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) (k : Fin (N + 1)) (j : Fin (N + 1)) : ℝ :=
  (if (k : ℕ) < (σ'.symm (lab N j) : ℕ) then 1 else 0) -
    (if (k : ℕ) < (σ'.symm (Fin.last (N + 1)) : ℕ) then 1 else 0)

theorem colU_last {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) (k : Fin (N + 1)) :
    colU σ' k (Fin.last N) = 0 := by
  simp [colU, lab_last]

theorem colU_castSucc {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) (k : Fin (N + 1))
    (j : Fin N) : colU σ' k j.castSucc = Lmat σ' j.castSucc k := by
  simp only [colU, lab_castSucc, Lmat]
  split_ifs <;> (try norm_num) <;> omega

theorem ind_mono {k p p' : ℕ} (h : p ≤ p') :
    (if k < p then (1 : ℝ) else 0) ≤ if k < p' then 1 else 0 := by
  by_cases h1 : k < p
  · have h2 : k < p' := lt_of_lt_of_le h1 h
    simp [h1, h2]
  · by_cases h2 : k < p' <;> simp [h1, h2]

theorem colU_mono {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) (k : Fin (N + 1)) :
    Monotone (colU σ' k ∘ subPerm σ') := by
  intro a b hab
  have h := Tuple.monotone_sort (fun j => σ'.symm (lab N j)) hab
  simp only [Function.comp_apply] at h ⊢
  have h' := Fin.le_iff_val_le_val.mp h
  exact sub_le_sub_right (ind_mono h') _

/-- The gaps of the restricted columns along `σ`. -/
def gmat {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  fun k k' => gap (subPerm σ') (colU σ' k') k

theorem gmat_nonneg {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) (k : Fin N) (k' : Fin (N + 1)) :
    0 ≤ gmat σ' k k' :=
  gap_nonneg (colU_mono σ' k') k

theorem lmat_mul_gmat {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) :
    Lmat (subPerm σ') * gmat σ' = Matrix.of fun j k' => Lmat σ' j.castSucc k' := by
  ext j k'
  have h := mulVec_gap (subPerm σ') (colU σ' k') (colU_last σ' k') j
  simp only [mulVec, dotProduct] at h
  rw [Matrix.mul_apply, of_apply, ← colU_castSucc]
  exact h

theorem selM_mul {α β γ : Type*} [Fintype α] [DecidableEq α] (f : β → α) (A : Matrix α γ ℝ) :
    selM f * A = Matrix.of fun b c => A (f b) c := by
  ext b c
  simp [selM, Matrix.mul_apply]

/-- `cut`: drop the oldest lag of both halves of the window. -/
def cutM (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ :=
  selM (Sum.map Fin.castSucc Fin.castSucc)

/-- `Ĝ = diag(G, G)`. -/
def ghat {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) :
    Matrix (Fin N ⊕ Fin N) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ :=
  Matrix.fromBlocks (gmat σ') 0 0 (gmat σ')

theorem ghat_nonneg {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) (a b) : 0 ≤ ghat σ' a b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [ghat, fromBlocks, gmat_nonneg]

theorem cut_mul_kmat {N : ℕ} (σ' : Equiv.Perm (Fin (N + 1 + 1))) :
    cutM N * Kmat σ' = Kmat (subPerm σ') * ghat σ' := by
  rw [cutM, selM_mul, Kmat, Kmat, ghat, fromBlocks_multiply, lmat_mul_gmat]
  ext (j | j) (k | k) <;> simp [fromBlocks]

/-- **Cones.** The splitting (9) for every ordering of the shorter window gives it for every
ordering of the longer one, with `Π' = cutᵀ Π cut`. -/
theorem cone_succ {N : ℕ} (Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hcone : ∀ σ : Equiv.Perm (Fin (N + 1)), ∃ P Nn : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
      (Kmat σ)ᵀ * Q * Kmat σ = P + Nn ∧ P.PosSemidef ∧ ∀ a b, 0 ≤ Nn a b)
    (σ' : Equiv.Perm (Fin (N + 1 + 1))) :
    ∃ P Nn : Matrix (Fin (N + 1) ⊕ Fin (N + 1)) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ,
      (Kmat σ')ᵀ * ((cutM N)ᵀ * Q * cutM N) * Kmat σ' = P + Nn ∧ P.PosSemidef ∧
        ∀ a b, 0 ≤ Nn a b := by
  obtain ⟨P, Nn, hdec, hP, hN⟩ := hcone (subPerm σ')
  have e : (Kmat σ')ᵀ * ((cutM N)ᵀ * Q * cutM N) * Kmat σ' =
      (ghat σ')ᵀ * ((Kmat (subPerm σ'))ᵀ * Q * Kmat (subPerm σ')) * ghat σ' := by
    calc (Kmat σ')ᵀ * ((cutM N)ᵀ * Q * cutM N) * Kmat σ'
        = (cutM N * Kmat σ')ᵀ * Q * (cutM N * Kmat σ') := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [cut_mul_kmat]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e]
  exact split_congr (ghat σ') (ghat_nonneg σ') hdec hP hN

/-! ### The strict LMI -/

/-- The shorter state inside the longer one. -/
def stEmb (M : ℕ) : SIdx M → SIdx (M + 1) :=
  Sum.map id (Sum.map Fin.castSucc Fin.castSucc)

/-- The two new state coordinates `x_{t-M-1}`, `y_{t-M-1}`. -/
def lastIdx (M : ℕ) : Fin 2 → SIdx (M + 1) :=
  ![Sum.inr (Sum.inl (Fin.last M)), Sum.inr (Sum.inr (Fin.last M))]

def extIdx (M : ℕ) : SIdx M ⊕ Fin 2 → SIdx (M + 1) :=
  Sum.elim (stEmb M) (lastIdx M)

/-- `X' = X ⊕ τ I` on the longer state. -/
noncomputable def Xext {M : ℕ} (X : Matrix (SIdx M) (SIdx M) ℝ) (τ : ℝ) :
    Matrix (SIdx (M + 1)) (SIdx (M + 1)) ℝ :=
  (selM (extIdx M))ᵀ * Matrix.fromBlocks X 0 0 (τ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
    selM (extIdx M)

/-- `Π' = cutᵀ Π cut` on the longer window. -/
noncomputable def Qext {M : ℕ}
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ) :
    Matrix (Fin (M + 1 + 1) ⊕ Fin (M + 1 + 1)) (Fin (M + 1 + 1) ⊕ Fin (M + 1 + 1)) ℝ :=
  (cutM (M + 1))ᵀ * Q * cutM (M + 1)

theorem vform_fromBlocks {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α α ℝ)
    (B : Matrix β β ℝ) (f : α → ℝ) (g : β → ℝ) :
    vform (Matrix.fromBlocks A 0 0 B) (Sum.elim f g) = vform A f + vform B g := by
  simp only [vform, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero, zero_add, sumElim_dotProduct_sumElim]

theorem vform_Xext {M : ℕ} (X : Matrix (SIdx M) (SIdx M) ℝ) (τ : ℝ) (s : Fin 2 → ℝ)
    (α β : Fin (M + 1) → ℝ) :
    vform (Xext X τ) (stateVec s α β) =
      vform X (stateVec s (fun i => α i.castSucc) (fun i => β i.castSucc)) +
        τ * (α (Fin.last M) ^ 2 + β (Fin.last M) ^ 2) := by
  rw [Xext, ← vform_mulVec, selM_mulVec]
  have e : stateVec s α β ∘ extIdx M =
      Sum.elim (stateVec s (fun i => α i.castSucc) (fun i => β i.castSucc))
        ![α (Fin.last M), β (Fin.last M)] := by
    funext x
    rcases x with (i | i | i) | i
    · rfl
    · rfl
    · rfl
    · fin_cases i <;> rfl
  rw [e, vform_fromBlocks, vform_smul, vform_one]
  simp [dotProduct, Fin.sum_univ_two, sq]

theorem vform_Qext {M : ℕ}
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (f g : Fin (M + 1 + 1) → ℝ) :
    vform (Qext Q) (Sum.elim f g) =
      vform Q (Sum.elim (fun i => f i.castSucc) (fun i => g i.castSucc)) := by
  rw [Qext, cutM, ← vform_mulVec, selM_mulVec]
  congr 1
  funext x
  rcases x with i | i <;> rfl

theorem cons_castSucc {M : ℕ} (x : ℝ) (ξ : Fin (M + 1) → ℝ) :
    (fun i : Fin (M + 1) => (Fin.cons x ξ : Fin (M + 1 + 1) → ℝ) i.castSucc) =
      (Fin.cons x (fun j : Fin M => ξ j.castSucc) : Fin (M + 1) → ℝ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]

/-- **One step of the longer test** is the step of the shorter one plus the two new terms. -/
theorem dForm_ext {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (τ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin (M + 1) → ℝ)
    (w : ℝ) :
    dForm κ (Qext Q) (Xext X τ) s ξx ξy w 0 =
      dForm κ Q X s (fun i : Fin M => ξx i.castSucc) (fun i : Fin M => ξy i.castSucc) w 0 +
        τ * ((Fin.cons (plantOut s - w / κ + 0) (fun i : Fin M => ξx i.castSucc) : Fin (M + 1) → ℝ)
              (Fin.last M) ^ 2 +
            (Fin.cons w (fun i : Fin M => ξy i.castSucc) : Fin (M + 1) → ℝ) (Fin.last M) ^ 2) -
        τ * (ξx (Fin.last M) ^ 2 + ξy (Fin.last M) ^ 2) := by
  simp only [dForm, vform_Qext]
  simp only [cons_castSucc]
  rw [vform_Xext, vform_Xext]
  ring

theorem sq_le_dot {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : f i ^ 2 ≤ f ⬝ᵥ f := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => f j * f j) (fun j _ => mul_self_nonneg (f j))
    (Finset.mem_univ i)

theorem dot_castSucc {M : ℕ} (f : Fin (M + 1) → ℝ) :
    f ⬝ᵥ f = (fun i : Fin M => f i.castSucc) ⬝ᵥ (fun i : Fin M => f i.castSucc) +
      f (Fin.last M) ^ 2 := by
  simp only [dotProduct]
  rw [Fin.sum_univ_castSucc (fun i => f i * f i), sq]

theorem vecOf_eta {M : ℕ} (v : VIdx M → ℝ) :
    v = vecOf (fun i => v (Sum.inl (Sum.inl i))) (fun i => v (Sum.inl (Sum.inr (Sum.inl i))))
      (fun i => v (Sum.inl (Sum.inr (Sum.inr i)))) (v (Sum.inr ())) := by
  funext x
  rcases x with (i | i | i) | u
  · rfl
  · rfl
  · rfl
  · rfl

theorem lmi7_transpose {M : ℕ} (κ : ℝ)
    {Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ}
    {X : Matrix (SIdx M) (SIdx M) ℝ} (hQ : Qᵀ = Q) (hX : Xᵀ = X) :
    (lmi7 M κ Q X)ᵀ = lmi7 M κ Q X := by
  simp only [lmi7, transpose_add, transpose_sub, transpose_mul, transpose_transpose, hQ, hX,
    Matrix.mul_assoc]

/-- The margin of the strict LMI as an inequality on one step. -/
theorem step_of_margin {M : ℕ} {κ : ℝ}
    {Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ}
    {X : Matrix (SIdx M) (SIdx M) ℝ} {ε : ℝ}
    (h : ∀ v : VIdx M → ℝ, ε * (v ⬝ᵥ v) ≤ vform (-lmi7 M κ Q X) v)
    (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    dForm κ Q X s ξx ξy w 0 ≤ -ε * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2) := by
  have hv := h (vecOf s ξx ξy w)
  rw [vform_neg, ← dForm_zero_eq_vform, dot_vecOf] at hv
  linarith

/-- **Strict LMI and storage for the longer window.** -/
theorem pre_succ {M : ℕ} {κ : ℝ}
    {Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ}
    {X : Matrix (SIdx M) (SIdx M) ℝ} (h : PreTest M κ Q X) :
    ∃ τ : ℝ, PreTest (M + 1) κ (Qext Q) (Xext X τ) := by
  obtain ⟨hQ, hL, hX, hcone⟩ := h
  obtain ⟨ε, hε, hm⟩ := exists_margin _ hL
  set k2 : ℝ := (κ⁻¹) ^ 2 with hk2
  have hk2n : 0 ≤ k2 := sq_nonneg _
  set K : ℝ := 7 + 2 * k2 with hK
  have hK0 : 0 < K := by positivity
  set τ : ℝ := ε / (2 * K) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτK : τ * K = ε / 2 := by rw [hτ]; field_simp
  have hτε : τ ≤ ε / 2 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hQs : Qᵀ = Q := hQ
  have hXs : Xᵀ = X := transpose_of_posSemidef hX
  -- the storage `X'`
  have hB : (Matrix.fromBlocks X 0 0 (τ • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef := by
    refine posSemidef_of_form _ ?_ fun v => ?_
    · rw [fromBlocks_transpose, hXs]
      simp
    · have e : v = Sum.elim (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i)) := by
        funext x; rcases x with i | i <;> rfl
      rw [e, vform_fromBlocks, vform_smul, vform_one]
      exact add_nonneg (form_of_posSemidef hX _) (mul_nonneg hτ0.le (dot_self_nonneg _))
  have hX' : (Xext X τ).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same (selM (extIdx M))
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hQ' : (Qext Q)ᵀ = Qext Q := by
    simp only [Qext, transpose_mul, transpose_transpose, hQs, Matrix.mul_assoc]
  refine ⟨τ, hQ', ?_, hX', ?_⟩
  · -- the strict LMI with margin `τ`
    refine posDef_of_margin _ ?_ hτ0 fun v => ?_
    · rw [transpose_neg, lmi7_transpose κ hQ' (transpose_of_posSemidef hX')]
    rw [vecOf_eta v]
    set s := fun i => v (Sum.inl (Sum.inl i))
    set ξx := fun i => v (Sum.inl (Sum.inr (Sum.inl i)))
    set ξy := fun i => v (Sum.inl (Sum.inr (Sum.inr i)))
    set w := v (Sum.inr ())
    rw [vform_neg, ← dForm_zero_eq_vform, dot_vecOf, dForm_ext]
    have hold := step_of_margin hm s (fun i : Fin M => ξx i.castSucc)
      (fun i : Fin M => ξy i.castSucc) w
    set x : ℝ := plantOut s - w / κ + 0
    set a := (Fin.cons x (fun i : Fin M => ξx i.castSucc) : Fin (M + 1) → ℝ) (Fin.last M)
    set b := (Fin.cons w (fun i : Fin M => ξy i.castSucc) : Fin (M + 1) → ℝ) (Fin.last M)
    have ha : a ^ 2 ≤
        x ^ 2 + (fun i : Fin M => ξx i.castSucc) ⬝ᵥ (fun i : Fin M => ξx i.castSucc) := by
      rw [← dot_cons]
      exact sq_le_dot (Fin.cons x (fun i : Fin M => ξx i.castSucc) : Fin (M + 1) → ℝ) (Fin.last M)
    have hb : b ^ 2 ≤
        w ^ 2 + (fun i : Fin M => ξy i.castSucc) ⬝ᵥ (fun i : Fin M => ξy i.castSucc) := by
      rw [← dot_cons]
      exact sq_le_dot (Fin.cons w (fun i : Fin M => ξy i.castSucc) : Fin (M + 1) → ℝ) (Fin.last M)
    have hx : x ^ 2 ≤ 6 * (s 0 ^ 2 + s 1 ^ 2) + 2 * k2 * w ^ 2 := by
      have e1 : x = (11 / 10 * s 0 + 3 / 5 * s 1) - w * κ⁻¹ := by
        simp only [x, plantOut, div_eq_mul_inv, add_zero]
      rw [e1, hk2]
      nlinarith [sq_nonneg (11 / 10 * s 0 + 3 / 5 * s 1 + w * κ⁻¹),
        sq_nonneg (3 / 5 * s 0 - 11 / 10 * s 1), sq_nonneg (s 0), sq_nonneg (s 1)]
    have hS := dot_stateVec s (fun i : Fin M => ξx i.castSucc) (fun i : Fin M => ξy i.castSucc)
    have hS' := dot_stateVec s ξx ξy
    have hcx := dot_castSucc ξx
    have hcy := dot_castSucc ξy
    set S := stateVec s (fun i : Fin M => ξx i.castSucc) (fun i : Fin M => ξy i.castSucc) ⬝ᵥ
      stateVec s (fun i : Fin M => ξx i.castSucc) (fun i : Fin M => ξy i.castSucc)
    have hS0 : 0 ≤ S + w ^ 2 := by
      have := dot_self_nonneg
        (stateVec s (fun i : Fin M => ξx i.castSucc) (fun i : Fin M => ξy i.castSucc))
      positivity
    have hab : a ^ 2 + b ^ 2 ≤ K * (S + w ^ 2) := by
      rw [hS, hK]
      nlinarith [dot_self_nonneg (fun i : Fin M => ξx i.castSucc),
        dot_self_nonneg (fun i : Fin M => ξy i.castSucc), sq_nonneg w,
        mul_nonneg hk2n (sq_nonneg w),
        sq_nonneg (s 0), sq_nonneg (s 1)]
    have h1 : τ * (a ^ 2 + b ^ 2) ≤ ε / 2 * (S + w ^ 2) := by
      rw [← hτK, mul_assoc]
      exact mul_le_mul_of_nonneg_left hab hτ0.le
    have h2 : 0 ≤ (ε / 2 - τ) * (S + w ^ 2) := mul_nonneg (by linarith) hS0
    rw [hS', hcx, hcy]
    rw [hS] at hold h1 h2
    nlinarith
  · intro σ'
    exact cone_succ Q hcone σ'

/-- **Monotonicity of the hierarchy.** A feasible window `N` gives a feasible window `N + 1`. -/
theorem windowTest_succ {N : ℕ} {κ : ℝ} (h : WindowTest N κ) : WindowTest (N + 1) κ := by
  obtain ⟨M, rfl, Q, X, hQ, hL, hX, -, hcone⟩ := h
  obtain ⟨τ, hpre⟩ := pre_succ ⟨hQ, hL, hX, hcone⟩
  exact windowTest_of_pre hpre

theorem windowTest_mono {N N' : ℕ} {κ : ℝ} (hNN : N ≤ N') (h : WindowTest N κ) :
    WindowTest N' κ := by
  induction hNN with
  | refl => exact h
  | step _ ih => exact windowTest_succ ih

end G1Window
