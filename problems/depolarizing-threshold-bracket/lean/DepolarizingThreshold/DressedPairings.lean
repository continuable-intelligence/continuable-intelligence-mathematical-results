import DepolarizingThreshold.LiftedCleanFace

/-!
The frame-B pairing on the clean face, the minimal polynomial of the dressed site operator and the
sign of the dirty block of the second and third pairings.

The pairing of frame B, `A₂(Z) = re tr ((1 ⊗ liftedTwo K) Γ Z)` with `Γ` the partial transpose on
the indices of `L`, is the pairing of `Z` with the frame-P operator `swapL (liftedTwo K)`, the swap
of the indices `(i, y)` between row and column (`momentPairing_partialTransposeL`,
`secondPairing_eq_momentPairing_swapL`). For every Kraus family this operator and `liftedOne K`
have the same columns at the clean face `x ⊗ vec 1`
(`liftedOne_sub_swapL_liftedTwo_mulVec_liftVec_one`), so their dressed operators coincide
(`dressedOp_swapL_liftedTwo_eq_liftedOne`); for a trace-preserving family the three pairings have
one dressed operator (`dressedOp_swapL_liftedTwo_eq_liftedThree`), for every number of uses of
`D_p` (`dressedOp_swapL_liftedTwo_depolarizing`). The swap fixes the clean projector
(`swapL_cleanProj`).

For one use of `D_p` and `η = 1 - 4p/3 ≠ 0` the vector `v = u + k` (`u = e₀ ⊗ vec 1` on the clean
face, `k = e_(0,1,0)` in the kernel of the dressed operator `O`) has `v`, `O v`, `O² v` linearly
independent (`linearIndependent_dressed_krylov`), so `x (x² - x/2 - 3η²/4)` is the minimal
polynomial of `O` (`minpoly_dressedOp_siteKernelOp`); `l u + q`, `q = (1 - P) w u`, is an
eigenvector for each root `l` of `l² = l/2 + 3η²/4` (`dressedOp_siteKernelOp_mulVec_eigen`).

On the dirty block `rᵢ = (1 - P) Oᵢ (1 - P)` the form of `r₂ - r₃` at the vector
`2 e_(0,0,1) - e_(1,0,0) + e_(1,1,1)` of the dirty block is `3 (1 - 3η) (1 + η)`
(`dirtyWitness_form_two_sub_three`), negative for `0 ≤ p < 1/2`: `r₂ - r₃` is not positive
semidefinite there (`not_posSemidef_dirty_two_sub_three`). The frame-P operator of the frame-B
pairing is `η F + ((1 - η)/2) 1` with `F` the swap of `a` and `y`
(`swapL_liftedTwo_depolarizing_eq`); on the antisymmetric vector `e_(0,0,1) - e_(1,0,0)` it acts
as `(1 - 3η)/2` (`swapL_liftedTwo_depolarizing_mulVec_swapOddVec`).

Tactic marks: `fin_cases` on fixed 8-dimensional vectors and on one fixed 8 x 8 identity.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section FrameB

variable {κ α β : Type*}

/-- The swap of the indices `(i, y)` between row and column: the frame-P operator of a frame-B
operator. -/
def swapL (X : Matrix (α × β × β) (α × β × β) ℂ) : Matrix (α × β × β) (α × β × β) ℂ :=
  of fun s t => X (s.1, t.2.1, t.2.2) (t.1, s.2.1, s.2.2)

/-- The swap of the `L`-indices of two points of the second level. -/
def swapLPair {γ : Type*} :
    (γ × α × β × β) × (γ × α × β × β) ≃ (γ × α × β × β) × (γ × α × β × β) where
  toFun q := ((q.1.1, q.1.2.1, q.2.2.2.1, q.2.2.2.2), (q.2.1, q.2.2.1, q.1.2.2.1, q.1.2.2.2))
  invFun q := ((q.1.1, q.1.2.1, q.2.2.2.1, q.2.2.2.2), (q.2.1, q.2.2.1, q.1.2.2.1, q.1.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The partial transpose on the indices of `L` moves from the moment to the operator. -/
theorem momentPairing_partialTransposeL {γ : Type*} [Fintype γ] [DecidableEq γ] [Fintype α]
    [Fintype β] (X : Matrix (α × β × β) (α × β × β) ℂ)
    (Z : Matrix (γ × α × β × β) (γ × α × β × β) ℂ) :
    momentPairing X (partialTransposeL Z) = momentPairing (swapL X) Z := by
  unfold momentPairing
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp swapLPair _)
  rfl

/-- The pairing `A₂` of frame B is the pairing of the moment with `swapL (liftedTwo K)`. -/
theorem secondPairing_eq_momentPairing_swapL {γ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β] (K : κ → Matrix β α ℂ)
    (Z : Matrix (γ × α × β × β) (γ × α × β × β) ℂ) :
    secondPairing K Z = momentPairing (swapL (liftedTwo K)) Z :=
  momentPairing_partialTransposeL _ _

/-- The entries of `liftedTwo`: `δ(i, i') χ_K(y, y', a, a')`. -/
theorem liftedTwo_apply [Fintype κ] [Fintype β] [DecidableEq β] (K : κ → Matrix β α ℂ)
    (s t : α × β × β) :
    liftedTwo K s t = if s.2.1 = t.2.1 then heisKernel K s.2.2 t.2.2 s.1 t.1 else 0 := by
  simp only [liftedTwo, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, liftOpB,
    of_apply, heisKernel]
  by_cases h : s.2.1 = t.2.1
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single t.2.1]
    · simp [h]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : s.2.1 = i
    · have h2 : ¬ t.2.1 = i := fun h2 => h (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

/-- The entries of the frame-P operator of the frame-B pairing. -/
theorem swapL_liftedTwo_apply [Fintype κ] [Fintype β] [DecidableEq β] (K : κ → Matrix β α ℂ)
    (s t : α × β × β) :
    swapL (liftedTwo K) s t = if t.2.1 = s.2.1 then heisKernel K t.2.2 s.2.2 s.1 t.1 else 0 := by
  simp only [swapL, of_apply, liftedTwo_apply]

theorem liftVec_one_apply [DecidableEq β] (x : α → ℂ) (t : α × β × β) :
    liftVec x (1 : Matrix β β ℂ) t = if t.2.1 = t.2.2 then x t.1 else 0 := by
  by_cases h : t.2.1 = t.2.2 <;> simp [liftVec, Matrix.one_apply, h]

/-- `liftedOne K` at the clean face: `(a, i, y) ↦ ∑ a', χ_K(i, y, a, a') x a'`. -/
theorem liftedOne_mulVec_liftVec_one_apply [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (x : α → ℂ) (s : α × β × β) :
    (liftedOne K *ᵥ liftVec x (1 : Matrix β β ℂ)) s =
      ∑ a, heisKernel K s.2.1 s.2.2 s.1 a * x a := by
  simp only [mulVec, dotProduct, liftedOne_apply, liftVec_one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single s.2.2 fun i hi => Finset.sum_eq_zero fun y _ => by
    by_cases hy : s.2.2 = y
    · subst hy
      simp [hi]
    · simp [hy]]
  rw [Fintype.sum_eq_single s.2.2 fun y hy => by simp [Ne.symm hy]]
  simp

/-- The frame-P operator of the frame-B pairing at the clean face: the same vector. -/
theorem swapL_liftedTwo_mulVec_liftVec_one_apply [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq β] (K : κ → Matrix β α ℂ) (x : α → ℂ) (s : α × β × β) :
    (swapL (liftedTwo K) *ᵥ liftVec x (1 : Matrix β β ℂ)) s =
      ∑ a, heisKernel K s.2.1 s.2.2 s.1 a * x a := by
  simp only [mulVec, dotProduct, swapL_liftedTwo_apply, liftVec_one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single s.2.1 fun i hi => Finset.sum_eq_zero fun y _ => by simp [hi]]
  rw [Fintype.sum_eq_single s.2.1 fun y hy => by simp [Ne.symm hy]]
  simp

/-- The face lemma of the frame-B pairing, for every Kraus family. -/
theorem liftedOne_sub_swapL_liftedTwo_mulVec_liftVec_one [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq β] (K : κ → Matrix β α ℂ) (x : α → ℂ) :
    (liftedOne K - swapL (liftedTwo K)) *ᵥ liftVec x (1 : Matrix β β ℂ) = 0 := by
  ext s
  rw [sub_mulVec, Pi.sub_apply, liftedOne_mulVec_liftVec_one_apply,
    swapL_liftedTwo_mulVec_liftVec_one_apply, sub_self, Pi.zero_apply]

theorem swapL_conjTranspose (X : Matrix (α × β × β) (α × β × β) ℂ) :
    (swapL X)ᴴ = swapL Xᴴ := by
  ext s t
  simp only [swapL, conjTranspose_apply, of_apply]

theorem liftedOne_conjTranspose [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : (liftedOne K)ᴴ = liftedOne K := by
  rw [liftedOne, conjTranspose_sum]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]

theorem liftedTwo_conjTranspose [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : (liftedTwo K)ᴴ = liftedTwo K := by
  rw [liftedTwo, conjTranspose_sum]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]

/-- The swap fixes the clean projector. -/
theorem swapL_cleanProj [Fintype β] [DecidableEq α] [DecidableEq β] :
    swapL (cleanProj α β) = cleanProj α β := by
  ext s t
  simp only [swapL, cleanProj, of_apply]
  by_cases h : s.1 = t.1 ∧ s.2.1 = s.2.2 ∧ t.2.1 = t.2.2
  · rw [if_pos ⟨h.1, h.2.2, h.2.1⟩, if_pos h]
  · rw [if_neg fun h' => h ⟨h'.1, h'.2.2, h'.2.1⟩, if_neg h]

/-- Two Hermitian operators with a difference that kills the clean face have one dressed
operator. -/
theorem dressedOp_eq_of_mul_cleanProj [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {X Y : Matrix (α × β × β) (α × β × β) ℂ} (hD : (X - Y)ᴴ = X - Y)
    (hP : (X - Y) * cleanProj α β = 0) : dressedOp X = dressedOp Y := by
  have hPD : cleanProj α β * (X - Y) = 0 := by
    have h := congrArg conjTranspose hP
    rwa [conjTranspose_mul, cleanProj_conjTranspose, hD, conjTranspose_zero] at h
  have key : (1 - cleanProj α β) * (X - Y) * (1 - cleanProj α β) = X - Y := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPD, sub_zero, Matrix.mul_sub, Matrix.mul_one, hP,
      sub_zero]
  have e : (1 - cleanProj α β) * X * (1 - cleanProj α β) =
      (1 - cleanProj α β) * Y * (1 - cleanProj α β) + (X - Y) := by
    rw [← key]
    noncomm_ring
  unfold dressedOp
  rw [e]
  abel

/-- The face `i = 2`: the dressed operator of the frame-B pairing is that of `liftedOne K`, for
every Kraus family. -/
theorem dressedOp_swapL_liftedTwo_eq_liftedOne [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (K : κ → Matrix β α ℂ) :
    dressedOp (swapL (liftedTwo K)) = dressedOp (liftedOne K) := by
  refine (dressedOp_eq_of_mul_cleanProj ?_ ?_).symm
  · rw [conjTranspose_sub, liftedOne_conjTranspose, swapL_conjTranspose, liftedTwo_conjTranspose]
  · exact mul_cleanProj_eq_zero fun x => liftedOne_sub_swapL_liftedTwo_mulVec_liftVec_one K x

/-- For a trace-preserving family the three pairings have one dressed operator. -/
theorem dressedOp_swapL_liftedTwo_eq_liftedThree [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) :
    dressedOp (swapL (liftedTwo K)) = dressedOp (liftedThree K) :=
  (dressedOp_swapL_liftedTwo_eq_liftedOne K).trans (dressedOp_liftedOne_eq_liftedThree hK)

/-- The face `i = 2` for `m` uses of `D_p`, `0 ≤ p ≤ 1`. -/
theorem dressedOp_swapL_liftedTwo_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    dressedOp (swapL (liftedTwo (krausPow (depolarizing p) m))) =
      dressedOp (liftedThree (krausPow (depolarizing p) m)) :=
  dressedOp_swapL_liftedTwo_eq_liftedThree
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m)

/-- One use of `D_p`: the dressed operator of the frame-B pairing obeys the cube law. -/
theorem dressedOp_swapL_liftedTwo_depolarizing_cube {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    dressedOp (swapL (liftedTwo (depolarizing p))) *
        dressedOp (swapL (liftedTwo (depolarizing p))) *
        dressedOp (swapL (liftedTwo (depolarizing p))) =
      (1 / 2 : ℂ) • (dressedOp (swapL (liftedTwo (depolarizing p))) *
          dressedOp (swapL (liftedTwo (depolarizing p)))) +
        ((3 * (1 - 4 * p / 3) ^ 2 / 4 : ℝ) : ℂ) •
          dressedOp (swapL (liftedTwo (depolarizing p))) := by
  rw [dressedOp_swapL_liftedTwo_eq_liftedOne]
  exact dressedOp_liftedOne_depolarizing_cube h0 h1

end FrameB

section MinimalPolynomial

/-- `X - (1 - P) X (1 - P) = P X + X P - P X P`. -/
theorem dressedOp_eq_peirce {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (X : Matrix (α × β × β) (α × β × β) ℂ) :
    dressedOp X = cleanProj α β * X + X * cleanProj α β - cleanProj α β * X * cleanProj α β := by
  unfold dressedOp
  noncomm_ring

theorem dressedOp_siteKernelOp_eq (e : ℝ) :
    dressedOp (siteKernelOp e) = cleanProj (Fin 2) (Fin 2) * siteKernelOp e +
      siteKernelOp e * cleanProj (Fin 2) (Fin 2) - (1 / 2 : ℂ) • cleanProj (Fin 2) (Fin 2) := by
  rw [dressedOp_eq_peirce, cleanProj_siteKernelOp_cleanProj]

/-- The clean vector `e₀ ⊗ vec 1`. -/
def cleanVec : Fin 2 × Fin 2 × Fin 2 → ℂ := fun s => if s.1 = 0 ∧ s.2.1 = s.2.2 then 1 else 0

/-- The dirty vector `(1 - P) w u`: `e/2` at `(0,0,0)`, `-e/2` at `(0,1,1)`, `e` at `(1,1,0)`. -/
noncomputable def dirtyVec (e : ℝ) : Fin 2 × Fin 2 × Fin 2 → ℂ := fun s =>
  if s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 = 0 then (e : ℂ) / 2
  else if s.1 = 0 ∧ s.2.1 = 1 ∧ s.2.2 = 1 then -(e : ℂ) / 2
  else if s.1 = 1 ∧ s.2.1 = 1 ∧ s.2.2 = 0 then (e : ℂ) else 0

/-- A vector of the kernel of the dressed operator off the clean face: `e_(0,1,0)`. -/
def kerVec : Fin 2 × Fin 2 × Fin 2 → ℂ := fun s =>
  if s.1 = 0 ∧ s.2.1 = 1 ∧ s.2.2 = 0 then 1 else 0

theorem dressedOp_siteKernelOp_mulVec_cleanVec (e : ℝ) :
    dressedOp (siteKernelOp e) *ᵥ cleanVec = (1 / 2 : ℂ) • cleanVec + dirtyVec e := by
  rw [dressedOp_siteKernelOp_eq, cleanProj_mul_siteKernelOp, siteKernelOp_mul_cleanProj]
  ext ⟨a, i, y⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;>
    simp [mulVec, dotProduct, cleanVec, dirtyVec, cleanProj, scaleKernel, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

theorem dressedOp_siteKernelOp_mulVec_dirtyVec (e : ℝ) :
    dressedOp (siteKernelOp e) *ᵥ dirtyVec e = ((3 * e ^ 2 / 4 : ℝ) : ℂ) • cleanVec := by
  rw [dressedOp_siteKernelOp_eq, cleanProj_mul_siteKernelOp, siteKernelOp_mul_cleanProj]
  ext ⟨a, i, y⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;>
    simp [mulVec, dotProduct, cleanVec, dirtyVec, cleanProj, scaleKernel, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

theorem dressedOp_siteKernelOp_mulVec_kerVec (e : ℝ) :
    dressedOp (siteKernelOp e) *ᵥ kerVec = 0 := by
  rw [dressedOp_siteKernelOp_eq, cleanProj_mul_siteKernelOp, siteKernelOp_mul_cleanProj]
  ext ⟨a, i, y⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;>
    simp [mulVec, dotProduct, kerVec, cleanProj, scaleKernel, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem dressedOp_siteKernelOp_mulVec_cyclicVec (e : ℝ) :
    dressedOp (siteKernelOp e) *ᵥ (cleanVec + kerVec) = (1 / 2 : ℂ) • cleanVec + dirtyVec e := by
  rw [mulVec_add, dressedOp_siteKernelOp_mulVec_cleanVec, dressedOp_siteKernelOp_mulVec_kerVec,
    add_zero]

theorem dressedOp_siteKernelOp_mulVec_sq_cyclicVec (e : ℝ) :
    dressedOp (siteKernelOp e) *ᵥ (dressedOp (siteKernelOp e) *ᵥ (cleanVec + kerVec)) =
      ((1 / 4 : ℂ) + ((3 * e ^ 2 / 4 : ℝ) : ℂ)) • cleanVec + (1 / 2 : ℂ) • dirtyVec e := by
  rw [dressedOp_siteKernelOp_mulVec_cyclicVec, mulVec_add, mulVec_smul,
    dressedOp_siteKernelOp_mulVec_cleanVec, dressedOp_siteKernelOp_mulVec_dirtyVec]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For `e ≠ 0` the vectors `v`, `O v`, `O² v` of `v = u + k` are linearly independent. -/
theorem linearIndependent_dressed_krylov {e : ℝ} (he : e ≠ 0) :
    LinearIndependent ℂ ![cleanVec + kerVec, (1 / 2 : ℂ) • cleanVec + dirtyVec e,
      ((1 / 4 : ℂ) + ((3 * e ^ 2 / 4 : ℝ) : ℂ)) • cleanVec + (1 / 2 : ℂ) • dirtyVec e] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have h0 : g 0 = 0 := by
    have h := congrFun hg (0, 1, 0)
    simp [Fin.sum_univ_three, cleanVec, kerVec, dirtyVec] at h
    linear_combination h
  have h1 : g 1 * (e : ℂ) + g 2 * ((e : ℂ) / 2) = 0 := by
    have h := congrFun hg (1, 1, 0)
    simp [Fin.sum_univ_three, cleanVec, kerVec, dirtyVec] at h
    linear_combination h
  have h2 : g 0 + g 1 * (1 / 2 + (e : ℂ) / 2) +
      g 2 * (1 / 4 + 3 * (e : ℂ) ^ 2 / 4 + (e : ℂ) / 4) = 0 := by
    have h := congrFun hg (0, 0, 0)
    simp [Fin.sum_univ_three, cleanVec, kerVec, dirtyVec] at h
    linear_combination h
  have hb : g 2 = -2 * g 1 := by
    have h : (e : ℂ) * (g 2 + 2 * g 1) = 0 := by linear_combination 2 * h1
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h he'
    · linear_combination h
  have hc : g 1 = 0 := by
    have h : (e : ℂ) ^ 2 * g 1 = 0 := by
      linear_combination (-2 / 3 : ℂ) * h2 + (2 / 3 : ℂ) * h0 +
        (2 / 3 : ℂ) * (1 / 4 + 3 * (e : ℂ) ^ 2 / 4 + (e : ℂ) / 4) * hb
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he'
    · exact h
  intro i
  fin_cases i
  · exact h0
  · exact hc
  · simp [hb, hc]

/-- `l u + q` is an eigenvector of the dressed site operator for each root `l` of
`l² = l/2 + 3e²/4`. -/
theorem dressedOp_siteKernelOp_mulVec_eigen (e : ℝ) (l : ℂ)
    (hl : l ^ 2 = l / 2 + ((3 * e ^ 2 / 4 : ℝ) : ℂ)) :
    dressedOp (siteKernelOp e) *ᵥ (l • cleanVec + dirtyVec e) =
      l • (l • cleanVec + dirtyVec e) := by
  rw [mulVec_add, mulVec_smul, dressedOp_siteKernelOp_mulVec_cleanVec,
    dressedOp_siteKernelOp_mulVec_dirtyVec]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-cleanVec s) * hl

theorem eigenVec_ne_zero {e : ℝ} (he : e ≠ 0) (l : ℂ) : l • cleanVec + dirtyVec e ≠ 0 := by
  intro h
  have h' : e = 0 := by simpa [cleanVec, dirtyVec] using congrFun h (1, 1, 0)
  exact he h'

open Polynomial in
/-- For `e ≠ 0` the minimal polynomial of the dressed site operator is
`x (x² - x/2 - 3e²/4)`. -/
theorem minpoly_dressedOp_siteKernelOp {e : ℝ} (he : e ≠ 0) :
    minpoly ℂ (dressedOp (siteKernelOp e)) =
      X * (X ^ 2 - C (1 / 2 : ℂ) * X - C ((3 * e ^ 2 / 4 : ℝ) : ℂ)) := by
  have hint : IsIntegral ℂ (dressedOp (siteKernelOp e)) := IsIntegral.of_finite ℂ _
  have hann : aeval (dressedOp (siteKernelOp e))
      (X * (X ^ 2 - C (1 / 2 : ℂ) * X - C ((3 * e ^ 2 / 4 : ℝ) : ℂ))) = 0 := by
    have hc := dressedOp_siteKernelOp_cube e
    simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sq,
      Matrix.mul_sub, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one,
      ← Matrix.mul_assoc, hc]
    abel
  have hmon : (X * (X ^ 2 - C (1 / 2 : ℂ) * X - C ((3 * e ^ 2 / 4 : ℝ) : ℂ)) : ℂ[X]).Monic := by
    monicity!
  have hdeg : (X * (X ^ 2 - C (1 / 2 : ℂ) * X - C ((3 * e ^ 2 / 4 : ℝ) : ℂ)) : ℂ[X]).natDegree =
      3 := by
    compute_degree!
  have hmin : 3 ≤ (minpoly ℂ (dressedOp (siteKernelOp e))).natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 := minpoly.aeval ℂ (dressedOp (siteKernelOp e))
    rw [aeval_eq_sum_range' hlt] at h0
    have hv := congrArg (fun M => M *ᵥ (cleanVec + kerVec)) h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_mulVec, smul_mulVec,
      pow_zero, pow_one, one_mulVec, sq, ← mulVec_mulVec, zero_mulVec] at hv
    rw [dressedOp_siteKernelOp_mulVec_sq_cyclicVec, dressedOp_siteKernelOp_mulVec_cyclicVec] at hv
    have hli := Fintype.linearIndependent_iff.1 (linearIndependent_dressed_krylov he)
      ![(minpoly ℂ (dressedOp (siteKernelOp e))).coeff 0,
        (minpoly ℂ (dressedOp (siteKernelOp e))).coeff 1,
        (minpoly ℂ (dressedOp (siteKernelOp e))).coeff 2] (by simpa [Fin.sum_univ_three] using hv)
    have hz : minpoly ℂ (dressedOp (siteKernelOp e)) = 0 := by
      ext n
      rcases n with _ | _ | _ | n
      · simpa using hli 0
      · simpa using hli 1
      · simpa using hli 2
      · rw [coeff_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact minpoly.ne_zero hint hz
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd ℂ _ hann) (by rw [hdeg]; exact hmin)).symm

end MinimalPolynomial

section DirtySign

/-- The vector `2 e_(0,0,1) - e_(1,0,0) + e_(1,1,1)` of the dirty block. -/
def dirtyWitness : Fin 2 × Fin 2 × Fin 2 → ℂ := fun s =>
  if s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 = 1 then 2
  else if s.1 = 1 ∧ s.2.1 = 0 ∧ s.2.2 = 0 then -1
  else if s.1 = 1 ∧ s.2.1 = 1 ∧ s.2.2 = 1 then 1 else 0

theorem cleanProj_mulVec_dirtyWitness : cleanProj (Fin 2) (Fin 2) *ᵥ dirtyWitness = 0 := by
  ext ⟨a, i, y⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;>
    simp [mulVec, dotProduct, cleanProj, dirtyWitness, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- On a vector of the dirty block the form of `(1 - P) X (1 - P)` is that of `X`. -/
theorem dotProduct_dirtyBlock {n : Type*} [Fintype n] [DecidableEq n] (P X : Matrix n n ℂ)
    (hP : Pᴴ = P) (v : n → ℂ) (hv : P *ᵥ v = 0) :
    star v ⬝ᵥ (((1 - P) * X * (1 - P)) *ᵥ v) = star v ⬝ᵥ (X *ᵥ v) := by
  have hq : (1 - P) *ᵥ v = v := by rw [sub_mulVec, one_mulVec, hv, sub_zero]
  have hqh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hq, dotProduct_mulVec, ← hqh, ← star_mulVec, hq]

/-- The entries of `outMap`: `χ_K(y, i, a', a)` at `(a', (a, i, y))`. -/
theorem outMap_apply {κ α β : Type*} [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (a : α) (s : α × β × β) :
    outMap K a s = heisKernel K s.2.2 s.2.1 a s.1 := by
  simp only [outMap, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, liftOp, of_apply,
    heisKernel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single s.2.2 fun j hj => by simp [Ne.symm hj]]
  simp

theorem swapL_liftedTwo_depolarizing_apply {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (s t : Fin 2 × Fin 2 × Fin 2) :
    swapL (liftedTwo (depolarizing p)) s t =
      if t.2.1 = s.2.1 then scaleKernel (1 - 4 * p / 3) t.2.2 s.2.2 s.1 t.1 else 0 := by
  rw [swapL_liftedTwo_apply, heisKernel_depolarizing h0 h1]

theorem dirtyWitness_form_swapL_liftedTwo {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    star dirtyWitness ⬝ᵥ (swapL (liftedTwo (depolarizing p)) *ᵥ dirtyWitness) =
      ((3 - 6 * (1 - 4 * p / 3) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, swapL_liftedTwo_depolarizing_apply h0 h1]
  simp [dirtyWitness, scaleKernel, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofNat]
  ring

theorem outMap_depolarizing_mulVec_dirtyWitness {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    outMap (depolarizing p) *ᵥ dirtyWitness = ![0, ((3 * (1 - 4 * p / 3) : ℝ) : ℂ)] := by
  ext a
  fin_cases a
  · simp [mulVec, dotProduct, outMap_apply, heisKernel_depolarizing h0 h1, scaleKernel,
      dirtyWitness, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, outMap_apply, heisKernel_depolarizing h0 h1, scaleKernel,
      dirtyWitness, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

theorem dirtyWitness_form_liftedThree {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    star dirtyWitness ⬝ᵥ (liftedThree (depolarizing p) *ᵥ dirtyWitness) =
      ((9 * (1 - 4 * p / 3) ^ 2 : ℝ) : ℂ) := by
  rw [liftedThree, ← gram_quadratic_form, outMap_depolarizing_mulVec_dirtyWitness h0 h1]
  simp [dotProduct, Fin.sum_univ_two, Complex.conj_ofNat]
  ring

/-- The form of `r₂ - r₃` on the dirty block at the fixed vector: `3 (1 - 3η) (1 + η)`. -/
theorem dirtyWitness_form_two_sub_three {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    star dirtyWitness ⬝ᵥ
        (((1 - cleanProj (Fin 2) (Fin 2)) * swapL (liftedTwo (depolarizing p)) *
            (1 - cleanProj (Fin 2) (Fin 2)) -
          (1 - cleanProj (Fin 2) (Fin 2)) * liftedThree (depolarizing p) *
            (1 - cleanProj (Fin 2) (Fin 2))) *ᵥ dirtyWitness) =
      ((3 * (1 - 3 * (1 - 4 * p / 3)) * (1 + (1 - 4 * p / 3)) : ℝ) : ℂ) := by
  rw [sub_mulVec, dotProduct_sub,
    dotProduct_dirtyBlock _ _ (cleanProj_conjTranspose _ _) _ cleanProj_mulVec_dirtyWitness,
    dotProduct_dirtyBlock _ _ (cleanProj_conjTranspose _ _) _ cleanProj_mulVec_dirtyWitness,
    dirtyWitness_form_swapL_liftedTwo h0 h1, dirtyWitness_form_liftedThree h0 h1]
  push_cast
  ring

/-- For `0 ≤ p < 1/2` the dirty block of `r₂ - r₃` is not positive semidefinite. -/
theorem not_posSemidef_dirty_two_sub_three {p : ℝ} (h0 : 0 ≤ p) (hp : p < 1 / 2) :
    ¬ ((1 - cleanProj (Fin 2) (Fin 2)) * swapL (liftedTwo (depolarizing p)) *
          (1 - cleanProj (Fin 2) (Fin 2)) -
        (1 - cleanProj (Fin 2) (Fin 2)) * liftedThree (depolarizing p) *
          (1 - cleanProj (Fin 2) (Fin 2))).PosSemidef := by
  intro h
  have hv := h.dotProduct_mulVec_nonneg dirtyWitness
  rw [dirtyWitness_form_two_sub_three h0 (by linarith), Complex.zero_le_real] at hv
  nlinarith [mul_pos (sub_pos.2 hp) (by linarith : (0 : ℝ) < 3 / 2 - p)]

/-- The point `p = 23/100`. -/
theorem not_posSemidef_dirty_two_sub_three_at :
    ¬ ((1 - cleanProj (Fin 2) (Fin 2)) * swapL (liftedTwo (depolarizing (23 / 100))) *
          (1 - cleanProj (Fin 2) (Fin 2)) -
        (1 - cleanProj (Fin 2) (Fin 2)) * liftedThree (depolarizing (23 / 100)) *
          (1 - cleanProj (Fin 2) (Fin 2))).PosSemidef :=
  not_posSemidef_dirty_two_sub_three (by norm_num) (by norm_num)

/-- The swap of `a` and `y` at fixed `i`. -/
def siteSwapAY : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  of fun s t => if t.1 = s.2.2 ∧ t.2.1 = s.2.1 ∧ t.2.2 = s.1 then 1 else 0

/-- One use of `D_p`: the frame-P operator of the frame-B pairing is `η F + ((1 - η)/2) 1`. -/
theorem swapL_liftedTwo_depolarizing_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    swapL (liftedTwo (depolarizing p)) =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • siteSwapAY + ((4 * p / 3 / 2 : ℝ) : ℂ) • 1 := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  rw [swapL_liftedTwo_depolarizing_apply h0 h1]
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [siteSwapAY, scaleKernel]

/-- The antisymmetric vector `e_(0,0,1) - e_(1,0,0)` of the swap of `a` and `y`. -/
def swapOddVec : Fin 2 × Fin 2 × Fin 2 → ℂ := fun s =>
  if s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 = 1 then 1
  else if s.1 = 1 ∧ s.2.1 = 0 ∧ s.2.2 = 0 then -1 else 0

theorem siteSwapAY_mulVec_swapOddVec : siteSwapAY *ᵥ swapOddVec = -swapOddVec := by
  ext ⟨a, i, y⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;>
    simp [mulVec, dotProduct, siteSwapAY, swapOddVec, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- On the antisymmetric vector the frame-P operator of the frame-B pairing is `(1 - 3η)/2`. -/
theorem swapL_liftedTwo_depolarizing_mulVec_swapOddVec {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    swapL (liftedTwo (depolarizing p)) *ᵥ swapOddVec =
      (((1 - 3 * (1 - 4 * p / 3)) / 2 : ℝ) : ℂ) • swapOddVec := by
  rw [swapL_liftedTwo_depolarizing_eq h0 h1, add_mulVec, smul_mulVec, smul_mulVec,
    siteSwapAY_mulVec_swapOddVec, one_mulVec]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  push_cast
  ring

end DirtySign

end DepolarizingThreshold
