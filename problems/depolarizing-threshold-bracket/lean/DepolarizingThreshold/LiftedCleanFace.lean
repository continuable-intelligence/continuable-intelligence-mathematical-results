import DepolarizingThreshold.LiftedKadisonSchwarz
import DepolarizingThreshold.NearQuarter

/-!
The clean face of the lifted Kadison-Schwarz operators and the dressed operator of one use of
the depolarizing channel.

For a trace-preserving Kraus family `K` the defect of every Kraus operator vanishes on the lifted
vectors `x ⊗ conj vec 1` (`defectMap_mulVec_liftVec_one`), so the Kadison-Schwarz difference
`liftedOne K - liftedThree K` kills them (`liftedOne_sub_liftedThree_mulVec_liftVec_one`), for
every number of uses of `D_p` (`liftedOne_sub_liftedThree_mulVec_liftVec_one_depolarizing`). With
the projector `cleanProj α β` on the span of these vectors (the clean face) the difference lives on
the complement on both sides, so the dressed operators `X - (1 - P) X (1 - P)` of `liftedOne K`
and `liftedThree K` coincide (`dressedOp_liftedOne_eq_liftedThree`).

The cube law (`dressed_cube_law`): if a projector `P` compresses `X` to `h P` and
`P X X P = (h² + c) P`, the dressed operator `O = X - (1 - P) X (1 - P)` obeys
`O³ = h O² + c O`. For one use of `D_p`, `η = 1 - 4p/3`, `liftedOne` is the site operator
`δ(y, y') χ_η(i, i', a, a')` (`liftedOne_depolarizing`) with `h = 1/2` and `c = 3η²/4`, so its
dressed operator, which is also that of `liftedThree`, is annihilated by `x (x² - x/2 - 3η²/4)`
(`dressedOp_liftedOne_depolarizing_cube`, `dressedOp_liftedThree_depolarizing_cube`): its
eigenvalues lie in `{0, (1 + √(1 + 12η²))/4, (1 - √(1 + 12η²))/4}`.

Tactic marks: `fin_cases` 5 uses, each on the 64 entries of one fixed 8 x 8 identity.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section Face

/-- On the clean face `x ⊗ conj vec 1` the defect of every Kraus operator of a trace-preserving
family vanishes. -/
theorem defectMap_mulVec_liftVec_one {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) (k : κ)
    (x : α → ℂ) : defectMap K k *ᵥ liftVec x (1 : Matrix β β ℂ) = 0 := by
  rw [defectMap_mulVec, conjTranspose_one, Matrix.one_mul, adjointMap_one hK, conjTranspose_one,
    Matrix.mul_one, sub_self, zero_mulVec]

/-- The face lemma: the Kadison-Schwarz difference of the lifted operators kills the clean face. -/
theorem liftedOne_sub_liftedThree_mulVec_liftVec_one {κ α β : Type*} [Fintype κ] [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) (x : α → ℂ) :
    (liftedOne K - liftedThree K) *ᵥ liftVec x (1 : Matrix β β ℂ) = 0 := by
  rw [liftedOne_sub_liftedThree hK, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← mulVec_mulVec, defectMap_mulVec_liftVec_one hK, mulVec_zero]

/-- The two lifted operators have the same columns at the clean face. -/
theorem liftedOne_mulVec_liftVec_one {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    (x : α → ℂ) :
    liftedOne K *ᵥ liftVec x (1 : Matrix β β ℂ) = liftedThree K *ᵥ liftVec x 1 := by
  have h := liftedOne_sub_liftedThree_mulVec_liftVec_one hK x
  rwa [sub_mulVec, sub_eq_zero] at h

/-- The face lemma for `m` uses of `D_p`, `0 ≤ p ≤ 1`. -/
theorem liftedOne_sub_liftedThree_mulVec_liftVec_one_depolarizing {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (m : ℕ) (x : (Fin m → Fin 2) → ℂ) :
    (liftedOne (krausPow (depolarizing p) m) - liftedThree (krausPow (depolarizing p) m)) *ᵥ
      liftVec x (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) = 0 :=
  liftedOne_sub_liftedThree_mulVec_liftVec_one
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m) x

/-- The projector on the clean face `span {x ⊗ conj vec 1}`: the entry
`δ(a, a') δ(i, y) δ(i', y') / |β|` at `((a, i, y), (a', i', y'))`. -/
noncomputable def cleanProj (α β : Type*) [Fintype β] [DecidableEq α] [DecidableEq β] :
    Matrix (α × β × β) (α × β × β) ℂ :=
  of fun s t => if s.1 = t.1 ∧ s.2.1 = s.2.2 ∧ t.2.1 = t.2.2 then ((Fintype.card β : ℂ))⁻¹ else 0

theorem liftVec_single_one_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α)
    (u : α × β × β) :
    liftVec (Pi.single a (1 : ℂ)) (1 : Matrix β β ℂ) u =
      if u.1 = a ∧ u.2.1 = u.2.2 then 1 else 0 := by
  by_cases h1 : u.1 = a <;> by_cases h2 : u.2.1 = u.2.2 <;>
    simp [liftVec, Matrix.one_apply, h1, h2]

/-- An operator that kills the clean face vanishes after the clean projector. -/
theorem mul_cleanProj_eq_zero {ι α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix ι (α × β × β) ℂ}
    (h : ∀ x : α → ℂ, M *ᵥ liftVec x (1 : Matrix β β ℂ) = 0) : M * cleanProj α β = 0 := by
  ext s t
  have hx := congrFun (h (Pi.single t.1 1)) s
  simp only [mulVec, dotProduct, liftVec_single_one_apply, Pi.zero_apply] at hx
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases ht : t.2.1 = t.2.2
  · calc ∑ u, M s u * cleanProj α β u t
          = ((Fintype.card β : ℂ))⁻¹ *
              ∑ u, M s u * (if u.1 = t.1 ∧ u.2.1 = u.2.2 then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [cleanProj, of_apply, ht, and_true]
            split_ifs <;> ring
      _ = 0 := by rw [hx, mul_zero]
  · refine Finset.sum_eq_zero fun u _ => ?_
    simp [cleanProj, ht]

theorem cleanProj_conjTranspose (α β : Type*) [Fintype β] [DecidableEq α] [DecidableEq β] :
    (cleanProj α β)ᴴ = cleanProj α β := by
  ext s t
  simp only [conjTranspose_apply, cleanProj, of_apply]
  by_cases h : s.1 = t.1 ∧ s.2.1 = s.2.2 ∧ t.2.1 = t.2.2
  · rw [if_pos ⟨h.1.symm, h.2.2, h.2.1⟩, if_pos h, star_inv₀, star_natCast]
  · rw [if_neg fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩, if_neg h, star_zero]

/-- The dressed operator `X - (1 - P) X (1 - P)`, `P` the clean projector: `X` without its block
on the complement of the clean face. -/
noncomputable def dressedOp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (X : Matrix (α × β × β) (α × β × β) ℂ) : Matrix (α × β × β) (α × β × β) ℂ :=
  X - (1 - cleanProj α β) * X * (1 - cleanProj α β)

/-- For a trace-preserving family the dressed operators of `liftedOne K` and `liftedThree K`
coincide: their difference lives on the complement of the clean face on both sides. -/
theorem dressedOp_liftedOne_eq_liftedThree {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) :
    dressedOp (liftedOne K) = dressedOp (liftedThree K) := by
  set D := liftedOne K - liftedThree K with hD
  have hDP : D * cleanProj α β = 0 :=
    mul_cleanProj_eq_zero fun x => liftedOne_sub_liftedThree_mulVec_liftVec_one hK x
  have hDh : Dᴴ = D := (posSemidef_liftedOne_sub_liftedThree hK).1.eq
  have hPD : cleanProj α β * D = 0 := by
    have h := congrArg conjTranspose hDP
    rwa [conjTranspose_mul, cleanProj_conjTranspose, hDh, conjTranspose_zero] at h
  have key : (1 - cleanProj α β) * D * (1 - cleanProj α β) = D := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPD, sub_zero, Matrix.mul_sub, Matrix.mul_one, hDP,
      sub_zero]
  have hA : liftedOne K = liftedThree K + D := by
    rw [hD]
    abel
  unfold dressedOp
  rw [hA, Matrix.mul_add, Matrix.add_mul, key]
  abel

end Face

section CubeLaw

/-- The cube law of a dressed operator: if the projector `P` compresses `X` to `h P` and
`P X X P = (h² + c) P`, then `O = X - (1 - P) X (1 - P)` obeys `O³ = h O² + c O`. -/
theorem dressed_cube_law {n : Type*} [Fintype n] [DecidableEq n] (P X : Matrix n n ℂ) (h c : ℂ)
    (hP : P * P = P) (hX : P * X * P = h • P) (hXX : P * X * (X * P) = (h ^ 2 + c) • P) :
    (X - (1 - P) * X * (1 - P)) * (X - (1 - P) * X * (1 - P)) * (X - (1 - P) * X * (1 - P)) =
      h • ((X - (1 - P) * X * (1 - P)) * (X - (1 - P) * X * (1 - P))) +
        c • (X - (1 - P) * X * (1 - P)) := by
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [Matrix.mul_sub, Matrix.mul_one, hQP, sub_zero]
  have hO : X - (1 - P) * X * (1 - P) = h • P + P * X * (1 - P) + (1 - P) * X * P := by
    rw [← hX]
    noncomm_ring
  have hab0 : P * X * (1 - P) * ((1 - P) * X * P) = c • P := by
    have e1 : P * X * (1 - P) * ((1 - P) * X * P) = P * X * ((1 - P) * (1 - P)) * X * P := by
      simp only [Matrix.mul_assoc]
    have e2 : P * X * (1 - P) * X * P = P * X * (X * P) - P * X * P * (X * P) := by
      noncomm_ring
    have e3 : P * X * P * (X * P) = h ^ 2 • P := by
      rw [hX, Matrix.smul_mul, ← Matrix.mul_assoc, hX, smul_smul, sq]
    rw [e1, hQQ, e2, hXX, e3, add_smul, add_sub_cancel_left]
  obtain ⟨a, ha⟩ : ∃ a, a = P * X * (1 - P) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - P) * X * P := ⟨_, rfl⟩
  rw [hO, ← ha, ← hb]
  have hPa : P * a = a := by rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  have haP : a * P = 0 := by rw [ha, Matrix.mul_assoc, hQP, Matrix.mul_zero]
  have hPb : P * b = 0 := by
    rw [hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mul]
  have hbP : b * P = b := by rw [hb, Matrix.mul_assoc, hP]
  have haa : a * a = 0 := by
    rw [ha, show P * X * (1 - P) * (P * X * (1 - P)) = P * X * ((1 - P) * P) * X * (1 - P) by
      simp only [Matrix.mul_assoc], hQP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hbb : b * b = 0 := by
    rw [hb, show (1 - P) * X * P * ((1 - P) * X * P) = (1 - P) * X * (P * (1 - P)) * X * P by
      simp only [Matrix.mul_assoc], hPQ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hab : a * b = c • P := by rw [ha, hb, hab0]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    hP, hPa, haP, hPb, hbP, haa, hbb, hab, smul_zero, Matrix.mul_zero, add_zero, zero_add,
    smul_smul, smul_add]
  module

end CubeLaw

section OneUse

/-- The entries of `liftedOne`: `δ(y, y') χ_K(i, i', a, a')`. -/
theorem liftedOne_apply {κ α β : Type*} [Fintype κ] [Fintype β] [DecidableEq β]
    (K : κ → Matrix β α ℂ) (s t : α × β × β) :
    liftedOne K s t = if s.2.2 = t.2.2 then heisKernel K s.2.1 t.2.1 s.1 t.1 else 0 := by
  simp only [liftedOne, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, liftOp, of_apply,
    heisKernel]
  by_cases h : s.2.2 = t.2.2
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single t.2.2]
    · simp [h]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : s.2.2 = i
    · have h2 : ¬ t.2.2 = i := fun h2 => h (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

/-- The site operator `δ(y, y') χ_e(i, i', a, a')` on `(a, i, y)`. -/
noncomputable def siteKernelOp (e : ℝ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  of fun s t => if s.2.2 = t.2.2 then scaleKernel e s.2.1 t.2.1 s.1 t.1 else 0

/-- One use of `D_p`: `liftedOne` is the site operator at `η = 1 - 4p/3`. -/
theorem liftedOne_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    liftedOne (depolarizing p) = siteKernelOp (1 - 4 * p / 3) := by
  ext s t
  rw [liftedOne_apply, heisKernel_depolarizing h0 h1]
  simp only [siteKernelOp, of_apply]

theorem cleanProj_two_mul_self :
    cleanProj (Fin 2) (Fin 2) * cleanProj (Fin 2) (Fin 2) = cleanProj (Fin 2) (Fin 2) := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [cleanProj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- `P w` in closed form. -/
theorem cleanProj_mul_siteKernelOp (e : ℝ) :
    cleanProj (Fin 2) (Fin 2) * siteKernelOp e =
      of fun s t => if s.2.1 = s.2.2 then scaleKernel e t.2.1 t.2.2 t.1 s.1 / 2 else 0 := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [cleanProj, siteKernelOp, scaleKernel, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

/-- `w P` in closed form. -/
theorem siteKernelOp_mul_cleanProj (e : ℝ) :
    siteKernelOp e * cleanProj (Fin 2) (Fin 2) =
      of fun s t => if t.2.1 = t.2.2 then scaleKernel e s.2.1 s.2.2 s.1 t.1 / 2 else 0 := by
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [cleanProj, siteKernelOp, scaleKernel, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

/-- The clean face compresses the site operator to `1/2`. -/
theorem cleanProj_siteKernelOp_cleanProj (e : ℝ) :
    cleanProj (Fin 2) (Fin 2) * siteKernelOp e * cleanProj (Fin 2) (Fin 2) =
      (1 / 2 : ℂ) • cleanProj (Fin 2) (Fin 2) := by
  rw [cleanProj_mul_siteKernelOp]
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [cleanProj, scaleKernel, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

/-- `P w w P = (1/4 + 3e²/4) P`: the coupling of the clean face to its complement is `3e²/4`
times an isometry. -/
theorem cleanProj_siteKernelOp_sq_cleanProj (e : ℝ) :
    cleanProj (Fin 2) (Fin 2) * siteKernelOp e * (siteKernelOp e * cleanProj (Fin 2) (Fin 2)) =
      ((1 / 2 : ℂ) ^ 2 + ((3 * e ^ 2 / 4 : ℝ) : ℂ)) • cleanProj (Fin 2) (Fin 2) := by
  rw [cleanProj_mul_siteKernelOp, siteKernelOp_mul_cleanProj]
  ext ⟨a, i, y⟩ ⟨b, j, z⟩
  fin_cases a <;> fin_cases i <;> fin_cases y <;> fin_cases b <;> fin_cases j <;> fin_cases z <;>
    simp [cleanProj, scaleKernel, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

/-- The dressed site operator is annihilated by `x (x² - x/2 - 3e²/4)`. -/
theorem dressedOp_siteKernelOp_cube (e : ℝ) :
    dressedOp (siteKernelOp e) * dressedOp (siteKernelOp e) * dressedOp (siteKernelOp e) =
      (1 / 2 : ℂ) • (dressedOp (siteKernelOp e) * dressedOp (siteKernelOp e)) +
        ((3 * e ^ 2 / 4 : ℝ) : ℂ) • dressedOp (siteKernelOp e) :=
  dressed_cube_law _ _ _ _ cleanProj_two_mul_self (cleanProj_siteKernelOp_cleanProj e)
    (cleanProj_siteKernelOp_sq_cleanProj e)

/-- One use of `D_p`: the dressed operator of `liftedOne` is annihilated by
`x (x² - x/2 - 3η²/4)`, `η = 1 - 4p/3`. -/
theorem dressedOp_liftedOne_depolarizing_cube {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    dressedOp (liftedOne (depolarizing p)) * dressedOp (liftedOne (depolarizing p)) *
        dressedOp (liftedOne (depolarizing p)) =
      (1 / 2 : ℂ) • (dressedOp (liftedOne (depolarizing p)) *
          dressedOp (liftedOne (depolarizing p))) +
        ((3 * (1 - 4 * p / 3) ^ 2 / 4 : ℝ) : ℂ) • dressedOp (liftedOne (depolarizing p)) := by
  rw [liftedOne_depolarizing h0 h1]
  exact dressedOp_siteKernelOp_cube _

/-- The same law for `liftedThree`, whose dressed operator is the same. -/
theorem dressedOp_liftedThree_depolarizing_cube {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    dressedOp (liftedThree (depolarizing p)) * dressedOp (liftedThree (depolarizing p)) *
        dressedOp (liftedThree (depolarizing p)) =
      (1 / 2 : ℂ) • (dressedOp (liftedThree (depolarizing p)) *
          dressedOp (liftedThree (depolarizing p))) +
        ((3 * (1 - 4 * p / 3) ^ 2 / 4 : ℝ) : ℂ) • dressedOp (liftedThree (depolarizing p)) := by
  rw [← dressedOp_liftedOne_eq_liftedThree (depolarizing_isTracePreserving h0 h1)]
  exact dressedOp_liftedOne_depolarizing_cube h0 h1

end OneUse

end DepolarizingThreshold
