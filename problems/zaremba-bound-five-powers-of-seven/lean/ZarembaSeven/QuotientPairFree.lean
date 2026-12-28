import ZarembaSeven.QuotientPair
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

set_option autoImplicit false

namespace ZarembaSeven

open Mat
open scoped MatrixGroups Pointwise

/-! The two quotients generate a free group of infinite index in `SL(2, ℤ)`.

In the coordinates `X = 14 x - 17 y`, `Y = 5 x - 6 y` (the matrix `[[14, -17], [5, -6]]` of
`SL(2, ℤ)` sends the cusp `6 / 5` of `h` to `∞` and the cusp `17 / 14` of `g h⁻¹` to `0`), the
quotient `g h⁻¹ = [[-475, 578], [-392, 477]]` acts as `[[1, 0], [-2, 1]]`, the quotient `h` as
`-[[1, -8], [0, 1]]`, and the parabolic `c = [[-59, 75], [-48, 61]]` as `[[-5, 12], [-3, 7]]`,
which fixes the ratio `X / Y = 2`. On the ratio `X / Y` the six sets `[-1, 0]`, `(0, 1]`,
`[-∞, -4]` with `∞`, `[4, ∞)`, `[4/3, 2]` and `(2, 8/3]`, written as signs of binary quadratic
forms, are pairwise disjoint; each generator maps the complement of its second set into its
first set (`pingX_maps`). By the ping-pong lemma `g h⁻¹, h, c` are a free basis of the group
they generate (`pingGen_injective`). So `g, h` are a free basis of `⟨g, h⟩`
(`quotientPair_free`), no positive power of `c` lies in `⟨g, h⟩`, and `⟨g, h⟩` has infinite
index in `SL(2, ℤ)` (`quotientPair_index_eq_zero`). -/

section Schottky

/-- The element of `SL(2, ℤ)` with the entries of a matrix of determinant one. -/
def slOfMat (M : Mat) (hM : det M = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![M.q, M.b], ![M.a, M.s]], by
    rw [Matrix.det_fin_two_of]
    unfold det at hM
    linear_combination hM⟩

/-- The entries of `g`, checked by `decide` on this one matrix. -/
theorem ellipticQuotient_eq : ellipticQuotient = ⟨-1125, 1342, -928, 1107⟩ := by
  ext <;> decide +kernel

/-- The entries of `h`, checked by `decide` on this one matrix. -/
theorem parabolicQuotient_eq : parabolicQuotient = ⟨-241, 288, -200, 239⟩ := by
  ext <;> decide +kernel

/-- `g` in `SL(2, ℤ)`. -/
def ellipticSL : SL(2, ℤ) := slOfMat ellipticQuotient det_ellipticQuotient

/-- `h` in `SL(2, ℤ)`. -/
def parabolicSL : SL(2, ℤ) := slOfMat parabolicQuotient det_parabolicQuotient

/-- The parabolic quotient `g h⁻¹`, with the cusp `17 / 14`; its determinant is checked by
`decide` on this one matrix. -/
def cuspPairSL : SL(2, ℤ) := slOfMat ⟨-475, 578, -392, 477⟩ (by decide +kernel)

/-- The parabolic matrix with the cusp `5 / 4`, in the gap of the ping-pong sets of `g h⁻¹` and
`h`; its determinant is checked by `decide` on this one matrix. -/
def gapCuspSL : SL(2, ℤ) := slOfMat ⟨-59, 75, -48, 61⟩ (by decide +kernel)

theorem ellipticSL_eq : ellipticSL = cuspPairSL * parabolicSL := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticSL, parabolicSL, cuspPairSL, slOfMat, ellipticQuotient_eq, parabolicQuotient_eq,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- A nonzero vector of `ℤ ^ 2`. -/
@[ext] structure NonzeroVec where
  /-- the first coordinate -/
  x : ℤ
  /-- the second coordinate -/
  y : ℤ
  /-- one coordinate is not zero -/
  ne : x ≠ 0 ∨ y ≠ 0

/-- The product of a matrix of `SL(2, ℤ)` and a nonzero vector. -/
def slSmul (γ : SL(2, ℤ)) (v : NonzeroVec) : NonzeroVec where
  x := γ.1 0 0 * v.x + γ.1 0 1 * v.y
  y := γ.1 1 0 * v.x + γ.1 1 1 * v.y
  ne := by
    have hd : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact γ.2
    by_contra hc
    push Not at hc
    rcases v.ne with hx | hy
    · exact hx (by linear_combination γ.1 1 1 * hc.1 - γ.1 0 1 * hc.2 - v.x * hd)
    · exact hy (by linear_combination -(γ.1 1 0) * hc.1 + γ.1 0 0 * hc.2 - v.y * hd)

instance : MulAction SL(2, ℤ) NonzeroVec where
  smul := slSmul
  one_smul v := by
    change slSmul 1 v = v
    ext <;> simp [slSmul]
  mul_smul γ δ v := by
    change slSmul (γ * δ) v = slSmul γ (slSmul δ v)
    ext <;> simp [slSmul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem slOfMat_smul (M : Mat) (hM : det M = 1) (v : NonzeroVec) :
    (slOfMat M hM • v).x = M.q * v.x + M.b * v.y ∧
      (slOfMat M hM • v).y = M.a * v.x + M.s * v.y :=
  ⟨rfl, rfl⟩

/-- The first coordinate in the frame of the two cusps. -/
def frameX (v : NonzeroVec) : ℤ := 14 * v.x - 17 * v.y

/-- The second coordinate in the frame of the two cusps. -/
def frameY (v : NonzeroVec) : ℤ := 5 * v.x - 6 * v.y

theorem frame_ne (v : NonzeroVec) : frameX v ≠ 0 ∨ frameY v ≠ 0 := by
  by_contra hc
  push Not at hc
  unfold frameX frameY at hc
  rcases v.ne with hx | hy
  · exact hx (by linear_combination -6 * hc.1 + 17 * hc.2)
  · exact hy (by linear_combination -5 * hc.1 + 14 * hc.2)

theorem frame_sq_pos (v : NonzeroVec) : 0 < frameX v ^ 2 + frameY v ^ 2 := by
  rcases frame_ne v with h | h
  · have := lt_of_le_of_ne (sq_nonneg (frameX v)) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (frameY v)]
  · have := lt_of_le_of_ne (sq_nonneg (frameY v)) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (frameX v)]

/-- The first set of `g h⁻¹`: the ratio `X / Y` in `[-1, 0]`. -/
def setXA : Set NonzeroVec := {v | frameX v ^ 2 + frameX v * frameY v ≤ 0}

/-- The second set of `g h⁻¹`: the ratio `X / Y` in `(0, 1]`. -/
def setYA : Set NonzeroVec :=
  {v | frameX v ≠ 0 ∧ frameX v ^ 2 - frameX v * frameY v ≤ 0}

/-- The first set of `h`: the ratio `X / Y` in `[-∞, -4]` or `∞`. -/
def setXB : Set NonzeroVec := {v | frameX v * frameY v + 4 * frameY v ^ 2 ≤ 0}

/-- The second set of `h`: the ratio `X / Y` in `[4, ∞)`. -/
def setYB : Set NonzeroVec :=
  {v | frameY v ≠ 0 ∧ 4 * frameY v ^ 2 - frameX v * frameY v ≤ 0}

/-- The first set of `c`: the ratio `X / Y` in `[4/3, 2]`. -/
def setXC : Set NonzeroVec :=
  {v | 3 * frameX v ^ 2 - 10 * frameX v * frameY v + 8 * frameY v ^ 2 ≤ 0}

/-- The second set of `c`: the ratio `X / Y` in `(2, 8/3]`. -/
def setYC : Set NonzeroVec :=
  {v | frameX v - 2 * frameY v ≠ 0 ∧
    3 * frameX v ^ 2 - 14 * frameX v * frameY v + 16 * frameY v ^ 2 ≤ 0}

theorem disjoint_XA_YA : Disjoint setXA setYA := Set.disjoint_left.mpr fun v h1 h2 => by
  have := lt_of_le_of_ne (sq_nonneg (frameX v)) (Ne.symm (pow_ne_zero 2 h2.1))
  simp only [setXA, Set.mem_ofPred_eq] at h1
  nlinarith [h2.2]

theorem disjoint_XB_YB : Disjoint setXB setYB := Set.disjoint_left.mpr fun v h1 h2 => by
  have := lt_of_le_of_ne (sq_nonneg (frameY v)) (Ne.symm (pow_ne_zero 2 h2.1))
  simp only [setXB, Set.mem_ofPred_eq] at h1
  nlinarith [h2.2]

theorem disjoint_XC_YC : Disjoint setXC setYC := Set.disjoint_left.mpr fun v h1 h2 => by
  have := lt_of_le_of_ne (sq_nonneg (frameX v - 2 * frameY v)) (Ne.symm (pow_ne_zero 2 h2.1))
  simp only [setXC, Set.mem_ofPred_eq] at h1
  nlinarith [h2.2]

theorem disjoint_XA_XB : Disjoint setXA setXB := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXA, setXB, Set.mem_ofPred_eq] at h1 h2
  nlinarith [frame_sq_pos v, sq_nonneg (2 * frameX v + 2 * frameY v),
    sq_nonneg (2 * frameX v + 8 * frameY v)]

theorem disjoint_XA_YB : Disjoint setXA setYB := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXA, Set.mem_ofPred_eq] at h1
  nlinarith [frame_sq_pos v, h2.2]

theorem disjoint_XA_XC : Disjoint setXA setXC := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXA, setXC, Set.mem_ofPred_eq] at h1 h2
  nlinarith [frame_sq_pos v]

theorem disjoint_XA_YC : Disjoint setXA setYC := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXA, Set.mem_ofPred_eq] at h1
  nlinarith [frame_sq_pos v, h2.2]

theorem disjoint_YA_XB : Disjoint setYA setXB := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXB, Set.mem_ofPred_eq] at h2
  nlinarith [frame_sq_pos v, h1.2]

theorem disjoint_YA_YB : Disjoint setYA setYB := Set.disjoint_left.mpr fun v h1 h2 => by
  nlinarith [frame_sq_pos v, h1.2, h2.2, sq_nonneg (2 * frameX v - 2 * frameY v),
    sq_nonneg (-2 * frameX v + 8 * frameY v)]

theorem disjoint_YA_XC : Disjoint setYA setXC := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXC, Set.mem_ofPred_eq] at h2
  nlinarith [frame_sq_pos v, h1.2, sq_nonneg (10 * frameX v - 12 * frameY v),
    sq_nonneg (-12 * frameX v + 16 * frameY v)]

theorem disjoint_YA_YC : Disjoint setYA setYC := Set.disjoint_left.mpr fun v h1 h2 => by
  nlinarith [frame_sq_pos v, h1.2, h2.2, sq_nonneg (10 * frameX v - 16 * frameY v),
    sq_nonneg (-16 * frameX v + 32 * frameY v)]

theorem disjoint_XB_XC : Disjoint setXB setXC := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXB, setXC, Set.mem_ofPred_eq] at h1 h2
  nlinarith [frame_sq_pos v]

theorem disjoint_XB_YC : Disjoint setXB setYC := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXB, Set.mem_ofPred_eq] at h1
  nlinarith [frame_sq_pos v, h2.2]

theorem disjoint_YB_XC : Disjoint setYB setXC := Set.disjoint_left.mpr fun v h1 h2 => by
  simp only [setXC, Set.mem_ofPred_eq] at h2
  nlinarith [frame_sq_pos v, h1.2, sq_nonneg (6 * frameX v - 24 * frameY v),
    sq_nonneg (-24 * frameX v + 128 * frameY v)]

theorem disjoint_YB_YC : Disjoint setYB setYC := Set.disjoint_left.mpr fun v h1 h2 => by
  nlinarith [frame_sq_pos v, h1.2, h2.2, sq_nonneg (6 * frameX v - 24 * frameY v),
    sq_nonneg (-24 * frameX v + 112 * frameY v)]

theorem frame_cuspPair (v : NonzeroVec) :
    frameX (cuspPairSL • v) = frameX v ∧ frameY (cuspPairSL • v) = frameY v - 2 * frameX v := by
  obtain ⟨h1, h2⟩ := slOfMat_smul ⟨-475, 578, -392, 477⟩ (by decide +kernel) v
  unfold frameX frameY
  constructor <;> simp only [cuspPairSL, h1, h2] <;> ring

theorem frame_parabolic (v : NonzeroVec) :
    frameX (parabolicSL • v) = -frameX v + 8 * frameY v ∧
      frameY (parabolicSL • v) = -frameY v := by
  obtain ⟨h1, h2⟩ := slOfMat_smul parabolicQuotient det_parabolicQuotient v
  unfold frameX frameY
  constructor <;> simp only [parabolicSL, h1, h2] <;> simp only [parabolicQuotient_eq] <;> ring

theorem frame_gapCusp (v : NonzeroVec) :
    frameX (gapCuspSL • v) = -5 * frameX v + 12 * frameY v ∧
      frameY (gapCuspSL • v) = -3 * frameX v + 7 * frameY v := by
  obtain ⟨h1, h2⟩ := slOfMat_smul ⟨-59, 75, -48, 61⟩ (by decide +kernel) v
  unfold frameX frameY
  constructor <;> simp only [gapCuspSL, h1, h2] <;> ring

theorem cuspPair_maps : cuspPairSL • setYAᶜ ⊆ setXA := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨e1, e2⟩ := frame_cuspPair v
  simp only [setXA, setYA, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not,
    not_le] at hv ⊢
  rw [e1, e2]
  rcases hv with h | h
  · rw [h]; norm_num
  · nlinarith

theorem parabolic_maps : parabolicSL • setYBᶜ ⊆ setXB := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨e1, e2⟩ := frame_parabolic v
  simp only [setXB, setYB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not,
    not_le] at hv ⊢
  rw [e1, e2]
  rcases hv with h | h
  · rw [h]; norm_num
  · nlinarith

theorem gapCusp_maps : gapCuspSL • setYCᶜ ⊆ setXC := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨e1, e2⟩ := frame_gapCusp v
  simp only [setXC, setYC, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not,
    not_le] at hv ⊢
  rw [e1, e2]
  rcases hv with h | h
  · have hx : frameX v = 2 * frameY v := by linarith
    rw [hx]; ring_nf; exact le_refl _
  · nlinarith

/-- For a bijective action the second ping-pong inclusion is the first one read backwards. -/
theorem inv_smul_compl_subset {G α : Type*} [Group G] [MulAction G α] (g : G) (X Y : Set α)
    (h : g • Yᶜ ⊆ X) : g⁻¹ • Xᶜ ⊆ Y := by
  rintro _ ⟨v, hv, rfl⟩
  by_contra hy
  exact hv (by simpa using h ⟨g⁻¹ • v, hy, rfl⟩)

/-- The three generators of the ping-pong. -/
def pingGen : Fin 3 → SL(2, ℤ) := ![cuspPairSL, parabolicSL, gapCuspSL]

/-- The first sets of the ping-pong. -/
def pingX : Fin 3 → Set NonzeroVec := ![setXA, setXB, setXC]

/-- The second sets of the ping-pong. -/
def pingY : Fin 3 → Set NonzeroVec := ![setYA, setYB, setYC]

/-- The vector of the cusp `17 / 14` lies in the first set of `g h⁻¹`. -/
theorem setXA_nonempty : setXA.Nonempty :=
  ⟨⟨17, 14, Or.inl (by decide)⟩, by norm_num [setXA, frameX, frameY]⟩

/-- The vector of the cusp `6 / 5` lies in the first set of `h`. -/
theorem setXB_nonempty : setXB.Nonempty :=
  ⟨⟨-6, -5, Or.inl (by decide)⟩, by norm_num [setXB, frameX, frameY]⟩

/-- The vector of the cusp `5 / 4` lies in the first set of `c`. -/
theorem setXC_nonempty : setXC.Nonempty :=
  ⟨⟨5, 4, Or.inl (by decide)⟩, by norm_num [setXC, frameX, frameY]⟩

theorem pingX_nonempty : ∀ i, (pingX i).Nonempty := by
  intro i
  fin_cases i
  · exact setXA_nonempty
  · exact setXB_nonempty
  · exact setXC_nonempty

theorem pingX_disjoint : Pairwise (Function.onFun Disjoint pingX) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disjoint_XA_XB
  · exact disjoint_XA_XC
  · exact disjoint_XA_XB.symm
  · exact absurd rfl hij
  · exact disjoint_XB_XC
  · exact disjoint_XA_XC.symm
  · exact disjoint_XB_XC.symm
  · exact absurd rfl hij

theorem pingY_disjoint : Pairwise (Function.onFun Disjoint pingY) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disjoint_YA_YB
  · exact disjoint_YA_YC
  · exact disjoint_YA_YB.symm
  · exact absurd rfl hij
  · exact disjoint_YB_YC
  · exact disjoint_YA_YC.symm
  · exact disjoint_YB_YC.symm
  · exact absurd rfl hij

theorem pingXY_disjoint : ∀ i j, Disjoint (pingX i) (pingY j) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact disjoint_XA_YA
  · exact disjoint_XA_YB
  · exact disjoint_XA_YC
  · exact disjoint_YA_XB.symm
  · exact disjoint_XB_YB
  · exact disjoint_XB_YC
  · exact disjoint_YA_XC.symm
  · exact disjoint_YB_XC.symm
  · exact disjoint_XC_YC

theorem pingX_maps : ∀ i, pingGen i • (pingY i)ᶜ ⊆ pingX i := by
  intro i
  fin_cases i
  · exact cuspPair_maps
  · exact parabolic_maps
  · exact gapCusp_maps

/-- `g h⁻¹`, `h` and `c` are a free basis of the group they generate (ping-pong). -/
theorem pingGen_injective : Function.Injective (FreeGroup.lift pingGen) :=
  FreeGroup.injective_lift_of_ping_pong pingGen pingX pingY pingX_nonempty pingX_disjoint
    pingY_disjoint pingXY_disjoint pingX_maps
    (fun i => inv_smul_compl_subset (pingGen i) _ _ (pingX_maps i))

/-- The words in `g, h` as words in `g h⁻¹, h, c`. -/
def pairToTriple : FreeGroup (Fin 2) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 1]

/-- A left inverse of `pairToTriple`. -/
def tripleToPair : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0 * (FreeGroup.of 1)⁻¹, FreeGroup.of 1, 1]

theorem tripleToPair_comp : tripleToPair.comp pairToTriple = MonoidHom.id _ := by
  ext i
  fin_cases i <;> simp [tripleToPair, pairToTriple]

theorem lift_pair_eq :
    FreeGroup.lift ![ellipticSL, parabolicSL] = (FreeGroup.lift pingGen).comp pairToTriple := by
  ext i
  fin_cases i <;> simp [pairToTriple, pingGen, ellipticSL_eq]

/-- `g` and `h` are a free basis of the group they generate. -/
theorem quotientPair_free : Function.Injective (FreeGroup.lift ![ellipticSL, parabolicSL]) := by
  rw [lift_pair_eq, MonoidHom.coe_comp]
  refine pingGen_injective.comp (Function.LeftInverse.injective (g := tripleToPair) ?_)
  intro w
  rw [← MonoidHom.comp_apply, tripleToPair_comp, MonoidHom.id_apply]

/-- The number of letters `c` of a word in `g h⁻¹, h, c`, counted with sign. -/
def gapLetterCount : FreeGroup (Fin 3) →* Multiplicative ℤ :=
  FreeGroup.lift ![1, 1, Multiplicative.ofAdd 1]

/-- The group generated by `g` and `h` has infinite index in `SL(2, ℤ)`. -/
theorem quotientPair_index_eq_zero :
    (Subgroup.closure {ellipticSL, parabolicSL}).index = 0 := by
  by_contra hne
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hne gapCuspSL
  have hle : Subgroup.closure {ellipticSL, parabolicSL} ≤
      (FreeGroup.lift ![ellipticSL, parabolicSL]).range := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp⟩
    · exact ⟨FreeGroup.of 1, by simp⟩
  obtain ⟨w, hw⟩ := hle hmem
  have h1 : FreeGroup.lift pingGen (pairToTriple w) =
      FreeGroup.lift pingGen (FreeGroup.of 2 ^ n) := by
    rw [← MonoidHom.comp_apply, ← lift_pair_eq, hw, map_pow, FreeGroup.lift_apply_of]
    rfl
  have h2 := congrArg gapLetterCount (pingGen_injective h1)
  have h3 : gapLetterCount.comp pairToTriple = 1 := by
    ext i
    fin_cases i <;> simp [gapLetterCount, pairToTriple]
  have h5 : gapLetterCount (FreeGroup.of 2) = Multiplicative.ofAdd 1 := by
    simp [gapLetterCount]
  rw [← MonoidHom.comp_apply, h3, MonoidHom.one_apply, map_pow, h5, ← ofAdd_nsmul] at h2
  have h4 := congrArg Multiplicative.toAdd h2
  simp at h4
  omega

end Schottky

end ZarembaSeven
